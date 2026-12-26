import Mathlib
import Conjectures.TriangleLogSaving.Ow04.OWBase
import Conjectures.TriangleLogSaving.Ow04.OWIncidence

/- Adapted to the 184 rows of OW04 from Oj04, Apache-2.0.
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f3ac0d6f02e17f7dd7ff39b0557c866a59188203/lean/Conjectures/TriangleLogSaving/Oj04
The disjoint-pair masks and traces are regenerated for OW04. Row 177
is partitioned into rows 1, 6 and 8 to handle an exceptional erasure. -/

/- Adapted from the Apache-2.0 Oh05 proofs by carl-joseph-lee,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c33fb4e14d98/lean/Conjectures/TriangleLogSaving/Oh05
Modified for Oj04: changed completion, incidence tables, linear algebra
and support certificates. The original proof structure is used with the
new row data and fresh kernel checks. -/

/-!
A cap is an upper bound for the difference support. A pin is a point
known to be in that support. The certificates shrink caps by exhibiting
measurements whose traces are singletons.
-/
namespace OWFixed.Peel
open Finset

abbrev On (b x : ℕ) : Prop := b.testBit x = true

def Fits (X : Finset ℕ) (T : ℕ) := ∀ x ∈ X, On T x
def Pins (X : Finset ℕ) (K : ℕ) := ∀ x, On K x → x ∈ X
def Wide (X : Finset ℕ) (P : ℕ) :=
  ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ On P x ∧ On P y

def Alone (X : Finset ℕ) (r : ℕ) :=
  ∃ x ∈ X, x ∈ row r ∧ ∀ z ∈ X, z ∈ row r → z = x

def tiny (t : ℕ) : Bool := t &&& (t-1) == 0
def full : ℕ := 2^184 - 1

variable {X : Finset ℕ} {i j p q x y e r s T P Q K a b : ℕ} {m d : ℕ → ℝ}

theorem on_and : On (a &&& b) x ↔ On a x ∧ On b x := by
  simp only [On, Nat.testBit_and, Bool.and_eq_true]
theorem on_or : On (a ||| b) x ↔ On a x ∨ On b x := by
  simp only [On, Nat.testBit_or, Bool.or_eq_true]
theorem on_pow : On (2^x) y ↔ x = y := by
  simp only [On, Nat.testBit_two_pow, decide_eq_true_eq]
theorem on_full (he : e ∈ I) : On full e := by
  rw [On, full, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (mem_range.mp he)
theorem off_zero (x : ℕ) : ¬ On 0 x := by simp [On]
theorem on_ne (h : On a x) : a ≠ 0 := fun eq => off_zero x (eq ▸ h)
theorem on_xor (ha : On a x) (hb : ¬ On b x) : On (a ^^^ b) x := by
  have hh : b.testBit x = false := Bool.eq_false_iff.mpr hb
  simp [On, Nat.testBit_xor, ha, hh]

theorem tiny_unique (h : tiny T = true) (hx : On T x) (hy : On T y) : x = y := by
  induction T using Nat.strong_induction_on generalizing x y with
  | ind T ih =>
    have hp : T ≠ 0 := on_ne hx
    have ht : T &&& (T-1) = 0 := eq_of_beq h
    have hh : T / 2 &&& ((T-1)/2) = 0 := by
      have hh := Nat.and_div_two_pow (a := T) (b := T-1) (n := 1)
      rw [ht, Nat.zero_div, pow_one] at hh
      exact hh.symm
    by_cases ho : T % 2 = 1
    · rw [show (T-1)/2 = T/2 by omega, Nat.and_self] at hh
      have h1 : T = 2^0 := by omega
      rw [h1] at hx hy
      exact (on_pow.mp hx).symm.trans (on_pow.mp hy)
    · rw [show (T-1)/2 = T/2-1 by omega] at hh
      cases x with
      | zero => simp [On,Nat.testBit_zero,ho] at hx
      | succ x =>
        cases y with
        | zero => simp [On,Nat.testBit_zero,ho] at hy
        | succ y =>
          rw [On, Nat.testBit_succ] at hx hy
          exact congrArg Nat.succ (ih (T/2) (by omega) (by simp [tiny,hh]) hx hy)

theorem code_bound : (List.range 184).all (fun i => decide (code i < 2^171)) = true := by
  decide +kernel

theorem point_of_on (hi : i ∈ I) (h : On (code i) x) : x ∈ D := by
  have b : code i < 2^171 := of_decide_eq_true
    (List.all_eq_true.mp code_bound i (List.mem_range.mpr (mem_range.mp hi)))
  apply mem_range.mpr
  by_contra! hle
  have hh := Nat.testBit_eq_false_of_lt (b.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) hle))
  exact Bool.false_ne_true (hh.symm.trans h)

theorem code_disjoint (hi : i ∈ I) (hj : j ∈ I) :
    code i &&& code j = 0 ↔ Disjoint (row i) (row j) := by
  constructor
  · intro h
    exact disjoint_left.mpr fun _ hu hv =>
      on_ne (on_and.mpr ⟨(mem_row.mp hu).2,(mem_row.mp hv).2⟩) h
  · intro h
    by_contra ne
    obtain ⟨a,b⟩ := on_and.mp (Nat.testBit_log2 ne)
    exact disjoint_left.mp h (mem_row.mpr ⟨point_of_on hi a,a⟩)
      (mem_row.mpr ⟨point_of_on hj b,b⟩)

theorem alone_of (fit : Fits X T) (sm : tiny (T &&& code i) = true)
    (hx : x ∈ X) (xr : x ∈ row i) : Alone X i := by
  exact ⟨x,hx,xr,fun z hz zr => tiny_unique sm
    (on_and.mpr ⟨fit z hz,(mem_row.mp zr).2⟩)
    (on_and.mpr ⟨fit x hx,(mem_row.mp xr).2⟩)⟩

theorem active_of_alone (hr : r ∈ I) (hn : r ≠ e)
    (hz : ∑ x ∈ D, d x = 0) (ha : Alone (support d) r) : r ∈ active e d := by
  obtain ⟨x,hx,hxr,hu⟩ := ha
  have hs : ∑ z ∈ row r, d z = d x := by
    apply sum_eq_single x _ (fun h => (h hxr).elim)
    intro z hz' hn'
    by_contra hne
    exact hn' (hu z (mem_support.mpr ⟨row_sub _ hr hz',hne⟩) hz')
  refine mem_active.mpr ⟨mem_erase.mpr ⟨hn,hr⟩,?_⟩
  rw [lin_eq _ hr, hz, hs]
  intro heq
  exact (mem_support.mp hx).2 (by linarith)

theorem no_pure (h : Scene e m d) (_hp : p ∈ active e d) (hq : q ∈ active e d)
    (hd : Disjoint (row p) (row q)) (hz : ∑ x ∈ D, d x = 0)
    (wide : Wide (support d) (code p)) (hr : r ∈ I) (hne : r ≠ e)
    (al : Alone (support d) r) : code r &&& code q ≠ 0 := by
  intro heq
  have sub := h.inside (active_of_alone hr hne hz al) hq
    ((code_disjoint hr (active_label hq)).mp heq)
  have inc : ∀ x ∈ support d, On (code p) x → x ∈ row r := by
    intro x hx ho
    exact (mem_union.mp (sub hx)).resolve_right
      (disjoint_left.mp hd (mem_row.mpr ⟨(mem_support.mp hx).1,ho⟩))
  obtain ⟨x,hx,y,hy,ne,hxp,hyp⟩ := wide
  obtain ⟨_,_,_,hu⟩ := al
  exact ne ((hu x hx (inc x hx hxp)).trans (hu y hy (inc y hy hyp)).symm)

theorem no_cross (h : Scene e m d) (hz : ∑ x ∈ D, d x = 0)
    (n : 3 ≤ (support d).card) (hr : r ∈ I) (hs : s ∈ I)
    (ner : r ≠ e) (nes : s ≠ e) (ar : Alone (support d) r)
    (as' : Alone (support d) s) : code r &&& code s ≠ 0 := by
  intro eq
  have sub := h.inside (active_of_alone hr ner hz ar) (active_of_alone hs nes hz as')
    ((code_disjoint hr hs).mp eq)
  obtain ⟨x,_,_,u⟩ := ar
  obtain ⟨y,_,_,v⟩ := as'
  have ht : support d ⊆ ({x,y} : Finset ℕ) := by
    intro z hz'
    rcases mem_union.mp (sub hz') with h₁|h₂
    · exact mem_insert.mpr (Or.inl (u _ hz' h₁))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (v _ hz' h₂)))
  have hh := n.trans ((card_le_card ht).trans (card_insert_le x {y}))
  simp at hh

/-- When K = 0 both sides are wide. Otherwise K records the known point
of the singleton side. -/
structure Game (X : Finset ℕ) (e P Q K : ℕ) : Prop where
  label : e ∈ I
  domain : X ⊆ D
  cap : Fits X (P ||| Q)
  known : Pins X K
  left : Wide X P
  right : K = 0 → Wide X Q
  pure : K = 0 → ∀ r ∈ I, r ≠ e → Alone X r → code r &&& P ≠ 0 ∧ code r &&& Q ≠ 0
  cross : ∀ r ∈ I, ∀ s ∈ I, r ≠ e → s ≠ e → Alone X r → Alone X s → code r &&& code s ≠ 0

theorem two_game (he : e ∈ I) (h : Scene e m d) (hp : p ∈ active e d) (hq : q ∈ active e d)
    (hd : Disjoint (row p) (row q)) (hz : ∑ x ∈ D, d x = 0) (n : 3 ≤ (support d).card)
    (u : Wide (support d) (code p)) (v : Wide (support d) (code q)) :
    Game (support d) e (code p) (code q) 0 where
  label := he
  domain := filter_subset _ _
  cap := by
    intro x hx
    exact on_or.mpr ((mem_union.mp (h.inside hp hq hd hx)).imp
      (fun hx => (mem_row.mp hx).2) (fun hx => (mem_row.mp hx).2))
  known := fun x hx => (off_zero x hx).elim
  left := u
  right := fun _ => v
  pure := fun _ _ hr hne ha =>
    ⟨no_pure h hq hp hd.symm hz v hr hne ha,no_pure h hp hq hd hz u hr hne ha⟩
  cross := fun _ hr _ hs => no_cross h hz n hr hs

theorem one_game (he : e ∈ I) (h : Scene e m d)
    (hz : ∑ x ∈ D, d x = 0) (n : 3 ≤ (support d).card)
    (u : Wide (support d) (code p)) (hy : y ∈ support d)
    (sub : ∀ z ∈ support d, z ∉ row p → z = y) :
    Game (support d) e (code p) (2^y) (2^y) where
  label := he
  domain := filter_subset _ _
  cap := by
    intro z hz'
    by_cases hx : z ∈ row p
    · exact on_or.mpr (Or.inl (mem_row.mp hx).2)
    · exact on_or.mpr (Or.inr (on_pow.mpr (sub z hz' hx).symm))
  known := fun z hz' => (on_pow.mp hz') ▸ hy
  left := u
  right := fun eq => (by simp at eq)
  pure := fun eq => (by simp at eq)
  cross := fun _ hr _ hs => no_cross h hz n hr hs

end OWFixed.Peel

/-!
The checker reads a sequence of two-byte instructions, low word first.
An ordinary instruction gives an isolating row r and either a disjoint
row s isolating a pin, or the marker 255 for a pure-side obstruction.
Instruction 184 introduces a temporary pin. Instruction 185 discharges
the temporary contradiction and drops that point from the saved cap.
Each closing trace returns the mask of row labels it needed. The erased
label must occur in that mask. A malformed trace returns the full mask,
so it certifies no exclusions.
-/
namespace OWFixed.Peel
open Finset

variable {X : Finset ℕ} {T P Q K e r s a b x t : ℕ}

def plusPin (K a : ℕ) : ℕ := if a = 0 then K else K ||| 2^(a-1)

def dead (P Q K T a : ℕ) : Bool :=
  tiny (T &&& P) || ((K == 0) && tiny (T &&& Q)) ||
    (T &&& plusPin K a != plusPin K a)

def permit (P Q K T a r s : ℕ) : Bool :=
  tiny (T &&& code r) &&
  if s < 184 then
    tiny (T &&& code s) && (code s &&& plusPin K a != 0) &&
      (code r &&& code s == 0)
  else
    (K == 0) && ((code r &&& P == 0) || (code r &&& Q == 0))

def finish (P Q K T a w : ℕ) : ℕ :=
  if (a == 0) && dead P Q K T a then w else full

def spent (r s : ℕ) : ℕ := if s < 184 then 2^r ||| 2^s else 2^r

def readTrace (P Q K : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, T, _, a, w => finish P Q K T a w
  | n+1, h, T, U, a, w =>
    if h = 0 then finish P Q K T a w
    else
      let r := h % 256
      let s := h / 256 % 256
      let tail := h / 65536
      if r < 184 then
        if permit P Q K T a r s then
          readTrace P Q K n tail (T ^^^ (T &&& code r)) U a (w ||| spent r s)
        else full
      else if r = 184 then
        if a = 0 then readTrace P Q K n tail T T (s+1) w else full
      else
        if dead P Q K T a && (a != 0) then
          readTrace P Q K n tail (U ^^^ 2^(a-1)) 0 0 w
        else full

def trace (P Q K h : ℕ) := readTrace P Q K 1536 h (P ||| Q) 0 0 0

def ready (X : Finset ℕ) (a : ℕ) : Prop := a = 0 ∨ a-1 ∈ X

theorem pins_plus (hk : Pins X K) (ha : ready X a) : Pins X (plusPin K a) := by
  intro x hx
  rw [plusPin] at hx
  split at hx
  · exact hk x hx
  next hn =>
    rcases on_or.mp hx with h|h
    · exact hk x h
    · exact (on_pow.mp h) ▸ (ha.resolve_left hn)

theorem wide_not_tiny (h : Wide X P) (ht : Fits X T) : tiny (T &&& P) ≠ true := by
  obtain ⟨x,hx,y,hy,ne,hp,hq⟩ := h
  exact fun he => ne (tiny_unique he (on_and.mpr ⟨ht x hx,hp⟩)
    (on_and.mpr ⟨ht y hy,hq⟩))

theorem pins_subset (ht : Fits X T) (hk : Pins X K) : T &&& K = K := by
  apply Nat.eq_of_testBit_eq
  intro z
  rw [Nat.testBit_and]
  cases h : K.testBit z
  · simp
  · rw [Bool.and_eq_true]
    exact ⟨ht z (hk z h),rfl⟩

theorem alive (g : Game X e P Q K) (ht : Fits X T) (ha : ready X a) :
    dead P Q K T a ≠ true := by
  intro hh
  simp only [dead,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at hh
  rcases hh with (h | ⟨h0,hq⟩) | hh
  · exact wide_not_tiny g.left ht h
  · exact wide_not_tiny (g.right h0) ht hq
  · exact hh (pins_subset ht (pins_plus g.known ha))

theorem no_spent (h : ¬ On (spent r s) e) : r ≠ e ∧ (s < 184 → s ≠ e) := by
  unfold spent at h
  split at h
  · rw [on_or,on_pow,on_pow,not_or] at h
    exact ⟨h.1,fun _ => h.2⟩
  next hs =>
    rw [on_pow] at h
    exact ⟨h,fun hl => (hs hl).elim⟩

theorem drop_point (g : Game X e P Q K) (hr : r < 184)
    (ok : permit P Q K T a r s = true) (survive : ¬ On (spent r s) e)
    (ht : Fits X T) (ha : ready X a) : Fits X (T ^^^ (T &&& code r)) := by
  intro x hx
  apply on_xor (ht x hx)
  intro hxr
  obtain ⟨nr,ns⟩ := no_spent survive
  rw [permit,Bool.and_eq_true] at ok
  obtain ⟨sm,ok⟩ := ok
  have ar := alone_of ht sm hx (mem_row.mpr ⟨g.domain hx,(on_and.mp hxr).2⟩)
  split at ok
  next hs =>
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ok
    obtain ⟨⟨ss,hp⟩,dj⟩ := ok
    obtain ⟨hr',hk⟩ := on_and.mp (Nat.testBit_log2 hp)
    have hx' := pins_plus g.known ha _ hk
    have as' := alone_of ht ss hx' (mem_row.mpr ⟨g.domain hx',hr'⟩)
    exact g.cross r (mem_range.mpr hr) s (mem_range.mpr hs) nr (ns hs) ar as' dj
  · simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
    obtain ⟨l,r⟩ := g.pure ok.1 _ (mem_range.mpr hr) nr ar
    exact ok.2.elim l r

theorem finish_sound (g : Game X e P Q K)
    (ht : ready X a → Fits X T) (w : ℕ) : On (finish P Q K T a w) e := by
  unfold finish
  split
  next h =>
    rw [Bool.and_eq_true] at h
    obtain ⟨ha,hd⟩ := h
    have h0 : ready X a := Or.inl (eq_of_beq ha)
    exact (alive g (ht h0) h0 hd).elim
  · exact on_full g.label

theorem read_sound (g : Game X e P Q K) (n h T U a w : ℕ)
    (ht : ready X a → Fits X T) (hu : a ≠ 0 → Fits X U) :
    On (readTrace P Q K n h T U a w) e := by
  -- A previously spent erased label makes every continuation harmless.
  suffices aux : ∀ N h T U a w, (On w e ∨
      ((ready X a → Fits X T) ∧ (a ≠ 0 → Fits X U))) →
      On (readTrace P Q K N h T U a w) e from aux n h T U a w (Or.inr ⟨ht,hu⟩)
  have ff : ∀ t b c, (On c e ∨ (ready X b → Fits X t)) →
      On (finish P Q K t b c) e := by
    intro t b c hyp
    rcases hyp with hw|hf
    · unfold finish
      split
      · exact hw
      · exact on_full g.label
    · exact finish_sound g hf c
  intro N
  induction N with
  | zero =>
    intro h T U a w hstate
    exact ff _ _ _ (hstate.imp_right And.left)
  | succ n ih =>
    intro h T U a w hstate
    rw [readTrace]
    split
    · exact ff _ _ _ (hstate.imp_right And.left)
    · dsimp only
      split
      next hr =>
        split
        next ok =>
          apply ih
          rcases hstate with hw | ⟨ht,hu⟩
          · exact Or.inl (on_or.mpr (Or.inl hw))
          by_cases hs : On (spent (h % 256) (h / 256 % 256)) e
          · exact Or.inl (on_or.mpr (Or.inr hs))
          · exact Or.inr ⟨fun ha => drop_point g hr ok hs (ht ha) ha,hu⟩
        · exact on_full g.label
      · split
        · split
          next ha =>
            apply ih
            rcases hstate with hw|⟨ht,_⟩
            · exact Or.inl hw
            have hf := ht (Or.inl ha)
            exact Or.inr ⟨fun _ => hf,fun _ => hf⟩
          · exact on_full g.label
        · split
          next hh =>
            apply ih
            rcases hstate with hw|⟨ht,hu⟩
            · exact Or.inl hw
            rw [Bool.and_eq_true] at hh
            obtain ⟨hd,na⟩ := hh
            have hn : a ≠ 0 := bne_iff_ne.mp na
            refine Or.inr ⟨fun _ x hx => on_xor (hu hn x hx) ?_,fun h => (h rfl).elim⟩
            intro hx'
            have ha : ready X a := Or.inr ((on_pow.mp hx').symm ▸ hx)
            exact alive g (ht ha) ha hd
          · exact on_full g.label

theorem trace_sound (g : Game X e P Q K) (h : ℕ) : On (trace P Q K h) e :=
  read_sound g _ _ _ _ _ _ (fun _ => g.cap) (fun h => (h rfl).elim)

end OWFixed.Peel

namespace OWFixed.Peel

/- Masks of the labels disjoint from each row. -/
def apartData : List ℕ := [
  9430684275828018508295821349819733450784148696393073150,
  17317683764616447005496466863370163381425370354908398077,
  22196164801327377295020483818313278925247991681397031419,
  14460705281643425287826410545381718048048504032838287863,
  23702563036778055554257502353860271664480410468700330447,
  23596492681874484922721090926885494212555513349609154511,
  23106410855655183199647116639084866545081718747611267519,
  23726701521785020687958886686661286171899474335842173311,
  23428363772465110306786773099122347817588217273152176383,
  23504500794461211843244432850302849732909032777825123360,
  2104971605331307418875086955448780766886611542421535264,
  17412684191940650338954590391026127129061328433396839952,
  6672516519575056076931743755740673089446923821054684688,
  23155049774234851552689986001822916213746618907204230688,
  21261645211575607610077207957987340374535104439216217633,
  23555383446383917049703713658878097418936355863480466976,
  23529148885413557926512129129089232133759209036503514640,
  23385337164263131575239099947925689179530423943009795600,
  23460351613175224566154274108907006288063728211904184320,
  19317823232642357213088346758566204210311613002248634368,
  1245107319890208749008087527053083256243376448927965184,
  21143696182010601059372286248534679673733833479562207232,
  11523648110025310978916604090157081700748757121543979008,
  24232585739757880926551880161592086014869057563105444865,
  24310407777720122710909918369724027179658225701722267648,
  24322380400535254632702637984058776556226717367626637312,
  24328366688410022542977247459605468294642585499795709933,
  24328366711245980181256274323103284939501861126023405037,
  24519928650999726337687808706009048015770379199107006443,
  24519928653852827915890996337899946989046872467035879403,
  24316394089476158946224037500650746038862136615016327133,
  24519905269828024418019213242888969510910598489054314459,
  24519928653854210839380898981234452618297159890757418459,
  24328363788242710963303694652856576984477637166714781627,
  24328366711245980160653240388437088909492851666084363707,
  24280452841567729305147600265021248356916961452493766590,
  24328366708391490240362225296002128414596589555600301949,
  24328179639036407270699075484879456121607991516603588477,
  24519927192352584402789095855851835600588561503732236158,
  24519928653853524835425329164997634636189682883685645182,
  24328366699828003914649896547075638802664215459175063287,
  24328366711240410397603830535108466427457492246773880567,
  24136617696428165719052564870943366543774893112589016574,
  24136804768637727400790115816617244522645644915314253302,
  23155049806883142736846065103983773197260201394477191103,
  24328366619899345700107510340388164280395608237847066559,
  24328366711223684870606404466590295588444273167782885307,
  24328273175140499550364539938208691456637783111216642815,
  24328366711245898471617531430647203733125732890565393143,
  24519922807842097223822246963880232143197896390936065919,
  24519928653851434140542197731643976352085812089221773182,
  24326870133569315225707552602619133504178849223962229503,
  24328366711245810721302161693640938115392508236358712055,
  24328319943193580148509635068065680540876395160469961983,
  24328366711245982904174631391644915755295072016421289214,
  24424146951085661168281716702836493270949310972577574879,
  24424147682371697707864086793796439884403924994445144027,
  24472037802826752013054656855131437742910210152081128911,
  24472038122441033559525015403375205880004956982865293263,
  24328366699805703339592549384403334814349491855177775039,
  24328366688410022537826488975938919285410950884500406203,
  24519905269816874066687595863876855611317658251613370239,
  24519927192352584400172178239150282468891663150793817979,
  24519916961838335493360390477033593215181471551706822527,
  24519922807847672410038802869929058803041143279357722494,
  24328365249744346934406373168572471609485569739384028415,
  24328363788242710794491739188172261015013676094640226039,
  24519741581644469153588158842253065563152447161182960623,
  24518432076177594719004128400667013289678536795064614887,
  24327992566826741803005767152447334526707518037118810879,
  24328273175141196448646801723323327849318264012499975934,
  24328366665574059459515735863199771215787963130861551612,
  24322380400361072286497551777804059564968061668436176892,
  24322368708526379590228627167178335347005461917359603705,
  24322380400539476885627101083397554334097838859710561785,
  24223606273882106505178842177465384544246469507225092092,
  11966635102308205771418273382696478297770487561884400636,
  23753680881994029569313123174653745096536779842551259123,
  21454890804070049087841108941250764839048755803018207219,
  24519881885801827144829785322771416972856714028669337594,
  24519928653854134621364543924419929683214413537241594874,
  24519928562510369399222892050882475465310642391095934963,
  24519928653765018750280973950261718764083930613287972851,
  23753680877712286533689001021699355627593480777454256118,
  24519928653852827937148259676712517080579973339458500598,
  23562118939296590523759503168695517976915021020377378239,
  24328366711201384135875544310138915490606206558329105853,
  24328366708034678317850349323165787343954101904699288511,
  24328366710532361778756551119232871917586911333089012667,
  24519928631018236872366711395553799711804957727265651071,
  24519928653854219008816161073470497426167281967849011579,
  24316391166829521983355134534570947583373136138683282175,
  24316394089832622335518515691212703902296518527283098359,
  24519928642436229303050131886197267411467300449680092543,
  24519928653854199955641300277198585028561701738842680702,
  24328343327219766553920584738149929402047787046257290495,
  24328366711245980011779704741684267372869954550169070839,
  23750687728068020893118961931415706605883316028586065359,
  23753634115324281225263934681263098902902505119726432207,
  23466332123502371097741580037166770687918303982207499519,
  23729735634886251575800815686330208788616509651128876415,
  24495983388192229137015956768504277505768595491260661630,
  24304409776406852021285678307410654825942746649688669439,
  24304415622413406108850488015288474178319329318173802231,
  24519881885801478695696382028274902566233914992690723791,
  24518432075999188927557006028775148762895239546208776143,
  24328366687696398696790177629634195973985726447332585407,
  23556132628679286126200419979387668013395020800477331389,
  24327618376734352240978040855904335268085185372296279999,
  24327617691656853536033750120303584168911946310611337147,
  23750687726639382126093135506643856325903267512771606399,
  24516935487082986502884728829323215803444089656461426558,
  23753584240142158071488771557905273505911630408106238462,
  10727410302801516413191591802353746390511068581026391038,
  24519904893028339702231517542569461613071265254109934078,
  23705414694703405444082348131404982235553245395610034686,
  24421147947562597397737616103092490343201530462928433662,
  18198195260438089021500255522525019634525899787044357117,
  23561741821629872430861610129294525637709544438729236989,
  24316294339402432111934208320534478826799661889127432701,
  24519738566572740801761812635695789455149767604614620667,
  23753678685365049645364366545290240537775626131190474235,
  24495229253299269514933566954480035530394732916696637947,
  24519823377009140305085757418377125543825563753117803003,
  22987409534498063962809190002092142345613382525072368123,
  23753493078671147437490338144825610411805897814784066039,
  24424042408046314585659094801825132808857605057878026743,
  24518428959067931506382423273153705166314057367367555575,
  15324906810693692716414643182717103707158582667417723383,
  24519548640581225976814120880516221480100103820405240311,
  24327990737095284823144625124819097265530212396982074594,
  24325367664214253637066712721179018126583878688971422946,
  23561920170881367787047547773648687701844271639944756336,
  24280425792369446204554908933813864504528521621198339184,
  24322263274884801897185674521002872172895087090014092400,
  2871931054273307360270484344029885535128290271844367090,
  24327992201451332426997050988778595490978270336044759796,
  24328176613271123807784497468513282384604684870786218722,
  23562071440582231715823099186706438967495366635072781284,
  23562019370304310184575817680211194530320652141695597296,
  17432135268747280755605886372743678220576058148514953016,
  24327606636193437899537307383212174289083889668598265650,
  23556079644957614571337845141646205041019870956577093488,
  24519717992083627279556688785304710703693976251419326322,
  24327991824635727951944822424281629895394905055751829432,
  24304371777319685366442371615683216805916054479799054296,
  23561738903198958319045445652515827966546951866660679576,
  20489644599435322841547643109468237686405605168612896657,
  10535707893331296859319850212185375674314992557691760560,
  24328272420840790767152296024910298238489517433709391763,
  23556132628588340857145957175297694059583463478596944692,
  24328366708031889011907183676981920910379480746773136816,
  23562118934919366932710240927251990769552899327477342520,
  24328366699805518034552747655084398002956323265330204978,
  24328366687685225860061405183151650637249023596044109104,
  24328366665483416308040063743988654787636079439071633809,
  24328366619899171474164880449239258687025393252020220858,
  22789884676617203559815868966568844597098515249782841840,
  21263375263954728614725308259606100880007221028853375460,
  24328365979758882985812689736476517646834630877374800336,
  15133392004547576088389902174751258968283191813409140976,
  24328363788197924188820345657299505792246374757089208560,
  24328360865143957828557594295763712368693715367384375408,
  10440114179776164143783911098976717840793216189037601906,
  24328343327208616160032902385814530777894922463528940666,
  21257342550704769587306785663656520894972797953148559556,
  24316300553013839072859930480203338231695256901379809520,
  24328179638668265261969062086633184154916979669884445152,
  24327992566715236034945067137294368746434056620720775412,
  24327618422404884605676936902683476816461760972829194171,
  24326870133390909093978083592198408427826109141806459607,
  24421154527196847268563768100326120789064115998041111918,
  23460304706451065891337496545474459560423345372865259005,
  24316300553728181691281455428712154485173019004958144221,
  23921297583158882402723330882742619061447190978466467387,
  24280476225593915710537780866513601678511370581288287630,
  23457346811436063343705730670351652242106503701312700116,
  16860444104889182863682724027144583299781728746264854717,
  23921297583203483898437323126924357413048725199004360638,
  23460351651390548538949214761722511607321351297749762048,
  10727456911003606750467696288572603351451291409592086522,
  15324906813550997473047862212788029266816538414634478583,
  15133392004547577452219364224943223230122654072401032181,
  10727457093691267881955243116468462537634104650411011070]

/- Candidate disjoint partners for a side containing two or more points. -/
def partnerData : List ℕ := [
  191561942608236107294793378393788647952342390272950670,
  333,
  191561942608236107294793378393788647952342390272950763,
  191561942608236107294793378393788647952342390272950727,
  191561942608236107294793378393788647952342390272954383,
  191561942608236107294793378393788647952342390272951887,
  41538374868278621028243970633760783,
  191561942608236107294793378393788647952342390272950351,
  5986310706507378373731480508945205762632685012910255,
  211968,
  2787593149816327892691964784081045188500000,
  243200,
  167440,
  2104832,
  766247770432944429179173513575154591809369561092070400,
  7680,
  138752,
  21778071482940061661655974875633165606400,
  58195968,
  57933824,
  57409536,
  766247770432944429179173513575154591809369561148170240,
  37486592,
  766247770432944429179173513575154591809369561112510464,
  766247770432944429179173513575154591809369561133481984,
  766271245802994056807297160262780097105372784516399104,
  6656,
  3407872,
  6656,
  35389440,
  8126464,
  2560,
  3932160,
  4608,
  1310720,
  21778071482940061661655974875633165601280,
  2103808,
  269312,
  69120,
  1835008,
  3584,
  766247770432944429179173513575154591809369561095733248,
  191561942608236107294793378393788647952342390272950286,
  3932160,
  6,
  41538374868278621028243970633760773,
  2883584,
  15,
  2621440,
  191561942608236107294793378393788647952342390272950287,
  91343852333181432387730302044767688728499716096,
  8,
  3407872,
  11,
  3670016,
  191561942608236107294793378393788647952342390272950284,
  19660800,
  191561942608236107294793378393788647952342390272950281,
  191561942608236107294793378393788647952342390272950854,
  5,
  6656,
  5,
  2560,
  191561942608236107294793378393788647952342390272950285,
  134656,
  13,
  1536,
  191561942608236107294793378393788647952342390272950285,
  1024,
  11,
  7680,
  7680,
  766247770432944429179173513575154591809369561094684672,
  6656,
  3670016,
  66048,
  3145728,
  2104320,
  766247770432944429179173513575154591809369561092068352,
  7168,
  3670016,
  6144,
  766247770432944429179173513575154591809369561093636096,
  7680,
  766247770432944429179173513575154591809369561093111808,
  3,
  766247770432944429179173513575154591809369561095733248,
  15,
  2883584,
  191561942608236107294793378393788647952342390272950287,
  1835008,
  13,
  2621440,
  191561942608236107294793378393788647952342390272950285,
  23384026197294446691258957323460528314494926716928,
  20769187434139310514121985316880525,
  3407872,
  4097,
  191561942608236107294793378393788647952342390272950787,
  5986310706507378352962293074805895248510699696029743,
  191561942608236107294793378393788647952342390272950279,
  6144,
  141,
  3584,
  191561942608236107294793378393788647952342390272954379,
  191561942608236107294793378393788647952342390272951304,
  14,
  6144,
  6,
  6656,
  191561942608236107294793378393788647952342390272950339,
  3584,
  191561942608236107294793378393788647952342390272950542,
  191561942608236107294793378393788647952342390272950404,
  191561942608236107294793378393788647952342390272950410,
  191561942608236107294793378393788647952342390272950406,
  191561942608236107294793378393788647952342390272950414,
  9,
  269,
  269,
  191561942608236107294793378393788647952342390272950345,
  191561942608236107294793378393788647952342390272950403,
  191561942608236107294793378393788647952342390272950603,
  191561942608236107294793378393788647952342390272950635,
  191561942608236107294793378393788647952342390272950281,
  191561942608236107294793378393788647952342390272950535,
  191561942608236107294793378393788647952342390272950533,
  191561942608236107294793378393788647952342390272950535,
  191561942608236107294793378393788647952342390272950343,
  191561942608236107294793378393788647952342390272950661,
  199680,
  136192,
  204800,
  138240,
  7168,
  39424,
  137728,
  2787593149816327892691964784081045188332032,
  6176,
  137728,
  99328,
  102912,
  210432,
  71168,
  5632,
  132624,
  36352,
  33792,
  3584,
  165376,
  23592960,
  20447232,
  37224448,
  35127296,
  36700160,
  24117248,
  24379392,
  41156608,
  3407872,
  3407872,
  23855104,
  40632320,
  2883584,
  6291456,
  37748736,
  766247770432944429179173513575154591809369561096781824,
  1835008,
  6037504,
  766247770432944429179173513575154591809369561110413312,
  35389440,
  4194304,
  4456448,
  77,
  5632,
  3407872,
  37486592,
  70144,
  16860444104889182863682724027144583299781728746264854717,
  4608,
  58195968,
  3584,
  191561942608236107294793378393788647952342390272950274,
  19660800,
  191561942608236107294793378393788647952342390272950276]

/- A target below 184 indexes a second wide row. A target 184+y
represents a single remaining support point y. -/
def targetData : List (List ℕ) := [
  [1, 2, 3, 7, 8, 177, 184, 187, 188, 190, 191, 193, 195, 198, 200, 202, 203, 205, 206, 211, 214, 219, 226, 227, 236, 242, 248, 249, 251, 256, 271, 272, 273, 275, 278, 282, 285, 286, 288, 291, 296, 300, 301, 311, 316, 319, 321, 329, 331, 332, 333, 338, 339, 340, 342],
  [2, 3, 6, 8, 197, 199, 202, 205, 211, 218, 226, 231, 236, 241, 242, 258, 260, 281, 283, 288, 298, 300, 301, 313, 314, 334, 342],
  [3, 5, 6, 7, 8, 177, 189, 190, 194, 200, 202, 203, 206, 207, 208, 211, 212, 214, 219, 228, 231, 241, 242, 248, 256, 258, 271, 272, 273, 278, 281, 282, 283, 285, 286, 291, 293, 296, 297, 298, 301, 302, 309, 325, 326, 327, 328, 330, 337, 341, 346, 350, 354],
  [6, 7, 8, 177, 184, 185, 187, 193, 194, 195, 198, 199, 200, 207, 214, 218, 226, 236, 248, 256, 271, 274, 278, 281, 282, 285, 288, 291, 293, 296, 298, 300, 301, 306, 320, 322, 324, 335, 342, 352],
  [12, 177, 276],
  [10, 177, 216, 295, 332],
  [196, 197, 203, 223, 228, 235, 239, 247, 259, 262, 266],
  [177, 205, 206, 217, 220, 235, 244, 250],
  [184, 191, 200, 210, 214, 224, 226, 232, 236, 243, 244, 246, 253, 254, 255, 275, 284, 310, 353],
  [10, 11, 12, 13, 16, 17, 184, 185, 187, 188, 190, 193, 197, 198, 199, 202, 203, 205, 206, 207, 208, 210, 211, 217, 219, 231, 236, 241, 246, 250, 252, 255, 262, 275, 277, 284, 290, 292, 294, 299, 304, 306, 310, 320, 321, 325, 327, 332, 333, 337, 342, 349, 351],
  [11, 12, 14, 15, 16, 17, 188, 189, 190, 191, 196, 197, 199, 200, 203, 204, 207, 208, 210, 211, 215, 217, 226, 231, 234, 235, 241, 242, 246, 250, 255, 257, 262, 268, 270, 279, 292, 302, 308, 310, 311, 324, 336, 338, 339, 343, 352],
  [12, 13, 15, 16, 17, 185, 187, 190, 191, 194, 195, 197, 198, 210, 211, 214, 217, 218, 219, 220, 225, 226, 228, 236, 242, 247, 250, 252, 255, 259, 262, 263, 265, 268, 269, 277, 279, 284, 292, 294, 299, 307, 317, 326, 328, 329, 331, 335, 340, 341],
  [15, 17, 184, 185, 188, 189, 193, 195, 198, 200, 203, 205, 207, 214, 218, 219, 225, 226, 236, 242, 247, 255, 259, 268, 275, 279, 307, 310, 313, 314, 323, 330, 334, 336, 344, 346, 353],
  [21, 233, 257, 287],
  [312],
  [185, 196, 201, 238, 258, 293],
  [17, 187, 205, 229, 240, 245, 273, 284, 286, 291, 292],
  [184, 208, 209, 214, 226, 231, 239, 244, 250, 253, 256, 271, 272, 296],
  [19, 20, 21, 22, 24, 25, 184, 188, 190, 191, 195, 196, 197, 199, 200, 201, 202, 207, 211, 214, 224, 226, 228, 229, 235, 236, 238, 239, 241, 242, 243, 244, 245, 249, 253, 261, 265, 266, 280, 313, 315, 316, 321, 327, 329, 334, 345, 346],
  [20, 21, 22, 24, 25, 184, 186, 187, 188, 190, 192, 193, 194, 196, 197, 200, 201, 203, 208, 209, 211, 222, 223, 226, 231, 232, 235, 236, 238, 239, 240, 244, 249, 253, 254, 261, 265, 266, 280, 314, 318, 326, 330],
  [21, 22, 24, 25, 185, 187, 189, 191, 192, 193, 194, 196, 197, 198, 199, 202, 203, 206, 207, 209, 211, 222, 224, 226, 227, 228, 229, 230, 232, 235, 237, 238, 239, 240, 242, 243, 244, 245, 249, 253, 261, 265, 280, 301, 305, 306, 320, 331, 332, 337, 338, 340, 342, 350],
  [22, 24, 25, 179, 185, 186, 189, 190, 192, 194, 195, 198, 200, 201, 202, 203, 204, 206, 207, 209, 214, 218, 219, 223, 224, 228, 230, 231, 232, 235, 236, 239, 240, 241, 242, 243, 249, 254, 261, 265, 266, 275, 311, 319, 322, 324, 333, 336, 339, 342, 343, 344, 347, 352, 353],
  [25, 189, 202, 214, 228, 244, 248, 267, 268, 272, 274, 275, 284, 292, 298, 300],
  [342],
  [179, 188, 260, 263, 279, 281, 307],
  [164, 179, 196, 214, 228, 239, 262, 263, 272, 278, 284, 285, 290, 299, 302],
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
  [177],
  [],
  [],
  [],
  [],
  [],
  [],
  [177],
  [],
  [],
  [],
  [],
  [],
  [177],
  [],
  [177],
  [177],
  [],
  [],
  [],
  [],
  [177],
  [],
  [],
  [],
  [177],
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
  [177],
  [],
  [],
  [],
  [177],
  [],
  [],
  [],
  [],
  [177],
  [],
  [177],
  [],
  [],
  [],
  [177],
  [177],
  [],
  [],
  [],
  [],
  [177],
  [],
  [177],
  [177, 311],
  [177, 338],
  [177, 338],
  [177, 311],
  [],
  [314],
  [],
  [177, 330, 337],
  [177],
  [177],
  [177],
  [177],
  [177, 335],
  [177],
  [177],
  [177],
  [177],
  [],
  [],
  [],
  [321],
  [320, 321, 327],
  [324],
  [],
  [],
  [],
  [],
  [],
  [331],
  [],
  [],
  [],
  [],
  [313],
  [],
  [346],
  [346],
  [],
  [],
  [],
  [],
  [334],
  [],
  [],
  [],
  [],
  [],
  [306],
  [],
  [],
  [],
  [244],
  [344],
  [],
  [],
  [],
  [],
  [],
  [],
  [314],
  [],
  [],
  [],
  [],
  [181, 183, 185, 186, 187, 189, 191, 193, 194, 196, 197, 199, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 215, 216, 217, 218, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 249, 250, 251, 252, 253, 254, 255, 259, 261, 262, 263, 264, 266, 267, 268, 269, 270, 273, 275, 276, 277, 278, 280, 282, 284, 285, 286, 289, 290, 291, 292, 295, 297, 298, 299, 303, 304, 307, 311, 312, 314, 315, 316, 318, 321, 322, 323, 327, 328, 329, 330, 331, 336, 338, 340, 343, 344, 345, 347, 349, 350, 351, 353],
  [],
  [184, 197, 201, 238, 313, 329, 334],
  [],
  [],
  [],
  []]

end OWFixed.Peel

namespace OWFixed.Peel
open Finset

def apart (i : ℕ) := apartData.getD i 0
def partners (i : ℕ) := partnerData.getD i 0
def targets (i : ℕ) := targetData.getD i []

def encode : List ℕ → ℕ
  | [] => 0
  | x::xs => 2^x ||| encode xs

def block (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | r::rs => if tiny (code i &&& code r) then apart r ||| block i rs else block i rs

def through (i y : ℕ) := encode (column y) &&& apart i
def outside (i y : ℕ) := through i y ^^^ (through i y &&& partners i)

def startOne (i y : ℕ) :=
  let B := through i y
  let H := outside i y
  if H = 0 then (if tiny B then full ^^^ B else full) else H

def testApart (i : ℕ) : Bool :=
  (List.range 184).all fun j =>
    (apart i).testBit j == (code i &&& code j == 0)

def testBlock (x : ℕ) : Bool :=
  (column x).all fun i =>
    ((partners i ||| block i (column x)) &&& apart i == apart i)

def testTwo (i : ℕ) : Bool :=
  (List.range 184).all fun j =>
    !(i < j && (partners i).testBit j && (partners j).testBit i) ||
      (encode (targets i)).testBit j

def testOne (i : ℕ) : Bool :=
  (List.range 171).all fun y =>
    ((through i y &&& partners i) == 0) || !(tiny (outside i y)) ||
      (encode (targets i)).testBit (184+y)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
theorem apart_ok : (List.range 184).all testApart = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
theorem block_ok : (List.range 171).all testBlock = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
theorem two_ok : (List.range 184).all testTwo = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
theorem one_ok : (List.range 184).all testOne = true := by
  decide +kernel

end OWFixed.Peel

namespace OWFixed.Peel
open Finset

def queue : List (ℕ × ℕ) :=
  (List.range 184).flatMap fun i => (targets i).map (fun t => (i,t))

def second (t : ℕ) := if t < 184 then code t else 2^(t-184)
def known (t : ℕ) := if t < 184 then 0 else 2^(t-184)
def allowed (i t : ℕ) := if t < 184 then (if i = 0 ∧ t = 177 then full ^^^ 2^116 else full) else startOne i (t-184)

def Safe (i t : ℕ) := ∀ (X : Finset ℕ) (e : ℕ),
  Game X e (code i) (second t) (known t) → On (allowed i t) e → False

/-- Every successful contradiction trace requires the erased index to
occur in its list of used labels. Intersect those masks. -/
def survivors (P Q K w : ℕ) : List ℕ → ℕ
  | [] => w
  | h::hs => trace P Q K h &&& survivors P Q K w hs

def checkPacket : List (ℕ × ℕ) → List (List ℕ) → Bool
  | _, [] => true
  | [], _::_ => false
  | (i,t)::is, a::as' =>
    (survivors (code i) (second t) (known t) (allowed i t) a == 0) && checkPacket is as'

def packet (lo hi : ℕ) (a : List (List ℕ)) :=
  (a.length == hi-lo) && checkPacket (queue.drop lo) a

def Segment (lo hi : ℕ) : Prop :=
  ∀ u, lo ≤ u → u < hi → ∀ i t, queue[u]? = some (i,t) → Safe i t

theorem survivors_sound {X : Finset ℕ} {e P Q K w : ℕ} (g : Game X e P Q K)
    (h : On w e) (a : List ℕ) : On (survivors P Q K w a) e := by
  induction a with
  | nil => exact h
  | cons c cs ih => exact on_and.mpr ⟨trace_sound g c,ih⟩

theorem check_sound {L : List (ℕ × ℕ)} {a : List (List ℕ)}
    (h : checkPacket L a = true) {n i t : ℕ} (hn : n < a.length)
    (ht : L[n]? = some (i,t)) : Safe i t := by
  induction a generalizing L n with
  | nil => simp at hn
  | cons b bs ih =>
    cases L with
    | nil => simp [checkPacket] at h
    | cons u us =>
      obtain ⟨u,v⟩ := u
      rw [checkPacket,Bool.and_eq_true] at h
      cases n with
      | zero =>
        rw [List.getElem?_cons_zero,Option.some.injEq] at ht
        cases ht
        intro X e g hw
        exact on_ne (survivors_sound g hw b) (eq_of_beq h.1)
      | succ n =>
        rw [List.getElem?_cons_succ] at ht
        exact ih h.2 (Nat.lt_of_succ_lt_succ hn) ht

theorem segment_of {lo hi : ℕ} (a : List (List ℕ)) (h : packet lo hi a = true) :
    Segment lo hi := by
  rw [packet,Bool.and_eq_true,beq_iff_eq] at h
  intro u hu hv i t he
  apply check_sound h.2 (n := u-lo) (by rw [h.1]; omega)
  rw [List.getElem?_drop,Nat.add_sub_of_le hu,he]

theorem Segment.join {lo mid hi : ℕ} (a : Segment lo mid) (b : Segment mid hi) :
    Segment lo hi := by
  intro u hl hh
  rcases lt_or_ge u mid with l|r
  · exact a u hl l
  · exact b u r hh

theorem queue_size : queue.length = 858 := by decide +kernel

theorem safe_of_all (h : Segment 0 858) {i t : ℕ} (hi : i ∈ I)
    (ht : t ∈ targets i) : Safe i t := by
  have mem : (i,t) ∈ queue := List.mem_flatMap.mpr
    ⟨i,List.mem_range.mpr (mem_range.mp hi),List.mem_map.mpr ⟨t,ht,rfl⟩⟩
  obtain ⟨u,hu⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hu
  rw [queue_size] at lt
  exact h u (Nat.zero_le u) lt i t hu

end OWFixed.Peel
