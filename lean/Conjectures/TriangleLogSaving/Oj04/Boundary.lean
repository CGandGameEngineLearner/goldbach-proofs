import Mathlib
import Conjectures.TriangleLogSaving.Oj04.Incidence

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
namespace Summit.Peel
open Finset

abbrev On (b x : ℕ) : Prop := b.testBit x = true

def Fits (X : Finset ℕ) (T : ℕ) := ∀ x ∈ X, On T x
def Pins (X : Finset ℕ) (K : ℕ) := ∀ x, On K x → x ∈ X
def Wide (X : Finset ℕ) (P : ℕ) :=
  ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ On P x ∧ On P y

def Alone (X : Finset ℕ) (r : ℕ) :=
  ∃ x ∈ X, x ∈ row r ∧ ∀ z ∈ X, z ∈ row r → z = x

def tiny (t : ℕ) : Bool := t &&& (t-1) == 0
def full : ℕ := 2^176 - 1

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

theorem code_bound : (List.range 176).all (fun i => decide (code i < 2^171)) = true := by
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

end Summit.Peel

/-!
The checker reads a sequence of two-byte instructions, low word first.
An ordinary instruction gives an isolating row r and either a disjoint
row s isolating a pin, or the marker 255 for a pure-side obstruction.
Instruction 176 introduces a temporary pin. Instruction 177 discharges
the temporary contradiction and drops that point from the saved cap.
Each closing trace returns the mask of row labels it needed. The erased
label must occur in that mask. A malformed trace returns the full mask,
so it certifies no exclusions.
-/
namespace Summit.Peel
open Finset

variable {X : Finset ℕ} {T P Q K e r s a b x t : ℕ}

def plusPin (K a : ℕ) : ℕ := if a = 0 then K else K ||| 2^(a-1)

def dead (P Q K T a : ℕ) : Bool :=
  tiny (T &&& P) || ((K == 0) && tiny (T &&& Q)) ||
    (T &&& plusPin K a != plusPin K a)

def permit (P Q K T a r s : ℕ) : Bool :=
  tiny (T &&& code r) &&
  if s < 176 then
    tiny (T &&& code s) && (code s &&& plusPin K a != 0) &&
      (code r &&& code s == 0)
  else
    (K == 0) && ((code r &&& P == 0) || (code r &&& Q == 0))

def finish (P Q K T a w : ℕ) : ℕ :=
  if (a == 0) && dead P Q K T a then w else full

def spent (r s : ℕ) : ℕ := if s < 176 then 2^r ||| 2^s else 2^r

def readTrace (P Q K : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, T, _, a, w => finish P Q K T a w
  | n+1, h, T, U, a, w =>
    if h = 0 then finish P Q K T a w
    else
      let r := h % 256
      let s := h / 256 % 256
      let tail := h / 65536
      if r < 176 then
        if permit P Q K T a r s then
          readTrace P Q K n tail (T ^^^ (T &&& code r)) U a (w ||| spent r s)
        else full
      else if r = 176 then
        if a = 0 then readTrace P Q K n tail T T (s+1) w else full
      else
        if dead P Q K T a && (a != 0) then
          readTrace P Q K n tail (U ^^^ 2^(a-1)) 0 0 w
        else full

def trace (P Q K h : ℕ) := readTrace P Q K 128 h (P ||| Q) 0 0 0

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

theorem no_spent (h : ¬ On (spent r s) e) : r ≠ e ∧ (s < 176 → s ≠ e) := by
  unfold spent at h
  split at h
  · rw [on_or,on_pow,on_pow,not_or] at h
    exact ⟨h.1,fun _ => h.2⟩
  next hs =>
    rw [on_pow] at h
    exact ⟨h,fun hl => (hs hl).elim⟩

theorem drop_point (g : Game X e P Q K) (hr : r < 176)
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

end Summit.Peel

namespace Summit.Peel

/- Masks of the labels disjoint from each row. -/
def apartData : List ℕ := [
  47891975698693765371821709347643300137738520536039934,
  60988851990349066335308196381868048960242759359267325,
  73344043853720401925330867082761263868810454148055547,
  751399569262523801580917420930360187617158029640183,
  76313769478014196789694649316380453690819357681326543,
  82286893859944894765567444183071616325290216543807439,
  95775127304635797884008839333997338619165869554532799,
  34607033615895021950961634979220472515589712092594559,
  6033078725494402932799153949107136553323629346029823,
  47893499997792230802082112389258022281959325795875872,
  1123300980816179046764891033496876990719554857728544,
  93580394033752759527881982246931243517634947577360,
  48688832348682393437775688191472955807139628417543696,
  95779738162104723466161120366603216584961730169511456,
  76325461507952735129745048514235111584197464959196705,
  95752335006410949927154087860834841191397088972471840,
  94329882865951982404825945591010099460933695328943632,
  29978321584901533234267098132741700176751683784801808,
  83806889820984925566196282127931896357696549043060736,
  83762997668615875236987177977922971995836768125730816,
  94331145277687704511215347232785858404718076268126208,
  49387017701361961190121338376224352367130453353439232,
  47890485607503812253158093938646375838845803358339072,
  95780965416545373983966122087200098824053969691362305,
  95780926301213075950408744516515252528864520264491008,
  95780971168962362549380878537845518007227128760508416,
  95780240553299382879025604214814474219433125838839789,
  95780971303943807807885236144947109716253165116972525,
  95780879960265380183597380528128815833875034050101227,
  95780971259515882685591459832094134846447634140329963,
  92787541919263785522162573031862901826294143212238236,
  95780959886136501365893674451279585149753618593736669,
  95032682465803950788542560685616660320892481218478043,
  95780971303769434362476046536274270855645362059673051,
  95687435199328833325335788250292548941087234908422075,
  95780971303943148510799326826674149427951077263605179,
  95032682465804631020969403616314618844155386440581054,
  95776586798682652824583845477134949796930440542911928,
  95780879960265699198316368907938312747568677521170301,
  89794660597610669977522412982424937112431429683224445,
  47843717599664437265701828791342304479549779046432638,
  47890485629758281292860722510682475489482172452961150,
  95780605928703276403796403260270730911684178713763575,
  95780971125710730929684020310754724296541381867853559,
  89794660597436450722570875628795180928602653551746558,
  95780971303410266324201137192890504792660340694310390,
  95780782907422616460692389503146356642602086380588991,
  95780946907102592947648146774083865034203260364769210,
  95778048211640411047437789261086018318694011226273727,
  95780970590493867012049827729287875875971769156220859,
  92787815928563619272384919517955658075889784058788607,
  95780971301329099368112677550348505690282723153787639,
  95593898916133736485621632406020893554957544806381439,
  95780971214915072188660198738293514420022682568324990,
  83808349889709500366563939100936551033066077615520511,
  47890485646462062452582748751401576391004678493534967,
  94284393627142759915429074941606354349860607443795199,
  95780971304030941278388179213690457804007939088776446,
  95757564441957675905347333306995351391243389627658207,
  95780965595126942541190244025286981938892089373618139,
  95769279290975847622629188025077532495884046959115727,
  95779506947985337332558723395489665335396752613175247,
  95780605215084874568687197746543146345610657671116735,
  95780240553299218054754126885246220312299595995250619,
  95032682108992708176786432297972039367501352440625023,
  95734203251723379683422441047631481735658126214889339,
  95406826795758361706214053313575861071616945849038719,
  95593899094539696744638621753390545484919290958118782,
  95734203251679908611048291158923205526075400887598335,
  95687435199323431342760918352184182425478769085906679,
  89794660592035488994801740336700957384636252794371055,
  83808349891097852423601368031863577710568735183454183,
  71835728475300947085731189004964611098598742192683775,
  92787815950864364387838792922919967195979295049514750,
  95779509802480712110654519232677956064900483762323452,
  95780965595127280165101173393862031972782093285421052,
  95406826884961002217969624941028818557354101632335865,
  95780971304074454969134943956036405513416256830504441,
  83808349891103295612244107261459966210631763576619004,
  95780971302724256906335025776527163106443818121952252,
  95780925632190525927212811574262670635053216291332083,
  94284393627480320023414645893735244717761816103460851,
  94284393627491208893002616440571256215692087574527994,
  95780971301330459168352365504779376452907539567082490,
  95778048300843349306264416651892519146803616458178547,
  95780968449622583164885196787678079892026864026218483,
  95780788616413386619917915611718540622881405353525238,
  95780971259516563084181943208594645951749050523908086,
  95780922777696501644760732286716333229301351931702719,
  95780969876870355624524824070489833447412611441225149,
  95780868542284178818285249286484405756380550864300991,
  95780948468154927816742723433190762006141521838992315,
  95780240552602489908483490526024503214077807049832831,
  95780971304030856290873183860351362808453505709242747,
  47796949541694662737300593562647504608412332345783039,
  47890485640905931965497606098849710156648767507395319,
  95780605928360271777939859604612106514393369839136127,
  95780971303421155027635370593004821761186388103916926,
  95032682465107733065821369851420424702035973844757759,
  95780971303938384557661482950235491011396098989223159,
  83808349891016184655536539848835224891442772970307023,
  94284392200243516353192431918106196026343893717741519,
  95593899094452583129463653914625531289720622108245247,
  89420515776688485929932248492306598660926006796874995,
  95780788616239162712607546014186031630516831065931135,
  95780240553299388029723240652552526710413642880450430,
  95406826884787117928229636471181887679046844064070911,
  95593899094517920002140288561401163729692235588304631,
  94284393616340836458917248696449710847369871394601935,
  83808344182112526116659023153163375500819782148550607,
  95780217717336304896685267778001333921341312797994943,
  95780925632191884394330281118010435063314838079635389,
  95779509757879232331840348653385688262263327201654719,
  95757587277920674114536809429350514718613353283420091,
  83808304174575639891387100596642143007642752531494783,
  95780605928708720527052577027039245137098560130187134,
  80715764959287838925113239199265224444448975699960318,
  93909506993539003674794347620391490483300556631237630,
  95020624875893045956125999644846604302466490805842430,
  59813230372077864153523280578628083254916326317154814,
  83597801595020316764828240361021424008470391521604094,
  70134489012063122787065851515465907539817578262389989,
  89723776285200565483703094736942912612172214149809149,
  71740536029702772206258882520041268162718051906839037,
  92588957526877804091359910730728799150564286105108989,
  89698178296728230551712996785175072375090731343570427,
  95710633504832959577385295474924045371259225051915771,
  83620545391606237932949290119693867954348461371122171,
  92412112261512336917956176306836388922029595869471227,
  95026459615512851534893582792239420774421836341633531,
  89771219299962307598091857066699204335957525158674935,
  92412187182867031981436478580902507423875150534535671,
  83708602381875048529039189081902201503929003292072439,
  94225836417850304244929848052527749972231519656452599,
  23757439503180046037670301716618189563819741885886967,
  71777177068677590199958309116868115307500907528453346,
  83619816179797688108025880251981492791333403041987810,
  89420333490568926862291401526701043269561069303757936,
  94167108120745412387143900405946027814005238359391344,
  92032950354474822517337395664130176853050315577228400,
  83760120335666351086001327058443675344617783385651954,
  71824036462200916136041947419217226145088649000647412,
  29834729043466073846017015830389764554611262906170082,
  82288342505199891057310106833670593091011491564616676,
  92594715024725648099132096949229922046736473268681456,
  83760074620543034083622991157657065844263347806271288,
  83431191035605550171481743671476244678745621426075442,
  94085446538702129120348249693523166576646097968822128,
  89039794645095520070826526521090300950488871443101554,
  71811978362857714464727883487289794537191476565374904,
  94190856095454163025256469774990097140636637509185496,
  71647146240451194753609624538628974078433579923402648,
  83796469481297980554208754228392165750014786571333521,
  89414567410068713212411009247830107902442900967124912,
  92763678337882556481877775611646620805219669620551571,
  83808301308928518048143827977376775182815534683734836,
  95780868453026389966212559760034168560030838987376048,
  95780782706541588733003283842655954738130419160113464,
  95780605209155113668877471039560286141338974387097906,
  95780217359805529739564911054885431081088011843814704,
  95779506901899864894339001335373752955092998450274705,
  83805426793050424841970684296981615766509809156191162,
  95775113499771493901432832413264172810053239789052400,
  95769273400780611425031949231242183364176027271553508,
  95757563716833554952791053590379273390444383271608784,
  95734203205673641551219699631938218092837821286772976,
  95687433766152049941244739581695296182861823000504560,
  95593896039228520121073836577741365803359928285192304,
  95406815377599532779124425591417360385526933752702066,
  95032682108295128992291192588993133032452162774168698,
  94284392010327841161280882244377283715667842186453188,
  92787793091900553797545769870815332068365608421286128,
  89794648817066390617083527896923718939823734435848672,
  83805375354895142012765916090024314152895638125256770,
  71835724907116367149488710432657498793225608119705844,
  47890485646462062452582689330279690710762583310070391]

/- Candidate disjoint partners for a side containing two or more points. -/
def partnerData : List ℕ := [
  13292279957849158729038070602803446158,
  333,
  1496577676626850652845839957550620037240518309052907,
  471,
  83076749736557242056487941267525903,
  1615,
  11972621413014760028994575611901472756539050092920847,
  2658455991569831745807614120560689167,
  401414264611775517840030555570140851598262415,
  2937749642424334210959787530392819253661130767392,
  89202980794122492566142873090593583463127584,
  1449896887048217545186408192543525673982080528,
  111852175136390297899066922019835957249019408,
  1075846656,
  925184,
  7680,
  11972621413014756705924586149611790497021536831151616,
  4384505608893654664684597502885852693384015224320,
  58195968,
  3742174942385776922061015334905285399410860566511616,
  47890485652059026823698344598447161988085735064600576,
  199038254234087744071593509000382867996148598841344,
  11972621413014756705924586149611790497021399429545984,
  20709376,
  13505736630574873868097610151907140576650223450587136,
  12723833254602840805881280153627959969124548727275520,
  6656,
  3407872,
  6656,
  34865152,
  5120,
  3932160,
  2560,
  3407872,
  137438958080,
  1048576,
  696898287454081973172991196020261297162752,
  3407872,
  1075845632,
  269312,
  69120,
  1835008,
  3584,
  3932160,
  14,
  3932160,
  7,
  3407872,
  11972621413014757370538584042069726948924929532231685,
  2883584,
  15,
  2621440,
  2658455991569831745807614120560689167,
  1572864,
  13,
  2097152,
  11,
  11972621413014756705924586149611790497021399395729408,
  12,
  19660800,
  4104,
  582,
  5,
  6656,
  5,
  2560,
  13,
  134656,
  13,
  1536,
  13,
  132608,
  11,
  7680,
  4608,
  11692013098647223345629478661730264157384902180864,
  6656,
  3670016,
  3584,
  3145728,
  2104320,
  269824,
  7168,
  3670016,
  4096,
  1835008,
  2560,
  262144,
  3,
  3932160,
  15,
  786432,
  15,
  1835008,
  13,
  2621440,
  13,
  748288838313422294120286634350736906063837468033024,
  332306998946228968225951765070086285,
  3407872,
  83076749736557242056487941267525901,
  11972621413014756705924586149611790497021399392059907,
  12,
  2658455991569831745807614120560693248,
  7,
  6656,
  141,
  2658455991569831745807614120560692736,
  4107,
  1036,
  2658455991569831745807614120560689166,
  6144,
  6,
  6656,
  1,
  11972621413014756705924586149611790497021399392062976,
  270,
  140,
  2658455991569831745807614120560689290,
  6,
  134,
  1093,
  13,
  269,
  13,
  72,
  131,
  664613997892457936451903530140172747,
  363,
  11,
  263,
  260,
  279,
  2658455991569831745807614120560689479,
  389,
  199680,
  5152,
  204800,
  138240,
  7168,
  170496,
  137728,
  89202980794122492566142873090593446024006144,
  6176,
  137728,
  33792,
  71168,
  79360,
  71168,
  5632,
  89202980794122492566142873090593446024056336,
  36352,
  36368,
  200192,
  165376,
  24641536,
  20447232,
  3670016,
  35127296,
  36700160,
  7340032,
  2359296,
  24379392,
  3407872,
  3407872,
  23855104,
  47890485652059026823698344598447161988085735047823360,
  2883584,
  2359296,
  37748736,
  198764222677002796875701137249414490673206831874048,
  91343852333181432387730302044767688728497618944,
  6037504,
  140737527152640,
  18612224,
  0]

/- A target below 176 indexes a second wide row. A target 176+y
represents a single remaining support point y. -/
def targetData : List (List ℕ) := [
  [1, 2, 3, 7, 8, 121, 123, 176, 179, 180, 182, 183, 187, 188, 190, 192, 193, 194, 195, 197, 198, 203, 205, 206, 211, 218, 219, 222, 226, 228, 234, 239, 240, 241, 243, 248, 257, 263, 264, 265, 266, 270, 271, 274, 277, 278, 280, 283, 288, 292, 293, 302, 303, 307, 308, 311, 313, 321, 323, 325, 330, 331, 332],
  [2, 3, 6, 8, 189, 191, 194, 196, 197, 203, 218, 219, 223, 228, 231, 233, 234, 250, 252, 273, 275, 280, 290, 292, 293, 305, 306, 324, 326],
  [3, 5, 6, 7, 8, 116, 119, 122, 176, 181, 182, 184, 187, 189, 192, 194, 195, 198, 199, 200, 203, 204, 205, 206, 207, 211, 213, 220, 223, 224, 226, 227, 231, 233, 234, 240, 247, 248, 249, 250, 256, 260, 263, 264, 265, 266, 267, 268, 270, 273, 274, 275, 277, 278, 283, 284, 285, 289, 290, 292, 293, 294, 301, 305, 309, 315, 317, 318, 319, 320, 322, 324, 329, 333, 334, 338, 340, 342],
  [4, 6, 7, 8, 176, 177, 179, 185, 187, 188, 190, 191, 192, 193, 199, 206, 210, 213, 218, 219, 228, 239, 240, 248, 263, 266, 270, 273, 274, 277, 280, 281, 283, 285, 287, 288, 290, 292, 293, 295, 297, 298, 300, 304, 312, 314, 316, 327, 334, 335, 341, 344],
  [12, 210, 224, 256, 262, 268],
  [9, 10, 208, 287, 295],
  [121, 188, 189, 193, 195, 215, 220, 227, 231, 239, 251, 254, 258],
  [176, 188, 197, 198, 206, 209, 212, 236, 239, 242],
  [127, 176, 179, 183, 188, 192, 202, 205, 206, 216, 218, 224, 226, 228, 235, 236, 238, 245, 246, 247, 253, 267, 272, 276, 278, 291],
  [10, 11, 12, 13, 16, 17, 40, 86, 142, 144, 146, 148, 151, 153, 176, 177, 179, 180, 182, 185, 188, 189, 190, 191, 194, 195, 196, 197, 198, 199, 200, 202, 203, 204, 205, 209, 211, 213, 219, 220, 222, 223, 227, 228, 230, 233, 238, 240, 242, 244, 245, 247, 252, 254, 257, 259, 267, 269, 273, 276, 278, 282, 283, 284, 286, 291, 293, 294, 296, 297, 298, 302, 304, 307, 310, 312, 313, 317, 319, 321, 324, 325, 329, 334, 336, 340, 341, 342, 343, 345],
  [11, 12, 14, 15, 16, 17, 146, 180, 181, 182, 188, 189, 191, 192, 195, 196, 199, 200, 202, 203, 207, 209, 218, 219, 223, 226, 231, 233, 234, 238, 242, 247, 249, 259, 260, 262, 271, 284, 294, 300, 302, 303, 311, 316, 324, 328, 330, 331, 335, 344],
  [12, 13, 15, 16, 63, 138, 144, 150, 177, 179, 182, 183, 184, 186, 187, 189, 190, 192, 194, 196, 203, 205, 206, 209, 210, 211, 212, 213, 217, 218, 219, 220, 222, 223, 228, 231, 234, 239, 242, 244, 245, 251, 253, 254, 257, 261, 268, 269, 277, 286, 291, 292, 293, 299, 308, 309, 318, 320, 321, 323, 327, 332, 333, 337, 340, 342],
  [15, 16, 17, 63, 103, 138, 144, 146, 176, 177, 180, 181, 185, 187, 188, 190, 192, 194, 195, 197, 199, 206, 210, 211, 212, 217, 218, 227, 228, 231, 234, 239, 247, 251, 253, 260, 267, 269, 277, 282, 283, 292, 293, 299, 302, 305, 306, 310, 315, 322, 326, 328, 333, 334, 336, 338, 342, 345],
  [21, 225, 249, 279, 302],
  [304],
  [177, 193, 230, 250, 285],
  [17, 179, 197, 213, 231, 232, 237, 259, 265, 276, 278, 283, 284, 324, 345],
  [176, 181, 200, 201, 206, 213, 218, 220, 223, 229, 231, 236, 242, 245, 248, 263, 264, 288, 329],
  [19, 20, 21, 22, 24, 25, 176, 180, 182, 183, 187, 188, 189, 191, 192, 193, 194, 196, 199, 203, 206, 213, 218, 219, 220, 226, 228, 230, 231, 233, 234, 235, 236, 241, 245, 253, 256, 257, 258, 259, 272, 295, 302, 305, 307, 308, 313, 319, 321, 326, 337, 338, 340, 345],
  [20, 21, 22, 24, 25, 45, 97, 171, 176, 178, 179, 180, 182, 184, 188, 189, 192, 193, 195, 197, 198, 200, 201, 203, 205, 210, 211, 212, 214, 215, 218, 223, 224, 226, 227, 228, 230, 231, 232, 236, 241, 245, 246, 247, 251, 256, 257, 258, 259, 264, 266, 270, 275, 276, 278, 285, 291, 293, 295, 302, 306, 309, 310, 312, 313, 318, 319, 322, 324, 341],
  [21, 22, 24, 25, 37, 176, 177, 179, 181, 183, 184, 185, 188, 189, 190, 191, 194, 195, 197, 198, 199, 201, 203, 206, 211, 214, 216, 218, 219, 222, 224, 229, 230, 231, 232, 234, 235, 236, 237, 239, 241, 245, 253, 257, 272, 293, 297, 298, 300, 312, 317, 323, 324, 329, 330, 332, 334, 342],
  [22, 23, 24, 25, 43, 47, 156, 157, 163, 167, 177, 178, 181, 182, 184, 186, 187, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 201, 202, 205, 206, 208, 209, 210, 211, 213, 214, 215, 217, 220, 222, 223, 224, 225, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 241, 242, 245, 246, 253, 254, 257, 258, 265, 267, 273, 274, 275, 279, 281, 286, 288, 299, 303, 311, 314, 316, 323, 325, 327, 328, 331, 334, 335, 336, 339, 340, 341, 344, 345],
  [25, 173, 181, 194, 205, 210, 220, 236, 240, 259, 260, 264, 266, 276, 284, 290, 292, 295],
  [24],
  [59, 176, 177, 180, 187, 196, 204, 208, 217, 219, 222, 226, 233, 250, 252, 255, 256, 268, 271, 273, 281, 287, 289, 291, 295, 299, 310, 315, 324, 328, 334, 336, 342],
  [169, 173, 188, 220, 222, 231, 255, 262, 264, 270, 276, 277, 282, 291, 294, 295, 324, 334],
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
  [192],
  [302],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [188],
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
  [295],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [239],
  [],
  [],
  [],
  [],
  [],
  [],
  [303, 321],
  [206],
  [188],
  [303, 311],
  [191, 306, 326],
  [],
  [306],
  [],
  [322, 329],
  [],
  [227],
  [],
  [],
  [327],
  [],
  [],
  [176, 206],
  [],
  [],
  [],
  [341],
  [313, 334],
  [312, 313, 319],
  [316],
  [],
  [188, 300],
  [],
  [],
  [],
  [220, 222],
  [],
  [],
  [],
  [188],
  [305],
  [],
  [338],
  [338],
  [326],
  [302],
  [307],
  [],
  [326],
  [318],
  [188],
  [],
  [176],
  [],
  [298],
  [231],
  [176, 297, 334],
  [334],
  [236],
  [191, 196, 328, 336],
  [],
  [341],
  [222, 224, 227, 328, 335],
  [],
  []]

end Summit.Peel

namespace Summit.Peel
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
  (List.range 176).all fun j =>
    (apart i).testBit j == (code i &&& code j == 0)

def testBlock (x : ℕ) : Bool :=
  (column x).all fun i =>
    ((partners i ||| block i (column x)) &&& apart i == apart i)

def testTwo (i : ℕ) : Bool :=
  (List.range 176).all fun j =>
    !(i < j && (partners i).testBit j && (partners j).testBit i) ||
      (encode (targets i)).testBit j

def testOne (i : ℕ) : Bool :=
  (List.range 171).all fun y =>
    ((through i y &&& partners i) == 0) || !(tiny (outside i y)) ||
      (encode (targets i)).testBit (176+y)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem apart_ok : (List.range 176).all testApart = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem block_ok : (List.range 171).all testBlock = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem two_ok : (List.range 176).all testTwo = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem one_ok : (List.range 176).all testOne = true := by
  decide +kernel

end Summit.Peel

namespace Summit.Peel
open Finset

def queue : List (ℕ × ℕ) :=
  (List.range 176).flatMap fun i => (targets i).map (fun t => (i,t))

def second (t : ℕ) := if t < 176 then code t else 2^(t-176)
def known (t : ℕ) := if t < 176 then 0 else 2^(t-176)
def allowed (i t : ℕ) := if t < 176 then full else startOne i (t-176)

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

theorem queue_size : queue.length = 992 := by decide +kernel

theorem safe_of_all (h : Segment 0 992) {i t : ℕ} (hi : i ∈ I)
    (ht : t ∈ targets i) : Safe i t := by
  have mem : (i,t) ∈ queue := List.mem_flatMap.mpr
    ⟨i,List.mem_range.mpr (mem_range.mp hi),List.mem_map.mpr ⟨t,ht,rfl⟩⟩
  obtain ⟨u,hu⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hu
  rw [queue_size] at lt
  exact h u (Nat.zero_le u) lt i t hu

end Summit.Peel
