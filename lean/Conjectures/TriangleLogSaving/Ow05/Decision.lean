import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Geometry
import Conjectures.TriangleLogSaving.Ow05.Inventory
import Conjectures.TriangleLogSaving.Ow05.Tools

/- RCheck -/

namespace F.Cert
open Finset

def rev (i : ℕ) := full ^^^ code i
def face (i : ℕ) (b : Bool) := if b then rev i else code i
def seen (p u : ℕ) : Bool := (p &&& u &&& full) != 0
def onBoth (p n u : ℕ) := seen p u && seen n u
def cross (p n i : ℕ) := onBoth p n (code i) && onBoth p n (rev i)
def rot (s : ℕ) : ℕ × ℕ × ℕ :=
  let q := tri (s / 3)
  if s % 3 = 0 then (q.2.1,q.2.2,q.1) else if s % 3 = 1 then (q.1,q.2.2,q.2.1) else q
def gate (p n s : ℕ) (b : Bool) :=
  let q := rot s
  decide (s / 3 < 1321) && cross p n q.1 && cross p n q.2.1 && onBoth p n (face q.2.2 (!b))

def foldX : ℕ → ℕ → ℕ
  | 0, m => m
  | n+1, m =>
    let p := foldX n m
    p ^^^ (p >>> (2^n))

theorem foldX_sum (n m s : ℕ) :
    ((foldX n m).testBit s).toNat =
      (∑ i ∈ range (2^n), (m.testBit (s+i)).toNat) % 2 := by
  induction n generalizing s with
  | zero =>
    simp only [foldX, pow_zero, sum_range_one, Nat.add_zero]
    cases m.testBit s <;> decide
  | succ n ih =>
    rw [foldX, Nat.testBit_xor, Nat.testBit_shiftRight, pow_succ, Nat.mul_two, sum_range_add]
    simp only [← Nat.add_assoc]
    rw [Nat.add_mod, ← ih, ← ih]
    rw [Nat.add_comm (2^n) s]
    cases (foldX n m).testBit s <;> cases (foldX n m).testBit (s + 2 ^ n) <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem parity (j y : ℕ) :
    ((foldX 8 (j &&& y &&& full)).testBit 0).toNat = lawWt (j &&& y &&& full) % 2 := by
  rw [foldX_sum, ← lawWt_eq, paint, Finset.card_filter]
  simp only [Nat.zero_add]
  apply congrArg (fun t : ℕ => t % 2)
  have hsub : D ⊆ range (2^8) := range_mono (by decide : 171 ≤ 2^8)
  rw [← sum_subset hsub (f := fun i => ((j &&& y &&& full).testBit i).toNat) (by
    intro i _ hi
    have e : ¬ i < 171 := fun h => hi (mem_range.mpr h)
    simp only [full, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_false e,
      Bool.and_false, Bool.toNat_false])]
  refine sum_congr rfl fun i _ => ?_
  cases (j &&& y &&& full).testBit i <;> decide

def leaf (p n op v : ℕ) : Bool :=
  if op = 0 then seen p n
  else if (p ||| n) != full then false
  else if op = 255 then
    decide (v < 4776) && (extra v == p || extra v == n)
  else if op = 210 then p == 0 || n == 0
  else if op < 255 then
    let q := lawMasks[op - 200]?.getD 0
    decide (q ∈ lawMasks) && ((foldX 8 (p &&& q &&& full)).testBit 0).toNat == 1
  else
    let i := op - 300
    decide (i ∈ I \ L) && (p == code i || n == code i)

def check : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | h+1, p, n, t =>
    let op := t % 65536
    let b := (t >>> 16) % 65536
    if 0 < op ∧ op ≤ 171 then
      check h (p ||| 2^(op-1)) n (t >>> 32) &&
      check h p (n ||| 2^(op-1)) (t >>> (32+16*b))
    else if op < 1024 then leaf p n op b
    else
      let s := (op-1024) / 4
      let u := face (rot s).2.2 (op.testBit 1)
      gate p n s (op.testBit 1) &&
        if op.testBit 0 then seen n u && check h p (n ||| u) (t >>> 16)
        else seen p u && check h (p ||| u) n (t >>> 16)

end F.Cert

/- RInfer -/

namespace F.Cert
open Finset

abbrev plus (V : Finset ℕ) (m : ℕ) := ∃ x ∈ D, x ∈ V ∧ m.testBit x = true
abbrev minus (V : Finset ℕ) (m : ℕ) := ∃ x ∈ D, x ∉ V ∧ m.testBit x = true
abbrev mixUp (V : Finset ℕ) (m : ℕ) := plus V m ∧ minus V m

structure Valid (V : Finset ℕ) : Prop where
  sub : V ⊆ D
  okV : ok V
  orig : V ∉ B
  orig' : D \ V ∉ B
  safe : ¬ risk V
  pos : V.Nonempty
  neg : (D \ V).Nonempty

abbrev Spans (V : Finset ℕ) := ∀ i ∈ I \ L, mixUp V (rev i)
abbrev Pos (V : Finset ℕ) (p : ℕ) := ∀ x ∈ D, p.testBit x = true → x ∈ V
abbrev Neg (V : Finset ℕ) (n : ℕ) := ∀ x ∈ D, n.testBit x = true → x ∉ V
def Listed (V : Finset ℕ) := V ∈ extras ∨ D \ V ∈ extras

variable {V : Finset ℕ} {k p n t u i j x : ℕ} {w b : Bool}

theorem full_iff : full.testBit x = true ↔ x ∈ D := by
  rw [full,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact mem_range.symm

theorem exists_of_seen (h : seen p u) :
    ∃ x ∈ D, p.testBit x = true ∧ u.testBit x = true := by
  have ne : (p &&& u &&& full) ≠ 0 := by simpa [seen] using h
  by_contra hn
  apply ne
  apply Nat.eq_of_testBit_eq
  intro x
  simp only [Nat.testBit_and,Nat.zero_testBit]
  by_cases hd : x ∈ D
  · have hh := fun ha hb => hn ⟨x,hd,ha,hb⟩
    cases hp : p.testBit x <;> cases hu : u.testBit x <;> simp
    exact False.elim (hh hp hu)
  · have h0 : full.testBit x = false := Bool.eq_false_iff.mpr fun e => hd (full_iff.mp e)
    rw [h0,Bool.and_false]

theorem plus_of (hp : Pos V p) (h : seen p u) : plus V u := by
  obtain ⟨x,hd,hx,hy⟩ := exists_of_seen h
  exact ⟨x,hd,hp x hd hx,hy⟩

theorem minus_of (hn : Neg V n) (h : seen n u) : minus V u := by
  obtain ⟨x,hd,hx,hy⟩ := exists_of_seen h
  exact ⟨x,hd,hn x hd hx,hy⟩

theorem both_of (hp : Pos V p) (hn : Neg V n) (h : onBoth p n u) : mixUp V u := by
  simp only [onBoth,Bool.and_eq_true] at h
  obtain ⟨ha,hb⟩ := h
  exact ⟨plus_of hp ha,minus_of hn hb⟩

theorem rev_iff (hd : x ∈ D) : (rev i).testBit x = true ↔ x ∉ r i := by
  simp [rev,Nat.testBit_xor,full_iff.mpr hd,r,hd]

theorem mix_of (h : mixUp V (code i)) (g : mixUp V (rev i)) : abMix V i := by
  obtain ⟨⟨a,ha,xa,ya⟩,⟨b,hb,xb,yb⟩⟩ := h
  obtain ⟨⟨c,hc,xc,yc⟩,⟨d,hd,xd,yd⟩⟩ := g
  exact ⟨⟨⟨a,ha,xa,mem_filter.mpr ⟨ha,ya⟩⟩,⟨b,hb,xb,mem_filter.mpr ⟨hb,yb⟩⟩⟩,
    ⟨c,hc,xc,(rev_iff hc).mp yc⟩,⟨d,hd,xd,(rev_iff hd).mp yd⟩⟩

theorem cross_of (hp : Pos V p) (hn : Neg V n) (h : cross p n i) : abMix V i := by
  simp only [cross,Bool.and_eq_true] at h
  obtain ⟨ha,hb⟩ := h
  exact mix_of (both_of hp hn ha) (both_of hp hn hb)

theorem ban_of (hv : Valid V) (s : ℕ) (h : s / 3 < 1321)
    (ha : abMix V (rot s).1) (hb : abMix V (rot s).2.1) : ¬ abMix V (rot s).2.2 := by
  intro hc
  apply blocked _ _ _ (ready (s / 3) h) V hv.safe
  by_cases a : s % 3 = 0
  · simp only [rot,a,ite_true] at ha hb hc
    exact ⟨hc,ha,hb⟩
  by_cases d : s % 3 = 1
  · simp only [rot,d,ite_true] at ha hb hc
    exact ⟨ha,hc,hb⟩
  simp only [rot,a,d,ite_false] at ha hb hc
  exact ⟨ha,hb,hc⟩

theorem gate_of {s : ℕ} (hv : Valid V) (hp : Pos V p) (hn : Neg V n)
    (h : gate p n s b) : ¬ mixUp V (face (rot s).2.2 b) := by
  simp only [gate,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs,ha⟩,hb⟩,hc⟩ := h
  have hg := both_of hp hn hc
  intro hm
  apply ban_of hv s hs (cross_of hp hn ha) (cross_of hp hn hb)
  cases b
  · exact mix_of hm hg
  · exact mix_of hg hm

theorem pos_or (ha : Pos V p) (hb : Pos V u) : Pos V (p ||| u) := by
  intro x hd h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (ha x hd) (hb x hd)

theorem neg_or (ha : Neg V n) (hb : Neg V u) : Neg V (n ||| u) := by
  intro x hd h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (ha x hd) (hb x hd)

theorem pos_more (hp : Pos V p) (h : ¬ mixUp V u) (h' : seen p u) : Pos V (p ||| u) := by
  apply pos_or hp
  intro x hd ht
  by_contra hx
  exact h ⟨plus_of hp h',x,hd,hx,ht⟩

theorem neg_more (hn : Neg V n) (h : ¬ mixUp V u) (h' : seen n u) : Neg V (n ||| u) := by
  apply neg_or hn
  intro x hd ht hx
  exact h ⟨⟨x,hd,hx,ht⟩,minus_of hn h'⟩

theorem full_of (hv : V ⊆ D) (hp : Pos V p) (hn : Neg V n) (e : p ||| n = full) :
    V = paint p ∧ D \ V = paint n := by
  have tt (x : ℕ) (hd : x ∈ D) : p.testBit x = true ∨ n.testBit x = true := by
    have h := full_iff.mpr hd
    rw [← e,Nat.testBit_or,Bool.or_eq_true] at h
    exact h
  constructor
  · ext x
    rw [paint,mem_filter]
    exact ⟨fun hx => ⟨hv hx, (tt x (hv hx)).resolve_right (fun h => hn x (hv hx) h hx)⟩,
      fun h => hp x h.1 h.2⟩
  · ext x
    rw [mem_sdiff,paint,mem_filter]
    exact ⟨fun h => ⟨h.1,(tt x h.1).resolve_left (fun w => h.2 (hp x h.1 w))⟩,
      fun h => ⟨h.1,hn x h.1 h.2⟩⟩

theorem weight_full (u : ℕ) : lawWt (u &&& full) = lawWt u := by
  rw [← lawWt_eq,← lawWt_eq]
  apply congrArg Finset.card
  ext x
  simp only [paint,mem_filter,Nat.testBit_and,Bool.and_eq_true,full_iff]
  tauto

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem leaf_sound {op v : ℕ} (hv : Valid V) (hp : Pos V p) (hn : Neg V n)
    (h : leaf p n op v) : Listed V := by
  unfold leaf at h
  split at h
  · obtain ⟨x,hd,hx,hx'⟩ := exists_of_seen h
    exact False.elim (hn x hd hx' (hp x hd hx))
  split at h
  · contradiction
  rename_i he
  have eq : p ||| n = full := by simpa using he
  obtain ⟨ep,en⟩ := full_of hv.sub hp hn eq
  split at h
  · simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at h
    have hmem : paint (extra v) ∈ extras := mem_image.mpr ⟨v,mem_range.mpr h.1,rfl⟩
    rcases h.2 with rfl | rfl
    · exact .inl (ep.symm ▸ hmem)
    · exact .inr (en.symm ▸ hmem)
  split at h
  · simp only [Bool.or_eq_true,beq_iff_eq] at h
    rcases h with rfl | rfl
    · have hx := hv.pos
      rw [ep] at hx
      simp [paint] at hx
    · have hx := hv.neg
      rw [en] at hx
      simp [paint] at hx
  split at h
  · let q := lawMasks[op - 200]?.getD 0
    change (decide (q ∈ lawMasks) && _) = true at h
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,parity,weight_full] at h
    have hw := (ok_iff_masks V).mp hv.okV q h.1
    rw [ep,lawMeet,Nat.even_iff] at hw
    have hq : lawWt (p &&& q) % 2 = 1 := h.2
    exact False.elim (by rw [hw] at hq; contradiction)
  · let i := op - 300
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at h
    have hmem : paint (code i) ∈ B := mem_image.mpr ⟨i,h.1,rfl⟩
    rcases h.2 with he | he
    · have em : V = paint (code i) := ep.trans (congrArg paint he)
      exact False.elim (hv.orig (em.symm ▸ hmem))
    · have em : D \ V = paint (code i) := en.trans (congrArg paint he)
      exact False.elim (hv.orig' (em.symm ▸ hmem))

theorem point_pos (hx : x ∈ V) : Pos V (2^x) := by
  intro y _ h
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
  exact h ▸ hx

theorem point_neg (hx : x ∉ V) : Neg V (2^x) := by
  intro y _ h
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
  exact h ▸ hx

set_option maxHeartbeats 700000 in
theorem check_sound (hv : Valid V) (hp : Pos V p) (hn : Neg V n)
    (h : check k p n t) : Listed V := by
  induction k generalizing p n t with
  | zero => simp [check] at h
  | succ k ih =>
    rw [check] at h
    dsimp only at h
    split at h
    · rw [Bool.and_eq_true] at h
      by_cases hx : t % 65536 - 1 ∈ V
      · exact ih (pos_or hp (point_pos hx)) hn h.1
      · exact ih hp (neg_or hn (point_neg hx)) h.2
    split at h
    · exact leaf_sound hv hp hn h
    rw [Bool.and_eq_true] at h
    have hg := gate_of hv hp hn h.1
    have hc := h.2
    split at hc <;> rw [Bool.and_eq_true] at hc
    · exact ih hp (neg_more hn hg hc.1) hc.2
    · exact ih (pos_more hp hg hc.1) hn hc.2

end F.Cert

/- RWide -/

namespace F.Cert
open Finset

def joinBits (b : ℕ) : List ℕ → ℕ
  | [] => b
  | m :: ms => if seen b m then joinBits b ms ||| m else joinBits b ms

def fuse (g : List ℕ) (i : ℕ) : List ℕ :=
  let b := code i
  joinBits b g :: g.filter (fun m => !(seen b m))

def holds (g : List ℕ) (b : ℕ) : Bool := g.any fun m => b &&& m == b

def sweep : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], p, n, t => leaf p n (t % 65536) ((t >>> 16) % 65536)
  | m :: ms, p, n, t =>
    sweep ms (p ||| m) n t && sweep ms p (n ||| m) (t >>> (32 * 2^ms.length))

def spread : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | h+1, g, a, t =>
    let op := t % 65536
    let d := (t >>> 16) % 65536
    if op < 175 then
      spread h (fuse g op) a (t >>> 32) &&
      spread h g (a ||| 2^op) (t >>> (32 + 16*d))
    else if op < 350 then
      a.testBit (op-175) && holds g (code (op-175))
    else if op = 352 then sweep g 0 0 (t >>> 16)
    else
      let s := op-1024
      let q := rot s
      decide (s / 3 < 1321) && a.testBit q.1 && a.testBit q.2.1 &&
        spread h (fuse g q.2.2) a (t >>> 16)

end F.Cert

/- RFuse -/

namespace F.Cert
open Finset

abbrev monoAt (V : Finset ℕ) (m : ℕ) := ¬ mixUp V m
abbrev Settled (V : Finset ℕ) (g : List ℕ) := ∀ m ∈ g, monoAt V m
abbrev SplitAt (V : Finset ℕ) (a : ℕ) := ∀ i : ℕ, a.testBit i = true → mixUp V (code i)
variable {V : Finset ℕ} {p n a b m i j k t : ℕ} {g : List ℕ}

theorem color_of (h : monoAt V m) : Pos V m ∨ Neg V m := by
  by_cases hp : plus V m
  · left
    intro x hd hx
    by_contra hn
    exact h ⟨hp,x,hd,hn,hx⟩
  · exact .inr (fun x hd hx hv => hp ⟨x,hd,hv,hx⟩)

theorem mono_pos (h : Pos V m) : monoAt V m := by
  rintro ⟨_,x,hd,hx,hm⟩
  exact hx (h x hd hm)

theorem mono_neg (h : Neg V m) : monoAt V m := by
  rintro ⟨⟨x,hd,hx,hm⟩,_⟩
  exact h x hd hm hx

theorem mono_join (h : Settled V g) (hb : monoAt V b) : monoAt V (joinBits b g) := by
  rcases color_of hb with hp | hn
  · apply mono_pos
    induction g with
    | nil => exact hp
    | cons m ms ih =>
      rw [joinBits]
      have hs := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
      split
      · rename_i he
        have hm := h m (List.mem_cons_self ..)
        have hp' := plus_of hp he
        apply pos_or hs
        intro x hd hx
        by_contra hx'
        exact hm ⟨hp',x,hd,hx',hx⟩
      exact hs
  · apply mono_neg
    induction g with
    | nil => exact hn
    | cons m ms ih =>
      rw [joinBits]
      have hs := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
      split
      · rename_i he
        have hm := h m (List.mem_cons_self ..)
        have hn' := minus_of hn he
        exact neg_or hs fun x hd hx hx' => hm ⟨⟨x,hd,hx',hx⟩,hn'⟩
      exact hs

theorem fuse_mono (h : Settled V g) (hi : monoAt V (code i)) : Settled V (fuse g i) := by
  intro m hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact mono_join h hi
  exact h m (List.mem_filter.mp hm).1

theorem holds_mono (h : Settled V g) (hb : holds g b) : monoAt V b := by
  obtain ⟨m,hm,he⟩ := List.any_eq_true.mp hb
  have eq : b &&& m = b := by simpa using he
  have sub (x : ℕ) (hx : b.testBit x = true) : m.testBit x = true := by
    have hh : (b &&& m).testBit x = true := by rw [eq,hx]
    rw [Nat.testBit_and,Bool.and_eq_true] at hh
    exact hh.2
  rcases color_of (h m hm) with hp | hn
  · exact mono_pos fun x hd hx => hp x hd (sub x hx)
  · exact mono_neg fun x hd hx => hn x hd (sub x hx)

theorem sweep_sound (hv : Valid V) (hs : Settled V g) (hp : Pos V p) (hn : Neg V n)
    (h : sweep g p n t) : Listed V := by
  induction g generalizing p n t with
  | nil =>
    rw [sweep] at h
    exact leaf_sound hv hp hn h
  | cons m ms ih =>
    rw [sweep,Bool.and_eq_true] at h
    have hr : Settled V ms := fun c hc => hs c (List.mem_cons_of_mem _ hc)
    rcases color_of (hs m (List.mem_cons_self ..)) with hu | hu
    · exact ih hr (pos_or hp hu) hn h.1
    · exact ih hr hp (neg_or hn hu) h.2

end F.Cert

/- RFlip -/

namespace F
open Finset
open scoped Classical

theorem flip_twice {V : Finset ℕ} (hs : V ⊆ D) : D \ (D \ V) = V := by
  ext x
  simp only [mem_sdiff]
  exact ⟨fun h => by_contra fun hx => h.2 ⟨h.1,hx⟩,fun h => ⟨hs h,fun e => e.2 h⟩⟩

theorem flip_lin (V : Finset ℕ) (m : ℕ → ℝ) : lin (D \ V) m = -lin V m := by
  unfold lin
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro x hx
  by_cases hv : x ∈ V <;> simp [hx,hv]

theorem Cert.Valid.swap {V : Finset ℕ} (h : Cert.Valid V) : Cert.Valid (D \ V) := by
  refine ⟨sdiff_subset,?_,h.orig',by rw [flip_twice h.sub]; exact h.orig,?_,
    h.neg,by rw [flip_twice h.sub]; exact h.pos⟩
  · intro W hw
    have he := h.okV W hw
    obtain ⟨hd,hwe,_⟩ := mem_filter.mp hw
    have hs : V ∩ W ⊆ W := inter_subset_right
    rw [Nat.even_iff] at he hwe
    rw [Nat.even_iff,sdiff_inter_right_comm,inter_eq_right.mpr (mem_powerset.mp hd),
      ← sdiff_inter_self_right W V,card_sdiff_of_subset hs]
    omega
  · rintro ⟨G,hg,m,hm,hv,hu⟩
    rw [flip_lin,neg_eq_zero] at hv
    exact h.safe ⟨G,hg,m,hm,hv,hu⟩

theorem flip_card {V : Finset ℕ} (hs : V ⊆ D) :
    V.card + (D \ V).card = 171 := by
  have hle := card_le_card hs
  rw [show D.card = 171 from card_range 171] at hle
  rw [card_sdiff_of_subset hs,show D.card = 171 from card_range 171]
  omega

set_option maxHeartbeats 3000000 in
theorem flip_bound : ∀ i ∈ List.range 175, lawWt (code i) ≤ 85 := by
  decide +kernel

end F
