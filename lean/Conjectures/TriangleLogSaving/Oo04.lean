import Mathlib

import Conjectures.TriangleLogSaving.Oo02.Cover
import Conjectures.TriangleLogSaving.Oo02.Examples

/-
The verified OO02 tables give all maximal failing families. We use a
different finite argument for the extremal question. For every member of
a minimal cover, deleting it leaves a still uncovered block. Such private
blocks for different members are distinct. Branch on a block left to cover
and keep only rows that hit some block missed by the chosen row.
-/
namespace PrivateBlocks
open Finset

def many : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, a => (a != 0) && many k (a &&& (a-1))

lemma keep_bit {a i j : ℕ} (hj : a.testBit j = true) (hlt : j < i) :
    (a-1).testBit i = a.testBit i := by
  have hn : a % 2^i ≠ 0 := by
    have e : (a % 2^i).testBit j = true := by
      simp [Nat.testBit_mod_two_pow, hlt, hj]
    intro z
    rw [z, Nat.testBit_eq_false_of_lt (Nat.two_pow_pos _)] at e
    contradiction
  have ht : (a-1) / 2^i = a / 2^i := by
    have eq : a-1 = (a % 2^i - 1) + 2^i*(a / 2^i) := by
      have := Nat.mod_add_div a (2^i)
      omega
    rw [eq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i),
      Nat.div_eq_of_lt (show a % 2^i - 1 < 2^i from
        lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (Nat.two_pow_pos _))),zero_add]
  simp only [Nat.testBit_eq_decide_div_mod_eq,ht]

lemma enough {k a : ℕ} {S : Finset ℕ}
    (hs : k ≤ S.card) (ht : ∀ i ∈ S, a.testBit i = true) : many k a = true := by
  induction k generalizing S a with
  | zero => rfl
  | succ k ih =>
    let he := card_pos.mp (show 0 < S.card by omega)
    let j := S.min' he
    have hj : j ∈ S := min'_mem _ _
    have ha : a ≠ 0 := by
      have r := ht _ hj
      intro h
      rw [h, Nat.testBit_eq_false_of_lt (Nat.two_pow_pos j)] at r
      contradiction
    rw [many, Bool.and_eq_true]
    refine ⟨bne_iff_ne.mpr ha, ih (S := S.erase j) ?_ ?_⟩
    · rw [card_erase_of_mem hj]
      omega
    intro i hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    have lt : j < i := lt_of_le_of_ne (min'_le S _ hi) hne.symm
    rw [Nat.testBit_and, keep_bit (ht _ hj) lt, ht _ hi]
    rfl

def pick (P : List ℕ) (u : ℕ) : ℕ :=
  (P.find? u.testBit).getD u.log2

lemma pick_on (P : List ℕ) {u : ℕ} (hu : u ≠ 0) : u.testBit (pick P u) = true := by
  unfold pick
  cases he : P.find? u.testBit with
  | none => exact Nat.testBit_log2 hu
  | some a => exact List.find?_some he

def trim (k u : ℕ) (l : List ℕ) := l.filter (fun x => many k (u &&& x))

def rest (u a : ℕ) (l : List ℕ) :=
  l.filter (fun b => ((u &&& b) &&& a) != (u &&& b))

def scan (P : List ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | k+1, u, l =>
    let v := trim k u l
    u == 0 || (v.all fun a => a.testBit (pick P u) || scan P k (u &&& a) (rest u a v))

variable {α : Type} [DecidableEq α]

def privateAt (H : Finset α) (f : α → ℕ) (u : ℕ) :=
  ∀ c ∈ H, ∃ i : ℕ, u.testBit i = true ∧ (f c).testBit i = false ∧
    ∀ d ∈ H, d ≠ c → (f d).testBit i = true

def covered (H : Finset α) (f : α → ℕ) (u : ℕ) :=
  ∀ i : ℕ, u.testBit i = true → ∃ c ∈ H, (f c).testBit i = false

lemma survives {k u : ℕ} {H : Finset α} {f : α → ℕ}
    (hp : privateAt H f u) (hk : k+1 ≤ H.card) {c : α} (hc : c ∈ H) :
    many k (u &&& f c) = true := by
  unfold privateAt at hp
  choose! g hu h0 h1 using hp
  have hg : Set.InjOn g ((H.erase c : Finset α) : Set α) := by
    intro x hx y hy he
    have hx' := (mem_erase.mp hx).2
    have hy' := (mem_erase.mp hy).2
    by_contra h
    have hz := h1 y hy' x hx' h
    rw [← he, h0 x hx'] at hz
    contradiction
  apply enough (S := (H.erase c).image g)
  · rw [card_image_iff.mpr hg, card_erase_of_mem hc]
    omega
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨hn,hx⟩ := mem_erase.mp hx
  rw [Nat.testBit_and, Bool.and_eq_true]
  exact ⟨hu x hx, h1 x hx c hc (Ne.symm hn)⟩

theorem scan_bound {P : List ℕ} {k u : ℕ} {l : List ℕ}
    {H : Finset α} {f : α → ℕ} (hc : covered H f u) (hp : privateAt H f u)
    (hl : ∀ c ∈ H, f c ∈ l) (hs : scan P k u l = true) : H.card < k := by
  induction k generalizing H u l with
  | zero => simp [scan] at hs
  | succ k ih =>
    by_contra! hk
    have hz : u ≠ 0 := by
      obtain ⟨c, h⟩ := card_pos.mp (show 0 < H.card by omega)
      obtain ⟨i,hi,_⟩ := hp _ h
      intro e
      rw [e, Nat.testBit_eq_false_of_lt (Nat.two_pow_pos i)] at hi
      contradiction
    have hv (c : α) (h : c ∈ H) : f c ∈ trim k u l :=
      List.mem_filter.mpr ⟨hl _ h, survives hp hk h⟩
    obtain ⟨c,h,ha⟩ := hc _ (pick_on P hz)
    have hn : scan P k (u &&& f c) (rest u (f c) (trim k u l)) = true := by
      rw [scan, Bool.or_eq_true] at hs
      have hx := List.all_eq_true.mp (hs.resolve_left (mt beq_iff_eq.mp hz)) _ (hv _ h)
      simpa only [ha, Bool.false_or] using hx
    have next : covered (H.erase c) f (u &&& f c) := by
      intro i hi
      rw [Nat.testBit_and, Bool.and_eq_true] at hi
      obtain ⟨b,hb,hz'⟩ := hc _ hi.1
      refine ⟨b, mem_erase.mpr ⟨?_, hb⟩, hz'⟩
      rintro rfl
      simp [hz'] at hi
    have hp' : privateAt (H.erase c) f (u &&& f c) := by
      intro b hb
      obtain ⟨hne,hb⟩ := mem_erase.mp hb
      obtain ⟨i,hi,h0,h1⟩ := hp _ hb
      exact ⟨i, by rw [Nat.testBit_and, hi, h1 _ h hne.symm]; rfl,
        h0, fun d hd => h1 d (mem_erase.mp hd).2⟩
    have hl' : ∀ b ∈ H.erase c, f b ∈ rest u (f c) (trim k u l) := by
      intro b hb
      obtain ⟨hne,hb⟩ := mem_erase.mp hb
      refine List.mem_filter.mpr ⟨hv _ hb, bne_iff_ne.mpr ?_⟩
      obtain ⟨i,hi,h0,h1⟩ := hp _ h
      intro he
      have hh := congrArg (fun z : ℕ => z.testBit i) he
      simp [Nat.testBit_and, hi, h0, h1 _ hb hne] at hh
    have ht := ih next hp' hl' hn
    rw [card_erase_of_mem h] at ht
    omega

open OA07Frame OF02Frame OF04 OF05 OO02
open scoped Classical
noncomputable section

def minimal (t : Bool) (H : Family) :=
  works t H ∧ ∀ C ∈ H, ¬ works t (H.erase C)

def pool (t ban : Bool) : Family :=
  if ban then (V t).erase {88,92} else V t

lemma inpool {t ban : Bool} : pool t ban ⊆ V t := by
  cases ban
  · exact Subset.rfl
  · exact erase_subset _ _

lemma subset_bad {t : Bool} {H : Family}
    (hb : ∀ i < size t, ¬ works t (block t i))
    (hh : H.Nonempty) {i : ℕ} (hi : i < size t) (hs : H ⊆ block t i) :
    ¬ works t H := by
  intro hw
  apply hb _ hi
  intro E _ w v pw pv hv
  by_cases he : E ∈ oldS ∪ H
  · have hm : oldS ∪ H ⊆ oldS ∪ block t i := union_subset_union Subset.rfl hs
    exact hw E he w v pw pv fun U hu => hv U (erase_subset_erase _ hm hu)
  · obtain ⟨C,hc⟩ := hh
    apply hw C (mem_union_right _ hc) w v pw pv
    intro U hu
    have h := (mem_erase.mp hu).2
    exact hv _ (mem_erase.mpr ⟨fun h' => he (h' ▸ h),union_subset_union Subset.rfl hs h⟩)

def allMasks (t ban : Bool) (bank : List ℕ) :=
  (items t).all fun e => (ban && e.1 == (88,92)) || bank.contains e.2

theorem upper {t ban : Bool} {K : ℕ} {bank P : List ℕ}
    (hb : ∀ i < size t, ¬ works t (block t i))
    (hc : ∀ H ⊆ V t, 2 ≤ H.card → ¬ works t H → ∃ i < size t, H ⊆ block t i)
    (hk : 2 ≤ K) (hm : allMasks t ban bank = true)
    (hs : scan P (K+1) (2^size t-1) bank = true)
    {H : Family} (hv : H ⊆ pool t ban) (hh : minimal t H) : H.card ≤ K := by
  by_contra! ht
  have hv' := hv.trans inpool
  have inc : ∀ C ∈ H, ∃ e ∈ items t, pairSet e.1 = C := fun _ h => included (hv' h)
  choose! g hg he using inc
  let f := fun C => (g C).2
  have bit (C) (h : C ∈ H) (i : ℕ) : C ∈ block t i ↔ (f C).testBit i = true := by
    have hh' := has_bit (i := i) (hg C h)
    rw [he C h] at hh'
    exact hh'
  have hl : ∀ C ∈ H, f C ∈ bank := by
    intro C h
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hm _ (hg C h)) with e|e
    · obtain ⟨hban,hp⟩ := Bool.and_eq_true_iff.mp e
      have heq := he C h
      rw [beq_iff_eq.mp hp] at heq
      have v := hv h
      rw [pool,hban,ite_eq_left rfl] at v
      exact ((mem_erase.mp v).1 heq.symm).elim
    · exact List.contains_iff_mem.mp e
  have full : covered H f (2^size t-1) := by
    intro i hi
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hi
    by_contra! h
    apply subset_bad hb (card_pos.mp (by omega)) hi _ hh.1
    exact fun C hC => (bit C hC i).mpr (by simpa using h C hC)
  have single : privateAt H f (2^size t-1) := by
    intro C hC
    have hl' : H.erase C ⊆ V t := (erase_subset _ _).trans hv'
    obtain ⟨i,hi,hsub⟩ := hc _ hl' (by rw [card_erase_of_mem hC]; omega) (hh.2 C hC)
    refine ⟨i,by simp [Nat.testBit_two_pow_sub_one,hi],?_,fun E hE hne =>
      (bit E hE i).mp (hsub (mem_erase.mpr ⟨hne,hE⟩))⟩
    apply Bool.eq_false_iff.mpr
    intro he'
    apply subset_bad hb ⟨C,hC⟩ hi _ hh.1
    intro E hE
    by_cases e : E = C
    · exact e.symm ▸ (bit C hC i).mpr he'
    · exact hsub (mem_erase.mpr ⟨e,hE⟩)
  exact (Nat.not_lt.mpr ht) (scan_bound full single hl hs)

def bundle (l : List Item) := (l.map fun e => pairSet e.1).toFinset
def valid (t ban : Bool) (l : List Item) :=
  l.all fun e => (items t).contains e && (!(ban && e.1 == (88,92)))

lemma bundle_pool {t ban : Bool} {l : List Item} (h : valid t ban l = true) :
    bundle l ⊆ pool t ban := by
  intro C hc
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  obtain ⟨hi,hb⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h e he)
  have hcan := in_candidates (t := t) (List.contains_iff_mem.mp hi)
  have hv : pairSet e.1 ∈ V t := mem_filter.mpr (one hcan)
  cases ban
  · exact hv
  change pairSet e.1 ∈ (V t).erase {88,92}
  refine mem_erase.mpr ⟨fun heq => ?_,hv⟩
  have hbasic : Basic (88,92) := by
    simp [Basic, OA07Frame.D]
  have he' := edge_inj (basic hcan) hbasic heq
  simp [he'] at hb

def hit (t : Bool) (l : List Item) : Bool := (List.range (size t)).all fun i =>
  l.any fun e => !(e.2.testBit i)

def onlyHit (t : Bool) (l : List Item) : Bool := l.all fun e =>
  (List.range (size t)).any fun i => l.all fun f =>
    (f.1 == e.1) || f.2.testBit i

lemma lower {t ban : Bool} {l : List Item} {K : ℕ}
    (hb : ∀ i < size t, ¬ works t (block t i))
    (hc : ∀ H ⊆ V t, 2 ≤ H.card → ¬ works t H → ∃ i < size t, H ⊆ block t i)
    (hv : valid t ban l = true) (hk : 2 ≤ K)
    (hn : l.length = K) (hd : (l.map Prod.fst).Nodup)
    (hs : hit t l = true) (hp : onlyHit t l = true) :
    ∃ H ∈ (pool t ban).powersetCard K, minimal t H := by
  have he (e) (h : e ∈ l) : e ∈ items t :=
    List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hv e h)).1
  have hn' : (bundle l).card = K := by
    rw [bundle, List.toFinset_card_of_nodup, List.length_map, hn]
    exact List.Nodup.map_on (fun e h f g hf => OO02.inject (he _ h) (he _ g) hf) hd.of_map
  refine ⟨_,mem_powersetCard.mpr ⟨bundle_pool hv, hn'⟩,?_,?_⟩
  · by_contra h
    obtain ⟨i,hi,hsub⟩ := hc _ ((bundle_pool hv).trans inpool) (hn'.symm ▸ hk) h
    obtain ⟨e,hel,hmiss⟩ := List.any_eq_true.mp (List.all_eq_true.mp hs i (List.mem_range.mpr hi))
    have hb' := (has_bit (i := i) (he _ hel)).mp
      (hsub (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,hel,rfl⟩)))
    simp [hb'] at hmiss
  · intro C hC
    have hor : (Finset.erase (bundle l) C).Nonempty := by
      rw [← card_pos, card_erase_of_mem hC,hn']
      omega
    obtain ⟨e,hel,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hC)
    obtain ⟨i,hi,hi'⟩ := List.any_eq_true.mp (List.all_eq_true.mp hp e hel)
    apply subset_bad hb hor (List.mem_range.mp hi)
    intro F hF
    obtain ⟨hne,hF⟩ := mem_erase.mp hF
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hF)
    apply (has_bit (he _ hw)).mpr
    exact (Bool.or_eq_true_iff.mp (List.all_eq_true.mp hi' w hw)).resolve_left
      (fun eq => hne (congrArg pairSet (beq_iff_eq.mp eq)))

def unpack (n z : ℕ) : List ℕ :=
  (List.range n).map (fun i => (z >>> (56*i)) % 2^56)

def opts0 : List ℕ := [14, 13, 17, 15, 16, 30, 34, 40, 45, 46, 35, 37, 31, 32, 33, 36, 43, 44, 47, 48, 41, 42, 29, 19, 20, 21, 22, 23, 18, 38, 39, 11, 12, 24, 25, 26, 27, 28, 10, 3, 0, 1, 2, 4, 5, 6, 7, 8, 9]
def code0 : ℕ := 0x60000003e0000000001f03e000002400000400000064c000040000006000200400000060c01f04000001993fc00070000060001f0060000060c00000600000040000006000004000000060000060002000600000617fc00640000060c0000640000000c0048640000060c000f86000019b3fc003f000019f002003f0000010008000000001fdffe0fce800000000000001400060000004600800640000006008000000000060080060800005200801848000040000007088800400000020001f040000000080000400000060001f00600800608000040000006600000400000060001f03e400006000000064000000c0048000000060c01f0060000004c0000060000000c00004000100200000fc00010000002000000000608800fc0000007800000000000010000000000000020000000000006000022400000060c00004000000640000fc0000006000000060010060001f04000001e13fc0f860000000000000010201800000f860000060001f0240000060c0000240000000c00003c000002000000240000060e41f024000006014000240000000c000024000007000000240000000000000009000002200000000006000000240010060001f0004000060c000f804000000000004600000000008400000000400000000010100000000000000013fc000000000e0000000000000600400fa4000006200200240000000d21f0000000004001f00000000640000f8000100600000f800010060000003f0000000c0000000800064c0000000800060c020000080018400210810000180000000006000000020f8000000600100f80000000000000002400060000000004001e7ffe0ffe80000000010f8004401ffffff07e8000060001010004001fec060ffe80000000000fb800800000020000008006400000000080000000000002200600000046000000000000002020000000000041000000008f8000001800200f8000000000000000006006ac060ffe8000064000004000000613fc004000001ffc020ffe80000000000fc000000400000000000018400000000000000001f04000000613fc000000000600000fb800000600000038000006400000240000064001f0000000180001f000000007b3fc003f00001e0000000100000040000f80000006000000400080000c00000000800640000f8000001800000f8000001e00000f80000006000000000020000000003e00001ffffe0fff80001ff3fc0ffe8000060000000600800600000f860000064c0000000000020001f00000000000000f800010000c000f800000060001f00000800000000f8000800600000f80008019f3fe003f800001f3fe003f0000060002000000000600000fa40000180c000000000007f3fe003f0000060c00000000801fec020ffe80001ff3fe0ffe8000000000003800000600000fc0000000400000000000060000000040000000000000001019e002003f00001fdffe0fc68000000c01f040000018400200010000060000000008001800000000000000000000000080062c020ffe800019d3fe000700001873fc003f000001f3fc003f0000002002003f00001e7ffc0ffe800007fffc0ffe80001ffffc0ffe80001ffffe0fbe800001fffe0ffe000006000000240000000000002400001993fe00390000186000000100001e4002000080001f9ffe0ff88000000c01f00000001e60000fc000001fdffe0ffe8000060c01f000000019d3fe003e000019b3fe003f00001fbffe0ffe800019f3fc003f00000000000006000000000000400000064000000000001e000000000000060c000f8000000600000000001019f3fe003e000006000000000080000001f000000006000000400000060001f00000000600000006000002000000000000060c0000000000000c00000000000000000f8000001ffffe0ffe800019f3fe003f00000600000f800000060000000000000000000000000
def bank0 := unpack 203 code0

def opts1 : List ℕ := [46, 47, 48, 45, 49, 50, 51, 14, 13, 17, 20, 21, 18, 19, 22, 23, 42, 15, 16, 39, 34, 38, 52, 30, 33, 35, 36, 40, 53, 31, 32, 37, 44, 29, 43, 41, 11, 28, 12, 25, 24, 26, 27, 3, 0, 10, 6, 7, 1, 2, 4, 5, 8, 9]
def code1 : ℕ := 0xfe0000003e0000000001f03e00001c400000400000fe4c0000400000fe000200400000fe0c01f04000030193fc00070000fe0001f0060000fe0c00000600000040000006000082000000060000fe000200060000fe17fc00640000fe0c0000640000000c0048640000fe0c000f86000301b3fc003f000301f002003f000001000800000000ff800000000000c0000000000003ffdffe0fce800000000000001400fe000000460080fe40000006008000000000060080fe08000052008300480000400000ff0888004000001c0001f040000000080000400000fe0001f0060080fe080000400000fe600000400000fe0001f03e4000fe000000064000000c0048000000fe0c01f0060000004c0000060000000c00004000101c00000fc0001000000200000000fe08800fc00000a000000000000050000000000000280000000000000100000000000000200000000000fe000022400000fe0c0000400000fe40000fc00000fe000000060010fe0001f0400003fe13fc0f860000000000000010230000000f860000fe0001f0240000fe0c0000240000000c00003c00001c000000240000fe0e41f0240000fe014000240000000c0000240000ff0000002400000000000000090000022000000000fe000000240010fe0001f0004000fe0c000f804000000000004600000000008400000000400000000012000000000000000013fc00000001fe000000000000fe00400fa40000fe200200240000000d21f0000000004001f0000000fe40000f800010fe00000f800010fe0000003f0000000c0000000800fe4c0000000800fe0c020000080300400210810003000000000006000600000f8000000000020f800000fe00100f80000000000000002400fe000000000403fe7ffe0ffe80000000010f800440fe000101000403ffec060ffe80000000000fb8008000000200000080fe40000000008000000000000220fe00000046000000000000002020000000000041000000008f8000030000200f80000000000000000060feac060ffe8000fe400000400000fe13fc00400003fffc020ffe80000000000fc0000300400000000000000001f0400000fe13fc00000000fe00000fb80000fe000000380000fe400000240000fe4001f0000003000001f0000000ffb3fc003f0003fe0000000100000040000f800000fe000000400080000c0000000080fe40000f8000030000000f800003fe00000f800000fe000000000020000000003e0003fffffe0fff8003fff3fc0ffe8000fe000000060080fe00000f860000fe4c00000000001c0001f00000000000000f800010000c000f800000fe0001f00000800000000f800080fe00000f80008301f3fe003f800001f3fe003f0000fe000200000000fe00000fa40003000c0000000000fff3fe003f0000fe0c0000000083ffec020ffe8003fff3fe0ffe800000000000380000fe00000fc0000000400000000000fe0000000040000000000000001301e002003f0003ffdffe0fc68000000c01f040000300400200010000fe0000000008030000000000000000000000000080fe2c020ffe800301d3fe000700030073fc003f000001f3fc003f0000002002003f0003fe7ffc0ffe8000fffffc0ffe8003fffffc0ffe8003fffffe0fbe800001fffe0ffe0000fe000000240000000000002400030193fe0039000300600000010003fe400200008003ff9ffe0ff88000000c01f0000003fe60000fc00003ffdffe0ffe8000fe0c01f000000301d3fe003e000301b3fe003f0003ffbffe0ffe800301f3fc003f00000000000006000000000000400000fe400000000003fe000000000000fe0c000f800000fe00000000001301f3fe003e0000fe000000000080000001f0000000fe000000400000fe0001f0000000fe0000000600001c000000000000fe0c0000000000000c00000000000000000f800003fffffe0ffe800301f3fe003f0000fe00000f800000fe0000000000000000000000000
def bank1 := unpack 206 code1

def opts2 : List ℕ := [45, 46, 14, 13, 17, 19, 20, 21, 22, 23, 15, 16, 30, 33, 34, 40, 32, 35, 36, 37, 31, 47, 48, 42, 43, 44, 41, 18, 29, 38, 39, 11, 12, 28, 24, 25, 26, 27, 3, 0, 10, 2, 6, 1, 4, 5, 7, 8, 9]
def code2 : ℕ := 0x60000003e0000000001f03e000002400000400000064c000040000006000200400000060c01f04000001993fc00070000060001f0060000060c00000600000040000006000004000000060000060002000600000617fc00640000060c0000640000000c0048640000060c000f86000019b3fc003f000019f002003f0000010008000000001fdffe0fce800000000000001400060000004600800640000006008000000000060080060800005200801848000040000007088800400000020001f040000000080000400000060001f00600800608000040000006600000400000060001f03e400006000000064000000c0048000000060c01f0060000004c0000060000000c00004000100200000fc00010000002000000000608800fc0000007800000000000010000000000000020000000000006000022400000060c00004000000640000fc0000006000000060010060001f04000001e13fc0f860000000000000010201800000f860000060001f0240000060c0000240000000c00003c000002000000240000060e41f024000006014000240000000c000024000007000000240000000000000009000002200000000006000000240010060001f0004000060c000f804000000000004600000000008400000000400000000010100000000000000013fc000000000e0000000000000600400fa4000006200200240000000d21f0000000004001f00000000640000f8000100600000f800010060000003f0000000c0000000800064c0000000800060c020000080018400210810000180000000006000000020f8000000600100f80000000000000002400060000000004001e7ffe0ffe80000000010f800440060001010004001fec060ffe80000000000fb800800000020000008006400000000080000000000002200600000046000000000000002020000000000041000000008f8000001800200f8000000000000000006006ac060ffe8000064000004000000613fc004000001ffc020ffe80000000000fc000000400000000000018400000000000000001f04000000613fc000000000600000fb800000600000038000006400000240000064001f0000000180001f000000007b3fc003f00001e0000000100000040000f80000006000000400080000c00000000800640000f8000001800000f8000001e00000f80000006000000000020000000003e00001ffffe0fff80001ff3fc0ffe8000060000000600800600000f860000064c0000000000020001f00000000000000f800010000c000f800000060001f00000800000000f8000800600000f80008019f3fe003f800001f3fe003f0000060002000000000600000fa40000180c000000000007f3fe003f0000060c00000000801fec020ffe80001ff3fe0ffe8000000000003800000600000fc0000000400000000000060000000040000000000000001019e002003f00001fdffe0fc68000000c01f040000018400200010000060000000008001800000000000000000000000080062c020ffe800019d3fe000700001873fc003f000001f3fc003f0000002002003f00001e7ffc0ffe800007fffc0ffe80001ffffc0ffe80001ffffe0fbe800001fffe0ffe000006000000240000000000002400001993fe00390000186000000100001e4002000080001f9ffe0ff88000000c01f00000001e60000fc000001fdffe0ffe8000060c01f000000019d3fe003e000019b3fe003f00001fbffe0ffe800019f3fc003f00000000000006000000000000400000064000000000001e000000000000060c000f8000000600000000001019f3fe003e000006000000000080000001f000000006000000400000060001f00000000600000006000002000000000000060c0000000000000c00000000000000000f8000001ffffe0ffe800019f3fe003f00000600000f800000060000000000000000000000000
def bank2 := unpack 202 code2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
lemma tested0 : scan opts0 11 (2^49-1) bank0 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
lemma tested1 : scan opts1 9 (2^54-1) bank1 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
lemma tested2 : scan opts2 9 (2^49-1) bank2 = true := by decide +kernel


def bestSize (t ban : Bool) (K : ℕ) :=
  (∃ H ∈ (pool t ban).powersetCard K, minimal t H) ∧
  ∀ H ∈ (pool t ban).powerset, minimal t H → H.card ≤ K

def tests (t ban : Bool) (l : List Item) (K : ℕ) (bank : List ℕ) : Prop :=
  allMasks t ban bank = true ∧ valid t ban l = true ∧ l.length = K ∧
  (l.map Prod.fst).Nodup ∧ hit t l = true ∧ onlyHit t l = true

instance (t ban : Bool) (l : List Item) (K : ℕ) (bank : List ℕ) :
    Decidable (tests t ban l K bank) := by unfold tests; infer_instance

lemma from_tests (t ban : Bool) (K : ℕ) (l : List Item) (P bank : List ℕ)
    (hb : ∀ i < size t, ¬ works t (block t i))
    (hc : ∀ H ⊆ V t, 2 ≤ H.card → ¬ works t H → ∃ i < size t, H ⊆ block t i)
    (hk : 2 ≤ K) (h : tests t ban l K bank)
    (hs : scan P (K+1) (2^size t-1) bank = true) : bestSize t ban K := by
  obtain ⟨ta,tb,tc,td,te,tf⟩ := h
  exact ⟨lower hb hc tb hk tc td te tf, fun _ h' =>
    upper hb hc hk ta hs (mem_powerset.mp h')⟩

def eg0 : List Item :=
  [((38, 44), 556352363530240), ((35, 44), 560750409836544), ((44, 50), 562675629156352), ((26, 46), 117374493648896), ((44, 65), 35183851986944), ((44, 68), 562949433059328), ((88, 92), 562949937162240), ((41, 44), 562124799600640), ((103, 106), 536561154254848), ((29, 44), 140736431384576)]
def eg1 : List Item :=
  [((23, 53), 13542959060606976), ((38, 44), 18007800919590912), ((44, 50), 18014124185217024), ((46, 52), 18013025747331072), ((35, 44), 18012198965897216), ((103, 106), 17988009710315520), ((44, 65), 35183851986944), ((42, 44), 18013572818790400)]
def eg2 : List Item :=
  [((23, 53), 454372643561472), ((38, 44), 556352363530240), ((44, 50), 562675629156352), ((46, 52), 561577191270400), ((35, 44), 560750409836544), ((103, 106), 536561154254848), ((53, 65), 139912318021632), ((42, 44), 562124262729728)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 250000000 in
lemma table0 : tests true false eg0 10 bank0 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 250000000 in
lemma table1 : tests false false eg1 8 bank1 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 250000000 in
lemma table2 : tests true true eg2 8 bank2 := by decide +kernel

lemma h0 : bestSize true false 10 :=
  from_tests true false 10 eg0 opts0 bank0
    (OO02.bad_all true) (OO02.cover true) (by decide) table0 tested0

lemma h1 : bestSize false false 8 :=
  from_tests false false 8 eg1 opts1 bank1
    (OO02.bad_all false) (OO02.cover false) (by decide) table1 tested1

lemma h2 : bestSize true true 8 :=
  from_tests true true 8 eg2 opts2 bank2
    (OO02.bad_all true) (OO02.cover true) (by decide) table2 tested2

end
end PrivateBlocks

-- The conversion of the frozen predicates follows the verified OO02 proof
-- by the Goldbach Proofs contributors and its OF02 definitions.
open PrivateBlocks in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in

theorem Conjectures.TriangleLogSaving.Oo04 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 179
let tape : ℕ := 42882158278272245206145695092341156403660429561207476491625895752242165522945756696018230409974341125148045698009406393638226550736476580190131101500489828218457832321579624457184952244868966655812508442115022701423624696381022461508875864503891145046032156381465689105410984226832080074919877793762991364257955702837658089170667801542059078281368693350665756886136579475840568827858144963327892125530717457558699940358740963447319394162075870783531453173865867183058700480859617439203004484857304332384862856250173289290627894038271886198327515455965241369254640722433054778927249056793501678912529434897257126275120864714051280951173036307848896674391779072934640708833169722330313319783947566478200491960917987250143273300654091698266244800719436673353138056652417105181552762297150439276340588424124286322901868186797484123344508734244978809564506827561124182523689420203080442606461136135107241663772084887155142734698002155797163078899121241858540026488684478912674202109437973377873294999744232591213092998250635771134220536837083600850045340477054247132368028778240408593897507420548197462671097780432044390574636753972951273225497555862327821026229494214731074544412639619560755642884242306002035357827924661979284484675132526172077216780666093751924467746296342827118328715277085252550197267823286395833922662377131329320571461693153192336535515851615841981732921143666930476694169715444850643900032466903984185815873591932958589301680186820290563359288024837916853651472778483637823242158533629836230210786349216955789216891293231117439323911036575658746780426133636012828205375009789801117639853023427363456924021866194928130412428171421061475169102634133029256573148141675455406764196609402023581836226897683156633228287629675523974546980349776143721656594446360872291358126263335122562842222152479775553766322772435924952158204850109584797636195312471328028735849700950269049670447916687996279774939870789804354606021187869314885176479972235626838159271351914570826630017613537175060087572132283695896198026311692959578502796330144925279285225842560773030336277532383031493186952536075628445556846324345633129379558211218738018707051823868408873265066947897334102353946809567900117151740909321264407589612729029029751735262630523017869276070569281564394645714062969121649444685036539696832228735531566432045789670016328387388435171611735945423397478786288352503990235806712829889906078626681393135808675209826327596575861923355098531766892012293262474153217
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let good := fun w : ℕ → ℝ => (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let A : Finset ℕ := {76,77,79,80,81,83,85,87,88,89,90,92,93,94,95,98,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,124,125,126,127,128,130,131,132,133,134,135,137,138,139,141,142,143,144,145,147,148,149,150,151,152,153,154,155,156,157,158,160,161,163,164,165,166,167,168,169,170}
let B : Finset ℕ := {74,75,76,77,78,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,103,104,105,106,108,109,110,111,112,113,114,115,117,119,123,124,125,126,128,129,131,132,133,134,135,136,138,139,140,141,142,144,145,146,147,148,149,150,151,152,153,155,156,157,158,159,160,161,162,164,165,166,167,169}
let enc := fun U : Finset ℕ => Even (U ∩ A).card ∧ Even (U ∩ B).card
let old := I.image r
let cuts := (D.powersetCard 2).filter fun C => enc C ∧ C ∉ old
let inj := fun (p : (ℕ → ℝ) → Prop) (H : Finset (Finset ℕ)) =>
  ∀ w v, p w → p v → (∀ C ∈ H, (lin C w)^2 = (lin C v)^2) → eqD w v
let works := fun p (H : Finset (Finset ℕ)) =>
  ∀ E ∈ old ∪ H, inj p ((old ∪ H).erase E)
let active := fun p => cuts.filter fun C => inj p (insert C old)
let essential := fun p (H : Finset (Finset ℕ)) =>
  works p H ∧ ∀ C ∈ H, ¬ works p (H.erase C)
let top := fun p (V : Finset (Finset ℕ)) (n : ℕ) =>
  (∃ H ∈ V.powersetCard n, essential p H) ∧
  (∀ H ∈ V.powerset, essential p H → H.card ≤ n)
top pos (active pos) 10 ∧ top good (active good) 8 ∧ top pos ((active pos).erase {88,92}) 8) := by
  intro D' I' tape' r' lin' pos' good' eqD' A' B' enc' old' cuts' inj' works' active' essential' top'
  have hflt : ∀ (s : Finset ℕ) (p : ℕ → Prop) (d1 d2 : DecidablePred p),
      @Finset.filter ℕ p d1 s = @Finset.filter ℕ p d2 s := fun s p d1 d2 => by
    ext x; rw [@Finset.mem_filter _ p d1, @Finset.mem_filter _ p d2]
  have hA : A' = OF02Frame.ASet := by
    ext x; simp only [A', OF02Frame.ASet, Finset.mem_insert, Finset.mem_singleton]
  have hB : B' = OF02Frame.BSet := by
    ext x; simp only [B', OF02Frame.BSet, Finset.mem_insert, Finset.mem_singleton]
  have hrow : ∀ i ∈ OA07Frame.I, r' i = OA07Frame.R i := fun i hi => by
    have h1 : r' i = OA07Frame.oldRow i := by
      dsimp only [r', OA07Frame.oldRow, D', OA07Frame.D, tape', OA07Frame.tape]
      exact hflt _ _ _ _
    exact h1.trans (OA07Frame.oldRow_eq_R (Finset.mem_range.mp hi))
  have hold : old' = OF02Frame.oldS := by
    ext U
    simp only [old', OF02Frame.oldS, I', OA07Frame.I, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, (hrow i hi).symm⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, hrow i hi⟩
  have henc : ∀ U, enc' U ↔ OF02Frame.encS U := by
    intro U
    dsimp only [enc', OF02Frame.encS]
    exact and_congr
      (iff_of_eq (congrArg Even (congrArg Finset.card (by ext x; simp only [@Finset.mem_inter, hA]))))
      (iff_of_eq (congrArg Even (congrArg Finset.card (by ext x; simp only [@Finset.mem_inter, hB]))))
  have hcuts : cuts' = OF02Frame.cutsS := by
    ext C
    dsimp only [cuts', OF02Frame.cutsS]
    rw [@Finset.mem_filter, @Finset.mem_filter]
    refine and_congr Iff.rfl (and_congr (henc C) (by rw [hold]))
  have hlin : ∀ U w, lin' U w = OF02Frame.linS U w := by
    intro U w
    dsimp only [lin', OF02Frame.linS, D', OA07Frame.D]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ U <;> simp [hx]
  have hpos_eq : ∀ w, pos' w ↔ OF02Frame.posS w := fun _ => Iff.rfl
  have hgood_eq : ∀ w, good' w ↔ OF02Frame.goodS w := by
    intro w
    dsimp only [good', OF02Frame.goodS, D', OA07Frame.D, OF02Frame.live]
    rw [hflt (Finset.range 171) (fun x => 0 < w x) _ (Classical.decPred _)]
  have hinj : ∀ (q : (ℕ → ℝ) → Prop) (p : (ℕ → ℝ) → Prop), (∀ w, p w ↔ q w) →
      ∀ H, inj' p H ↔ OF02Frame.injS (q) H := by
    intro q p hp H
    constructor
    · intro h w v hw hv hsq
      exact h w v ((hp w).mpr hw) ((hp v).mpr hv) fun C hC => by
        rw [hlin, hlin]; exact hsq C hC
    · intro h w v hw hv hsq
      exact h w v ((hp w).mp hw) ((hp v).mp hv) fun C hC => by
        rw [← hlin, ← hlin]; exact hsq C hC
  have hworks : ∀ (t : Bool) (p : (ℕ → ℝ) → Prop), (∀ w, p w ↔ OF04.domain t w) →
      ∀ H, works' p H ↔ OF04.works t H := by
    intro t p hp H
    dsimp only [works', OF04.works]
    constructor
    · intro h E hE
      have hi := (hinj (OF04.domain t) p hp _).mp (h E (by
        rw [@Finset.mem_union]; rw [@Finset.mem_union] at hE; rwa [hold]))
      convert hi using 1
      ext U
      rw [@Finset.mem_erase, @Finset.mem_erase, @Finset.mem_union, @Finset.mem_union, hold]
    · intro h E hE
      have hE' : E ∈ OF02Frame.oldS ∪ H := by
        rw [@Finset.mem_union]; rw [@Finset.mem_union] at hE; rwa [← hold]
      have hi := (hinj (OF04.domain t) p hp _).mpr (h E hE')
      convert hi using 1
      ext U
      rw [@Finset.mem_erase, @Finset.mem_erase, @Finset.mem_union, @Finset.mem_union, hold]

  have active_eq : ∀ (t : Bool) (p : (ℕ → ℝ) → Prop), (∀ w, p w ↔ OF04.domain t w) →
      active' p = OO02.V t := by
    intro t p hp
    ext C
    dsimp only [active', OO02.V]
    rw [hcuts]
    simp only [@Finset.mem_filter, hinj (OF04.domain t) p hp]
    refine and_congr Iff.rfl ?_
    apply iff_of_eq
    apply congrArg (OF02Frame.injS (OF04.domain t))
    ext U
    simp only [@Finset.mem_insert, hold]
  have bridge : ∀ (t b : Bool) (p : (ℕ → ℝ) → Prop) (W : OO02.Family) (K : ℕ),
      (∀ w, p w ↔ OF04.domain t w) → W = PrivateBlocks.pool t b →
      PrivateBlocks.bestSize t b K → top' p W K := by
    intro t b p W K hp he ht
    have equiv (H : OO02.Family) : essential' p H ↔ PrivateBlocks.minimal t H := by
      dsimp only [essential', PrivateBlocks.minimal]
      refine and_congr (hworks t p hp H) ?_
      refine forall_congr' fun C => forall_congr' fun _ => not_congr ?_
      refine (hworks t p hp _).trans ?_
      apply iff_of_eq
      apply congrArg (OF04.works t)
      ext U
      rw [@Finset.mem_erase, @Finset.mem_erase]
    rw [he]
    obtain ⟨⟨H,hH,hmin⟩,hu⟩ := ht
    exact ⟨⟨H,hH,(equiv H).mpr hmin⟩,fun F hF hf => hu F hF ((equiv F).mp hf)⟩
  refine ⟨bridge true false pos' _ _ hpos_eq (active_eq true pos' hpos_eq) h0,
    bridge false false good' _ _ hgood_eq (active_eq false good' hgood_eq) h1,
    bridge true true pos' _ _ hpos_eq ?_ h2⟩
  rw [active_eq true pos' hpos_eq]
  unfold PrivateBlocks.pool
  rw [ite_eq_left rfl]
  ext U
  rw [@Finset.mem_erase, @Finset.mem_erase]
  have hh : (@insert _ _ (@Finset.instInsert _ fun a b : ℕ => Classical.propDecidable (a = b))
      88 ({92} : Finset ℕ)) = ({88,92} : Finset ℕ) := by
    ext x
    rw [@Finset.mem_insert, @Finset.mem_insert]
  rw [hh]
