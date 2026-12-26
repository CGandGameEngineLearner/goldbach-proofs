import Mathlib
import Conjectures.TriangleLogSaving.Ol05.Extra
import Conjectures.TriangleLogSaving.Ol05.Laws
import Conjectures.TriangleLogSaving.Ol05.Layout

/- SoundFive -/

namespace F.E5
open Finset

def roofTape : ℕ := 0xd000001190013414400653fc5155e995488c41df00019000002804026828800ca7f8a2a9d22a911882bec0200001460000286a91081c3aaab4108748fe339880208826000000005154b580321354c2240c9f1c78c08240000000034012f430000010140f44f44c00710215c600000010020001e064000080281ea9e88800e2043b6904015000000002a6a6ac0f3f9aa6b3abcffae7c6041a00000068800005d05011012155580000611fca73100000d840311c31333c14401657fc315509954884419f40220b000000001d345561f0fcc1359d1effd7363020d000128481e464ff7e51144411ffd415154158008278a04000060400007550805032155502000611fcc7310140000000060000f431010454380f54f4440051021ee000130000008200a6a28800ca7faa2abc32a911883be900407000000002a6a6ac2f3f9804b3a8eff8c746041a04000068c000055550157f7f5411556047198e631000005800001510053424410653fc2155e995408c41cf48220b80000000153534607f9c8535fb5e7e153e2020902000024600002aaa80a8fbf8aabaaeb038fe7298800006f5000000005c0455518cf555d5511fff9cbef00000007fffffffbffffb4555557fff55545555403bffffffff00000fff7eaaa3dff5152aabfffd455573803be00001fffffffeffffed155595fffd5551655500f7ffffffffffffc000054545557fff55455557ffffcfff007ffff800007ffbf5652effa8a9556fffea2aab9c01ef
def locTape : ℕ := 0x80210800010840000000000000000000000000000000000010842108421084210842108421084210842108421084210842108421084210842108421088421084210842108421084210842108421084210842108421084210842108421084210842108420000000000000000000000000000000000000000000000006318c6318c210842108421084210866c6506c00421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084221084210842108421084108421084210842108422108421084108421084210842210841088411044210842108421084210841084210842108421084221084210841084210842108422108410884110421084210842108421084210842108421084210c94aac94a7bd4a78541108421084210842108421084210842108421084210842108421084210842108421084210842108400000000000000000000000000000000000000021084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421108421084210842108421084210842108421084108421084210842108421084210842108421084210842108421084210842108421084210842108442108421084210842108421084210842108421616bb8d638416b8da26318cd6b42631824210901908b108421084210842108421084210842108421084210842108421084210842108421084210842108400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000842108421084210842100000000000842108000004200000100000000000842108000004200000100000000000000000000000000000000000000000842108421084210842100000000000842108000004200000100000000000842108000004200008421080200108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108424210842108421084210842108421084210842102421084210842108421084210842108421084211ce084210842108421084210842108421084210842108421084210842108421084210842108421084210850843063108421084210842108420842129421084a529421084a50842110842108420842129421084a529421084a51084218c6318c6318c6318c6318c630000018c6300000084420886318c6318c6318c6318c6318c6318c6318c6318c42108421086318c6318c6318c6318c6318c6318c6310c421886310c424a5292108421084210842108421084210842108411047398e639ce6388421084210842108421084210842108421084210842108421084210842108421084210842108421252e4800000000000000000000000000000000000000000000000000000000000000000000000000000000421084210842108421084210842108421084210842108421084210842108421084210842108421080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000421084210842108421084210842108421084210842108421084210842108421084210842108421080000000000000000000000000000000000000000000000000000000000000000000000000000000842129421084a5210a50000000000000000042000420294000000000000000420042000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021084210842108421084421080000000000000000000021084000002008020080210840000020080201084200000000000000000000000000000000000000000000000000000000000000000000000000000000084210842108421084210842108421084210842100000000000000000000000000000000000000000842108421084210842100000000000000000000084210842100000000000000008421080200800000000000000000000000000000000000000000000000000000000000000000000000000000000421094a0000000000000000000000000000000000000000108422108421084210842108400000000002108420000010800000400000000002108452880000042000021084210842108421084210842108421084210847398e4414a000000000000000008400080000000000000000000000000000000000042108421084210842108421084210800008421084202940000000000000000000000000000000000000000000084210842104210842108842084211000210002084210842108421084210842108421084210842108420008021000000000008421080000042000010842000001004010084208420088210842108400004210842108421084210842108421000000000038000000000042108421084210842108421084210842108421000000000000000000000000000000000000000108421084210842108400000000108421084210842108420402108421084210842108421084210842108421084218c6318c6318c6318c631800318003180031800318c6318c6318c6318c600002108000000000108421084000000000108400000000002108421084842042108421084010842108421084210842318c6318c6318c6318c62108421084200002108421086318c00000630006300802108421084210842108210842108c6000000000000000000000000421084210042108421086318c0210821084210844108421084221042110843100400000008421084200000001000100000002210000100010842108420000210902108841084200884100020084401000000040
def roof (k : ℕ) : ℕ := (roofTape >>> (175*k)) % (2^175)
def loc (j : ℕ) : ℕ := (locTape >>> (5*j)) % 32

def clean (x u : ℕ) : Bool :=
  (List.range 175).all fun i => decide (i ∈ L) ||
    ((code i != x && code i != (x ^^^ full)) && (u.testBit i || !Shield.cut (code i) x))

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem roof_ok : ∀ k ∈ range 25, Shield.tri (roof k) = false := by decide +kernel

def foldX : ℕ → ℕ → ℕ
  | 0, m => m
  | n+1, m =>
    let p := foldX n m
    p ^^^ (p >>> (2^n))

def cert (j : ℕ) : Bool :=
  let x := extra j
  decide (loc j < 25) && x != 0 && clean x (roof (loc j)) &&
    lawMasks.all fun y => ((foldX 8 (x &&& y)).testBit 0).toNat == 0

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem batch0 : ∀ i ∈ range 608, cert (608*0 + i) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem batch1 : ∀ i ∈ range 608, cert (608*1 + i) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem batch2 : ∀ i ∈ range 608, cert (608*2 + i) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem batch3 : ∀ i ∈ range 608, cert (608*3 + i) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem batch4 : ∀ i ∈ range 608, cert (608*4 + i) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem batch5 : ∀ i ∈ range 608, cert (608*5 + i) = true := by decide +kernel

theorem cert_all (j : ℕ) (hj : j < 3648) : cert j = true := by
  have hk : j / 608 < 6 := by omega
  have hi : j % 608 ∈ range 608 := mem_range.mpr (by omega)
  have ht : ∀ k < 6, cert (608*k + j % 608) = true := by
    intro k hk'
    interval_cases k
    · exact batch0 _ hi
    · exact batch1 _ hi
    · exact batch2 _ hi
    · exact batch3 _ hi
    · exact batch4 _ hi
    · exact batch5 _ hi
  simpa only [Nat.div_add_mod] using ht _ hk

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
    ((foldX 8 (extra j &&& y)).testBit 0).toNat = lawWt (extra j &&& y) % 2 := by
  rw [foldX_sum, ← lawWt_eq, paint, Finset.card_filter]
  simp only [Nat.zero_add]
  apply congrArg (fun t : ℕ => t % 2)
  have hsub : D ⊆ range (2^8) := range_mono (by decide : 171 ≤ 2^8)
  rw [← sum_subset hsub (f := fun i => ((extra j &&& y).testBit i).toNat) (by
    intro i _ hi
    have e : ¬ i < 171 := fun h => hi (mem_range.mpr h)
    simp only [extra, Nat.testBit_and, Nat.testBit_mod_two_pow, decide_eq_false e,
      Bool.false_and, Bool.toNat_false])]
  refine sum_congr rfl fun i _ => ?_
  cases (extra j &&& y).testBit i <;> decide

theorem nonzero (j : ℕ) (h : extra j ≠ 0) : (paint (extra j)).Nonempty := by
  obtain ⟨x,hx⟩ := Nat.exists_testBit_of_ne_zero h
  have hd : x ∈ D := by
    simp only [extra,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq] at hx
    exact mem_range.mpr hx.1
  exact ⟨x,mem_filter.mpr ⟨hd,hx⟩⟩

theorem row_eq {i j : ℕ} (he : r i = paint (extra j)) : code i = extra j := by
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x < 171
  · have hd : x ∈ D := mem_range.mpr hx
    have hh : x ∈ r i ↔ x ∈ paint (extra j) := by rw [he]
    simpa [paint,r,hd] using hh
  · unfold code extra
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    simp [hx]

theorem row_flip {i j : ℕ} (he : r i = D \ paint (extra j)) :
    code i = extra j ^^^ full := by
  apply Nat.eq_of_testBit_eq
  intro x
  rw [Nat.testBit_xor, full, Nat.testBit_two_pow_sub_one]
  by_cases hx : x < 171
  · have hd : x ∈ D := mem_range.mpr hx
    have hh : x ∈ r i ↔ x ∈ D \ paint (extra j) := by rw [he]
    simp [paint,r,hd] at hh
    cases ei : (code i).testBit x <;> cases ej : (extra j).testBit x <;>
      simp [ei,ej,hx] at hh ⊢
  · unfold code extra
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    simp [hx]

theorem sound (j : ℕ) (h : cert j = true) :
    (paint (extra j)).Nonempty ∧ paint (extra j) ∉ B ∧ D \ paint (extra j) ∉ B ∧
    ok (paint (extra j)) ∧ ¬ risk (paint (extra j)) := by
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨hl,hn⟩,hc⟩,hp⟩ := h
  have hc' (i : ℕ) (hi : i ∈ I \ L) :
      (code i ≠ extra j ∧ code i ≠ extra j ^^^ full) ∧
        ((roof (loc j)).testBit i = true ∨ Shield.cut (code i) (extra j) = false) := by
    have h0 := List.all_eq_true.mp hc i (List.mem_range.mpr (mem_range.mp (mem_sdiff.mp hi).1))
    simpa [Bool.and_eq_true,Bool.or_eq_true,(mem_sdiff.mp hi).2] using h0
  have hb : paint (extra j) ∉ B := by
    intro he
    obtain ⟨i,hi,hei⟩ := mem_image.mp he
    exact (hc' i hi).1.1 (row_eq hei)
  have hco : D \ paint (extra j) ∉ B := by
    intro he
    obtain ⟨i,hi,hei⟩ := mem_image.mp he
    exact (hc' i hi).1.2 (row_flip hei)
  refine ⟨nonzero j hn,hb,hco,?_,roof_clear _ (roof (loc j)) (filter_subset _ _) hb hco
    (roof_ok _ (mem_range.mpr hl)) ?_⟩
  · apply (ok_iff_masks _).mpr
    intro y hy
    rw [Nat.even_iff, lawMeet, ← parity]
    exact beq_iff_eq.mp (List.all_eq_true.mp hp y hy)
  · intro i hi hm
    exact (hc' i hi).2.resolve_right (by simp [Shield.mix_cut hm])

end F.E5

namespace F
open Finset

theorem extra_sound (j : ℕ) (hj : j < 3648) :
    (paint (extra j)).Nonempty ∧ paint (extra j) ∉ B ∧ D \ paint (extra j) ∉ B ∧
    ok (paint (extra j)) ∧ ¬ risk (paint (extra j)) :=
  E5.sound j (E5.cert_all j hj)

end F

/- BigRoof -/

namespace F
open Finset

namespace BR

def bound (k : ℕ) : ℕ :=
  if k = 0 then 45671926161273737368566934500327373799415865343
  else 45671926161272824660133481057014308357114413055

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem no_tri : ∀ k ∈ range 2, Shield.tri (bound k) = false := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem covers : ∀ k ∈ range 2, ∀ i ∈ I \ L,
    (bound k).testBit i = true ∨
    ∃ d ∈ insert 21 (bigIdx k), code i &&& bigPart k d = code i := by decide +kernel

end BR

theorem bigSafe {V : Finset ℕ} (h : V ∈ bigUnion) (ha : V ∉ B) (hb : D \ V ∉ B) :
    ¬ risk V := by
  have e : ∃ k < 2, V ∈ bigFamily k := by
    rcases mem_union.mp h with h0 | h1
    · exact ⟨0,by decide,h0⟩
    · exact ⟨1,by decide,h1⟩
  obtain ⟨k,hk,hf⟩ := e
  obtain ⟨hd,_,hm⟩ := (bigFamily_iff k hk V).mp hf
  refine roof_clear V (BR.bound k) hd ha hb (BR.no_tri k (mem_range.mpr hk)) ?_
  intro i hi hu
  rcases BR.covers k (mem_range.mpr hk) i hi with ht | ⟨d,hd',hc⟩
  · exact ht
  · obtain ⟨⟨x,_,xv,xi⟩,⟨y,_,yv,yi⟩⟩ := hu.1
    exact False.elim (yv (hm d hd' x (Shield.inc hc xi) y (Shield.inc hc yi) xv))

end F

/- ExtraNet -/

namespace F
open Finset

namespace ET

def tests (k : ℕ) : List ℕ :=
  if k = 0 then [14,13,16,15,21,0,1,9,11,7] else [21,18,17,20,0,1,9,7]

def mixed (k v : ℕ) : Bool :=
  (tests k).any fun i =>
    let a := bigPart k i &&& full
    let b := a &&& v
    b != 0 && b != a

theorem tests_ok : ∀ k ∈ range 2, ∀ i ∈ tests k, i ∈ insert 21 (bigIdx k) := by
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
theorem checked : ∀ j ∈ range 3648,
    (0 < j → extra (j-1) < extra j) ∧ (extra j).testBit 0 = false ∧
      mixed 0 (extra j) = true ∧ mixed 1 (extra j) = true := by decide +kernel

theorem increases {i j : ℕ} (hj : j < 3648) (h : i < j) : extra i < extra j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h1 : extra j < extra (j+1) := (checked _ (mem_range.mpr hj)).1 (by omega)
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with h2 | h2
    · exact lt_trans (ih (by omega) h2) h1
    · exact h2.symm ▸ h1

theorem inject : Set.InjOn (fun j => paint (extra j)) (↑(range 3648) : Set ℕ) := by
  intro i hi j hj eq
  have ht : extra i = extra j := by
    apply Nat.eq_of_testBit_eq
    intro x
    by_cases hx : x < 171
    · have hd : x ∈ D := mem_range.mpr hx
      have he : x ∈ paint (extra i) ↔ x ∈ paint (extra j) :=
        Iff.of_eq (congrArg (fun S : Finset ℕ => x ∈ S) eq)
      simpa [paint,hd] using he
    · unfold extra
      rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
      simp [hx]
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((increases (mem_range.mp hj) h).ne ht)
  · exact h
  · exact False.elim ((increases (mem_range.mp hi) h).ne ht.symm)

theorem outside (k v : ℕ) (hk : k < 2) (h : mixed k v = true) :
    paint v ∉ bigFamily k := by
  intro hv
  obtain ⟨i,hi,hm⟩ := List.any_eq_true.mp h
  have hi' := tests_ok k (mem_range.mpr hk) i hi
  let a := bigPart k i &&& full
  change (a &&& v != 0 && a &&& v != a) = true at hm
  simp only [Bool.and_eq_true,bne_iff_ne] at hm
  have hs (t : ℕ) (ht : a.testBit t = true) : t ∈ paint (bigPart k i) := by
    simp only [a,full,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,
      decide_eq_true_eq] at ht
    exact mem_filter.mpr ⟨mem_range.mpr ht.2,ht.1⟩
  obtain ⟨x,hx⟩ := Nat.exists_testBit_of_ne_zero hm.1
  rw [Nat.testBit_and,Bool.and_eq_true] at hx
  have hu := hs x hx.1
  have hvx : x ∈ paint v := mem_filter.mpr ⟨(mem_filter.mp hu).1,hx.2⟩
  have hb := (bigFamily_iff k hk _).mp hv
  apply hm.2
  apply Nat.eq_of_testBit_eq
  intro y
  rw [Nat.testBit_and]
  cases he : a.testBit y with
  | false => rfl
  | true =>
    exact (mem_filter.mp (hb.2.2 i hi' x hu y (hs y he) hvx)).2

end ET

theorem extras_card : extras.card = 3648 := by
  unfold extras
  rw [card_image_of_injOn ET.inject,card_range]

theorem extras_disj : Disjoint extras bigUnion := by
  apply disjoint_left.mpr
  intro V hv h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  obtain ⟨_,_,h0,h1⟩ := ET.checked j hj
  exact (mem_union.mp h).elim (ET.outside 0 _ (by decide) h0)
    (ET.outside 1 _ (by decide) h1)

theorem extras_zero {V : Finset ℕ} (h : V ∈ extras) : 0 ∉ V := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  intro hx
  have ht := (mem_filter.mp hx).2
  exact Bool.false_ne_true ((ET.checked j hj).2.1.symm.trans ht)

end F
