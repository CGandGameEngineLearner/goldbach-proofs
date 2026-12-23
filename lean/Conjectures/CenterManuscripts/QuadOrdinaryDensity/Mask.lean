import Conjectures.CenterManuscripts.QuadOrdinaryDensity.Bound
import Conjectures.CenterManuscripts.QuadOrdinaryDensity.Engine

/- Apache-2.0. A checked representation of the signed divisor test. -/
namespace OrdinaryQ

def bits (p : ℕ) : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let r := Nat.mod d p
    (1 <<< r) ||| (1 <<< (p-r)) ||| bits p ds

def eligible (p : ℕ) (D : List ℕ) : Bool :=
  p == 3 || bits p D == (1 <<< p) - 1

def expand (p : ℕ) (D : List ℕ) := D ++ D.map (p * ·)

def initial (t : List ℕ) := t ++ t.map (3 * ·) ++ t.map (9 * ·)

def Table (B : ℕ) (D : List ℕ) : Prop :=
  (∀ x : ℕ, x ∈ D ↔ ∃ d : ℕ, d ∣ B ∧ (x = d ∨ x = 3*d ∨ x = 9*d)) ∧
  D.length = 3*B.divisors.card

theorem table_init {B : ℕ} {L : List ℕ} (ht : ∀ d, d ∈ L ↔ d ∣ B)
    (hl : L.length = B.divisors.card) : Table B (initial L) := by
  constructor
  · intro x
    simp only [initial,List.mem_append,List.mem_map,ht]
    constructor
    · rintro ((h|⟨d,h,rfl⟩)|⟨d,h,rfl⟩)
      · exact ⟨x,h,Or.inl rfl⟩
      · exact ⟨d,h,Or.inr (Or.inl rfl)⟩
      exact ⟨d,h,Or.inr (Or.inr rfl)⟩
    rintro ⟨d,h,rfl|rfl|rfl⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨d,h,rfl⟩)
    exact Or.inr ⟨d,h,rfl⟩
  · simp [initial,hl]; omega

theorem Table.grow {B p : ℕ} {D : List ℕ} (h : Table B D)
    (hp : p.Prime) (hf : ¬ p ∣ B) : Table (B*p) (expand p D) := by
  constructor
  · intro x
    simp only [expand,List.mem_append,List.mem_map]
    constructor
    · rintro (he|⟨a,ha,rfl⟩)
      · obtain ⟨d,hd,hh⟩ := (h.1 x).mp he
        exact ⟨d,dvd_mul_of_dvd_left hd _,hh⟩
      obtain ⟨d,hd,hh⟩ := (h.1 a).mp ha
      refine ⟨d*p,mul_dvd_mul_right hd _,?_⟩
      rcases hh with rfl|rfl|rfl
      · exact Or.inl (by ring)
      · exact Or.inr (Or.inl (by ring))
      exact Or.inr (Or.inr (by ring))
    rintro ⟨d,hd,hh⟩
    obtain ⟨a,b,ha,hb,rfl⟩ := dvd_mul.mp hd
    rcases (Nat.dvd_prime hp).mp hb with rfl|rfl
    · rw [mul_one] at hh
      exact Or.inl ((h.1 _).mpr ⟨a,ha,hh⟩)
    right
    rcases hh with rfl|rfl|rfl
    · exact ⟨a,(h.1 _).mpr ⟨a,ha,Or.inl rfl⟩,by ring⟩
    · exact ⟨3*a,(h.1 _).mpr ⟨a,ha,Or.inr (Or.inl rfl)⟩,by ring⟩
    exact ⟨9*a,(h.1 _).mpr ⟨a,ha,Or.inr (Or.inr rfl)⟩,by ring⟩
  · simp only [expand,List.length_append,List.length_map,div_count hp hf,h.2]
    ring

theorem mask_bits (p i : ℕ) (D : List ℕ) :
    (bits p D).testBit i = true ↔ i = 0 ∨
      ∃ d ∈ D, Nat.mod d p = i ∨ p-Nat.mod d p = i := by
  induction D with
  | nil => simp [bits,Nat.testBit_one_eq_true_iff_self_eq_zero]
  | cons d D ih =>
    simp only [bits,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    grind

theorem mask_full {p : ℕ} [NeZero p] {D : List ℕ} (hn : ∀ a ∈ D, ¬ p ∣ a) :
    bits p D = (1 <<< p)-1 ↔ ∀ x : ZMod p, x ≠ 0 →
      ∃ a ∈ D, x = a ∨ x = -(a:ZMod p) := by
  have hv (a : ℕ) (ha : a ∈ D) :
      (-(a:ZMod p)).val = p-Nat.mod a p := by
    have : NeZero (a:ZMod p) := ⟨fun e => hn a ha ((ZMod.natCast_eq_zero_iff a p).mp e)⟩
    rw [ZMod.val_neg_of_ne_zero,ZMod.val_natCast]
    rfl
  rw [Nat.one_shiftLeft]
  constructor
  · intro h x hx
    have hb := (mask_bits p x.val D).mp (by rw [h,Nat.testBit_two_pow_sub_one]; simp [x.val_lt])
    rcases hb with h0|⟨a,ha,h1|h1⟩
    · exact (hx (by simpa [h0] using (ZMod.natCast_zmod_val x).symm)).elim
    · refine ⟨a,ha,Or.inl ?_⟩
      exact ZMod.val_injective p (by rw [ZMod.val_natCast]; exact h1.symm)
    exact ⟨a,ha,Or.inr (ZMod.val_injective p (by rw [hv a ha]; exact h1.symm))⟩
  intro h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_two_pow_sub_one]
  apply Bool.eq_iff_iff.mpr
  rw [mask_bits,decide_eq_true_eq]
  constructor
  · rintro (rfl|⟨a,ha,rfl|rfl⟩)
    · exact NeZero.pos p
    · exact Nat.mod_lt _ (NeZero.pos p)
    exact (hv a ha) ▸ (-(a:ZMod p)).val_lt
  intro hi
  by_cases hi0 : i = 0
  · exact Or.inl hi0
  have he : (i:ZMod p).val = i := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt hi]
  obtain ⟨a,ha,hh⟩ := h i (fun e => hi0 (by rw [← he,e]; simp))
  right
  refine ⟨a,ha,?_⟩
  rcases hh with h1|h1
  · rw [h1,ZMod.val_natCast] at he
    exact Or.inl he
  rw [h1,hv a ha] at he
  exact Or.inr he

end OrdinaryQ

namespace OrdinaryQ

theorem test_zmod {p : ℕ} [Fact p.Prime] (z : ℤ) (d : ℕ) :
    (p:ℤ) ∣ test z d ↔
      (((z:ZMod p) = d ∨ (z:ZMod p) = -(d:ZMod p)) ∨
       ((z:ZMod p) = 3*d ∨ (z:ZMod p) = -(3*d))) ∨
      (3*(z:ZMod p) = d ∨ 3*(z:ZMod p) = -(d:ZMod p)) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold test
  push_cast
  rw [mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero,
      show (9:ZMod p)*d^2 = (3*d)^2 by ring,
      show (9:ZMod p)*(z:ZMod p)^2 = (3*z)^2 by ring,
      sq_eq_sq_iff_eq_or_eq_neg, sq_eq_sq_iff_eq_or_eq_neg, sq_eq_sq_iff_eq_or_eq_neg]

theorem checked {p B : ℕ} {D : List ℕ} (hd : Table B D) (hp : p.Prime)
    (ho : 2 < p) (hf : ¬ p ∣ B) : eligible p D = true ↔ Covered B p := by
  by_cases he : p = 3
  · simp [he,eligible,Covered]
  have hpi : Fact p.Prime := ⟨hp⟩
  have h3 : ¬ p ∣ 3 := fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega
  have hn : (3:ZMod p) ≠ 0 := fun h => h3 ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h))
  have hn' (a : ℕ) (ha : a ∈ D) : ¬ p ∣ a := by
    obtain ⟨d,hdb,hh⟩ := (hd.1 a).mp ha
    have hpd : ¬ p ∣ d := fun h => hf (dvd_trans h hdb)
    rcases hh with rfl|rfl|rfl
    · exact hpd
    · exact hp.not_dvd_mul h3 hpd
    exact hp.not_dvd_mul (hp.not_dvd_mul h3 h3) hpd
  simp only [eligible, Bool.or_eq_true,beq_iff_eq,he,false_or,Covered,mask_full hn']
  constructor
  · intro h z hz
    have hz' : (z:ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hz
    obtain ⟨a,ha,ha'⟩ := h (3*z) (mul_ne_zero hn hz')
    obtain ⟨d,hdb,h1⟩ := (hd.1 a).mp ha
    refine ⟨d,hdb,(test_zmod z d).mpr ?_⟩
    rcases h1 with rfl|rfl|rfl
    · exact Or.inr ha'
    · push_cast at ha'
      left; left
      rcases ha' with h2|h2
      · exact Or.inl (mul_left_cancel₀ hn h2)
      exact Or.inr (mul_left_cancel₀ hn (by rw [mul_neg]; exact h2))
    push_cast at ha'
    left; right
    rcases ha' with h2|h2
    · exact Or.inl (mul_left_cancel₀ hn (by rw [h2]; ring))
    exact Or.inr (mul_left_cancel₀ hn (by rw [h2]; ring))
  intro h x hx
  let z : ℤ := (x/3).val
  have hz : (z:ZMod p) = x/3 := by simp [z]
  have heq : 3*(z:ZMod p) = x := by rw [hz,mul_div_cancel₀ _ hn]
  have hnz : ¬ (p:ℤ) ∣ z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,hz]
    exact div_ne_zero hx hn
  obtain ⟨d,hdb,hz'⟩ := h z hnz
  rw [test_zmod] at hz'
  rcases hz' with (h1|h1)|h1
  · refine ⟨3*d,(hd.1 _).mpr ⟨d,hdb,Or.inr (Or.inl rfl)⟩,?_⟩
    push_cast
    rcases h1 with e|e
    · exact Or.inl (by rw [← heq,e])
    exact Or.inr (by rw [← heq,e]; ring)
  · refine ⟨9*d,(hd.1 _).mpr ⟨d,hdb,Or.inr (Or.inr rfl)⟩,?_⟩
    push_cast
    rcases h1 with e|e
    · exact Or.inl (by rw [← heq,e]; ring)
    exact Or.inr (by rw [← heq,e]; ring)
  exact ⟨d,(hd.1 _).mpr ⟨d,hdb,Or.inl rfl⟩,by rwa [heq] at h1⟩

end OrdinaryQ

namespace OrdinaryQ
open Finset

variable {p g l : ℕ} [Fact p.Prime]

theorem walk_ok {k i x : ℕ} (hw : walk p g l k i x = true)
    (hx : x = ((g : ZMod p)^i).val) :
    (g : ZMod p)^(i+k) = 1 ∧
    ∀ j, i ≤ j → j < i+k → indexOf p l ((g : ZMod p)^j).val = j := by
  induction k generalizing i x with
  | zero =>
    simp only [walk,beq_iff_eq] at hw
    refine ⟨?_,by omega⟩
    rw [add_zero]
    apply ZMod.val_injective p
    rw [← hx,hw,ZMod.val_one]
  | succ k ih =>
    rw [walk,Bool.and_eq_true,beq_iff_eq] at hw
    have hy : Nat.mod (x*g) p = ((g : ZMod p)^(i+1)).val := by
      rw [pow_succ]
      change x*g % p = _
      rw [hx,← ZMod.val_natCast]
      simp
    obtain ⟨h1,h2⟩ := ih hw.2 hy
    rw [show i+k.succ = i+1+k by omega]
    refine ⟨h1,fun j hj hj' => ?_⟩
    rcases eq_or_lt_of_le hj with rfl|hlt
    · rw [← hx]; exact hw.1
    exact h2 j hlt hj'

structure Cycle (p g l : ℕ) [Fact p.Prime] : Prop where
  period : (g : ZMod p)^(p-1) = 1
  nz : (g : ZMod p) ≠ 0
  inv : ∀ i, i < p-1 → indexOf p l ((g : ZMod p)^i).val = i
  log : ∀ x : ZMod p, x ≠ 0 → indexOf p l x.val < p-1 ∧
    (g : ZMod p)^indexOf p l x.val = x
  neg : indexOf p l (-1 : ZMod p).val = (p-1)/2

theorem cycle_ok (ho : 2 < p) (hv : valid (p,g,l) = true) : Cycle p g l := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at hv
  obtain ⟨hz,hi⟩ := walk_ok hv.2 (by rw [pow_zero,ZMod.val_one])
  simp only [zero_add,Nat.zero_le,forall_const] at hz hi
  have hn : (g : ZMod p) ≠ 0 := by
    intro he
    rw [he,zero_pow (by omega : p-1 ≠ 0)] at hz
    exact zero_ne_one hz
  refine ⟨hz,hn,hi,?_,?_⟩
  · let f := fun i : ℕ => (g : ZMod p)^i
    have he : (range (p-1)).image f = univ.erase 0 := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨j,_,rfl⟩ := mem_image.mp hx
        exact mem_erase.mpr ⟨pow_ne_zero j hn,mem_univ _⟩
      have hin : Set.InjOn f ↑(range (p-1)) := by
        intro i h1 j h2 he
        have e := congrArg (fun x : ZMod p => indexOf p l x.val) he
        exact (hi i (mem_range.mp h1)).symm.trans (e.trans (hi j (mem_range.mp h2)))
      rw [card_image_of_injOn hin,card_range,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
    intro x hx
    obtain ⟨i,hi',rfl⟩ := mem_image.mp (he.symm ▸ mem_erase.mpr ⟨hx,mem_univ _⟩ :
      x ∈ (range (p-1)).image f)
    unfold f
    rw [hi i (mem_range.mp hi')]
    exact ⟨mem_range.mp hi',rfl⟩
  rw [ZMod.val_neg_of_ne_zero (1 : ZMod p),ZMod.val_one]
  exact hv.1

end OrdinaryQ

namespace OrdinaryQ

def spanD : List ℕ → List ℕ
  | [] => [1]
  | q::qs => expand q (spanD qs)

def Signed {p : ℕ} (D : List ℕ) (x : ZMod p) :=
  ∃ d ∈ D, x = d ∨ x = -(d:ZMod p)

theorem turn_spec (n r m i : ℕ) (hr : r < n)
    (hb : ∀ j, m.testBit j = true → j < n) :
    (turn n r m).testBit i = true ↔ i < n ∧
      (m.testBit i = true ∨ m.testBit (if r ≤ i then i-r else n-r+i) = true) := by
  simp only [turn,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  have := hb i
  have := hb (n-r+i)
  split <;> grind

variable {p g l : ℕ} [Fact p.Prime]

theorem mask_spec (cy : Cycle p g l) (ho : 2 < p) (L : List ℕ)
    (hn : ∀ a ∈ spanD L, ¬ p ∣ a) (i : ℕ) :
    (mask p l L).testBit i = true ↔ i < p-1 ∧ Signed (spanD L) ((g : ZMod p)^i) := by
  induction L generalizing i with
  | nil =>
    simp only [mask,spanD,Signed,List.mem_singleton,exists_eq_left,Nat.cast_one,
      Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero]
    have ht : (p-1)/2 < p-1 := by omega
    have h0 := cy.inv 0 (by omega)
    rw [pow_zero] at h0
    have hx := (cy.log (-1) (neg_ne_zero.mpr one_ne_zero)).2
    rw [cy.neg] at hx
    constructor
    · rintro (h|h)
      · subst i; simp; omega
      subst i; exact ⟨ht,Or.inr hx⟩
    rintro ⟨hi,he|he⟩ <;> have h := cy.inv i hi
    · rw [he,h0] at h; exact Or.inl h.symm
    rw [he,cy.neg] at h
    exact Or.inr h
  | cons q L ih =>
    have hn' : ∀ a ∈ spanD L, ¬ p ∣ a := fun a ha =>
      hn a (List.mem_append_left _ ha)
    have hm : 1 ∈ spanD L := by
      clear ih hn hn'
      induction L with
      | nil => simp [spanD]
      | cons a L h => exact List.mem_append_left _ h
    have hq : (q : ZMod p) ≠ 0 := by
      intro e
      apply hn q _ ((ZMod.natCast_eq_zero_iff q p).mp e)
      exact List.mem_append_right _ (List.mem_map.mpr ⟨1,hm,mul_one q⟩)
    obtain ⟨hr,hg⟩ := cy.log q hq
    rw [ZMod.val_natCast] at hr hg
    let r := indexOf p l (Nat.mod q p)
    change r < p-1 at hr
    change (g:ZMod p)^r = q at hg
    let j := if r ≤ i then i-r else p-1-r+i
    rw [mask,turn_spec _ _ _ _ hr (fun k hk => ((ih hn' k).mp hk).1)]
    apply and_congr_right
    intro hi
    have hj : j < p-1 := by unfold j; split <;> omega
    have he : (g : ZMod p)^i = q * (g : ZMod p)^j := by
      rw [← hg,← pow_add]
      unfold j
      split
      · rw [Nat.add_sub_of_le (by omega : r ≤ i)]
      rw [show r+(p-1-r+i) = p-1+i by omega,pow_add,cy.period,one_mul]
    rw [ih hn' i,ih hn' j,and_iff_right hi,and_iff_right hj]
    simp only [spanD,expand,Signed,List.mem_append,List.mem_map]
    constructor
    · rintro (⟨a,ha,h⟩|⟨a,ha,h⟩)
      · exact ⟨a,Or.inl ha,h⟩
      refine ⟨q*a,Or.inr ⟨a,ha,rfl⟩,?_⟩
      rw [he,Nat.cast_mul]
      rcases h with h|h
      · exact Or.inl (by rw [h])
      exact Or.inr (by rw [h,mul_neg])
    rintro ⟨a,ha|⟨b,hb,rfl⟩,h⟩
    · exact Or.inl ⟨a,ha,h⟩
    rw [he,Nat.cast_mul,← mul_neg] at h
    exact Or.inr ⟨b,hb,h.imp (mul_left_cancel₀ hq) (mul_left_cancel₀ hq)⟩

end OrdinaryQ

namespace OrdinaryQ

def Matches (D L : List ℕ) := ∀ d, d ∈ D ↔ d ∈ spanD L

theorem Matches.grow {D L : List ℕ} (h : Matches D L) (q : ℕ) :
    Matches (expand q D) (q::L) := by
  intro d
  simp only [expand,spanD,List.mem_append,List.mem_map,h _]

theorem mask_checked {p B g l : ℕ} {D L : List ℕ} (hd : Table B D)
    (hm : Matches D L) (hp : p.Prime) (ho : 2 < p) (hf : ¬ p ∣ B)
    (hv : valid (p,g,l) = true) :
    (p == 3 || mask p l L == (1 <<< (p-1))-1) = true ↔ Covered B p := by
  by_cases he : p = 3
  · simp [he,Covered]
  have hpi : Fact p.Prime := ⟨hp⟩
  have h3 : ¬ p ∣ 3 := fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega
  have hn (a : ℕ) (ha : a ∈ D) : ¬ p ∣ a := by
    obtain ⟨d,hdb,hh⟩ := (hd.1 a).mp ha
    have hpd : ¬ p ∣ d := fun h => hf (dvd_trans h hdb)
    rcases hh with rfl|rfl|rfl
    · exact hpd
    · exact hp.not_dvd_mul h3 hpd
    exact hp.not_dvd_mul (hp.not_dvd_mul h3 h3) hpd
  have cy := cycle_ok ho hv
  have hs := mask_spec cy ho L (fun a ha => hn a ((hm a).mpr ha))
  rw [← checked hd hp ho hf]
  simp only [eligible,Bool.or_eq_true,beq_iff_eq,he,false_or,mask_full hn,hm _]
  rw [Nat.one_shiftLeft]
  constructor
  · intro h x hx
    obtain ⟨hi,heq⟩ := cy.log x hx
    have ht := ((hs _).mp (by rw [h,Nat.testBit_two_pow_sub_one]; simp [hi] :
      (mask p l L).testBit (indexOf p l x.val) = true)).2
    rw [heq] at ht
    exact ht
  intro h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_two_pow_sub_one]
  apply Bool.eq_iff_iff.mpr
  rw [hs,decide_eq_true_eq]
  exact and_iff_left (h _ (pow_ne_zero i cy.nz))

end OrdinaryQ
