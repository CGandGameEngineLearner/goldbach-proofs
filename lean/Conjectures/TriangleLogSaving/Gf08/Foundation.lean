import Mathlib

section
open Finset
open scoped Classical
noncomputable section
namespace GF8

def unitZ (i : ℕ) : ℤ := 257 ^ i
def h : ℤ := unitZ 4
def tint (q : ℕ) : ℤ := 1 + unitZ (q+1)
def delta (q : ℕ) : ℤ := 2 * tint q + unitZ (q+5)
def t (a : Fin 3) : ℤ := h - delta a.val

def hue (i : ℕ) : ℕ :=
  if i = 55 ∨ i = 155 then 0 else
  if i = 57 ∨ i = 107 then 1 else
  if i = 109 ∨ i = 159 then 2 else 3

def atom (j : ℕ) : ℕ :=
  if j = 200 ∨ j = 230 then 50 else
  if j = 260 then 55 else
  if j = 290 then 57 else
  if j = 320 ∨ j = 350 then 100 else
  if j = 380 then 107 else
  if j = 410 then 109 else
  if j = 440 then 150 else
  if j = 470 then 159 else
  if j = 500 then 155 else j

def seed (i : ℕ) : ℤ :=
  unitZ (i+8) + if hue i < 3 then tint (hue i) else 0
def offset (j : ℕ) : ℤ :=
  if j = 230 ∨ j = 350 then 2*h else
  if hue (atom j) < 3 then delta (hue (atom j)) else 0
def pt (j : ℕ) : ℤ :=
  if atom j = j then seed j else offset j - seed (atom j)
def step (a : Fin 3) : ℕ := 5+2*a.val
def σ (r : ℕ) (a : Fin 3) (j : ℕ) := (j + step a) % r
def arc (r : ℕ) (a : Fin 3) (j : ℕ) := t a + pt (σ r a j) - pt j

def P (r : ℕ) := (range r).image pt
def C (r : ℕ) (v : ℤ) := (P r).image fun p => p+v
def shifts (r : ℕ) (a : Fin 3) :=
  (range r).biUnion fun j => ({arc r a j, -arc r a j} : Finset ℤ)
def V (r : ℕ) := ({h,-h} : Finset ℤ) ∪ univ.biUnion (shifts r)
def holes (r : ℕ) := (univ : Finset (Fin 3)).biUnion fun a => C r (t a) ∪ C r (-t a)
def Wpos (r : ℕ) (a : Fin 3) := (range r).biUnion fun j =>
  ((range r).erase j).image fun l => pt l + arc r a j
def Wneg (r : ℕ) (a : Fin 3) := (range r).biUnion fun j =>
  ((range r).erase (σ r a j)).image fun l => pt l - arc r a j
def W (r : ℕ) (a : Fin 3) := Wpos r a ∪ Wneg r a
def E (r : ℕ) := (C r h ∪ C r (-h)) ∪ univ.biUnion (W r)

def natLift (d : ℤ) (S : Finset ℤ) : Finset ℕ := S.image fun x => (d+x).toNat
def ind (S : Finset ℤ) (z : ℤ) : ℝ := if z ∈ S then 1 else 0
def A (r : ℕ) (a : Fin 3) (z : ℤ) : ℝ :=
  ind (shifts r a) z - ind {t a,-t a} z
def Corr (r : ℕ) (w : ℤ → ℝ) : Prop :=
  ∀ y : ℤ, (∑ p ∈ P r, w (y+p)) = ∑ p ∈ P r, w (-y+p)
def cen (r : ℕ) (z : ℤ) : ℝ := ind (C r h) z + ind (C r (-h)) z
def expand (r : ℕ) (x : ℝ) (f : Fin 3 → ℝ) (z : ℤ) : ℝ :=
  x * cen r z + ∑ a, f a * ind (W r a) z

def Dig (i : ℕ) (x c : ℤ) (w : ℕ) : Prop :=
  |c| ≤ w ∧ ∃ q : ℤ, 257 * |x - (c+257*q)*unitZ i| ≤ (w:ℤ) * unitZ i

end GF8
end
end

section
open Finset
namespace GF8

lemma unitZ_pos (i : ℕ) : 0 < unitZ i := by unfold unitZ; positivity

namespace Dig

variable {i m n : ℕ} {x y c d : ℤ}

lemma zero (i w : ℕ) : Dig i 0 0 w := by
  refine ⟨by simp,0,?_⟩
  have := unitZ_pos i
  simp only [mul_zero,add_zero,zero_mul,sub_zero,abs_zero]
  positivity

lemma weaken (hx : Dig i x c m) (h : m ≤ n) : Dig i x c n := by
  obtain ⟨hc,q,hq⟩ := hx
  exact ⟨hc.trans (by exact_mod_cast h),q,hq.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (unitZ_pos i).le)⟩

lemma add (hx : Dig i x c m) (hy : Dig i y d n) : Dig i (x+y) (c+d) (m+n) := by
  obtain ⟨hc,q,hq⟩ := hx
  obtain ⟨hd,r,hr⟩ := hy
  refine ⟨(abs_add_le _ _).trans (by push_cast; exact add_le_add hc hd),q+r,?_⟩
  rw [show x+y-(c+d+257*(q+r))*unitZ i =
      (x-(c+257*q)*unitZ i)+(y-(d+257*r)*unitZ i) by ring]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by decide : (0:ℤ) ≤ 257)).trans
  rw [mul_add,Nat.cast_add,add_mul (m:ℤ)]
  exact add_le_add hq hr

lemma neg (hx : Dig i x c m) : Dig i (-x) (-c) m := by
  obtain ⟨hc,q,hq⟩ := hx
  refine ⟨by simpa using hc,-q,?_⟩
  rwa [show -x-(-c+257*(-q))*unitZ i = -(x-(c+257*q)*unitZ i) by ring, abs_neg]

lemma sub (hx : Dig i x c m) (hy : Dig i y d n) : Dig i (x-y) (c-d) (m+n) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma two (hx : Dig i x c m) : Dig i (2*x) (2*c) (m+m) := by
  simpa only [two_mul] using hx.add hx

lemma eq (hx : Dig i x c m) (hy : Dig i y d n) (e : x = y) (hw : m+n < 257) : c = d := by
  obtain ⟨hc,q,hq⟩ := hx.sub hy
  have hp := unitZ_pos i
  rw [e, sub_self,zero_sub,abs_neg,abs_mul,abs_of_pos hp,← mul_assoc] at hq
  have bound := (mul_le_mul_iff_left₀ hp).mp hq
  have ha := abs_le.mp hc
  have he : |c-d+257*q| ≤ 0 := by omega
  have := abs_le.mp he
  omega

lemma unit (i j : ℕ) : Dig i (unitZ j) (if i = j then 1 else 0) 1 := by
  have hp := unitZ_pos i
  obtain hij|hij|hij := lt_trichotomy i j
  · rw [ite_eq_right hij.ne]
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hij
    refine ⟨by simp,unitZ k,?_⟩
    have e : unitZ j = 257 * unitZ k * unitZ i := by
      dsimp [unitZ]
      rw [hk,pow_add,pow_succ]
      ring
    rw [e,zero_add,sub_self,abs_zero,mul_zero]
    positivity
  · subst j
    exact ⟨by simp,0,by simpa using hp.le⟩
  · rw [ite_eq_right hij.ne']
    refine ⟨by simp,0,?_⟩
    simp only [mul_zero,add_zero,zero_mul,sub_zero,abs_of_pos (unitZ_pos j),Nat.cast_one,one_mul]
    change (257:ℤ)*257^j ≤ 257^i
    rw [mul_comm,← pow_succ]
    exact pow_le_pow_right₀ (by decide) hij

end Dig

lemma hue_bound (j : ℕ) : hue j ≤ 3 := by
  unfold hue
  split_ifs <;> decide

def pol (j : ℕ) : ℤ := if atom j = j then 1 else -1

lemma atom_bound (j : ℕ) : atom j = j ∨ (j ≤ 500 ∧ atom j ≤ 159) := by
  unfold atom
  split_ifs <;> omega

lemma dig_h (i : ℕ) : Dig (i+8) h 0 1 := by
  simpa only [h,ite_eq_right (show i+8 ≠ 4 by omega)] using Dig.unit (i+8) 4

lemma dig_tint (i q : ℕ) (hq : q < 3) : Dig (i+8) (tint q) 0 2 := by
  have hz : Dig (i+8) 1 0 1 := by
    simpa only [ite_eq_right (show i+8 ≠ 0 by omega),unitZ,pow_zero] using Dig.unit (i+8) 0
  simpa only [tint,ite_eq_right (show i+8 ≠ q+1 by omega),zero_add] using
    hz.add (Dig.unit (i+8) (q+1))

lemma dig_delta (i q : ℕ) (hq : q < 3) : Dig (i+8) (delta q) 0 5 := by
  simpa only [delta,ite_eq_right (show i+8 ≠ q+5 by omega),mul_zero,zero_add] using
    (dig_tint i q hq).two.add (Dig.unit (i+8) (q+5))

lemma dig_t (i : ℕ) (a : Fin 3) : Dig (i+8) (t a) 0 6 := by
  simpa only [t,sub_zero] using (dig_h i).sub (dig_delta i a.val a.isLt)

lemma dig_seed (i j : ℕ) : Dig (i+8) (seed j) (if i=j then 1 else 0) 3 := by
  have ht : Dig (i+8) (if hue j < 3 then tint (hue j) else 0) 0 2 := by
    split
    next h => exact dig_tint i _ h
    next => exact Dig.zero _ _
  simpa only [seed,Nat.add_right_cancel_iff,add_zero] using (Dig.unit (i+8) (j+8)).add ht

lemma dig_offset (i j : ℕ) : Dig (i+8) (offset j) 0 5 := by
  unfold offset
  split
  · simpa only [mul_zero] using (dig_h i).two.weaken (show 1+1 ≤ 5 by decide)
  · split
    next h => exact dig_delta i _ h
    next => exact Dig.zero _ _

def dir (j i : ℕ) : ℤ := if i=atom j then pol j else 0

lemma dig_dir (i j : ℕ) : Dig (i+8) (pt j) (dir j i) 8 := by
  unfold pt dir pol
  split
  next hj =>
    simp only [hj]
    exact (dig_seed i j).weaken (by decide)
  next hj =>
    have ht := (dig_offset i j).sub (dig_seed i (atom j))
    split_ifs at * <;> simp_all

lemma dig_pt {i : ℕ} (hi : 501 ≤ i) (j : ℕ) :
    Dig (i+8) (pt j) (if i=j then 1 else 0) 8 := by
  have he : dir j i = if i=j then 1 else 0 := by
    unfold dir pol
    have := atom_bound j
    split_ifs <;> omega
  rw [← he]
  exact dig_dir i j

end GF8
end

section
open Finset
namespace GF8

def mark (j : ℕ) := hue (atom j)
def flag (i j : ℕ) : ℤ := if j < 3 ∧ (i=0 ∨ i=j+1) then 1 else 0

lemma flag_bounds (i j : ℕ) : 0 ≤ flag i j ∧ flag i j ≤ 1 := by
  unfold flag; split <;> decide

lemma tint_low (i q : ℕ) (hq : q < 3) : Dig i (tint q) (flag i q) 2 := by
  have hd : Dig i 1 (if i=0 then 1 else 0) 1 := by
    simpa only [unitZ,pow_zero] using Dig.unit i 0
  have hf : flag i q = (if i=0 then 1 else 0) + (if i=q+1 then 1 else 0) := by
    unfold flag
    split_ifs <;> omega
  rw [hf]
  exact hd.add (Dig.unit i (q+1))

lemma delta_low {i : ℕ} (hi : i ≤ 3) (q : ℕ) (hq : q < 3) :
    Dig i (delta q) (2*flag i q) 5 := by
  simpa only [delta,ite_eq_right (show i ≠ q+5 by omega),add_zero] using
    (tint_low i q hq).two.add (Dig.unit i (q+5))

lemma h_low {i : ℕ} (hi : i ≤ 3) : Dig i h 0 1 := by
  simpa only [h,ite_eq_right (show i ≠ 4 by omega)] using Dig.unit i 4

lemma t_low {i : ℕ} (hi : i ≤ 3) (a : Fin 3) : Dig i (t a) (-(2*flag i a.val)) 6 := by
  simpa only [t,zero_sub] using (h_low hi).sub (delta_low hi a.val a.isLt)

lemma seed_low {i : ℕ} (hi : i ≤ 3) (j : ℕ) : Dig i (seed j) (flag i (hue j)) 3 := by
  have hb : Dig i (unitZ (j+8)) 0 1 := by
    simpa only [ite_eq_right (show i ≠ j+8 by omega)] using Dig.unit i (j+8)
  unfold seed
  split
  next h => simpa only [zero_add] using hb.add (tint_low i _ h)
  next h =>
    simp only [flag,h,false_and,ite_false,add_zero]
    exact hb.weaken (by decide)

lemma offset_low {i : ℕ} (hi : i ≤ 3) (j : ℕ) :
    Dig i (offset j) (2*flag i (hue (atom j))) 5 := by
  unfold offset
  split
  next hj =>
    have h : hue (atom j) = 3 := by rcases hj with rfl|rfl <;> decide
    simpa [h,flag] using (h_low hi).two.weaken (show 1+1 ≤ 5 by decide)
  next =>
    split
    next h => exact delta_low hi _ h
    next h => simpa [flag,h] using Dig.zero i 5

lemma pt_low {i : ℕ} (hi : i ≤ 3) (j : ℕ) : Dig i (pt j) (flag i (mark j)) 8 := by
  unfold pt mark
  split
  next hj =>
    rw [hj]
    exact (seed_low hi j).weaken (by decide)
  next =>
    simpa only [two_mul,add_sub_cancel_right] using (offset_low hi j).sub (seed_low hi (atom j))

lemma pol_cases (i : ℕ) : pol i = 1 ∨ pol i = -1 := by
  unfold pol; split <;> simp

def Same (i j : ℕ) : Prop := atom i = atom j ∧ pol i = pol j
def Opp (i j : ℕ) : Prop := atom i = atom j ∧ pol i = -pol j

lemma same_of_dir {i j : ℕ} (h : ∀ a, dir i a = dir j a) : Same i j := by
  specialize h (atom i)
  simp only [dir,ite_true] at h
  split at h
  next he => exact ⟨he,h⟩
  next => have := pol_cases i; omega

def reverseAtom (v : ℕ) : ℕ :=
  if v=50 then 200 else if v=55 then 260 else if v=57 then 290 else
  if v=100 then 320 else if v=107 then 380 else if v=109 then 410 else
  if v=150 then 440 else if v=159 then 470 else 500

lemma atom_inv {j : ℕ} (hj : atom j ≠ j) :
    reverseAtom (atom j) = if j=230 then 200 else if j=350 then 320 else j := by
  by_cases h : j=200 ∨ j=230 ∨ j=260 ∨ j=290 ∨ j=320 ∨ j=350 ∨ j=380 ∨ j=410 ∨
      j=440 ∨ j=470 ∨ j=500
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · simp only [not_or] at h
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := h
    simp [atom,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] at hj

lemma same_clone {i j : ℕ} (h : Same i j) (hne : i ≠ j) :
    (i=200 ∧ j=230) ∨ (i=230 ∧ j=200) ∨ (i=320 ∧ j=350) ∨ (i=350 ∧ j=320) := by
  obtain ⟨ha,hp⟩ := h
  have hv : atom i ≠ i ∧ atom j ≠ j := by
    unfold pol at hp
    split_ifs at hp <;> omega
  have hh := congrArg reverseAtom ha
  rw [atom_inv hv.1,atom_inv hv.2] at hh
  split_ifs at hh <;> omega

lemma h_pos : 0 < h := unitZ_pos 4

lemma pt_inj : Function.Injective pt := by
  intro i j he
  by_contra hne
  have hS := same_of_dir (i := i) (j := j)
    fun a => (dig_dir a i).eq (dig_dir a j) he (by decide)
  have ha : pt 200 = 0 - seed 50 := rfl
  have hb : pt 230 = 2*h - seed 50 := rfl
  have hc : pt 320 = 0 - seed 100 := rfl
  have hd : pt 350 = 2*h - seed 100 := rfl
  have := h_pos
  rcases same_clone hS hne with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega

lemma P_card (r : ℕ) : (P r).card = r := by
  rw [P,card_image_of_injective _ pt_inj, card_range]

lemma sigma_lt {r : ℕ} (hr : 1000 ≤ r) (a : Fin 3) (j : ℕ) : σ r a j < r :=
  Nat.mod_lt _ (by omega)

lemma sigma_inj {r : ℕ} (a : Fin 3) {i j : ℕ} (hi : i < r) (hj : j < r)
    (he : σ r a i = σ r a j) : i = j := by
  have hm : i + step a ≡ j + step a [MOD r] := he
  exact (Nat.ModEq.add_right_cancel' (step a) hm).eq_of_lt_of_lt hi hj

lemma sigma_bij (r : ℕ) (hr : 1000 ≤ r) (a : Fin 3) :
    Function.Bijective (fun j : Fin r => (⟨σ r a j.val, Nat.mod_lt _ (by omega)⟩ : Fin r)) := by
  apply Finite.injective_iff_bijective.mp
  intro i j he
  exact Fin.ext (sigma_inj a i.isLt j.isLt (congrArg Fin.val he))


lemma t_charge (a : Fin 3) : Dig 0 (t a) (-2) 6 := by
  simpa [flag,a.isLt] using t_low (i := 0) (by decide) a

lemma t_own (a : Fin 3) : Dig (a.val+1) (t a) (-2) 6 := by
  simpa [flag,a.isLt] using t_low (i := a.val+1) (by omega) a

lemma t_other {a b : Fin 3} (hab : a ≠ b) : Dig (a.val+1) (t b) 0 6 := by
  have hne : a.val ≠ b.val := fun e => hab (Fin.ext e)
  simpa [flag,hne] using t_low (i := a.val+1) (by omega) b

lemma t_inj : Function.Injective t := by
  intro a b e
  by_contra hab
  exact (by decide : (-2 : ℤ) ≠ 0) ((t_own a).eq (t_other hab) e (by decide))

lemma t_ne (a b : Fin 3) : t a ≠ -t b := by
  intro e
  have hh := (t_charge a).eq (t_charge b).neg e (by decide)
  omega

lemma double_t {r : ℕ} (a : Fin 3) (i : ℕ) : pt i + 2*t a ∉ P r := by
  intro he
  obtain ⟨j,_,hj⟩ := mem_image.mp he
  have hx := (pt_low (i := 0) (by decide) j).eq
    ((pt_low (i := 0) (by decide) i).add (t_charge a).two) hj (by decide)
  have h1 := flag_bounds 0 (mark j)
  have h2 := flag_bounds 0 (mark i)
  omega

lemma hole_unique {r : ℕ} (_hr : 1000 ≤ r) {p q s u : ℤ} (hp : p ∈ P r) (hq : q ∈ P r)
    (hs : ∃ a, s=t a ∨ s= -t a) (hu : ∃ a, u=t a ∨ u= -t a)
    (eq : p+s=q+u) : p=q ∧ s=u := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  obtain ⟨j,_,rfl⟩ := mem_image.mp hq
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := hu
  have e : s = u := by
    have hh1 := flag_bounds 0 (mark i)
    have hh2 := flag_bounds 0 (mark j)
    have h3 := flag_bounds (a.val+1) (mark i)
    have h4 := flag_bounds (a.val+1) (mark j)
    have xi := pt_low (i := 0) (by decide) i
    have xj := pt_low (i := 0) (by decide) j
    have yi := pt_low (i := a.val+1) (by omega) i
    have yj := pt_low (i := a.val+1) (by omega) j
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · by_cases ab : a = b
      · rw [ab]
      have := (yi.add (t_own a)).eq (yj.add (t_other ab)) eq (by decide)
      omega
    · have := (xi.add (t_charge a)).eq (xj.add (t_charge b).neg) eq (by decide)
      omega
    · have := (xi.add (t_charge a).neg).eq (xj.add (t_charge b)) eq (by decide)
      omega
    · by_cases ab : a = b
      · rw [ab]
      have := (yi.add (t_own a).neg).eq (yj.add (t_other ab).neg) eq (by decide)
      omega
  exact ⟨by rw [e] at eq; exact add_right_cancel eq,e⟩

end GF8
end

section
open Finset
namespace GF8

def specials : Finset ℕ := {50,55,57,100,107,109,150,155,159,200,230,260,290,320,350,
  380,410,440,470,500}
def clones : Finset ℕ := {200,230,320,350}
def ch (i : ℕ) := flag 0 (mark i)

lemma ordinary_atom {i : ℕ} (hi : i ∉ specials) : atom i = i := by
  simp only [specials,mem_insert,mem_singleton,not_or] at hi
  unfold atom
  split_ifs <;> omega

lemma special_atom {i : ℕ} (hi : i ∈ specials) : atom i ∈ specials :=
  (by decide +kernel : ∀ j ∈ specials, atom j ∈ specials) i hi

lemma distinct_special {i j : ℕ} (he : atom i = atom j) (hn : i ≠ j) :
    i ∈ specials ∧ j ∈ specials := by
  by_cases hi : i ∈ specials
  · refine ⟨hi,?_⟩
    by_contra hj
    rw [ordinary_atom hj] at he
    exact hj (he ▸ special_atom hi)
  by_cases hj : j ∈ specials
  · rw [ordinary_atom hi] at he
    exact (hi (he.symm ▸ special_atom hj)).elim
  exact (hn ((ordinary_atom hi).symm.trans (he.trans (ordinary_atom hj)))).elim

lemma charge (j : ℕ) : Dig 0 (pt j) (ch j) 8 := pt_low (by decide) j
lemma ch_bounds (j : ℕ) : 0 ≤ ch j ∧ ch j ≤ 1 := flag_bounds 0 _
lemma Same.sym {i j : ℕ} (h : Same i j) : Same j i := ⟨h.1.symm,h.2.symm⟩
lemma Opp.sym {i j : ℕ} (h : Opp i j) : Opp j i :=
  ⟨h.1.symm,by have := h.2; omega⟩
lemma Same.ch {i j : ℕ} (h : Same i j) : GF8.ch i = GF8.ch j := by
  rw [GF8.ch,GF8.ch,mark,mark,h.1]
lemma Opp.ch {i j : ℕ} (h : Opp i j) : GF8.ch i = GF8.ch j := by
  rw [GF8.ch,GF8.ch,mark,mark,h.1]
lemma Opp.spec {i j : ℕ} (h : Opp i j) : i ∈ specials := by
  have hn : i ≠ j := by
    intro e
    have := pol_cases i
    have hp := h.2
    rw [← e] at hp
    omega
  exact (distinct_special h.1 hn).1

lemma Same.clone {i j : ℕ} (h : Same i j) (hn : i ≠ j) : i ∈ clones := by
  rcases same_clone h hn with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

structure Edge (i j : ℕ) : Prop where
  diff : atom i ≠ atom j
  split : i ∈ specials → j ∈ specials → ch i ≠ ch j
  left : i ∈ clones → j ∉ specials
  right : j ∈ clones → i ∉ specials

lemma Edge.sym {i j : ℕ} (e : Edge i j) : Edge j i :=
  ⟨e.diff.symm,fun hj hi => (e.split hi hj).symm,e.right,e.left⟩

lemma step_le (a : Fin 3) : step a ≤ 9 := by unfold step; omega
lemma step_pos (a : Fin 3) : 0 < step a := by unfold step; omega

lemma sigma_mod {r : ℕ} (hr : 1000 ≤ r) (a : Fin 3) {j : ℕ} (hj : j < r) :
    σ r a j = j + step a ∨ σ r a j + r = j + step a := by
  have := step_le a
  unfold σ
  by_cases lt : j+step a < r
  · exact Or.inl (Nat.mod_eq_of_lt lt)
  · right
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

lemma sigma_ne {r : ℕ} (hr : 1000 ≤ r) (a : Fin 3) {j : ℕ} (hj : j < r) :
    σ r a j ≠ j := by
  have := sigma_mod hr a hj
  have hp := step_pos a
  have hb := step_le a
  omega

lemma edge_of_sigma {r : ℕ} (hr : 1000 ≤ r) (a : Fin 3) {j : ℕ} (hj : j < r) :
    Edge (σ r a j) j := by
  have hsmall : ∀ b ∈ specials, b ≤ 500 := by decide +kernel
  have hc : clones ⊆ specials := by decide +kernel
  have base : ∀ b ∈ specials, ∀ a : Fin 3, b + step a ∈ specials →
      ch (b+step a) ≠ ch b ∧ b+step a ∉ clones ∧ b ∉ clones := by decide +kernel
  have he (hi : σ r a j ∈ specials) (hs : j ∈ specials) :
      ch (σ r a j) ≠ ch j ∧ σ r a j ∉ clones ∧ j ∉ clones := by
    have hx : σ r a j = j+step a := by
      have := hsmall j hs
      have := step_le a
      exact Nat.mod_eq_of_lt (by omega)
    rw [hx] at hi ⊢
    exact base j hs a hi
  constructor
  · intro eq
    obtain ⟨hi,hs⟩ := distinct_special eq (sigma_ne hr a hj)
    exact (he hi hs).1 (by rw [ch,ch,mark,mark,eq])
  · exact fun hi hs => (he hi hs).1
  · exact fun hi hs => (he (hc hi) hs).2.1 hi
  · exact fun hs hi => (he hi (hc hs)).2.2 hs

end GF8
end

section
namespace GF8

lemma Same.coord {i j : ℕ} (h : Same i j) (a : ℕ) : dir i a = dir j a := by
  simp only [dir,h.1,h.2]

lemma Opp.coord {i j : ℕ} (h : Opp i j) (a : ℕ) : dir i a = -dir j a := by
  simp only [dir,h.1,h.2]
  split <;> simp

lemma opposite_of_dir {i j : ℕ} (h : ∀ a, dir i a = -dir j a) : Opp i j := by
  specialize h (atom i)
  simp only [dir,ite_true] at h
  split at h
  next he => exact ⟨he,h⟩
  next => have := pol_cases i; omega

def dot (i j : ℕ) := dir j (atom i) * pol i

lemma dot_self (i : ℕ) : dot i i = 1 := by
  unfold dot dir
  rcases pol_cases i with h|h <;> simp [h]

lemma dot_pos {i j : ℕ} (he : 0 < dot i j) : Same i j := by
  unfold dot dir at he
  split at he
  next e =>
    refine ⟨e,?_⟩
    rcases pol_cases i with hi|hi <;> rcases pol_cases j with hj|hj <;>
      rw [hi,hj] at he ⊢ <;> contradiction
  next => simp at he

lemma dot_neg {i j : ℕ} (he : dot i j < 0) : Opp i j := by
  unfold dot dir at he
  split at he
  next e =>
    refine ⟨e,?_⟩
    rcases pol_cases i with hi|hi <;> rcases pol_cases j with hj|hj <;>
      rw [hi,hj] at he ⊢ <;> first | rfl | contradiction
  next => simp at he

lemma two_pairs {i j u v : ℕ} (h : ∀ a, dir i a + dir j a = dir u a + dir v a) :
    (Opp i j ∧ Opp u v) ∨ (Same i u ∧ Same j v) ∨ (Same i v ∧ Same j u) := by
  have hd : dot i i + dot i j = dot i u + dot i v := by
    unfold dot; rw [← add_mul,← add_mul,h]
  rw [dot_self] at hd
  by_cases e : dot i j < 0
  · have he := dot_neg e
    exact Or.inl ⟨he,opposite_of_dir (fun a => by have := h a; have := he.coord a; omega)⟩
  by_cases f : 0 < dot i u
  · have hf := dot_pos f
    exact Or.inr (Or.inl ⟨hf,same_of_dir (fun a => by have := h a; have := hf.coord a; omega)⟩)
  have hg := dot_pos (show 0 < dot i v by omega)
  exact Or.inr (Or.inr ⟨hg,same_of_dir (fun a => by have := h a; have := hg.coord a; omega)⟩)

lemma one_three {i u v w : ℕ} (h : ∀ a, dir i a = dir u a + dir v a + dir w a) :
    (Same i u ∧ Opp v w) ∨ (Same i v ∧ Opp u w) ∨ (Same i w ∧ Opp u v) := by
  have hd : dot i i = dot i u + dot i v + dot i w := by
    unfold dot; rw [← add_mul,← add_mul,h]
  rw [dot_self] at hd
  have hpos : 0 < dot i u ∨ 0 < dot i v ∨ 0 < dot i w := by omega
  rcases hpos with f|f|f
  · have hf := dot_pos f
    exact Or.inl ⟨hf,opposite_of_dir (fun a => by have := h a; have := hf.coord a; omega)⟩
  · have hf := dot_pos f
    exact Or.inr (Or.inl ⟨hf,opposite_of_dir (fun a => by have := h a; have := hf.coord a; omega)⟩)
  · have hf := dot_pos f
    exact Or.inr (Or.inr ⟨hf,opposite_of_dir (fun a => by have := h a; have := hf.coord a; omega)⟩)

lemma same_if_ord {i j : ℕ} (ho : i ∉ specials) (h : Same i j) : i = j := by
  by_contra hn
  exact ho (distinct_special h.1 hn).1

lemma edge_pair {i j l m : ℕ} (e : Edge i j) (h : pt i + pt l = pt j + pt m) :
    i = m ∧ l = j := by
  have hd (a : ℕ) := ((dig_dir a i).add (dig_dir a l)).eq
    ((dig_dir a j).add (dig_dir a m)) h (by decide)
  rcases two_pairs hd with ⟨a,b⟩|⟨a,_⟩|⟨a,b⟩
  · have hh := ((charge i).add (charge l)).eq ((charge j).add (charge m)) h (by decide)
    have ha := a.ch
    have hb := b.ch
    exact (e.split a.spec b.spec (by omega)).elim
  · exact (e.diff a.1).elim
  · by_cases hi : i = m
    · subst m
      exact ⟨rfl,pt_inj (by omega)⟩
    · have hl := same_if_ord (e.left (a.clone hi)) b.sym
      exact ⟨pt_inj (by rw [hl] at h; omega),hl.symm⟩


set_option maxHeartbeats 1500000 in
lemma edge_rows {i j u v l m : ℕ} (e : Edge i j) (f : Edge u v)
    (hi : i ≠ u) (hj : j ≠ v) (hl : l ≠ j)
    (h : pt i + pt v + pt l = pt u + pt j + pt m) : False := by
  have hc := (((charge i).add (charge v)).add (charge l)).eq
    (((charge u).add (charge j)).add (charge m)) h (by decide)
  have hd (a : ℕ) := (((dig_dir a i).add (dig_dir a v)).add (dig_dir a l)).eq
    (((dig_dir a u).add (dig_dir a j)).add (dig_dir a m)) h (by decide)
  have hq : dot i i + dot i v + dot i l = dot i u + dot i j + dot i m := by
    unfold dot; simp only [← add_mul,hd]
  rw [dot_self] at hq
  have hcases : dot i v < 0 ∨ dot i l < 0 ∨ 0 < dot i u ∨ 0 < dot i j ∨ 0 < dot i m := by
    omega
  rcases hcases with hh|hh|hh|hh|hh
  · have hop := dot_neg hh
    have hh' : ∀ a, dir l a = dir u a + dir j a + dir m a := by
      intro a; have := hd a; have := hop.coord a; omega
    have := hop.ch
    rcases one_three hh' with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · have := a.ch; have := b.ch
      exact e.split hop.spec b.spec (by omega)
    · have := a.ch; have := b.ch
      exact f.split b.spec hop.sym.spec (by omega)
    · have := a.ch; have := b.ch
      exact f.split b.spec hop.sym.spec (by omega)
  · have hop := dot_neg hh
    have hh' : ∀ a, dir v a = dir u a + dir j a + dir m a := by
      intro a; have := hd a; have := hop.coord a; omega
    have := hop.ch
    rcases one_three hh' with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact f.diff a.1.symm
    · exact e.right (a.sym.clone hj) hop.spec
    · have := a.ch; have := b.ch
      exact e.split hop.spec b.sym.spec (by omega)
  · have hsame := dot_pos hh
    have hh' : ∀ a, dir v a + dir l a = dir j a + dir m a := by
      intro a; have := hd a; have := hsame.coord a; omega
    have hj' := e.left (hsame.clone hi)
    have hv' := f.left (hsame.sym.clone hi.symm)
    rcases two_pairs hh' with ⟨a,_⟩|⟨a,_⟩|⟨_,b⟩
    · exact hv' a.spec
    · exact hj (same_if_ord hj' a.sym)
    · exact hl (same_if_ord hj' b.sym).symm
  · exact e.diff (dot_pos hh).1
  · have hsame := dot_pos hh
    have hh' : ∀ a, dir v a + dir l a = dir u a + dir j a := by
      intro a; have := hd a; have := hsame.coord a; omega
    rcases two_pairs hh' with ⟨a,b⟩|⟨a,_⟩|⟨a,b⟩
    · have := a.ch; have := b.ch; have := hsame.ch
      exact f.split b.spec a.spec (by omega)
    · exact f.diff a.1.symm
    · have him := same_if_ord (e.right (a.sym.clone hj)) hsame
      have hul := same_if_ord (f.right (a.clone hj.symm)) b.sym
      subst m l
      exact hj (pt_inj (by omega))

end GF8
end

section
open Finset
namespace GF8

lemma ch_one_spec {j : ℕ} (hj : ch j = 1) : j ∈ specials := by
  by_contra hn
  have ha := ordinary_atom hn
  simp only [specials,mem_insert,mem_singleton,not_or] at hn
  unfold ch flag mark at hj
  rw [ha] at hj
  unfold hue at hj
  split_ifs at hj <;> omega

lemma Edge.bound {i j : ℕ} (e : Edge i j) : ch i + ch j ≤ 1 := by
  have h0 := ch_bounds i
  have h1 := ch_bounds j
  by_contra hn
  exact e.split (ch_one_spec (by omega)) (ch_one_spec (by omega)) (by omega)

def tone (a : Fin 3) (j : ℕ) := flag (a.val+1) (mark j)
lemma tone_bounds (a : Fin 3) (j : ℕ) : 0 ≤ tone a j ∧ tone a j ≤ ch j := by
  unfold tone ch flag; split_ifs <;> omega

lemma pt_tone (a : Fin 3) (j : ℕ) : Dig (a.val+1) (pt j) (tone a j) 8 :=
  pt_low (by omega) j

lemma arc_charge (r : ℕ) (a : Fin 3) (j : ℕ) :
    Dig 0 (arc r a j) (-2 + ch (σ r a j) - ch j) 22 :=
  ((t_charge a).add (charge _)).sub (charge _)
lemma arc_tone (r : ℕ) (a : Fin 3) (j : ℕ) :
    Dig (a.val+1) (arc r a j) (-2 + tone a (σ r a j) - tone a j) 22 :=
  ((t_own a).add (pt_tone a _)).sub (pt_tone a _)

lemma arc_at_other (r : ℕ) {a b : Fin 3} (h : b ≠ a) (j : ℕ) :
    Dig (b.val+1) (arc r a j) (0 + tone b (σ r a j) - tone b j) 22 :=
  ((t_other h).add (pt_tone b _)).sub (pt_tone b _)

lemma arc_mismatch {r j : ℕ} (hr : 1000 ≤ r) (hj : j < r)
    {a b : Fin 3} (hne : a ≠ b) (l i : ℕ) :
    pt l + arc r a j ≠ pt i + t b := by
  intro h
  have ha := ((pt_tone a l).add (arc_tone r a j)).eq
    ((pt_tone a i).add (t_other hne)) h (by decide)
  have hb := ((pt_tone b l).add (arc_at_other r hne.symm j)).eq
    ((pt_tone b i).add (t_own b)) h (by decide)
  have hhi := (edge_of_sigma hr a hj).bound
  have hl := ch_bounds l
  have hi := ch_bounds i
  have h1 := tone_bounds a l
  have h2 := tone_bounds a (σ r a j)
  have h3 := tone_bounds a j
  have h4 := tone_bounds a i
  have h5 := tone_bounds b l
  have h6 := tone_bounds b (σ r a j)
  have h7 := tone_bounds b j
  have h8 := tone_bounds b i
  omega

lemma arc_opposite (r j : ℕ) (a b : Fin 3) (l i : ℕ) :
    pt l + arc r a j ≠ pt i + -t b := by
  intro h
  have hm := ((charge l).add (arc_charge r a j)).eq ((charge i).add (t_charge b).neg)
    h (by decide)
  have := ch_bounds l
  have := ch_bounds i
  have := ch_bounds (σ r a j)
  have := ch_bounds j
  omega

lemma arc_base {r j : ℕ} (hr : 1000 ≤ r) (hj : j < r) (a : Fin 3) :
    arc r a j ≠ t a := by
  intro h
  unfold arc at h
  exact sigma_ne hr a hj (pt_inj (by omega))

lemma arc_ne_neg (r j : ℕ) (a b : Fin 3) : arc r a j ≠ -t b := by
  intro he
  exact arc_opposite r j a b 0 0 (by rw [he])

lemma arc_diff {r j k : ℕ} (hr : 1000 ≤ r) (hj : j < r) {a b : Fin 3}
    (hne : a ≠ b) : arc r a j ≠ arc r b k := by
  intro he
  apply arc_mismatch hr hj hne k (σ r b k)
  rw [he, arc]
  ring

lemma arc_disjoint_sign (r j k : ℕ) (a b : Fin 3) : arc r a j ≠ -arc r b k := by
  intro he
  have hm := (arc_charge r a j).eq (arc_charge r b k).neg he (by decide)
  have := ch_bounds (σ r a j)
  have := ch_bounds (σ r b k)
  have := ch_bounds j
  have := ch_bounds k
  omega

lemma arc_center (r j : ℕ) (a : Fin 3) : arc r a j ≠ h ∧ arc r a j ≠ -h := by
  have := ch_bounds (σ r a j)
  have := ch_bounds j
  have hz := h_low (i := 0) (by decide)
  constructor
  · intro he
    have := (arc_charge r a j).eq hz he (by decide)
    omega
  · intro he
    have := (arc_charge r a j).eq hz.neg he (by decide)
    omega

lemma shifts_disj {r : ℕ} (hr : 1000 ≤ r) {a b : Fin 3} (hne : a ≠ b) :
    Disjoint (shifts r a) (shifts r b) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
  obtain ⟨k,_,hy⟩ := mem_biUnion.mp hy
  have h1 := arc_diff (k := k) hr (mem_range.mp hj) hne
  have h2 := arc_disjoint_sign r j k a b
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> omega

lemma shifts_center {r : ℕ} (_hr : 1000 ≤ r) (a : Fin 3) :
    Disjoint (shifts r a) ({h,-h} : Finset ℤ) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨j,_,hx⟩ := mem_biUnion.mp hx
  have := arc_center r j a
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> omega

lemma A_t {r : ℕ} (hr : 1000 ≤ r) (a : Fin 3) : A r a (t a) = -1 := by
  have neg : t a ∉ shifts r a := by
    intro hx
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    simp only [mem_insert,mem_singleton] at hx
    have hn := arc_base hr (mem_range.mp hj) a
    have ho := arc_ne_neg r j a a
    rcases hx with hx|hx <;> omega
  simp [A,ind,neg]

lemma A_arc {r : ℕ} (hr : 1000 ≤ r) (a : Fin 3) {i : ℕ} (hi : i < r) :
    A r a (arc r a i) = 1 := by
  have ha : arc r a i ∈ shifts r a :=
    mem_biUnion.mpr ⟨i,mem_range.mpr hi,by simp⟩
  simp [A,ind,ha,arc_base hr hi a,arc_ne_neg r i a a]

lemma avoid_hole_pos {r j l : ℕ} (hr : 1000 ≤ r) (hj : j < r) (hl : l ≠ j)
    (a b : Fin 3) (i : ℕ) : pt l + arc r a j ≠ pt i + t b := by
  by_cases h : a = b
  · subst b
    intro he
    unfold arc at he
    have hp : pt (σ r a j) + pt l = pt j + pt i := by omega
    exact hl (edge_pair (edge_of_sigma hr a hj) hp).2
  · exact arc_mismatch hr hj h l i

lemma avoid_hole_neg {r j l : ℕ} (hr : 1000 ≤ r) (hj : j < r) (a b : Fin 3)
    (hl : l ≠ σ r a j) (i : ℕ) : pt l - arc r a j ≠ pt i + -t b := by
  intro he
  by_cases h : a = b
  · subst b
    unfold arc at he
    have hp : pt j + pt l = pt (σ r a j) + pt i := by omega
    exact hl (edge_pair (edge_of_sigma hr a hj).sym hp).2
  · exact arc_mismatch hr hj h i l (by omega)

lemma repr_pair {r : ℕ} {z u : ℤ} (hz : z ∈ C r u ∪ C r (-u)) :
    ∃ i, z = pt i + u ∨ z = pt i + -u := by
  rcases mem_union.mp hz with hx|hx
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact ⟨i,Or.inl rfl⟩
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact ⟨i,Or.inr rfl⟩

lemma center_avoids (i l : ℕ) (a : Fin 3) {z : ℤ}
    (h1 : z = pt i + t a ∨ z = pt i + -t a)
    (h2 : z = pt l + h ∨ z = pt l + -h) : False := by
  have := ch_bounds i
  have := ch_bounds l
  have hx := h_low (i := 0) (by decide)
  rcases h1 with rfl|rfl <;> rcases h2 with he|he
  · have := ((charge i).add (t_charge a)).eq ((charge l).add hx) he (by decide)
    omega
  · have := ((charge i).add (t_charge a)).eq ((charge l).add hx.neg) he (by decide)
    omega
  · have := ((charge i).add (t_charge a).neg).eq ((charge l).add hx) he (by decide)
    omega
  · have := ((charge i).add (t_charge a).neg).eq ((charge l).add hx.neg) he (by decide)
    omega

lemma holes_disj {r : ℕ} (hr : 1000 ≤ r) : Disjoint (holes r) (E r) := by
  refine disjoint_left.mpr ?_
  intro z hh he
  obtain ⟨b,_,hh⟩ := mem_biUnion.mp hh
  obtain ⟨i,hi⟩ := repr_pair hh
  rcases mem_union.mp he with hcen | he
  · obtain ⟨l,hl⟩ := repr_pair hcen
    exact center_avoids i l b hi hl
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp he
  rcases mem_union.mp ha with hpos | hneg
  · obtain ⟨j,hj,hpos⟩ := mem_biUnion.mp hpos
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hpos
    rcases hi with hi|hi
    · exact avoid_hole_pos hr (mem_range.mp hj) (mem_erase.mp hl).1 a b i hi
    · exact arc_opposite r j a b l i hi
  · obtain ⟨j,hj,hneg⟩ := mem_biUnion.mp hneg
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hneg
    rcases hi with hi|hi
    · exact arc_opposite r j a b i l (by omega)
    · exact avoid_hole_neg hr (mem_range.mp hj) a b (mem_erase.mp hl).1 i hi

end GF8
end

section
open Finset
namespace GF8
namespace RowSum

variable {r : ℕ} {a : Fin 3} {z p q : ℤ}

private lemma clash {i j u v l m : ℕ} (e : Edge i j) (f : Edge u v)
    (hi : i ≠ u) (hj : j ≠ v)
    (h : pt i + pt v + pt l = pt u + pt j + pt m) : False := by
  by_cases hl : l = j
  · subst l
    exact hi (edge_pair (l := m) (m := i) f (by omega)).1.symm
  exact edge_rows e f hi hj hl h

private lemma mixed (r : ℕ) (a : Fin 3) (l m j u : ℕ) :
    pt l + arc r a j ≠ pt m - arc r a u := by
  intro he
  have hd (i : ℕ) : Dig 0 (arc r a i) (-2 + ch (σ r a i) - ch i) 22 :=
    ((t_charge a).add (charge _)).sub (charge i)
  have h := ((charge l).add (hd j)).eq ((charge m).sub (hd u)) he (by decide)
  have := ch_bounds l
  have := ch_bounds m
  have := ch_bounds j
  have := ch_bounds u
  have := ch_bounds (σ r a j)
  have := ch_bounds (σ r a u)
  omega

private lemma unique (hr : 1000 ≤ r) (hp : p ∈ P r) (hq : q ∈ P r)
    (hzp : z-p ∈ shifts r a) (hzq : z-q ∈ shifts r a) : p = q := by
  obtain ⟨l,_,rfl⟩ := mem_image.mp hp
  obtain ⟨m,_,rfl⟩ := mem_image.mp hq
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hzp
  obtain ⟨u,hu,hu'⟩ := mem_biUnion.mp hzq
  simp only [mem_insert,mem_singleton] at hj' hu'
  rw [mem_range] at hj hu
  have hpos (hne : j ≠ u) : σ r a j ≠ σ r a u := fun h => hne (sigma_inj a hj hu h)
  have e := edge_of_sigma hr a hj
  have f := edge_of_sigma hr a hu
  rcases hj' with hj'|hj' <;> rcases hu' with hu'|hu'
  · by_cases hne : j = u
    · subst u; omega
    unfold arc at hj' hu'
    exact False.elim (clash (l := l) (m := m) e f (hpos hne) hne (by omega))
  · exact False.elim (mixed r a l m j u (by omega))
  · exact False.elim (mixed r a m l u j (by omega))
  · by_cases hne : j = u
    · subst u; omega
    unfold arc at hj' hu'
    exact False.elim (clash (l := l) (m := m) e.sym f.sym hne (hpos hne) (by omega))

private lemma sum_ind {B U : Finset ℤ} (z : ℤ)
    (uniq : ∀ {p q : ℤ}, p ∈ B → q ∈ B → z-p ∈ U → z-q ∈ U → p = q) :
    ∑ p ∈ B, ind U (z-p) = if ∃ p ∈ B, z-p ∈ U then 1 else 0 := by
  split
  next h =>
    obtain ⟨p,hp,hu⟩ := h
    rw [sum_eq_single_of_mem p hp]
    · exact ite_eq_left hu
    · exact fun q hq hne => ite_eq_right fun h => hne (uniq hq hp h hu)
  next h =>
    exact sum_eq_zero fun p hp => ite_eq_right fun hu => h ⟨p,hp,hu⟩

private lemma hole_col {p : ℤ} (hp : p ∈ P r)
    (hu : z-p ∈ ({t a,-t a} : Finset ℤ)) : z ∈ holes r := by
  refine mem_biUnion.mpr ⟨a,mem_univ _,?_⟩
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with h|h
  · exact mem_union_left _ (mem_image.mpr ⟨p,hp,by omega⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨p,hp,by omega⟩)

private lemma lift_row (hr : 1000 ≤ r) :
    z ∈ W r a ∨ (∃ p ∈ P r, z-p ∈ ({t a,-t a} : Finset ℤ)) →
      ∃ p ∈ P r, z-p ∈ shifts r a := by
  rintro (hz|⟨p,hp,ht⟩)
  · rcases mem_union.mp hz with h|h
    · obtain ⟨j,hj,hh⟩ := mem_biUnion.mp h
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hh
      refine ⟨pt l,mem_image.mpr ⟨l,(mem_erase.mp hl).2,rfl⟩,mem_biUnion.mpr ⟨j,hj,?_⟩⟩
      simp
    · obtain ⟨j,hj,hh⟩ := mem_biUnion.mp h
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hh
      refine ⟨pt l,mem_image.mpr ⟨l,(mem_erase.mp hl).2,rfl⟩,mem_biUnion.mpr ⟨j,hj,?_⟩⟩
      simp only [mem_insert,mem_singleton]
      right; omega
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with h|h
    · obtain ⟨j,hj⟩ := (sigma_bij r hr a).2 ⟨i,mem_range.mp hi⟩
      have he : σ r a j = i := congrArg Fin.val hj
      refine ⟨pt j,mem_image.mpr ⟨_,mem_range.mpr j.isLt,rfl⟩,
        mem_biUnion.mpr ⟨_,mem_range.mpr j.isLt,?_⟩⟩
      rw [mem_insert,arc,he]
      left; omega
    · refine ⟨pt (σ r a i),mem_image.mpr ⟨_,mem_range.mpr (sigma_lt hr a i),rfl⟩,
        mem_biUnion.mpr ⟨_,hi,?_⟩⟩
      rw [mem_insert,mem_singleton,arc]
      right; omega

private lemma drop_row (hr : 1000 ≤ r) :
    (∃ p ∈ P r, z-p ∈ shifts r a) →
    z ∈ W r a ∨ (∃ p ∈ P r, z-p ∈ ({t a,-t a} : Finset ℤ)) := by
  rintro ⟨p,hp,hs⟩
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hp
  obtain ⟨j,hj,ha⟩ := mem_biUnion.mp hs
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with ha|ha
  · by_cases hn : l = j
    · subst l
      refine Or.inr ⟨pt (σ r a j),mem_image.mpr ⟨_,mem_range.mpr (sigma_lt hr a j),rfl⟩,?_⟩
      rw [mem_insert]
      left; unfold arc at ha; omega
    · exact Or.inl (mem_union_left _ (mem_biUnion.mpr ⟨j,hj,
        mem_image.mpr ⟨l,mem_erase.mpr ⟨hn,hl⟩,by omega⟩⟩))
  · by_cases hn : l = σ r a j
    · subst l
      refine Or.inr ⟨pt j,mem_image.mpr ⟨_,hj,rfl⟩,?_⟩
      rw [mem_insert,mem_singleton]
      right; unfold arc at ha; omega
    · exact Or.inl (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,
        mem_image.mpr ⟨l,mem_erase.mpr ⟨hn,hl⟩,by omega⟩⟩))

private lemma unique_hole (hr : 1000 ≤ r) (hp : p ∈ P r) (hq : q ∈ P r)
    (hu : z-p ∈ ({t a,-t a} : Finset ℤ)) (hv : z-q ∈ ({t a,-t a} : Finset ℤ)) : p = q := by
  simp only [mem_insert,mem_singleton] at hu hv
  exact (hole_unique hr hp hq ⟨a,hu⟩ ⟨a,hv⟩ (by omega)).1

end RowSum

lemma W_conv_aux {r : ℕ} (hr : 1000 ≤ r) (holes_disj : Disjoint (holes r) (E r))
    (a : Fin 3) (z : ℤ) : ind (W r a) z = ∑ p ∈ P r, A r a (z-p) := by
  have eq : (∃ p ∈ P r, z-p ∈ shifts r a) ↔
      z ∈ W r a ∨ (∃ p ∈ P r, z-p ∈ ({t a,-t a} : Finset ℤ)) :=
    ⟨RowSum.drop_row hr, RowSum.lift_row hr⟩
  unfold A
  rw [sum_sub_distrib,RowSum.sum_ind z (RowSum.unique hr),
    RowSum.sum_ind z (RowSum.unique_hole hr)]
  by_cases hz : z ∈ W r a
  · have no : ¬ ∃ p ∈ P r, z-p ∈ ({t a,-t a} : Finset ℤ) := by
      rintro ⟨p,hp,ht⟩
      exact disjoint_left.mp holes_disj (RowSum.hole_col hp ht)
        (mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,hz⟩))
    rw [ite_eq_left (eq.mpr (Or.inl hz)),ite_eq_right no,sub_zero]
    exact ite_eq_left hz
  · simp only [eq,hz,false_or,sub_self,ind,ite_false]

end GF8
end

section
open Finset
namespace GF8

lemma thin (r : ℕ) {d : ℤ} (hd : d ≠ 0) : ((P r).filter fun p => p+d ∈ P r).card ≤ 160 := by
  let F := (P r).filter fun p => p+d ∈ P r
  let S := specials.image pt
  have hs : (F ∩ S).card ≤ 20 := by
    apply (card_le_card inter_subset_right).trans
    exact card_image_le.trans (by decide +kernel : specials.card ≤ 20)
  have ho : (F \ S).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hfx,sx⟩ := mem_sdiff.mp hx
    obtain ⟨hfy,sy⟩ := mem_sdiff.mp hy
    obtain ⟨px,qx⟩ := mem_filter.mp hfx
    obtain ⟨py,qy⟩ := mem_filter.mp hfy
    obtain ⟨i,_,rfl⟩ := mem_image.mp px
    obtain ⟨j,_,rfl⟩ := mem_image.mp py
    obtain ⟨u,_,hu⟩ := mem_image.mp qx
    obtain ⟨v,_,hv⟩ := mem_image.mp qy
    have ni : i ∉ specials := fun hi => sx (mem_image_of_mem pt hi)
    have h : pt i + pt v = pt u + pt j := by omega
    have eq (a : ℕ) := ((dig_dir a i).add (dig_dir a v)).eq
      ((dig_dir a u).add (dig_dir a j)) h (by decide)
    rcases two_pairs eq with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩
    · exact (ni a.spec).elim
    · have hi := same_if_ord ni a
      subst u
      omega
    · exact congrArg pt (same_if_ord ni a)
  change F.card ≤ 160
  have := card_sdiff_add_card_inter F S
  omega

lemma central_card {r : ℕ} (hr : 1000 ≤ r) : (C r h ∩ C r (-h)).card = 2 := by
  have ha : pt 200 = 0 - seed 50 := rfl
  have hb : pt 230 = 2*h - seed 50 := rfl
  have hc : pt 320 = 0 - seed 100 := rfl
  have hd : pt 350 = 2*h - seed 100 := rfl
  have hp := h_pos
  have e : C r h ∩ C r (-h) = {pt 200 + h,pt 320 + h} := by
    ext z
    simp only [mem_inter,C,P,mem_image,mem_range,mem_insert,mem_singleton]
    constructor
    · rintro ⟨⟨_,⟨i,_,rfl⟩,e1⟩,⟨_,⟨j,_,rfl⟩,e2⟩⟩
      have hn : i ≠ j := by intro hij; subst j; omega
      have he : pt i + h = pt j + -h := e1.trans e2.symm
      have hsame : Same i j := by
        apply same_of_dir
        intro a
        have he' := ((dig_dir a i).add (dig_h a)).eq
          ((dig_dir a j).add (dig_h a).neg) he (by decide)
        omega
      rcases same_clone hsame hn with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega
    · rintro (rfl|rfl)
      · exact ⟨⟨_,⟨200,by omega,rfl⟩,rfl⟩,⟨_,⟨230,by omega,rfl⟩,by omega⟩⟩
      · exact ⟨⟨_,⟨320,by omega,rfl⟩,rfl⟩,⟨_,⟨350,by omega,rfl⟩,by omega⟩⟩
  rw [e]
  have hn : pt 200 + h ≠ pt 320 + h := by
    intro e
    exact (by decide : 200 ≠ (320:ℕ)) (pt_inj (add_right_cancel e))
  simp [hn]

end GF8
end

section
open Finset
namespace GF8
namespace Triple

private def score (a : Fin 3) (l i j : ℕ) (neg : Bool) (d : ℕ) : ℤ :=
  let z := -(2 * flag d a.val) + flag d i - flag d j
  if neg then flag d l - z else flag d l + z

private abbrev Profile := (ℤ × ℤ × ℤ) × Bool

private def profile (a : Fin 3) (l i j : ℕ) (neg : Bool) : Profile :=
  let f := score a l i j neg
  ((f 1,f 2,f 3), decide (neg = false ∧ l = a.val ∧ i = a.val ∧ j = 3))

private def colors : List ℕ := [0,1,2,3]

private def profiles (a : Fin 3) : List Profile :=
  colors.flatMap fun l => colors.flatMap fun i =>
    (if i = 3 then colors else [3]).flatMap fun j =>
      [profile a l i j false, profile a l i j true]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private lemma joint :
    ((profiles 0).all fun u => (profiles 1).all fun v =>
      if u.1 = v.1 then (profiles 2).all fun w =>
        if u.1 = w.1 then u.2 && v.2 && w.2 else true
      else true) = true := by
  decide +kernel

private lemma small (n : ℕ) : mark n ∈ colors := by
  have := hue_bound (atom n)
  simp only [colors,mark,List.mem_cons,List.not_mem_nil,or_false]
  omega

private lemma untagged {n : ℕ} (hn : n < 9) : mark n = 3 := by
  interval_cases n <;> decide

private lemma tag_large {n : ℕ} (hn : 501 ≤ n) : mark n = 3 := by
  have he : atom n = n := by have := atom_bound n; omega
  unfold mark hue
  rw [he]
  split_ifs <;> omega

private lemma unwrapped {r j : ℕ} (hr : 1000 ≤ r) (hj : j < r) (a : Fin 3)
    (hm : mark (σ r a j) ≠ 3) : j < 501 ∧ σ r a j = j+step a := by
  have hstep := step_le a
  rcases sigma_mod hr a hj with he | he
  · exact ⟨by by_contra! hn; exact hm (tag_large (by omega)),he⟩
  · exact False.elim (hm (untagged (by omega)))

set_option maxHeartbeats 2000000 in
private lemma tags :
    ((List.range 501).all fun j =>
      let u := mark (j+5)
      let v := mark (j+7)
      let w := mark (j+9)
      decide ((u = 3 ∨ v = 3 ∨ w = 3) ∧ (mark j = 3 ∨ (u = 3 ∧ v = 3 ∧ w = 3)))) = true := by
  decide +kernel

private lemma disjoint_tags {r j : ℕ} (hr : 1000 ≤ r) (hj : j < r) (a : Fin 3)
    (hm : mark (σ r a j) ≠ 3) : mark j = 3 := by
  obtain ⟨hb,he⟩ := unwrapped hr hj a hm
  have hh := of_decide_eq_true (List.all_eq_true.mp tags j (List.mem_range.mpr hb))
  rcases hh.2 with h|⟨h₀,h₁,h₂⟩
  · exact h
  · rw [he] at hm
    fin_cases a
    · exact False.elim (hm h₀)
    · exact False.elim (hm h₁)
    · exact False.elim (hm h₂)

private def Positive (r : ℕ) (a : Fin 3) (z : ℤ) : Prop :=
  ∃ j l, j < r ∧ z = pt l + arc r a j ∧ mark l = a.val ∧
    mark (σ r a j) = a.val ∧ mark j = 3

private def Records (z : ℤ) (w : Profile) : Prop :=
  Dig 1 z w.1.1 30 ∧ Dig 2 z w.1.2.1 30 ∧ Dig 3 z w.1.2.2 30

private lemma data {r j : ℕ} (hr : 1000 ≤ r) (a : Fin 3) (l : ℕ) (hj : j < r)
    (s : Bool) :
    profile a (mark l) (mark (σ r a j)) (mark j) s ∈ profiles a := by
  refine List.mem_flatMap.mpr ⟨_,small l,List.mem_flatMap.mpr ⟨_,small (σ r a j),
    List.mem_flatMap.mpr ⟨mark j,?_,?_⟩⟩⟩
  · split
    · exact small j
    next h => simp [disjoint_tags hr hj a h]
  · cases s <;> simp

private lemma arc_low {i : ℕ} (hi : i ≤ 3) (r : ℕ) (a : Fin 3) (j : ℕ) :
    Dig i (arc r a j) (-(2*flag i a.val) + flag i (mark (σ r a j)) - flag i (mark j)) 22 :=
  ((t_low hi a).add (pt_low hi _)).sub (pt_low hi _)

private lemma extract {r : ℕ} (hr : 1000 ≤ r) {z : ℤ} {a : Fin 3} (h : z ∈ W r a) :
    ∃ w ∈ profiles a, Records z w ∧ (w.2 = true → Positive r a z) := by
  rcases mem_union.mp h with h|h
  · obtain ⟨j,hj,hs⟩ := mem_biUnion.mp h
    obtain ⟨l,_,rfl⟩ := mem_image.mp hs
    refine ⟨_,data hr a l (mem_range.mp hj) false,⟨?_,?_,?_⟩,?_⟩
    · exact (pt_low (i := 1) (by decide) l).add (arc_low (by decide) r a j)
    · exact (pt_low (i := 2) (by decide) l).add (arc_low (by decide) r a j)
    · exact (pt_low (i := 3) (by decide) l).add (arc_low (by decide) r a j)
    · intro hx
      exact ⟨j,l,mem_range.mp hj,rfl,(of_decide_eq_true hx).2⟩
  · obtain ⟨j,hj,hs⟩ := mem_biUnion.mp h
    obtain ⟨l,_,rfl⟩ := mem_image.mp hs
    refine ⟨_,data hr a l (mem_range.mp hj) true,⟨?_,?_,?_⟩,?_⟩
    · exact (pt_low (i := 1) (by decide) l).sub (arc_low (by decide) r a j)
    · exact (pt_low (i := 2) (by decide) l).sub (arc_low (by decide) r a j)
    · exact (pt_low (i := 3) (by decide) l).sub (arc_low (by decide) r a j)
    · simp [profile]

private lemma same {z : ℤ} {u v : Profile} (hu : Records z u) (hv : Records z v) : u.1 = v.1 :=
  Prod.ext (hu.1.eq hv.1 rfl (by decide))
    (Prod.ext (hu.2.1.eq hv.2.1 rfl (by decide)) (hu.2.2.eq hv.2.2 rfl (by decide)))

private lemma triple_pos {r : ℕ} (hr : 1000 ≤ r) {z : ℤ}
    (h0 : z ∈ W r 0) (h1 : z ∈ W r 1) (h2 : z ∈ W r 2) :
    Positive r 0 z ∧ Positive r 1 z ∧ Positive r 2 z := by
  obtain ⟨u,hu,du,pu⟩ := extract hr h0
  obtain ⟨v,hv,dv,pv⟩ := extract hr h1
  obtain ⟨w,hw,dw,pw⟩ := extract hr h2
  have e := List.all_eq_true.mp (List.all_eq_true.mp joint u hu) v hv
  rw [ite_eq_left (same du dv)] at e
  have e' := List.all_eq_true.mp e w hw
  rw [ite_eq_left (same du dw),Bool.and_eq_true,Bool.and_eq_true] at e'
  exact ⟨pu e'.1.1,pv e'.1.2,pw e'.2⟩

private lemma other {i j : ℕ} (hne : mark i ≠ mark j) : dir j (atom i) = 0 :=
  ite_eq_right fun he => hne (congrArg hue he)

private lemma zero_at {r : ℕ} {z : ℤ} {a b : Fin 3} {i : ℕ}
    (hb : Positive r b z) (hab : a ≠ b) (hi : mark i = a.val) :
    Dig (atom i+8) z 0 30 := by
  obtain ⟨j,l,_,rfl,hl,hh,hj⟩ := hb
  have ne : a.val ≠ b.val := fun e => hab (Fin.ext e)
  have dj := other (show mark i ≠ mark j by omega)
  have dl := other (show mark i ≠ mark l by omega)
  have dh := other (show mark i ≠ mark (σ r b j) by omega)
  have h := (dig_dir (atom i) l).add
    (((dig_t (atom i) b).add (dig_dir (atom i) (σ r b j))).sub (dig_dir (atom i) j))
  rw [dj,dl,dh] at h
  exact h

private lemma col_offset {i : ℕ} {a : Fin 3} (hi : mark i = a.val) : offset i = delta a.val := by
  have hn : i ≠ 230 ∧ i ≠ 350 := by
    constructor
    · rintro rfl
      have he : mark 230 = 3 := rfl
      omega
    · rintro rfl
      have he : mark 350 = 3 := rfl
      omega
  simp [offset,hn.1,hn.2,show hue (atom i) = a.val from hi,a.isLt]

private lemma mirror {l i : ℕ} {a : Fin 3} (hl : mark l = a.val) (hi : mark i = a.val)
    (he : dir l (atom i) + dir i (atom i) = 0) : pt l + pt i = delta a.val := by
  simp only [dir,ite_true] at he
  split at he
  next h =>
    by_cases h₁ : atom l = l
    · have h₂ : atom i ≠ i := by intro e; simp [pol,h₁,e] at he
      rw [pt,ite_eq_left h₁,pt,ite_eq_right h₂,col_offset hi,h,h₁]
      omega
    · have h₂ : atom i = i := by by_contra hn; simp [pol,h₁,hn] at he
      rw [pt,ite_eq_right h₁,pt,ite_eq_left h₂,col_offset hl,← h,h₂]
      omega
  next => have := pol_cases i; omega

private lemma find_tail {r : ℕ} {z : ℤ} {a b : Fin 3} (ha : Positive r a z)
    (hb : Positive r b z) (hab : a ≠ b) :
    ∃ j < r, z = h - pt j ∧ mark (σ r a j) = a.val := by
  obtain ⟨j,l,hj,ez,hl,hi,hj'⟩ := ha
  let i := σ r a j
  have hd := (dig_dir (atom i) l).add
    (((dig_t (atom i) a).add (dig_dir (atom i) i)).sub (dig_dir (atom i) j))
  have e := hd.eq (zero_at hb hab hi) ez.symm (by decide)
  have dj := other (show mark i ≠ mark j by unfold i; omega)
  rw [dj,zero_add,sub_zero] at e
  have hmir := mirror hl hi e
  refine ⟨j,hj,?_,hi⟩
  rw [ez,arc,t]
  omega

private lemma impossible {r : ℕ} (hr : 1000 ≤ r) {z : ℤ}
    (h0 : z ∈ W r 0) (h1 : z ∈ W r 1) (h2 : z ∈ W r 2) : False := by
  obtain ⟨u,v,w⟩ := triple_pos hr h0 h1 h2
  obtain ⟨j,hj,h₀,m₀⟩ := find_tail u v (by decide)
  obtain ⟨k,_,h₁,m₁⟩ := find_tail v w (by decide)
  obtain ⟨l,_,h₂,m₂⟩ := find_tail w u (by decide)
  have jk := pt_inj (show pt k = pt j by omega)
  have jl := pt_inj (show pt l = pt j by omega)
  subst k l
  obtain ⟨hb,e₀⟩ := unwrapped hr hj 0 (by rw [m₀]; decide)
  have e₁ := (unwrapped hr hj 1 (by rw [m₁]; decide)).2
  have e₂ := (unwrapped hr hj 2 (by rw [m₂]; decide)).2
  rw [e₀] at m₀
  rw [e₁] at m₁
  rw [e₂] at m₂
  have hh := of_decide_eq_true (List.all_eq_true.mp tags j (List.mem_range.mpr hb))
  rcases hh.1 with h|h|h
  · exact (by decide : (0 : Fin 3).val ≠ 3) (m₀.symm.trans h)
  · exact (by decide : (1 : Fin 3).val ≠ 3) (m₁.symm.trans h)
  · exact (by decide : (2 : Fin 3).val ≠ 3) (m₂.symm.trans h)

end Triple

lemma no_triple {r : ℕ} (hr : 1000 ≤ r) {z : ℤ}
    (h0 : z ∈ W r 0) (h1 : z ∈ W r 1) (h2 : z ∈ W r 2) : False :=
  Triple.impossible hr h0 h1 h2

end GF8
end

section
open Finset
namespace GF8

private lemma row_point {r : ℕ} (hr : 1000 ≤ r) (a : Fin 3) (j l : ℕ)
    (hjl : j ≤ 150 ∧ 200 ≤ l ∧ l ≤ 500)
    (he : pt l + (t a + pt (j+step a) - pt j) = h-pt j) :
    h-pt j ∈ W r a := by
  have hs : σ r a j = j+step a := Nat.mod_eq_of_lt (by have := step_le a; omega)
  exact mem_union_left _ (mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),
    mem_image.mpr ⟨l,mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩,by rw [arc,hs,he]⟩⟩)

private lemma center_point {r : ℕ} (hr : 1000 ≤ r) (j u v : ℕ)
    (h : u ≤ 500 ∧ v ≤ 500)
    (he : pt u + GF8.h = GF8.h-pt j ∧ pt v + -GF8.h = GF8.h-pt j) :
    GF8.h-pt j ∈ C r GF8.h ∧ GF8.h-pt j ∈ C r (-GF8.h) :=
  ⟨mem_image.mpr ⟨pt u,mem_image.mpr ⟨u,mem_range.mpr (by omega),rfl⟩,he.1⟩,
    mem_image.mpr ⟨pt v,mem_image.mpr ⟨v,mem_range.mpr (by omega),rfl⟩,he.2⟩⟩

lemma meet_center {r : ℕ} (hr : 1000 ≤ r) (a : Fin 3) :
    ∃ z, z ∈ W r a ∧ z ∈ C r h ∧ z ∈ C r (-h) := by
  have c₀ := center_point hr 50 200 230 (by decide) (by decide +kernel)
  have c₁ := center_point hr 100 320 350 (by decide) (by decide +kernel)
  fin_cases a
  · exact ⟨_,row_point hr 0 50 260 (by decide) (by decide +kernel),c₀⟩
  · exact ⟨_,row_point hr 1 50 290 (by decide) (by decide +kernel),c₀⟩
  · exact ⟨_,row_point hr 2 100 410 (by decide) (by decide +kernel),c₁⟩

lemma meet_W {r : ℕ} (hr : 1000 ≤ r) (a b : Fin 3) :
    ∃ z, z ∈ W r a ∧ z ∈ W r b := by
  have h₀ := row_point hr 0 50 260 (by decide) (by decide +kernel)
  have h₁ := row_point hr 1 50 290 (by decide) (by decide +kernel)
  have h₂ := row_point hr 1 100 380 (by decide) (by decide +kernel)
  have h₃ := row_point hr 2 100 410 (by decide) (by decide +kernel)
  have h₄ := row_point hr 2 150 470 (by decide) (by decide +kernel)
  have h₅ := row_point hr 0 150 500 (by decide) (by decide +kernel)
  fin_cases a <;> fin_cases b
  · exact ⟨_,h₀,h₀⟩
  · exact ⟨_,h₀,h₁⟩
  · exact ⟨_,h₅,h₄⟩
  · exact ⟨_,h₁,h₀⟩
  · exact ⟨_,h₁,h₁⟩
  · exact ⟨_,h₂,h₃⟩
  · exact ⟨_,h₄,h₅⟩
  · exact ⟨_,h₃,h₂⟩
  · exact ⟨_,h₃,h₃⟩

end GF8
end

section
open Finset
namespace GF8

lemma W_conv {r : ℕ} (hr : 1000 ≤ r) (a : Fin 3) (z : ℤ) :
    ind (W r a) z = ∑ p ∈ P r, A r a (z-p) :=
  W_conv_aux hr (holes_disj hr) a z

end GF8
end

section
open Finset
open scoped Classical
noncomputable section
namespace GF8

lemma corr_conv (r : ℕ) (c : ℤ → ℝ) (hc : ∀ v, c (-v) = c v) :
    Corr r (fun z => ∑ p ∈ P r, c (z-p)) := by
  intro y
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [show -y+p-q = -(y+q-p) by omega,hc]

namespace Marker

lemma memC {r : ℕ} {s z : ℤ} : z ∈ C r s ↔ z-s ∈ P r := by
  constructor
  · intro hz
    obtain ⟨p,hp,h⟩ := mem_image.mp hz
    rwa [←h,add_sub_cancel_right]
  · intro hp
    exact mem_image.mpr ⟨z-s,hp,by omega⟩

lemma shift_sum (r : ℕ) (s z : ℤ) :
    ind (C r s) z = ∑ p ∈ P r, if z-p = s then (1:ℝ) else 0 := by
  simp only [ind,memC]
  have hf (p : ℤ) : z-p=s ↔ z-s=p := by omega
  simp only [hf,sum_ite_eq]

def twin (s y : ℤ) : ℝ :=
  (if y = s then 1 else 0) + (if y = -s then 1 else 0)

lemma twin_even (s y : ℤ) : twin s (-y) = twin s y := by
  unfold twin
  simp only [neg_eq_iff_eq_neg,neg_neg]
  rw [add_comm]

lemma cen_eq (r : ℕ) (z : ℤ) :
    cen r z = ∑ p ∈ P r, twin h (z-p) := by
  simp only [cen,twin,sum_add_distrib,shift_sum]

lemma shift_neg {r : ℕ} {a : Fin 3} {v : ℤ} (hv : v ∈ shifts r a) :
    -v ∈ shifts r a := by
  obtain ⟨j,hj,hm⟩ := mem_biUnion.mp hv
  refine mem_biUnion.mpr ⟨j,hj,?_⟩
  simp only [mem_insert,mem_singleton] at hm ⊢
  rcases hm with rfl|rfl <;> simp

lemma shift_neg_iff {r : ℕ} {a : Fin 3} {v : ℤ} :
    -v ∈ shifts r a ↔ v ∈ shifts r a :=
  ⟨fun h => by simpa using shift_neg h,shift_neg⟩

lemma negV {r : ℕ} {v : ℤ} (hv : v ∈ V r) : -v ∈ V r := by
  rcases mem_union.mp hv with hm|hm
  · apply mem_union_left
    simp only [mem_insert,mem_singleton] at hm ⊢
    rcases hm with rfl|rfl <;> simp
  · obtain ⟨a,ha,h⟩ := mem_biUnion.mp hm
    exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,shift_neg h⟩)

lemma evenA (r : ℕ) (a : Fin 3) (v : ℤ) : A r a (-v) = A r a v := by
  unfold A ind
  simp only [shift_neg_iff,mem_insert,mem_singleton,neg_eq_iff_eq_neg,neg_neg]
  simp only [or_comm]

end Marker

lemma corr_cen (r : ℕ) : Corr r (cen r) := by
  rw [funext (Marker.cen_eq r)]
  exact corr_conv r _ (Marker.twin_even h)

namespace Marker

structure Geometry (r : ℕ) (far : ℕ → ℤ → Prop) : Prop where
  present : ∀ {a z}, far a z → pt a ∈ P r
  findV : ∀ {v}, v ∈ V r → ∃ a, far a v
  findE : ∀ {z y}, z ∈ E r → y ∈ E r → ∃ a, far a z ∧ far a y
  marked : ∀ {v a}, v ∈ V r → far a v → pt a + v ∈ E r
  unique : ∀ {v a p}, v ∈ V r → far a v → p ∈ P r → pt a + v - p ∈ V r → p = pt a
  lhs : ∀ {z a p}, z ∈ E r → far a z → p ∈ P r → z - pt a + p ∈ E r → p = pt a
  rhs : ∀ {z a p}, z ∈ E r → far a z → p ∈ P r → pt a - z + p ∈ E r → z - p ∈ V r
  move : ∀ {z a p}, z ∈ E r → far a z → p ∈ P r → z - p ∈ V r → far a (p-z)

variable {r : ℕ} {far : ℕ → ℤ → Prop}

private lemma at_mark (g : Geometry r far) {w : ℤ → ℝ} (hs : ∀ z ∉ E r, w z = 0)
    (hc : Corr r w) {z : ℤ} (hz : z ∈ E r) {a : ℕ} (ha : far a z) :
    w z = ∑ p ∈ P r, w (pt a-z+p) := by
  have h := hc (z-pt a)
  rw [neg_sub,sum_eq_single_of_mem (pt a) (g.present ha),sub_add_cancel] at h
  · exact h
  · intro b hb hn
    exact hs _ fun hh => hn (g.lhs hz ha hb hh)

private lemma couple (g : Geometry r far) {w : ℤ → ℝ} (hs : ∀ z ∉ E r, w z = 0)
    (hc : Corr r w) {v : ℤ} (hv : v ∈ V r) {a b : ℕ} (ha : far a v)
    (hb : far b (pt a + v)) : w (pt a+v) = w (pt b-v) := by
  have hz := g.marked hv ha
  rw [at_mark g hs hc hz hb,sum_eq_single_of_mem (pt a) (g.present ha)]
  · congr 1
    omega
  · intro p hp hne
    exact hs _ fun hh => hne (g.unique hv ha hp (g.rhs hz hb hp hh))

private lemma same_mark (g : Geometry r far) {w : ℤ → ℝ} (hs : ∀ z ∉ E r, w z = 0)
    (hc : Corr r w) {v : ℤ} (hv : v ∈ V r) {a b : ℕ} (ha : far a v)
    (hb : far b v) : w (pt a+v) = w (pt b+v) := by
  obtain ⟨d,hd,hd'⟩ := g.findE (g.marked hv ha) (g.marked hv hb)
  exact (couple g hs hc hv ha hd).trans (couple g hs hc hv hb hd').symm

lemma read (g : Geometry r far) {w : ℤ → ℝ} (hs : ∀ z ∉ E r, w z = 0)
    (hc : Corr r w) :
    ∃ c : ℤ → ℝ, (∀ v ∉ V r, c v = 0) ∧ (∀ v, c (-v) = c v) ∧
      (∀ v ∈ V r, ∃ z ∈ E r, c v = w z) ∧
      (∀ z ∈ E r, w z = ∑ p ∈ P r, c (z-p)) := by
  classical
  let g₀ (v : ℤ) := if hv : v ∈ V r then (g.findV hv).choose else 0
  have hf (v : ℤ) (hv : v ∈ V r) : far (g₀ v) v := by
    unfold g₀
    rw [dite_eq_left hv]
    exact (g.findV hv).choose_spec
  let c (v : ℤ) := if v ∈ V r then w (pt (g₀ v)+v) else 0
  have at_c {v : ℤ} (hv : v ∈ V r) {a : ℕ} (ha : far a v) : c v = w (pt a+v) := by
    unfold c
    rw [ite_eq_left hv]
    exact same_mark g hs hc hv (hf v hv) ha
  have off : ∀ v ∉ V r, c v = 0 := fun _ h => ite_eq_right h
  have even : ∀ v, c (-v) = c v := by
    intro v
    by_cases hv : v ∈ V r
    · have ha := hf v hv
      have hz := g.marked hv ha
      obtain ⟨b,hb,_⟩ := g.findE hz hz
      have hfar : far b (-v) := by
        have hmv := g.move hz hb (g.present ha)
          (show pt (g₀ v)+v-pt (g₀ v) ∈ V r by simpa using hv)
        rwa [show pt (g₀ v)-(pt (g₀ v)+v) = -v by omega] at hmv
      rw [at_c (negV hv) hfar,at_c hv ha,couple g hs hc hv ha hb]
      exact congrArg w (by omega)
    · have hn : -v ∉ V r := fun hn => hv (by simpa using negV hn)
      rw [off _ hv,off _ hn]
  refine ⟨c,off,even,?_,?_⟩
  · exact fun v hv => ⟨_,g.marked hv (hf v hv),at_c hv (hf v hv)⟩
  intro z hz
  obtain ⟨a,ha,_⟩ := g.findE hz hz
  rw [at_mark g hs hc hz ha]
  refine sum_congr rfl fun p hp => ?_
  by_cases hv : z-p ∈ V r
  · have hn : p-z ∈ V r := by rw [←neg_sub]; exact negV hv
    rw [←even (z-p),neg_sub,at_c hn (g.move hz ha hp hv)]
    congr 1
    omega
  · rw [off _ hv]
    exact hs _ fun hm => hv (g.rhs hz ha hp hm)

end Marker
end GF8
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace GF8.Marker

variable {r i j l a : ℕ} {v p z s : ℤ}

def Tag (s : ℤ) : Prop := ∃ α, s = t α ∨ s = -t α

lemma Tag.neg (hs : Tag s) : Tag (-s) := by
  obtain ⟨α,hα⟩ := hs
  refine ⟨α,?_⟩
  rcases hα with rfl | rfl <;> simp

lemma Tag.dig (hs : Tag s) (i : ℕ) : Dig (i+8) s 0 6 := by
  obtain ⟨α,rfl|rfl⟩ := hs
  · exact dig_t i α
  · simpa only [neg_zero] using (dig_t i α).neg

lemma memP (hi : i < r) : pt i ∈ P r :=
  mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩

lemma memHole (hp : p ∈ P r) (hs : Tag s) : p+s ∈ holes r := by
  obtain ⟨α,hα⟩ := hs
  refine mem_biUnion.mpr ⟨α,mem_univ _,mem_union.mpr ?_⟩
  rcases hα with rfl|rfl
  · exact .inl (mem_image.mpr ⟨p,hp,rfl⟩)
  · exact .inr (mem_image.mpr ⟨p,hp,rfl⟩)

lemma repHole (hz : z ∈ holes r) : ∃ i < r, ∃ s, Tag s ∧ z = pt i + s := by
  obtain ⟨α,_,hα⟩ := mem_biUnion.mp hz
  rcases mem_union.mp hα with hm|hm <;>
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm <;>
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  · exact ⟨j,mem_range.mp hj,_,⟨α,.inl rfl⟩,rfl⟩
  · exact ⟨j,mem_range.mp hj,_,⟨α,.inr rfl⟩,rfl⟩

lemma memShift (hi : i < r) (α : Fin 3) : arc r α i ∈ shifts r α :=
  mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_insert_self ..⟩

lemma inV {α : Fin 3} (hv : v ∈ shifts r α) : v ∈ V r :=
  mem_union_right _ (mem_biUnion.mpr ⟨α,mem_univ _,hv⟩)

lemma cenV (hv : v = h ∨ v = -h) : v ∈ V r :=
  mem_union_left _ (by simpa only [mem_insert,mem_singleton] using hv)

lemma cenE (hp : p ∈ P r) (hv : v = h ∨ v = -h) : p+v ∈ E r := by
  apply mem_union_left
  rcases hv with rfl|rfl
  · exact mem_union_left _ (mem_image.mpr ⟨p,hp,rfl⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨p,hp,rfl⟩)

lemma Wrep {α : Fin 3} (hz : z ∈ W r α) :
    ∃ l < r, ∃ v ∈ shifts r α, z = pt l+v := by
  rcases mem_union.mp hz with hm|hm <;>
    obtain ⟨j,hj,hh⟩ := mem_biUnion.mp hm <;>
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hh
  · exact ⟨l,mem_range.mp (mem_erase.mp hl).2,_,memShift (mem_range.mp hj) α,rfl⟩
  · exact ⟨l,mem_range.mp (mem_erase.mp hl).2,_,shift_neg (memShift (mem_range.mp hj) α),
      sub_eq_add_neg ..⟩

lemma Erep (hz : z ∈ E r) : ∃ l < r, ∃ v ∈ V r, z = pt l+v := by
  rcases mem_union.mp hz with hm|hm
  · rcases mem_union.mp hm with hh|hh <;>
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hh <;>
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    · exact ⟨j,mem_range.mp hj,_,cenV (.inl rfl),rfl⟩
    · exact ⟨j,mem_range.mp hj,_,cenV (.inr rfl),rfl⟩
  · obtain ⟨α,_,hh⟩ := mem_biUnion.mp hm
    obtain ⟨l,hl,v,hv,he⟩ := Wrep hh
    exact ⟨l,hl,v,inV hv,he⟩

def Near (a i : ℕ) : Prop := a ≤ i+9 ∧ i ≤ a+9

structure Line (r : ℕ) (s : ℤ) (i j : ℕ) : Prop where
  tag : Tag s
  hi : i < r
  hj : j < r
  ne : i ≠ j
  near : ∀ a, 520 ≤ a → a+10 < r → i = a ∨ j = a → Near a i ∧ Near a j
  place : ∀ l < r, l ≠ j → pt l + (s + pt i - pt j) ∈ E r

lemma sigmaStep (hr : 1000 ≤ r) (α : Fin 3) (hj : j < r) :
    σ r α j ≠ j ∧ ∀ a, 520 ≤ a → a+10 < r → σ r α j = a ∨ j = a →
      Near a (σ r α j) ∧ Near a j := by
  have hb : 5 ≤ step α ∧ step α ≤ 9 := by unfold step; omega
  have hs : σ r α j = j + step α ∨ σ r α j + r = j + step α := by
    unfold σ
    by_cases hlt : j+step α < r
    · exact .inl (Nat.mod_eq_of_lt hlt)
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
  refine ⟨by omega,?_⟩
  intro a ha hb he
  unfold Near
  omega

lemma splitV (hr : 1000 ≤ r) (hv : v ∈ V r) :
    (v=h ∨ v= -h) ∨ ∃ s i j, Line r s i j ∧ v=s+pt i-pt j := by
  rcases mem_union.mp hv with hm|hm
  · exact .inl (by simpa only [mem_insert,mem_singleton] using hm)
  obtain ⟨α,_,hw⟩ := mem_biUnion.mp hm
  obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hw
  have ht := mem_range.mp hj
  obtain ⟨hn,hs⟩ := sigmaStep hr α ht
  simp only [mem_insert,mem_singleton] at hv
  right
  rcases hv with rfl|rfl
  · refine ⟨t α,σ r α j,j,⟨⟨α,.inl rfl⟩,sigma_lt hr _ _,ht,hn,hs,?_⟩,rfl⟩
    intro l hl hl'
    exact mem_union_right _ (mem_biUnion.mpr ⟨α,mem_univ _,
      mem_union_left _ (mem_biUnion.mpr ⟨j,hj,mem_image.mpr
        ⟨l,mem_erase.mpr ⟨hl',mem_range.mpr hl⟩,rfl⟩⟩)⟩)
  · refine ⟨-t α,j,σ r α j,⟨⟨α,.inr rfl⟩,ht,sigma_lt hr _ _,Ne.symm hn,?_,?_⟩,?_⟩
    · exact fun a ha hb he => (hs a ha hb he.symm).symm
    · intro l hl hl'
      exact mem_union_right _ (mem_biUnion.mpr ⟨α,mem_univ _,
        mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_image.mpr
          ⟨l,mem_erase.mpr ⟨hl',mem_range.mpr hl⟩,by unfold arc; omega⟩⟩)⟩)
    · unfold arc
      omega

lemma digC (hv : v=h ∨ v= -h) (i : ℕ) : Dig (i+8) v 0 22 := by
  rcases hv with rfl|rfl
  · exact (dig_h _).weaken (by decide)
  · simpa only [neg_zero] using (dig_h i).neg.weaken (n:=22) (by decide)

lemma Line.dig (hl : Line r s i j) {b : ℕ} (hb : 501 ≤ b) :
    Dig (b+8) (s+pt i-pt j) ((if b=i then 1 else 0)-(if b=j then 1 else 0)) 22 := by
  simpa only [zero_add] using ((hl.tag.dig b).add (dig_pt hb i)).sub (dig_pt hb j)

lemma Vdig (hr : 1000 ≤ r) (hv : v ∈ V r) (hi : 501 ≤ i) :
    ∃ c, Dig (i+8) v c 22 := by
  rcases splitV hr hv with hm|⟨s,i,j,hl,rfl⟩
  · exact ⟨_,digC hm _⟩
  · exact ⟨_,hl.dig hi⟩

end GF8.Marker
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace GF8.Marker

variable {r i j l a : ℕ} {v p z s : ℤ}

def Far (r a : ℕ) (z : ℤ) : Prop :=
  520 ≤ a ∧ a+10 < r ∧ ∀ i, Near a i → Dig (i+8) z 0 64

lemma Far.lt (ha : Far r a z) : a < r := by have := ha.2.1; omega
lemma Far.low (ha : Far r a z) : 501 ≤ a := by have := ha.1; omega
lemma Far.dig (ha : Far r a z) : Dig (a+8) z 0 64 := ha.2.2 a ⟨by omega,by omega⟩
lemma Far.near (ha : Far r a z) (hi : Near a i) : 501 ≤ i := by
  have := ha.1
  unfold Near at hi
  omega

def Blank (z : ℤ) (d m : ℕ) : Prop :=
  ∃ S : Finset ℕ, S.card ≤ d ∧ ∀ i, 501 ≤ i → i ∉ S → Dig (i+8) z 0 m

lemma blankV (hr : 1000 ≤ r) (hv : v ∈ V r) : Blank v 2 22 := by
  rcases splitV hr hv with hm|⟨s,i,j,hl,rfl⟩
  · exact ⟨∅,by simp,fun _ _ _ => digC hm _⟩
  refine ⟨{i,j},card_le_two,?_⟩
  intro b hb hn
  simp only [mem_insert,mem_singleton,not_or] at hn
  simpa only [ite_eq_right hn.1,ite_eq_right hn.2,sub_zero] using hl.dig hb

lemma blankE (hr : 1000 ≤ r) (hz : z ∈ E r) : Blank z 3 30 := by
  obtain ⟨j,_,v,hv,rfl⟩ := Erep hz
  obtain ⟨S,hs,hb⟩ := blankV hr hv
  refine ⟨insert j S,(card_insert_le ..).trans (by omega),?_⟩
  intro i hi hn
  simp only [mem_insert,not_or] at hn
  simpa only [ite_eq_right hn.1,zero_add] using (dig_pt hi j).add (hb i hi hn.2)

lemma blankShift (hr : 1000 ≤ r) (hz : z ∈ E r) (j : ℕ) : Blank (z-pt j) 4 38 := by
  obtain ⟨S,hs,hb⟩ := blankE hr hz
  refine ⟨insert j S,(card_insert_le ..).trans (by omega),?_⟩
  intro i hi hn
  simp only [mem_insert,not_or] at hn
  simpa only [ite_eq_right hn.1,sub_zero] using (hb i hi hn.2).sub (dig_pt hi j)

lemma farIndex (hr : 1000 ≤ r) {S : Finset ℕ} (hs : S.card ≤ 6) :
    ∃ a, 520 ≤ a ∧ a+10 < r ∧ ∀ i, Near a i → i ∉ S := by
  let f := fun i : ℕ => (i-511)/20
  obtain ⟨j,hj,hn⟩ : ∃ j ∈ range 7, j ∉ S.image f := by
    by_contra! h
    have hh : (range 7).card ≤ S.card := (card_le_card h).trans card_image_le
    rw [card_range] at hh
    omega
  rw [mem_range] at hj
  refine ⟨520+20*j,by omega,by omega,?_⟩
  intro i hi hm
  apply hn
  exact mem_image.mpr ⟨i,hm,by unfold Near at hi; unfold f; omega⟩

lemma blankFar {d m : ℕ} (hr : 1000 ≤ r) (hz : Blank z d m) (hd : d ≤ 6) (hm : m ≤ 64) :
    ∃ a, Far r a z := by
  obtain ⟨S,hs,hb⟩ := hz
  obtain ⟨a,ha,ha',hh⟩ := farIndex hr (hs.trans hd)
  exact ⟨a,ha,ha',fun i hi =>
    (hb i (by unfold Near at hi; omega) (hh i hi)).weaken hm⟩

lemma farPair (hr : 1000 ≤ r) (hz : z ∈ E r) (hv : v ∈ E r) :
    ∃ a, Far r a z ∧ Far r a v := by
  obtain ⟨S,hs,hb⟩ := blankE hr hz
  obtain ⟨T,ht,hc⟩ := blankE hr hv
  obtain ⟨a,ha,ha',hh⟩ := farIndex hr
    (show (S ∪ T).card ≤ 6 from (card_union_le ..).trans (by omega))
  refine ⟨a,⟨ha,ha',?_⟩,⟨ha,ha',?_⟩⟩
  · intro i hi
    exact (hb i (by unfold Near at hi; omega) (fun h => hh i hi (mem_union_left _ h))).weaken
      (by decide)
  · intro i hi
    exact (hc i (by unfold Near at hi; omega) (fun h => hh i hi (mem_union_right _ h))).weaken
      (by decide)

lemma markE (hr : 1000 ≤ r) (hv : v ∈ V r) (ha : Far r a v) : pt a+v ∈ E r := by
  rcases splitV hr hv with hm|⟨s,i,j,hl,rfl⟩
  · exact cenE (memP ha.lt) hm
  apply hl.place a ha.lt
  intro h
  have he := ha.dig.eq (hl.dig ha.low) rfl (by decide)
  have := hl.ne
  split_ifs at he <;> omega

def Positive (a : ℕ) (z : ℤ) : Prop :=
  ∀ b, Near a b → ∃ c : ℤ, (if b=a then 1 else 0) ≤ c ∧ Dig (b+8) z c 80

lemma positiveAdd (ha : Far r a z) : Positive a (pt a+z) := by
  intro b hb
  refine ⟨_,le_rfl,?_⟩
  simpa only [add_zero] using ((dig_pt (ha.near hb) a).add (ha.2.2 b hb)).weaken
    (n:=80) (by decide)

lemma positiveSub (ha : Far r a z) (l : ℕ) : Positive a (pt a-z+pt l) := by
  intro b hb
  refine ⟨_,?_,((dig_pt (ha.near hb) a).sub (ha.2.2 b hb)).add (dig_pt (ha.near hb) l)⟩
  split_ifs <;> omega

lemma forceOff (hr : 1000 ≤ r) (hz : z ∉ holes r) (ha : 520 ≤ a) (ha' : a+10 < r)
    (pos : Positive a z) (hv : v ∈ V r) (he : z=pt l+v) : l=a := by
  obtain ⟨c,hc,dc⟩ := pos a ⟨by omega,by omega⟩
  have hd := dig_pt (i:=a) (by omega) l
  rcases splitV hr hv with hm|⟨s,i,j,hl,rfl⟩
  · have e := dc.eq (hd.add (digC hm a)) he (by decide)
    split_ifs at hc e <;> omega
  have e := dc.eq (hd.add (hl.dig (by omega))) he (by decide)
  by_contra hn
  have hi : i = a := by split_ifs at hc e <;> omega
  have hj := (hl.near a ha ha' (.inl hi)).2
  obtain ⟨d,hd',dd⟩ := pos j hj
  have hj' : 501 ≤ j := by unfold Near at hj; omega
  have e' := dd.eq ((dig_pt hj' l).add (hl.dig hj')) he (by decide)
  have := hl.ne
  have hl' : l=j := by split_ifs at hd' e' <;> omega
  apply hz
  rw [show z = pt i+s by rw [hl'] at he; omega]
  exact memHole (memP hl.hi) hl.tag

lemma force (hr : 1000 ≤ r) (sep : Disjoint (holes r) (E r))
    (hz : z ∈ E r) (ha : 520 ≤ a) (ha' : a+10 < r)
    (pos : Positive a z) (hv : v ∈ V r) (he : z=pt l+v) : l=a :=
  forceOff hr (fun hh => disjoint_left.mp sep hh hz) ha ha' pos hv he

end GF8.Marker
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace GF8
open Marker
variable {r u : ℕ} {v : ℤ}

private lemma marker_w (hr : 1000 ≤ r) (hu : Far r u v) (hz : pt u+v ∉ holes r)
    {a : Fin 3} (hm : pt u+v ∈ W r a) : v ∈ shifts r a := by
  obtain ⟨l,_,w,hw,e⟩ := Wrep hm
  have hl := forceOff hr hz hu.1 hu.2.1 (positiveAdd hu) (inV hw) e
  rw [hl] at e
  rwa [add_left_cancel e]

private lemma marker_c (hr : 1000 ≤ r) (hu : Far r u v) (hz : pt u+v ∉ holes r)
    (s : ℤ) (hs : s=h ∨ s= -h) : pt u+v ∈ C r s ↔ v=s := by
  constructor
  · intro hm
    obtain ⟨p,hp,e⟩ := mem_image.mp hm
    obtain ⟨l,_,rfl⟩ := mem_image.mp hp
    have hl := forceOff hr hz hu.1 hu.2.1 (positiveAdd hu) (cenV hs) e.symm
    rw [hl] at e
    exact (add_left_cancel e).symm
  · rintro rfl
    exact mem_image.mpr ⟨_,memP hu.lt,rfl⟩

private lemma marker_arc (r : ℕ) (a : Fin 3) (j : ℕ) :
    ∃ c : ℤ, c < 0 ∧ Dig 0 (arc r a j) c 22 := by
  refine ⟨_,?_,((t_charge a).add (pt_low (by decide) (σ r a j))).sub
    (pt_low (by decide) j)⟩
  have := flag_bounds 0 (mark (σ r a j))
  have := flag_bounds 0 (mark j)
  omega

lemma mark_cen (hr : 1000 ≤ r) (hu : 700 ≤ u) (ht : u+10 < r)
    (v : ℤ) (hv : v=h ∨ v= -h) :
    cen r (pt u+v)=1 ∧ ∀ a, pt u+v ∉ W r a := by
  have hf : Far r u v := ⟨by omega,ht,fun i _ => (digC hv i).weaken (by decide)⟩
  have hd : Dig 0 v 0 1 := by
    rcases hv with rfl|rfl
    · exact h_low (by decide)
    · simpa only [neg_zero] using (h_low (i:=0) (by decide)).neg
  have hz : pt u+v ∉ holes r := by
    intro h₀
    obtain ⟨l,_,s,hs,e⟩ := repHole h₀
    have he := ((dig_pt hf.low u).add hf.dig).eq
      ((dig_pt hf.low l).add (hs.dig u)) e (by decide)
    have hl : l = u := by split_ifs at he <;> omega
    rw [hl] at e
    have hvs := add_left_cancel e
    obtain ⟨a,rfl|rfl⟩ := hs
    · have := hd.eq (t_charge a) hvs (by decide)
      omega
    · have := hd.eq (t_charge a).neg hvs (by decide)
      omega
  constructor
  · simp only [cen,ind,marker_c hr hf hz h (.inl rfl),marker_c hr hf hz (-h) (.inr rfl)]
    have := h_pos
    split_ifs <;> norm_num1
    all_goals omega
  intro a hm
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp (marker_w hr hf hz hm)
  obtain ⟨c,hc,dc⟩ := marker_arc r a j
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with e | e
  · have := hd.eq dc e (by decide)
    omega
  · have := hd.eq dc.neg e (by decide)
    omega

private lemma markerStep (hr : 1000 ≤ r) (a : Fin 3) :
    σ r a 600 = 600+step a ∧ 605 ≤ σ r a 600 ∧ σ r a 600 ≤ 609 := by
  have hb : 5 ≤ step a ∧ step a ≤ 9 := by unfold step; omega
  unfold σ
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private lemma markerDigit {i : ℕ} (hi : 501 ≤ i) (r : ℕ) (a : Fin 3) (j : ℕ) :
    Dig (i+8) (arc r a j) ((if i=σ r a j then 1 else 0)-(if i=j then 1 else 0)) 22 := by
  simpa only [arc,zero_add] using ((dig_t i a).add (dig_pt hi (σ r a j))).sub (dig_pt hi j)

lemma mark_row (hr : 1000 ≤ r) (hu : 700 ≤ u) (ht : u+10 < r) (a : Fin 3) :
    cen r (pt u+arc r a 600)=0 ∧ ∀ b, pt u+arc r a 600 ∈ W r b ↔ b=a := by
  obtain ⟨ha,ha₁,ha₂⟩ := markerStep hr a
  have hf : Far r u (arc r a 600) := by
    refine ⟨by omega,ht,?_⟩
    intro i hi
    unfold Near at hi
    have hm : i ≠ σ r a 600 := by omega
    have hn : i ≠ 600 := by omega
    simpa only [ite_eq_right hm,ite_eq_right hn,sub_zero] using
      (markerDigit (i:=i) (by omega) r a 600).weaken (n:=64) (by decide)
  have h₆ : 501 ≤ 600 := by decide
  have hd := markerDigit h₆ r a 600
  have hz : pt u+arc r a 600 ∉ holes r := by
    intro h₀
    obtain ⟨l,_,s,hs,e⟩ := repHole h₀
    have he := ((dig_pt h₆ u).add hd).eq ((dig_pt h₆ l).add (hs.dig 600)) e (by decide)
    split_ifs at he <;> omega
  constructor
  · simp only [cen,ind,marker_c hr hf hz h (.inl rfl),marker_c hr hf hz (-h) (.inr rfl)]
    have hn : ¬ (arc r a 600 = h ∨ arc r a 600 = -h) := by
      intro hm
      have e := hd.eq (digC hm 600) rfl (by decide)
      split_ifs at e <;> omega
    simp only [ite_eq_right (not_or.mp hn).1,ite_eq_right (not_or.mp hn).2,add_zero]
  intro b
  constructor
  · intro hm
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp (marker_w hr hf hz hm)
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with e|e
    · have he := hd.eq (markerDigit h₆ r b j) e (by decide)
      have hj' : j = 600 := by split_ifs at he <;> omega
      subst j
      obtain ⟨hb,_,_⟩ := markerStep hr b
      have hσ : 501 ≤ σ r a 600 := by omega
      have he' := (markerDigit hσ r a 600).eq (markerDigit hσ r b 600) e (by decide)
      unfold step at ha hb
      ext
      split_ifs at he' <;> omega
    · obtain ⟨c,hc,dc⟩ := marker_arc r a 600
      obtain ⟨d,h'd,dd⟩ := marker_arc r b j
      have := dc.eq dd.neg e (by decide)
      omega
  rintro rfl
  exact mem_union_left _ (mem_biUnion.mpr ⟨600,mem_range.mpr (by omega),
    mem_image.mpr ⟨u,mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩,rfl⟩⟩)

end GF8
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace GF8

lemma W_inj {r : ℕ} (hr : 1000 ≤ r) : Function.Injective (W r) := by
  intro a b he
  have hs := (mark_row hr (show 700 ≤ 700 by decide) (by omega) b).2
  apply (hs a).mp
  rw [he]
  exact (hs b).mpr rfl

lemma score {N r : ℕ} (hn : 1 ≤ N) (hr : r = 1000*N) :
    ∃ B ⊆ E r, (∑ z ∈ B, cen r z) = 20*(N:ℝ) ∧
      ∀ a, (∑ z ∈ B, ind (W r a) z) = (N:ℝ) := by
  have large : 1000 ≤ r := by omega
  let D := (range (20*N)).image fun i => pt (700+i) + h
  let B (a : Fin 3) := (range N).image fun i => pt (700+i) + arc r a 600
  have size (n : ℕ) (v : ℤ) :
      ((range n).image fun i => pt (700+i) + v).card = n := by
    rw [card_image_of_injective,card_range]
    intro i j hij
    exact Nat.add_left_cancel (pt_inj (add_right_cancel hij))
  have hd {z : ℤ} (hz : z ∈ D) :
      z ∈ E r ∧ cen r z = 1 ∧ ∀ a, z ∉ W r a := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have := mem_range.mp hi
    refine ⟨?_,mark_cen large (Nat.le_add_right 700 i) (by omega) h (.inl rfl)⟩
    exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨pt (700+i),
      mem_image.mpr ⟨700+i,mem_range.mpr (by omega),rfl⟩,rfl⟩))
  have hb {z : ℤ} {a : Fin 3} (hz : z ∈ B a) :
      cen r z = 0 ∧ ∀ b, z ∈ W r b ↔ b = a := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have := mem_range.mp hi
    exact mark_row large (Nat.le_add_right 700 i) (by omega) a
  have hD : Disjoint D (univ.biUnion B) := by
    apply disjoint_left.mpr
    intro z hz hu
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hu
    exact (hd hz).2.2 a (((hb ha).2 a).mpr rfl)
  have hB : (↑(univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint B := by
    intro a _ b _ hne
    refine disjoint_left.mpr ?_
    intro z za zb
    exact hne (((hb zb).2 a).mp (((hb za).2 a).mpr rfl))
  refine ⟨D ∪ univ.biUnion B,?_,?_,?_⟩
  · intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact (hd hz).1
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hz
    exact mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,((hb ha).2 a).mpr rfl⟩)
  · rw [sum_union hD,sum_biUnion hB]
    have hs : ∑ a, ∑ z ∈ B a, cen r z = 0 :=
      sum_eq_zero fun _ _ => sum_eq_zero fun _ hz => (hb hz).1
    rw [hs,add_zero, sum_congr rfl (fun z hz => (hd hz).2.1),sum_const]
    have hcd : D.card = 20*N := size (20*N) h
    simp [hcd]
  intro a
  rw [sum_union hD,sum_biUnion hB]
  have hzero : (∑ z ∈ D, ind (W r a) z) = 0 :=
    sum_eq_zero fun _ hz => ite_eq_right ((hd hz).2.2 a)
  rw [hzero,zero_add,sum_eq_single_of_mem a (mem_univ _)]
  · have hone (z : ℤ) (hz : z ∈ B a) : ind (W r a) z = 1 :=
      ite_eq_left (((hb hz).2 a).mpr rfl)
    have hcb : (B a).card = N := size N (arc r a 600)
    rw [sum_congr rfl hone,sum_const,hcb]
    simp
  · intro b _ hne
    exact sum_eq_zero fun z hz => ite_eq_right (fun he => hne (((hb hz).2 a).mp he).symm)
end GF8
end
end

section
open Finset
namespace GF8.Budget

def kernel (g : ℤ →₀ ℝ) (a : ℤ → ℝ) (z : ℤ) : ℝ :=
  ∑ y ∈ g.support, g y * a (z-y)

def Lower (f : ℤ → ℝ) : Prop := ∃ c : ℤ, ∀ z, z < c → f z = 0

lemma lower_sum {ι : Type} (I : Finset ι) (f : ι → ℤ → ℝ)
    (hf : ∀ i ∈ I, Lower (f i)) : Lower (fun z => ∑ i ∈ I, f i z) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨c,hc⟩ := hf i (mem_insert_self ..)
    obtain ⟨d,hd⟩ := ih (fun j hj => hf j (mem_insert_of_mem hj))
    exact ⟨min c d, fun z hz => by
      dsimp only at hd ⊢
      rw [sum_insert hi, hc _ (lt_min_iff.mp hz).1, hd _ (lt_min_iff.mp hz).2, add_zero]⟩

lemma lower_kernel (g : ℤ →₀ ℝ) {a : ℤ → ℝ} (ha : Lower a) : Lower (kernel g a) := by
  obtain ⟨c,hc⟩ := ha
  apply lower_sum g.support (fun y z => g y * a (z-y))
  exact fun y _ => ⟨c+y,fun z hz => by dsimp only; rw [hc _ (by omega),mul_zero]⟩

lemma cancel {P : Finset ℤ} (ne : P.Nonempty) {f : ℤ → ℝ} (hf : Lower f)
    (h : ∀ z, ∑ p ∈ P, f (z-p) = 0) : ∀ z, f z = 0 := by
  intro z
  by_contra hn
  obtain ⟨c,hc⟩ := hf
  obtain ⟨m,hm,hmin⟩ := Int.exists_least_of_bdd (P := fun y => f y ≠ 0)
    ⟨c,fun y hy => le_of_not_gt fun h => hy (hc y h)⟩ ⟨z,hn⟩
  have he := h (m + P.min' ne)
  rw [sum_eq_single_of_mem _ (min'_mem P ne), add_sub_cancel_right] at he
  · exact hm he
  · intro b hb hba
    have hle := min'_le P b hb
    by_contra hn'
    have := hmin _ hn'
    omega

def dot (b z : ℤ) : ℝ := if z = b then 1 else 0

lemma kernel_dot (g : ℤ →₀ ℝ) (b z : ℤ) : kernel g (dot b) z = g (z-b) := by
  unfold kernel dot
  rw [sum_eq_single (z-b)]
  · simp
  · intro y _ hy
    rw [ite_eq_right (by omega),mul_zero]
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

def mass (S : Finset ℕ) (z : ℤ) : ℝ := if z ∈ S.image (fun i : ℕ => (i : ℤ)) then 1 else 0

lemma mass_sum (S : Finset ℕ) (z : ℤ) : mass S z = ∑ i ∈ S, dot i z := by
  unfold mass dot
  split
  next h =>
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rw [sum_eq_single_of_mem i hi]
    · simp
    · intro j _ hj
      exact ite_eq_right (by omega)
  next h =>
    symm
    apply sum_eq_zero
    intro i hi
    exact ite_eq_right fun e => h (mem_image.mpr ⟨i,hi,e.symm⟩)

lemma decompose (g : ℤ →₀ ℝ) {S : Finset ℕ} {P : Finset ℤ} {s : ℤ} {a : ℤ → ℝ}
    (hs : ∀ z, mass S z = ∑ p ∈ P, a (z-s-p)) (z : ℤ) :
    (∑ i ∈ S, g (z-i)) = ∑ p ∈ P, kernel g a (z-s-p) := by
  calc
    _ = ∑ i ∈ S, kernel g (dot i) z := by simp only [kernel_dot]
    _ = kernel g (mass S) z := by
      unfold kernel
      simp only [mass_sum,mul_sum]
      rw [sum_comm]
    _ = _ := by
      unfold kernel
      simp only [hs,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => sum_congr rfl fun y _ => ?_
      rw [show z-y-s-p = z-s-p-y by omega]

lemma kernel_relation {ι : Type} [Fintype ι] {P : Finset ℤ} (ne : P.Nonempty)
    {S : ι → Finset ℕ} {s : ℤ} {a : ι → ℤ → ℝ}
    (hs : ∀ i z, mass (S i) z = ∑ p ∈ P, a i (z-s-p)) (ha : ∀ i, Lower (a i))
    {g : ι → ℤ →₀ ℝ} (e : ∀ z : ℤ, (∑ i, ∑ x ∈ S i, g i (z-x)) = 0) :
    ∀ z, ∑ i, kernel (g i) (a i) z = 0 := by
  apply cancel ne (lower_sum univ _ (fun i _ => lower_kernel (g i) (ha i)))
  intro z
  rw [sum_comm]
  have he := e (z+s)
  simp_rw [fun i => decompose (g i) (hs i) (z+s), add_sub_cancel_right] at he
  exact he

lemma kernel_balance {P : Finset ℤ} (ne : P.Nonempty)
    {S T : Finset ℕ} {s b : ℤ} {a : ℤ → ℝ}
    (hs : ∀ z, mass S z = ∑ p ∈ P, a (z-s-p)) (ha : Lower a)
    (ht : ∀ z, mass T z = ∑ p ∈ P, dot b (z-s-p))
    {X Y : ℤ →₀ ℝ} (e : ∀ z : ℤ, (∑ x ∈ S, X (z-x)) = ∑ y ∈ T, Y (z-y)) :
    ∀ z, kernel X a z = Y (z-b) := by
  have hd : Lower (dot b) := ⟨b,fun z hz => ite_eq_right hz.ne⟩
  obtain ⟨cx,hx⟩ := lower_kernel X ha
  obtain ⟨cy,hy⟩ := lower_kernel Y hd
  have h := cancel ne (f := fun z => kernel X a z - kernel Y (dot b) z)
    ⟨min cx cy,fun z hz => by
      dsimp only
      rw [hx _ (lt_min_iff.mp hz).1,hy _ (lt_min_iff.mp hz).2,sub_zero]⟩
  have h' : ∀ z, ∑ p ∈ P, (kernel X a (z-p) - kernel Y (dot b) (z-p)) = 0 := by
    intro z
    rw [sum_sub_distrib,sub_eq_zero]
    have he := e (z+s)
    rw [decompose X hs,decompose Y ht,add_sub_cancel_right] at he
    exact he
  intro z
  rw [← kernel_dot Y b]
  exact sub_eq_zero.mp (h h' z)

end GF8.Budget
end

section
open Finset
namespace GF8.Budget

variable {r : ℕ} {K S : ℤ}

lemma nonempty_P (hr : 1000 ≤ r) : (P r).Nonempty :=
  ⟨pt 0,mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩⟩

lemma sub_WE (r : ℕ) (a : Fin 3) : W r a ⊆ E r :=
  fun _ hx => mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,hx⟩)

lemma mem_lift {T : Finset ℤ} (ht : ∀ p ∈ T, 0 ≤ K+p) (z : ℤ) :
    z ∈ (natLift K T).image (fun i : ℕ => (i:ℤ)) ↔ z-K ∈ T := by
  simp only [natLift,mem_image]
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    rwa [Int.toNat_of_nonneg (ht p hp),add_sub_cancel_left]
  · intro hz
    exact ⟨z.toNat, ⟨z-K,hz,by rw [add_sub_cancel]⟩,
      Int.toNat_of_nonneg (by have := ht _ hz; omega)⟩

lemma mass_lift {T : Finset ℤ} (ht : ∀ p ∈ T, 0 ≤ K+p) (z : ℤ) :
    mass (natLift K T) z = ind T (z-K) := by
  simp only [mass,ind,mem_lift ht]

lemma mass_P (hp : ∀ p ∈ P r, 0 ≤ K+p) (S z : ℤ) :
    mass (natLift K (P r)) z = ∑ p ∈ P r, dot (-S) (z-(K+S)-p) := by
  rw [mass_lift hp]
  unfold ind dot
  symm
  split
  next h =>
    rw [sum_eq_single_of_mem (z-K) h]
    · exact ite_eq_left (by omega)
    · exact fun p _ hne => ite_eq_right (by omega)
  next h =>
    apply sum_eq_zero
    intro p hp
    exact ite_eq_right fun e => h (by rwa [show z-K = p by omega])

lemma lower_A (r : ℕ) (a : Fin 3) : Lower (A r a) := by
  obtain ⟨c,hc⟩ := (shifts r a ∪ {t a,-t a}).bddBelow
  refine ⟨c, fun z hz => ?_⟩
  have hs : z ∉ shifts r a := fun h => hz.not_ge (hc (mem_union_left _ h))
  have ht : z ∉ ({t a,-t a} : Finset ℤ) := fun h => hz.not_ge (hc (mem_union_right _ h))
  simp [A,ind,hs,ht]

def tabs (r : ℕ) (K S : ℤ) : Fin 4 → Finset ℕ :=
  Fin.lastCases (motive := fun _ => Finset ℕ) (natLift K (P r))
    (fun j => natLift (K+S) (W r j))

def weights (r : ℕ) (S : ℤ) : Fin 4 → ℤ → ℝ :=
  Fin.lastCases (motive := fun _ => ℤ → ℝ) (dot (-S)) (A r)

lemma table_relation (hr : 1000 ≤ r)
    (hp : ∀ p ∈ P r, 0 ≤ K+p) (he : ∀ e ∈ E r, 0 ≤ K+S+e)
    (hw : ∀ j z, ind (W r j) z = ∑ p ∈ P r, A r j (z-p))
    {g : Fin 4 → ℤ →₀ ℝ}
    (e : ∀ z : ℤ, (∑ i, ∑ x ∈ tabs r K S i, g i (z-x)) = 0) :
    ∀ z, ∑ i, kernel (g i) (weights r S i) z = 0 := by
  refine kernel_relation (nonempty_P hr) (s := K+S) ?_ ?_ e
  · intro i z
    cases i using Fin.lastCases with
    | last => exact mass_P hp S z
    | cast j =>
      simp only [tabs,weights,Fin.lastCases_castSucc]
      rw [mass_lift (fun p h => he p (sub_WE r j h)),hw]
  · intro i
    cases i using Fin.lastCases with
    | last => exact ⟨-S,fun z hz => ite_eq_right hz.ne⟩
    | cast j => simp only [weights,Fin.lastCases_castSucc]; exact lower_A r j

lemma first_active {g : Fin 4 → ℤ →₀ ℝ} (ng : ∃ i, g i ≠ 0)
    (eq : ∀ z, ∑ i, kernel (g i) (weights r S i) z = 0) :
    ∃ j : Fin 3, ∃ x, x ∈ (g j.castSucc).support := by
  by_contra! no
  have hz (j : Fin 3) : g j.castSucc = 0 := by
    ext x
    exact Finsupp.notMem_support_iff.mp (no j x)
  obtain ⟨i,hi⟩ := ng
  cases i using Fin.lastCases with
  | cast j => exact hi (hz j)
  | last =>
    apply hi
    ext x
    have h := eq (x + -S)
    rw [Fin.sum_univ_castSucc, sum_eq_zero (fun j _ => by rw [hz]; simp [kernel]),zero_add] at h
    change kernel (g (Fin.last 3)) (dot (-S)) (x + -S) = 0 at h
    rw [kernel_dot,add_sub_cancel_right] at h
    exact h

lemma charge {g : Fin 4 → ℤ →₀ ℝ} {a : Fin 4 → ℤ → ℝ}
    (eq : ∀ z, ∑ i, kernel (g i) (a i) z = 0)
    {j : Fin 4} {x : ℤ} (hx : x ∈ (g j).support) (Q : Finset ℕ) (u : ℕ → ℤ)
    (hit : ∀ q ∈ Q, a j (u q) ≠ 0)
    (few : ∀ k y, (k = j → y ≠ x) →
      (Q.filter fun q => a k (x+u q-y) ≠ 0).card ≤ 8) :
    Q.card ≤ 8 * ∑ k, (g k).support.card := by
  classical
  let I := univ.sigma (fun i => (g i).support)
  let pairs := I.erase ⟨j,x⟩
  let hits := fun d : Σ _ : Fin 4, ℤ => Q.filter fun q => a d.1 (x+u q-d.2) ≠ 0
  have hi : (⟨j,x⟩ : Σ _ : Fin 4, ℤ) ∈ I := mem_sigma.mpr ⟨mem_univ _,hx⟩
  have sub : Q ⊆ pairs.biUnion hits := by
    intro q hq
    by_contra hn
    have h := eq (x+u q)
    unfold kernel at h
    rw [sum_sigma',sum_eq_single_of_mem _ hi] at h
    · change g j x * a j (x+u q-x) = 0 at h
      rw [add_sub_cancel_left] at h
      exact (mul_ne_zero (Finsupp.mem_support_iff.mp hx) (hit q hq)) h
    · intro d hd hne
      apply mul_eq_zero_of_right
      by_contra hnd
      exact hn (mem_biUnion.mpr ⟨d,mem_erase.mpr ⟨hne,hd⟩,mem_filter.mpr ⟨hq,hnd⟩⟩)
  calc
    _ ≤ (pairs.biUnion hits).card := card_le_card sub
    _ ≤ ∑ d ∈ pairs, (hits d).card := card_biUnion_le
    _ ≤ ∑ _ ∈ pairs, 8 := by
      apply sum_le_sum
      rintro ⟨k,y⟩ hd
      apply few
      rintro rfl rfl
      exact (mem_erase.mp hd).1 rfl
    _ = 8 * pairs.card := by simp [mul_comm]
    _ ≤ 8 * I.card := Nat.mul_le_mul_left _ (card_le_card (erase_subset _ _))
    _ = _ := by rw [show I.card = _ from card_sigma _ _]

end GF8.Budget
end

section
open Finset
namespace GF8.Budget

variable {r : ℕ} {K S : ℤ}

private lemma sum_dot {B : Finset ℤ} {u z : ℤ} (hm : z-u ∈ B) :
    ∑ p ∈ B, dot u (z-p) = 1 := by
  unfold dot
  rw [sum_eq_single_of_mem _ hm]
  · exact ite_eq_left (by omega)
  · exact fun p _ hne => ite_eq_right (by omega)

private lemma isolate {B : Finset ℤ} {f : ℤ → ℝ} {z u v : ℤ}
    (hu : z-u ∈ B) (hv : z-v ∈ B) (hf : ∑ p ∈ B, f (z-p) = 0)
    (fu : f u = 1) (fv : f v = -1)
    (nonneg : ∀ p ∈ B, z-p ≠ v → 0 ≤ f (z-p)) :
    ∀ p ∈ B, dot u (z-p) - dot v (z-p) = f (z-p) := by
  have ne : u ≠ v := by intro he; rw [he,fv] at fu; norm_num at fu
  have le : ∀ p ∈ B, dot u (z-p) - dot v (z-p) ≤ f (z-p) := by
    intro p hp
    by_cases he : z-p = u
    · simp [dot,he,fu,ne]
    by_cases hv' : z-p = v
    · simp [dot,hv',fv,ne.symm]
    simpa [dot,he,hv'] using nonneg p hp hv'
  apply (sum_eq_sum_iff_of_le le).mp
  rw [sum_sub_distrib,sum_dot hu,sum_dot hv,hf,sub_self]

private lemma invariant {j : Fin 3}
    (hd : Disjoint (holes r) (E r))
    (hw : ∀ z, ind (W r j) z = ∑ p ∈ P r, A r j (z-p))
    (ht : ∀ i, pt i + 2*t j ∉ P r)
    (hn : A r j (t j) = -1) (hv : ∀ i < r, A r j (arc r j i) = 1)
    (hp : ∀ p ∈ P r, 0 ≤ K+p) (he : ∀ e ∈ E r, 0 ≤ K+S+e)
    {X Y : ℤ →₀ ℝ}
    (hx : X.support ⊆ (natLift K (P r)).image (fun i : ℕ => (i:ℤ)))
    (hy : Y.support ⊆ (natLift (K+S) (E r)).image (fun i : ℕ => (i:ℤ)))
    (bal : ∀ z, kernel X (A r j) z = Y (z- -S))
    (i : ℕ) (hi : i < r) : X (K+pt i) = X (K+pt (σ r j i)) := by
  let z := pt (σ r j i) + t j
  have hm : pt (σ r j i) ∈ P r := mem_image.mpr
    ⟨_,mem_range.mpr (Nat.mod_lt _ (by omega : 0 < r)),rfl⟩
  have hhole : z ∈ holes r := mem_biUnion.mpr
    ⟨j,mem_univ _,mem_union_left _ (mem_image.mpr ⟨_,hm,rfl⟩)⟩
  have hne := disjoint_left.mp hd hhole
  have hzero : ∑ p ∈ P r, A r j (z-p) = 0 := by
    rw [← hw]
    exact ite_eq_right (fun h => hne (sub_WE r j h))
  have eq₁ : z - arc r j i = pt i := by unfold arc z; omega
  have eq₂ : z - t j = pt (σ r j i) := add_sub_cancel_right _ _
  have nz (p : ℤ) (h : p ∈ P r) (hne : z-p ≠ t j) : 0 ≤ A r j (z-p) := by
    have hne' : z-p ≠ -t j := fun e => ht (σ r j i) (by
      rw [show pt (σ r j i)+2*t j = p by unfold z at e; omega]
      exact h)
    have hnmem : z-p ∉ ({t j,-t j} : Finset ℤ) := by simp [hne,hne']
    simp only [A,ind,ite_eq_right hnmem,sub_zero]
    split <;> norm_num
  have ha := isolate (show z - arc r j i ∈ P r by
    rw [eq₁]; exact mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
    (show z-t j ∈ P r by rwa [eq₂]) hzero (hv i hi) hn nz
  have hY : Y (K+z- -S) = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hy'
    have := (mem_lift he _).mp (hy hy')
    exact hne (by rwa [show K+z- -S-(K+S) = z by omega] at this)
  have ex : kernel X (dot (arc r j i)) (K+z) - kernel X (dot (t j)) (K+z) =
      kernel X (A r j) (K+z) := by
    unfold kernel
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y h => ?_
    rw [← mul_sub,show K+z-y = z-(y-K) by omega,ha _ ((mem_lift hp _).mp (hx h))]
  rw [kernel_dot,kernel_dot,bal,hY,sub_eq_zero,
    show K+z-arc r j i = K+pt i by omega,show K+z-t j = K+pt (σ r j i) by omega] at ex
  exact ex

private lemma orbit_size (hr : 1000 ≤ r) (inj : Function.Injective pt)
    {j : Fin 3} {X : ℤ →₀ ℝ} (hp : ∀ p ∈ P r, 0 ≤ K+p) (ne : X ≠ 0)
    (hx : X.support ⊆ (natLift K (P r)).image (fun i : ℕ => (i:ℤ)))
    (inv : ∀ i < r, X (K+pt i) = X (K+pt (σ r j i))) :
    r / 9 ≤ X.support.card := by
  obtain ⟨x,hx'⟩ := Finsupp.support_nonempty_iff.mpr ne
  obtain ⟨i,hi,hei⟩ := mem_image.mp ((mem_lift hp _).mp (hx hx'))
  have hi' := mem_range.mp hi
  let f := fun n : ℕ => (i+n*step j) % r
  have active (n : ℕ) : K + pt (f n) ∈ X.support := by
    induction n with
    | zero =>
      have h : f 0 = i := by simp [f,Nat.mod_eq_of_lt hi']
      rw [h,show K + pt i = x by omega]
      exact hx'
    | succ n ih =>
      have h : f (n+1) = σ r j (f n) := by
        simp only [f,σ,Nat.succ_mul,← add_assoc,Nat.mod_add_mod]
      rw [h,Finsupp.mem_support_iff,← inv (f n) (Nat.mod_lt _ (by omega))]
      exact Finsupp.mem_support_iff.mp ih
  have small {n : ℕ} (hn : n ∈ range (r / 9)) : n*step j < r := by
    have hu : step j ≤ 9 := by unfold step; omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_left n hu) (by rw [mem_range] at hn; omega)
  rw [← card_range (r / 9)]
  apply card_le_card_of_injOn (fun n => K+pt (f n)) (fun n _ => active n)
  intro n hn m hm eq
  have h : i+n*step j ≡ i+m*step j [MOD r] := inj (add_left_cancel eq)
  exact Nat.eq_of_mul_eq_mul_right (show 0 < step j by unfold step; omega)
    ((Nat.ModEq.add_left_cancel' i h).eq_of_lt_of_lt (small hn) (small hm))

lemma x_bound (hr : 1000 ≤ r) (inj : Function.Injective pt)
    (hd : Disjoint (holes r) (E r))
    (hw : ∀ j z, ind (W r j) z = ∑ p ∈ P r, A r j (z-p))
    (ht : ∀ j i, pt i + 2*t j ∉ P r)
    (hn : ∀ j, A r j (t j) = -1) (hv : ∀ j i, i < r → A r j (arc r j i) = 1)
    (K S : ℤ) (hp : ∀ p ∈ P r, 0 ≤ K+p) (he : ∀ e ∈ E r, 0 ≤ K+S+e)
    (j : Fin 3) (X Y : ℤ →₀ ℝ) (ne : X ≠ 0)
    (hx : X.support ⊆ (natLift K (P r)).image (fun i : ℕ => (i:ℤ)))
    (hy : Y.support ⊆ (natLift (K+S) (E r)).image (fun i : ℕ => (i:ℤ)))
    (eq : ∀ z : ℤ, (∑ x ∈ natLift (K+S) (W r j), X (z-x)) =
      ∑ x ∈ natLift K (P r), Y (z-x)) :
    (natLift K (P r)).card < X.support.card^2 := by
  have hmw (z : ℤ) : mass (natLift (K+S) (W r j)) z =
      ∑ p ∈ P r, A r j (z-(K+S)-p) := by
    rw [mass_lift (fun p h => he p (sub_WE r j h)),hw]
  have bal := kernel_balance (nonempty_P hr) hmw (lower_A r j) (mass_P hp S) eq
  have h := orbit_size hr inj hp ne hx (invariant hd (hw j) (ht j) (hn j) (hv j) hp he hx hy bal)
  have card : (natLift K (P r)).card ≤ r := card_image_le.trans (card_image_le.trans (card_range r).le)
  have h₁ : 10 ≤ X.support.card := by omega
  have h₂ : (natLift K (P r)).card < 10 * X.support.card := by omega
  exact h₂.trans_le (by rw [sq]; exact Nat.mul_le_mul_right _ h₁)

end GF8.Budget
end

section
open Finset
namespace GF8.Budget

variable {r : ℕ} {S : ℤ} {j k : Fin 3}

private def front (r : ℕ) := Ico 600 (r-20)

private lemma front_lt {q : ℕ} (hq : q ∈ front r) : 501 ≤ q ∧ q+18 < r := by
  have := mem_Ico.mp hq
  omega

private lemma plain {q : ℕ} (hq : q ∈ front r) (j : Fin 3) : σ r j q = q+step j := by
  have := front_lt hq
  exact Nat.mod_eq_of_lt (by unfold step; omega)

private def sign (u v i : ℕ) : ℤ :=
  (if i = u then 1 else 0) - (if i = v then 1 else 0)

private lemma arc_dig {i : ℕ} (hi : 501 ≤ i) (r : ℕ) (j : Fin 3) (q : ℕ) :
    Dig (i+8) (arc r j q) (sign (σ r j q) q i) 22 := by
  simpa only [zero_add,sign,arc,show 6+8+8 = (22:ℕ) by decide] using ((dig_t i j).add (dig_pt hi (σ r j q))).sub (dig_pt hi q)

private lemma coords {z : ℤ} (hz : A r k z ≠ 0) :
    ∃ u v : ℕ, (∀ i, 501 ≤ i → Dig (i+8) z (sign u v i) 22) ∧
      ∀ j : Fin 3, ∀ q ∈ front r, u = q+step j → v = q → k = j ∧ z = arc r j q := by
  by_cases hm : z ∈ shifts r k
  · obtain ⟨b,_,hb⟩ := mem_biUnion.mp hm
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl
    · refine ⟨σ r k b,b,fun _ hi => arc_dig hi r k b,?_⟩
      rintro j q hq he rfl
      rw [plain hq] at he
      have hkj : k = j := by apply Fin.ext; unfold step at he; omega
      exact ⟨hkj,by rw [hkj]⟩
    · refine ⟨b,σ r k b,?_,?_⟩
      · intro i hi
        simpa only [sign,neg_sub] using (arc_dig hi r k b).neg
      · intro j q hq he hf
        have := front_lt hq
        have hh : b + step k < r := by unfold step at *; omega
        rw [σ,Nat.mod_eq_of_lt hh] at hf
        unfold step at he hf
        omega
  · have ht : z ∈ ({t k,-t k} : Finset ℤ) := by
      by_contra h
      exact hz (by simp only [A,ind,ite_eq_right hm,ite_eq_right h,sub_zero])
    refine ⟨0,0,?_,fun _ q hq _ he => False.elim (by have := front_lt hq; omega)⟩
    intro i _
    simp only [sign,sub_self]
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact (dig_t i k).weaken (by decide)
    · simpa only [neg_zero] using (dig_t i k).neg.weaken (show 6 ≤ 22 by decide)

private lemma rigid {q q₀ u₀ v₀ : ℕ} {x y : ℤ}
    (hq : q ∈ front r) (hq₀ : q₀ ∈ front r)
    (h₀ : ∀ i, 501 ≤ i → Dig (i+8) (x+arc r j q₀-y) (sign u₀ v₀ i) 22)
    (h : A r k (x+arc r j q-y) ≠ 0)
    (sep : k = j → y ≠ x) :
    q ∈ ({q₀,q₀+step j,u₀,v₀} : Finset ℕ) ∨
      q+step j ∈ ({q₀,q₀+step j,u₀,v₀} : Finset ℕ) := by
  obtain ⟨u,v,hb,hpin⟩ := coords h
  by_contra! hn
  simp only [mem_insert,mem_singleton,not_or] at hn
  have hsign (i : ℕ) (hi : 501 ≤ i) (ha : i ≠ q₀ ∧ i ≠ q₀+step j ∧ i ≠ u₀ ∧ i ≠ v₀) :
      sign (q+step j) q i = sign u v i := by
    have e := ((arc_dig hi r j q).sub (hb i hi)).eq
      ((arc_dig hi r j q₀).sub (h₀ i hi)) (by omega) (by decide)
    rw [plain hq, plain hq₀] at e
    simp only [sign,ite_eq_right ha.1,ite_eq_right ha.2.1,ite_eq_right ha.2.2.1,
      ite_eq_right ha.2.2.2,sub_zero,sub_eq_zero] at e
    exact e
  have hq' := (front_lt hq).1
  have hu : u = q+step j := by
    have := hsign (q+step j) (by omega) hn.2
    unfold sign step at *
    split_ifs at this <;> omega
  have hv : v = q := by
    have := hsign q hq' hn.1
    unfold sign step at *
    split_ifs at this <;> omega
  obtain ⟨hk,eh⟩ := hpin j q hq hu hv
  exact sep hk (by omega)

private lemma overlap {x y : ℤ} (sep : k = j → y ≠ x) :
    ((front r).filter fun q => A r k (x+arc r j q-y) ≠ 0).card ≤ 8 := by
  let F := (front r).filter fun q => A r k (x+arc r j q-y) ≠ 0
  change F.card ≤ 8
  by_cases he : F.Nonempty
  · obtain ⟨q₀,h₀⟩ := he
    obtain ⟨hq₀,hb₀⟩ := mem_filter.mp h₀
    obtain ⟨u₀,v₀,hd,_⟩ := coords hb₀
    let T : Finset ℕ := {q₀,q₀+step j,u₀,v₀}
    have ht : T.card ≤ 4 := by
      unfold T
      exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
        (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))))
    have sub : F ⊆ T ∪ T.image (fun b => b-step j) := by
      intro q hq
      obtain ⟨hf,hb⟩ := mem_filter.mp hq
      rcases rigid hf hq₀ hd hb sep with h|h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_image.mpr ⟨_,h,Nat.add_sub_cancel _ _⟩)
    exact (card_le_card sub).trans ((card_union_le ..).trans
      (Nat.add_le_add ht (card_image_le.trans ht)))
  · simp [not_nonempty_iff_eq_empty.mp he]

private lemma few {x y : ℤ} {d : Fin 4} (sep : d = j.castSucc → y ≠ x) :
    ((front r).filter fun q => weights r S d (x+arc r j q-y) ≠ 0).card ≤ 8 := by
  cases d using Fin.lastCases with
  | cast k =>
    simp only [weights,Fin.lastCases_castSucc]
    exact overlap (fun he => sep (by rw [he]))
  | last =>
    apply le_trans _ (by decide : 1 ≤ 8)
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,hea⟩ := mem_filter.mp ha
    obtain ⟨hb,heb⟩ := mem_filter.mp hb
    have hz (q : ℕ) (h : weights r S (Fin.last 3) (x+arc r j q-y) ≠ 0) :
        x+arc r j q-y = -S := by
      by_contra hn
      exact h (ite_eq_right hn)
    have h1 := hz a hea
    have h2 := hz b heb
    have hi := (front_lt ha).1
    have eq := (arc_dig hi r j a).eq (arc_dig hi r j b) (by omega) (by decide)
    rw [plain ha,plain hb] at eq
    unfold sign step at eq
    split_ifs at eq <;> omega

lemma cost_bound (hr : 1000 ≤ r)
    (hw : ∀ j z, ind (W r j) z = ∑ p ∈ P r, A r j (z-p))
    (hv : ∀ j i, i < r → A r j (arc r j i) = 1)
    (K S : ℤ) (hp : ∀ p ∈ P r, 0 ≤ K+p) (he : ∀ e ∈ E r, 0 ≤ K+S+e)
    (b : ℕ) (hc : ∃ g : Fin 4 → ℤ →₀ ℝ, (∃ i, g i ≠ 0) ∧
      (∑ i, (g i).support.card) ≤ b ∧
      ∀ z : ℤ, (∑ i, ∑ x ∈ tabs r K S i, g i (z-x)) = 0) :
    (1/2000 : ℝ) * (natLift K (P r)).card ≤ b := by
  obtain ⟨g,ng,hb,hg⟩ := hc
  have eq := table_relation hr hp he hw hg
  obtain ⟨j,x,hx⟩ := first_active ng eq
  have hhit (q : ℕ) (hq : q ∈ front r) : weights r S j.castSucc (arc r j q) ≠ 0 := by
    simp only [weights,Fin.lastCases_castSucc,hv j q (by have := front_lt hq; omega)]
    exact one_ne_zero
  have cnt := charge eq hx (front r) (arc r j) hhit (fun _ _ h => few h)
  have card : (natLift K (P r)).card ≤ r := card_image_le.trans (card_image_le.trans (card_range r).le)
  rw [front,Nat.card_Ico] at cnt
  have h : (natLift K (P r)).card ≤ 2000 * b := by omega
  have h' : ((natLift K (P r)).card : ℝ) ≤ 2000 * b := by exact_mod_cast h
  linarith

end GF8.Budget
end

section
open Finset
open scoped Classical
noncomputable section
namespace GF8.Marker

variable {r i j l a : ℕ} {v p z s : ℤ}

lemma forceAdd (hr : 1000 ≤ r) (sep : Disjoint (holes r) (E r))
    (ha : Far r a z) (hz : pt a+z ∈ E r) : z ∈ V r := by
  obtain ⟨l,_,v,hv,he⟩ := Erep hz
  have hl := force hr sep hz ha.1 ha.2.1 (positiveAdd ha) hv he
  rw [hl] at he
  rwa [add_left_cancel he]

lemma markUnique (hr : 1000 ≤ r) (sep : Disjoint (holes r) (E r))
    (hv : v ∈ V r) (ha : Far r a v) (hp : p ∈ P r) (hm : pt a+v-p ∈ V r) :
    p=pt a := by
  obtain ⟨l,_,rfl⟩ := mem_image.mp hp
  exact congrArg pt (force hr sep (markE hr hv ha) ha.1 ha.2.1 (positiveAdd ha) hm (by omega))

lemma reflected (hr : 1000 ≤ r) (sep : Disjoint (holes r) (E r))
    (ha : Far r a z) (hp : p ∈ P r) (hm : pt a-z+p ∈ E r) :
    z-p ∈ V r := by
  obtain ⟨b,_,rfl⟩ := mem_image.mp hp
  obtain ⟨l,_,v,hv,he⟩ := Erep hm
  have hl := force hr sep hm ha.1 ha.2.1 (positiveSub ha b) hv he
  rw [hl] at he
  rw [show z-pt b = -v by omega]
  exact negV hv

lemma initial (hr : 1000 ≤ r) (sep : Disjoint (holes r) (E r))
    (hz : z ∈ E r) (ha : Far r a z) (hp : p ∈ P r) (hm : z-pt a+p ∈ E r) :
    p=pt a := by
  obtain ⟨b,_,rfl⟩ := mem_image.mp hp
  obtain ⟨l,hl',v,hv,he⟩ := Erep hm
  suffices b=a from congrArg pt this
  by_contra hn
  have hd := (ha.dig.sub (dig_pt ha.low a)).add (dig_pt ha.low b)
  rcases splitV hr hv with hc | ⟨s,i,j,hl,rfl⟩
  · have e := hd.eq ((dig_pt ha.low l).add (digC hc a)) he (by decide)
    split_ifs at e <;> omega
  have e := hd.eq ((dig_pt ha.low l).add (hl.dig ha.low)) he (by decide)
  have hj : j=a := by split_ifs at e <;> omega
  have hi := (hl.near a ha.1 ha.2.1 (.inr hj)).1
  have hdi := ((ha.2.2 i hi).sub (dig_pt (ha.near hi) a)).add (dig_pt (ha.near hi) b)
  have ei := hdi.eq ((dig_pt (ha.near hi) l).add (hl.dig (ha.near hi))) he (by decide)
  have := hl.ne
  have hb : b=i := by split_ifs at ei <;> omega
  apply disjoint_left.mp sep (memHole (memP hl') hl.tag)
  rwa [show pt l+s = z by rw [hb,hj] at he; omega]

lemma moveFar (hr : 1000 ≤ r) (sep : Disjoint (holes r) (E r))
    (hz : z ∈ E r) (ha : Far r a z) (hp : p ∈ P r) (hv : z-p ∈ V r) :
    Far r a (p-z) := by
  obtain ⟨b,_,rfl⟩ := mem_image.mp hp
  refine ⟨ha.1,ha.2.1,?_⟩
  intro m hm
  have hd := ha.2.2 m hm
  have hb : m ≠ b := by
    intro he
    subst b
    have d := hd.sub (dig_pt (ha.near hm) m)
    rcases splitV hr hv with hc|⟨s,i,j,hl,he⟩
    · have e := d.eq (digC hc m) rfl (by decide)
      simp at e
    have e := d.eq (hl.dig (ha.near hm)) he (by decide)
    have hj : j=m := by split_ifs at e <;> omega
    apply disjoint_left.mp sep (memHole (memP hl.hi) hl.tag)
    rwa [show pt i+s = z by rw [hj] at he; omega]
  have hv' : pt b-z ∈ V r := by rw [←neg_sub]; exact negV hv
  obtain ⟨c,hc⟩ := Vdig hr hv' (ha.near hm)
  have e := hc.eq ((dig_pt (ha.near hm) b).sub hd) rfl (by decide)
  rw [ite_eq_right hb,sub_zero] at e
  rw [e] at hc
  exact hc.weaken (by decide)

lemma geom (hr : 1000 ≤ r) (sep : Disjoint (holes r) (E r)) : Geometry r (Far r) where
  present h := memP h.lt
  findV hv := blankFar hr (blankV hr hv) (by decide) (by decide)
  findE hz hy := farPair hr hz hy
  marked hv ha := markE hr hv ha
  unique hv ha hp hm := markUnique hr sep hv ha hp hm
  lhs hz ha hp hm := initial hr sep hz ha hp hm
  rhs _ ha hp hm := reflected hr sep ha hp hm
  move hz ha hp hv := moveFar hr sep hz ha hp hv

lemma fullShift (hr : 1000 ≤ r) (sep : Disjoint (holes r) (E r))
    (ht : ∀ p ∈ P r, p+v ∈ E r) : v = h ∨ v = -h := by
  have hb := blankShift hr (ht _ (memP (i:=0) (by omega))) 0
  rw [add_sub_cancel_left] at hb
  obtain ⟨a,ha⟩ := blankFar hr hb (by decide) (by decide)
  have hv := forceAdd hr sep ha (ht _ (memP ha.lt))
  rcases splitV hr hv with hc|⟨s,i,j,hl,rfl⟩
  · exact hc
  exfalso
  apply disjoint_left.mp sep (memHole (memP hl.hi) hl.tag)
  rw [show pt i+s = pt j+(s+pt i-pt j) by omega]
  exact ht _ (memP hl.hj)

end GF8.Marker
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace GF8.Marker

variable {r i j l a : ℕ} {v p z s : ℤ}

lemma completion (hr : 1000 ≤ r) (hp : p ∈ P r) (hv : v ∈ V r) :
    p+v ∈ E r ∨ p+v ∈ holes r := by
  rcases splitV hr hv with hc|⟨s,i,j,hl,rfl⟩
  · exact .inl (cenE hp hc)
  obtain ⟨l,h₀,rfl⟩ := mem_image.mp hp
  by_cases hn : l = j
  · right
    rw [show pt l+(s+pt i-pt j) = pt i+s by rw [hn]; omega]
    exact memHole (memP hl.hi) hl.tag
  · exact .inl (hl.place l (mem_range.mp h₀) hn)

def residual (r : ℕ) (w c : ℤ → ℝ) : ℤ → ℝ :=
  fun z => w z - ∑ p ∈ P r, c (z-p)

lemma corrResidual {w c : ℤ → ℝ} (hc : Corr r w) (he : ∀ v, c (-v) = c v) :
    Corr r (residual r w c) := by
  intro y
  simp only [residual,sum_sub_distrib]
  rw [hc y]
  exact congrArg (_ - ·) (corr_conv r c he y)

lemma residualZero (hr : 1000 ≤ r) {w c : ℤ → ℝ} (hs : ∀ z ∉ E r, w z = 0)
    (ho : ∀ v ∉ V r, c v = 0) (hc : ∀ z ∈ E r, w z = ∑ p ∈ P r, c (z-p)) :
    ∀ z ∉ holes r, residual r w c z = 0 := by
  intro z hz
  unfold residual
  by_cases hm : z ∈ E r
  · exact sub_eq_zero.mpr (hc z hm)
  rw [hs z hm,sum_eq_zero,sub_zero]
  intro p hp
  refine ho _ fun hv => ?_
  have hh := completion hr hp hv
  rw [add_sub_cancel] at hh
  exact hh.elim hm hz

private lemma holeLeft (hi : 501 ≤ a) (hn : a ≠ i) (hs : Tag s) (hp : p ∈ P r)
    (hm : pt i+s-pt a+p ∈ holes r) : p = pt a := by
  obtain ⟨b,_,rfl⟩ := mem_image.mp hp
  obtain ⟨j,_,u,hu,e⟩ := repHole hm
  have d := (((dig_pt hi i).add (hs.dig a)).sub (dig_pt hi a)).add (dig_pt hi b)
  have h' := d.eq ((dig_pt hi j).add (hu.dig a)) e (by decide)
  exact congrArg pt (by split_ifs at h' <;> omega)

private lemma holeRight (hr : 1000 ≤ r) (hi : i < r) (ha : 501 ≤ a) (hn : a ≠ i)
    (hs : Tag s) (hp : p ∈ P r) (hm : pt a-(pt i+s)+p ∈ holes r) : p = pt i := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hp
  obtain ⟨j,_,u,hu,e⟩ := repHole hm
  have d := ((dig_pt ha a).sub ((dig_pt ha i).add (hs.dig a))).add (dig_pt ha b)
  have h' := d.eq ((dig_pt ha j).add (hu.dig a)) e (by decide)
  have hj : j=a := by split_ifs at h' <;> omega
  rw [hj] at e
  exact (hole_unique hr (memP (mem_range.mp hb)) (memP hi) hu.neg hs (by omega)).1

private lemma holeMove (hr : 1000 ≤ r) {R : ℤ → ℝ} (hc : Corr r R)
    (hs : ∀ z ∉ holes r, R z = 0) (hi : i < r) (ha : 501 ≤ a) (ha' : a < r)
    (hn : a ≠ i) (ht : Tag s) : R (pt i+s) = R (pt a-s) := by
  have he := hc (pt i+s-pt a)
  rw [neg_sub,sum_eq_single_of_mem (pt a) (memP ha'),sub_add_cancel,
    sum_eq_single_of_mem (pt i) (memP hi)] at he
  · rwa [show pt a-(pt i+s)+pt i = pt a-s by omega] at he
  · intro p hp hn'
    exact hs _ (fun h => hn' (holeRight hr hi ha hn ht hp h))
  · intro p hp hn'
    exact hs _ (fun h => hn' (holeLeft ha hn ht hp h))

lemma holeConst (hr : 1000 ≤ r) {R : ℤ → ℝ} (hc : Corr r R)
    (hs : ∀ z ∉ holes r, R z = 0) (hi : i < r) (hj : j < r) (ht : Tag s) :
    R (pt i+s) = R (pt j+s) := by
  obtain ⟨a,ha,hb,hn,hm⟩ : ∃ a, 501 ≤ a ∧ a < r ∧ a ≠ i ∧ a ≠ j := by
    by_cases h : i ≠ 501 ∧ j ≠ 501
    · exact ⟨501,by omega⟩
    by_cases h' : i ≠ 502 ∧ j ≠ 502
    · exact ⟨502,by omega⟩
    exact ⟨503,by omega⟩
  exact (holeMove hr hc hs hi ha hb hn ht).trans (holeMove hr hc hs hj ha hb hm ht).symm

lemma holeShift (hr : 1000 ≤ r) (sep : Disjoint (holes r) (E r)) (α : Fin 3)
    (hj : j < r) (hp : p ∈ P r) (hv : pt (σ r α j)+t α-p ∈ V r) : p=pt j := by
  let z := pt (σ r α j)+t α
  have hi := sigma_lt hr α j
  have htag : Tag (t α) := ⟨α,.inl rfl⟩
  have no : z ∉ E r := disjoint_left.mp sep (memHole (memP hi) htag)
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hp
  have hl' := mem_range.mp hl
  rcases mem_union.mp hv with hm|hm
  · simp only [mem_insert,mem_singleton] at hm
    have hh := cenE (memP hl') hm
    rw [add_sub_cancel] at hh
    exact (no hh).elim
  obtain ⟨β,_,hb⟩ := mem_biUnion.mp hm
  obtain ⟨k,hk,he⟩ := mem_biUnion.mp hb
  simp only [mem_insert,mem_singleton] at he
  rcases he with e|e
  · have hlk : l=k := by
      by_contra hn
      apply no
      change pt (σ r α j)+t α ∈ E r
      exact mem_union_right _ (mem_biUnion.mpr ⟨β,mem_univ _,
        mem_union_left _ (mem_biUnion.mpr ⟨k,hk,mem_image.mpr
          ⟨l,mem_erase.mpr ⟨hn,hl⟩,by omega⟩⟩)⟩)
    subst l
    unfold arc at e
    have hh := hole_unique hr (memP hi) (memP (sigma_lt hr β k)) htag
      (show Tag (t β) from ⟨β,.inl rfl⟩) (by omega)
    have he' := t_inj hh.2
    subst β
    exact congrArg pt (sigma_inj α (mem_range.mp hk) hj (pt_inj hh.1.symm))
  · have hlk : l = σ r β k := by
      by_contra hn
      apply no
      change pt (σ r α j)+t α ∈ E r
      exact mem_union_right _ (mem_biUnion.mpr ⟨β,mem_univ _,
        mem_union_right _ (mem_biUnion.mpr ⟨k,hk,mem_image.mpr
          ⟨l,mem_erase.mpr ⟨hn,hl⟩,by omega⟩⟩)⟩)
    subst l
    unfold arc at e
    have hh := hole_unique hr (memP hi) (memP (mem_range.mp hk)) htag
      (show Tag (-t β) from ⟨β,.inr rfl⟩) (by omega)
    exact (t_ne _ _ hh.2).elim

lemma holeValue (hr : 1000 ≤ r) (sep : Disjoint (holes r) (E r))
    {w c : ℤ → ℝ} (hs : ∀ z ∉ E r, w z = 0) (ho : ∀ v ∉ V r, c v = 0)
    (α : Fin 3) (hj : j < r) :
    residual r w c (pt (σ r α j)+t α) = -c (arc r α j) := by
  have hm := memHole (memP (sigma_lt hr α j)) (show Tag (t α) from ⟨α,.inl rfl⟩)
  unfold residual
  rw [hs _ (disjoint_left.mp sep hm),zero_sub,sum_eq_single_of_mem (pt j) (memP hj)]
  · rw [add_comm (pt (σ r α j))]
    rfl
  · intro p hp hn
    exact ho _ (fun hv => hn (holeShift hr sep α hj hp hv))

lemma sameArc (hr : 1000 ≤ r) (sep : Disjoint (holes r) (E r))
    {w c : ℤ → ℝ} (hs : ∀ z ∉ E r, w z = 0) (hc : Corr r w)
    (ho : ∀ v ∉ V r, c v = 0) (he : ∀ v, c (-v) = c v)
    (hw : ∀ z ∈ E r, w z = ∑ p ∈ P r, c (z-p)) (α : Fin 3) (hj : j < r) :
    c (arc r α j) = c (arc r α 0) := by
  have h₀ : 0 < r := by omega
  have eq := holeConst hr (corrResidual hc he) (residualZero hr hs ho hw)
    (sigma_lt hr α j) (sigma_lt hr α 0) (show Tag (t α) from ⟨α,.inl rfl⟩)
  rw [holeValue hr sep hs ho α hj,holeValue hr sep hs ho α h₀] at eq
  exact neg_inj.mp eq

end GF8.Marker
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace GF8.Marker

variable {r : ℕ} {v z : ℤ} {c : ℤ → ℝ}

lemma centerTwin (hv : v = h ∨ v = -h) : twin h v = 1 := by
  unfold twin
  have := h_pos
  split_ifs <;> norm_num1
  all_goals omega

lemma centerOff (hv : ¬(v=h ∨ v= -h)) : twin h v = 0 := by
  simp only [twin,ite_eq_right (not_or.mp hv).1,ite_eq_right (not_or.mp hv).2,add_zero]

lemma supportedValue
    (ds : ∀ {a b : Fin 3}, a ≠ b → Disjoint (shifts r a) (shifts r b))
    (dc : ∀ a, Disjoint (shifts r a) ({h,-h} : Finset ℤ))
    (ho : ∀ v ∉ V r, c v = 0) (he : ∀ v, c (-v) = c v)
    (ha : ∀ a j, j < r → c (arc r a j) = c (arc r a 0))
    (v : ℤ) :
    c v = c h * twin h v + ∑ a, c (arc r a 0) * ind (shifts r a) v := by
  by_cases hv : v=h ∨ v= -h
  · have hc : c v = c h := by rcases hv with rfl|rfl; rfl; exact he _
    have hs (a : Fin 3) : v ∉ shifts r a := by
      exact fun hm => disjoint_left.mp (dc a) hm
        (by simpa only [mem_insert,mem_singleton] using hv)
    simp only [hc,centerTwin hv,ind,ite_eq_right (hs _),mul_zero,sum_const_zero,
      mul_one]
    ring
  rw [centerOff hv,mul_zero,zero_add]
  by_cases hm : v ∈ V r
  · have hf : v ∉ ({h,-h} : Finset ℤ) := by simpa only [mem_insert,mem_singleton] using hv
    obtain ⟨a,_,hsa⟩ := mem_biUnion.mp ((mem_union.mp hm).resolve_left hf)
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · rw [ind,ite_eq_left hsa,mul_one]
      obtain ⟨j,hj,hh⟩ := mem_biUnion.mp hsa
      simp only [mem_insert,mem_singleton] at hh
      rcases hh with rfl|rfl
      · exact ha _ _ (mem_range.mp hj)
      · rw [he,ha _ _ (mem_range.mp hj)]
    intro b _ hb
    have hn : v ∉ shifts r b := fun hs => disjoint_left.mp (ds hb) hs hsa
    rw [ind,ite_eq_right hn,mul_zero]
  rw [ho _ hm,sum_eq_zero]
  intro a _
  have hn : v ∉ shifts r a := fun hs => hm (inV hs)
  rw [ind,ite_eq_right hn,mul_zero]

lemma expandValue
    (sep : Disjoint (holes r) (E r))
    (ds : ∀ {a b : Fin 3}, a ≠ b → Disjoint (shifts r a) (shifts r b))
    (dc : ∀ a, Disjoint (shifts r a) ({h,-h} : Finset ℤ))
    (wc : ∀ a z, ind (W r a) z = ∑ p ∈ P r, A r a (z-p))
    (ho : ∀ v ∉ V r, c v = 0) (he : ∀ v, c (-v) = c v)
    (ha : ∀ a j, j < r → c (arc r a j) = c (arc r a 0))
    (hz : z ∈ E r) : (∑ p ∈ P r, c (z-p)) = expand r (c h) (fun a => c (arc r a 0)) z := by
  have hw (a : Fin 3) (p : ℤ) (hp : p ∈ P r) : A r a (z-p) = ind (shifts r a) (z-p) := by
    have hn : z-p ∉ ({t a,-t a} : Finset ℤ) := by
      intro hm
      have ht : Tag (z-p) := ⟨a,by simpa only [mem_insert,mem_singleton] using hm⟩
      apply disjoint_left.mp sep (memHole hp ht)
      rwa [show p+(z-p) = z by omega]
    unfold A
    rw [show ind {t a,-t a} (z-p) = 0 by exact ite_eq_right hn,sub_zero]
  unfold expand
  rw [cen_eq,mul_sum]
  simp only [wc,mul_sum]
  rw [sum_comm (s:=univ) (t:=P r),←sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  simp only [fun a => hw a p hp]
  exact supportedValue ds dc ho he ha _

lemma expandZero (r : ℕ) (x : ℝ) (f : Fin 3 → ℝ) (hz : z ∉ E r) :
    expand r x f z = 0 := by
  have h₁ : z ∉ C r h := fun hm => hz (mem_union_left _ (mem_union_left _ hm))
  have h₂ : z ∉ C r (-h) := fun hm => hz (mem_union_left _ (mem_union_right _ hm))
  have hw (a : Fin 3) : z ∉ W r a := fun hm =>
    hz (mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,hm⟩))
  simp only [expand,cen,ind,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right (hw _),add_zero,
    mul_zero,sum_const_zero]

lemma reconstruction (hr : 1000 ≤ r)
    (sep : Disjoint (holes r) (E r))
    (ds : ∀ {a b : Fin 3}, a ≠ b → Disjoint (shifts r a) (shifts r b))
    (dc : ∀ a, Disjoint (shifts r a) ({h,-h} : Finset ℤ))
    (wc : ∀ a z, ind (W r a) z = ∑ p ∈ P r, A r a (z-p))
    (w : ℤ → ℝ) (hs : ∀ z ∉ E r, w z = 0) (hc : Corr r w) :
    ∃ (x : ℝ) (f : Fin 3 → ℝ), (∀ z, w z = expand r x f z) ∧
      (∃ z ∈ E r, x = w z) ∧ (∀ a, ∃ z ∈ E r, f a = w z) := by
  obtain ⟨c,ho,he,hit,hw⟩ := read (geom hr sep) hs hc
  have h₀ : 0 < r := by omega
  refine ⟨c h,fun a => c (arc r a 0),?_,hit _ (cenV (.inl rfl)),
    fun a => hit _ (inV (memShift h₀ a))⟩
  intro z
  by_cases hz : z ∈ E r
  · rw [hw z hz]
    exact expandValue sep ds dc wc ho he (fun a _ => sameArc hr sep hs hc ho he hw a) hz
  · rw [hs z hz,expandZero r _ _ hz]

end GF8.Marker
end
end

section
open Finset
namespace GF8

lemma corr_W {r : ℕ} (hr : 1000 ≤ r) (a : Fin 3) : Corr r (ind (W r a)) := by
  rw [funext (W_conv hr a)]
  exact corr_conv r _ (Marker.evenA r a)

lemma recover {r : ℕ} (hr : 1000 ≤ r) (w : ℤ → ℝ) (hs : ∀ z ∉ E r, w z = 0)
    (hc : Corr r w) :
    ∃ (x : ℝ) (f : Fin 3 → ℝ), (∀ z, w z = expand r x f z) ∧
      (∃ z ∈ E r, x = w z) ∧ (∀ a, ∃ z ∈ E r, f a = w z) :=
  Marker.reconstruction hr (holes_disj hr) (shifts_disj hr) (shifts_center hr)
    (W_conv hr) w hs hc

lemma translates {r : ℕ} (hr : 1000 ≤ r) (v : ℤ) (ht : ∀ p ∈ P r, p+v ∈ E r) :
    v = h ∨ v = -h :=
  Marker.fullShift hr (holes_disj hr) ht

end GF8
end

section
open Finset
namespace GF8.Budget

private lemma ext_one {U V : Finset ℕ} (h : U ⊆ V) (z : ℤ) :
    (if z ∈ V.image (fun x : ℕ => (x:ℤ)) then
      (if z.toNat ∈ U then (1:ℝ) else 0) else 0) = mass U z := by
  split
  next hz =>
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    simp [mass]
  next hz => exact (ite_eq_right fun hx => hz (image_mono (fun i : ℕ => (i:ℤ)) h hx)).symm

private lemma ind_sum (P : Finset ℤ) (z : ℤ) :
    ind P z = ∑ p ∈ P, dot p z := by
  unfold ind dot
  split
  next h =>
    rw [sum_eq_single_of_mem z h]
    · simp
    · exact fun p _ hp => ite_eq_right hp.symm
  next h =>
    symm
    apply sum_eq_zero
    intro p hp
    exact ite_eq_right (show z ≠ p from fun he => h (by rwa [he]))

lemma rep_one {r : ℕ} (hw : ∀ j z, ind (W r j) z = ∑ p ∈ P r, A r j (z-p))
    (K S : ℤ) (hp : ∀ p ∈ P r, 0 ≤ K+p) (he : ∀ e ∈ E r, 0 ≤ K+S+e)
    (j : Fin 3) :
    ∃ B : Finset ℤ, ∃ f : ℤ → ℝ, ∀ z : ℤ,
      (if z ∈ (natLift (K+S) (E r)).image (fun x : ℕ => (x:ℤ)) then
        (if z.toNat ∈ natLift (K+S) (W r j) then (1:ℝ) else 0) else 0) =
      ∑ b ∈ B, f b * (if z-b ∈ (natLift K (P r)).image (fun x : ℕ => (x:ℤ))
        then (1:ℝ) else 0) := by
  let U := shifts r j ∪ {t j,-t j}
  let B := U.image (fun x => S+x)
  refine ⟨B,fun b => A r j (b-S),?_⟩
  intro z
  have sub : natLift (K+S) (W r j) ⊆ natLift (K+S) (E r) := image_mono (fun x : ℤ => (K+S+x).toNat) (sub_WE r j)
  rw [ext_one sub,mass_lift (fun p h => he p (sub_WE r j h)),hw]
  change _ = ∑ b ∈ B, A r j (b-S) * mass (natLift K (P r)) (z-b)
  simp only [mass_lift hp,ind_sum,mul_sum]
  rw [sum_comm (s := B)]
  refine sum_congr rfl fun p _ => ?_
  let c := z-K-p
  rw [sum_eq_single c]
  · rw [dot,ite_eq_left (show z-c-K=p by unfold c;omega),mul_one,
      show z-(K+S)-p=c-S by unfold c;omega]
  · intro b _ hne
    rw [dot,ite_eq_right (show z-b-K ≠ p by unfold c at hne;omega),mul_zero]
  · intro hn
    have hu : c-S ∉ U := fun h => hn (mem_image.mpr ⟨c-S,h,by omega⟩)
    have hs : c-S ∉ shifts r j := fun h => hu (mem_union_left _ h)
    have ht : c-S ∉ ({t j,-t j} : Finset ℤ) := fun h => hu (mem_union_right _ h)
    simp only [A,ind,ite_eq_right hs,ite_eq_right ht,sub_zero,zero_mul]

end GF8.Budget
end

section
open Finset
namespace GF8.Budget

lemma center_inter {r : ℕ} (hr : 1000 ≤ r) : (C r h ∩ C r (-h)).card = 2 := by
  have he : C r h ∩ C r (-h) = {pt 200+h,pt 320+h} := by
    ext z
    rw [mem_inter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨h₁,h₂⟩
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h₁
      obtain ⟨q,hq,hpq⟩ := mem_image.mp h₂
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      obtain ⟨j,_,rfl⟩ := mem_image.mp hq
      have hs : Same i j := same_of_dir fun a => by
        simpa only [neg_zero,add_zero] using
          ((dig_dir a i).add (dig_h a)).eq ((dig_dir a j).add (dig_h a).neg) hpq.symm (by decide)
      have hn : i ≠ j := by intro e; rw [e] at hpq; have := h_pos; omega
      rcases same_clone hs hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl rfl
      · exact False.elim ((by decide +kernel : pt 200 + -h ≠ pt 230+h) hpq)
      · exact Or.inr rfl
      · exact False.elim ((by decide +kernel : pt 320 + -h ≠ pt 350+h) hpq)
    · have hm (i : ℕ) (hi : i ≤ 350) : pt i ∈ P r :=
        mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
      rintro (rfl|rfl)
      · exact ⟨mem_image.mpr ⟨_,hm 200 (by decide),rfl⟩,
          mem_image.mpr ⟨_,hm 230 (by decide),by decide +kernel⟩⟩
      · exact ⟨mem_image.mpr ⟨_,hm 320 (by decide),rfl⟩,
          mem_image.mpr ⟨_,hm 350 (by decide),by decide +kernel⟩⟩
  rw [he]
  decide +kernel

private lemma mem_shift {B : Finset ℤ} {z j : ℤ} :
    z ∈ B.image (fun x => x+j) ↔ z-j ∈ B := by
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rwa [add_sub_cancel_right]
  · exact fun hz => mem_image.mpr ⟨_,hz,sub_add_cancel _ _⟩

private lemma center_sub {r : ℕ} {x : ℤ} (hx : x ∈ C r h ∨ x ∈ C r (-h)) : x ∈ E r :=
  mem_union_left _ (mem_union.mpr hx)

lemma pair_center {r : ℕ} (hr : 1000 ≤ r)
    (translates : ∀ u : ℤ, (∀ p ∈ P r, p+u ∈ E r) → u=h ∨ u= -h)
    (K S : ℤ) (hp : ∀ p ∈ P r, 0 ≤ K+p) (he : ∀ e ∈ E r, 0 ≤ K+S+e)
    (w : ℕ → ℝ) (hw : ∀ z ∈ E r, w (K+S+z).toNat = (1/2:ℝ)*cen r z) :
    let Pz := (natLift K (P r)).image (fun x : ℕ => (x:ℤ))
    let Ez := (natLift (K+S) (E r)).image (fun x : ℕ => (x:ℤ))
    let tr := fun j : ℤ => ∀ p ∈ Pz, p+j ∈ Ez
    ∃ j k : ℤ, j ≠ k ∧ tr j ∧ tr k ∧ (∀ l : ℤ, tr l → l=j ∨ l=k) ∧
      ((Pz.image (fun x => x+j)) ∩ (Pz.image (fun x => x+k))).card = 2 ∧
      ∀ z : ℤ, 2 * (if z ∈ Ez then w z.toNat else 0) =
        ind Pz (z-j) + ind Pz (z-k) := by
  intro Pz Ez tr
  have hP (z : ℤ) : z ∈ Pz ↔ z-K ∈ P r := mem_lift hp z
  have hE (z : ℤ) : z ∈ Ez ↔ z-(K+S) ∈ E r := mem_lift he z
  have good (v : ℤ) (hv : v = h ∨ v = -h) : tr (S+v) := by
    intro p hpr
    rw [hE,show p+(S+v)-(K+S)=p-K+v by omega]
    apply center_sub
    rcases hv with rfl|rfl
    · exact Or.inl (mem_image.mpr ⟨_,(hP _).mp hpr,rfl⟩)
    · exact Or.inr (mem_image.mpr ⟨_,(hP _).mp hpr,rfl⟩)
  refine ⟨S+h,S+ -h,by have := h_pos; omega,good _ (Or.inl rfl),good _ (Or.inr rfl),
    ?_,?_,?_⟩
  · intro l hl
    have ht := translates (l-S) (fun p hpr => by
      have hkp : K+p ∈ Pz := (hP _).mpr (by rwa [add_sub_cancel_left])
      have hm := (hE _).mp (hl (K+p) hkp)
      rwa [show p+(l-S)=K+p+l-(K+S) by omega])
    omega
  · have eq :
        Pz.image (fun x => x+(S+h)) ∩ Pz.image (fun x => x+(S+ -h)) =
        (C r h ∩ C r (-h)).image (fun x => x+(K+S)) := by
      ext z
      simp only [mem_inter,mem_shift,hP,C]
      rw [show z-(S+h)-K = z-(K+S)-h by omega,show z-(S+ -h)-K=z-(K+S)- -h by omega]
    rw [eq,card_image_of_injective _ (fun _ _ e => add_right_cancel e),center_inter hr]
  · intro z
    have rhs : ind Pz (z-(S+h)) + ind Pz (z-(S+ -h)) = cen r (z-(K+S)) := by
      simp only [cen,ind,C,hP,mem_shift]
      rw [show z-(S+h)-K=z-(K+S)-h by omega,show z-(S+ -h)-K=z-(K+S)- -h by omega]
    rw [rhs]
    split
    next hz =>
      have e := hw _ ((hE z).mp hz)
      rw [show K+S+(z-(K+S))=z by omega] at e
      rw [e]
      ring
    next hz =>
      have hn : z-(K+S) ∉ E r := fun h => hz ((hE _).mpr h)
      have h₁ : z-(K+S) ∉ C r h := fun h => hn (center_sub (Or.inl h))
      have h₂ : z-(K+S) ∉ C r (-h) := fun h => hn (center_sub (Or.inr h))
      simp [cen,ind,h₁,h₂]

end GF8.Budget
end

section
open Finset
namespace GF8

lemma classify {r : ℕ} (hr : 1000 ≤ r) (w : ℤ → ℝ) (hs : ∀ z ∉ E r, w z = 0)
    (hc : Corr r w) (hb : ∀ z, w z = 0 ∨ w z = 1) (hn : ∃ z, w z ≠ 0) :
    ∃ a, w = ind (W r a) := by
  obtain ⟨x,f,hw,⟨u,_,hx⟩,hf⟩ := recover hr w hs hc
  have bx : x = 0 ∨ x = 1 := by rw [hx]; exact hb u
  have bf (a : Fin 3) : f a = 0 ∨ f a = 1 := by
    obtain ⟨z,_,he⟩ := hf a
    rw [he]
    exact hb z
  have nn (a : Fin 3) (z : ℤ) : 0 ≤ f a * ind (W r a) z := by
    apply mul_nonneg
    · rcases bf a with h|h <;> simp [h]
    · unfold ind; split <;> norm_num
  have le (z : ℤ) : w z ≤ 1 := by rcases hb z with h|h <;> simp [h]
  have hx0 : x = 0 := by
    rcases bx with h0|h1
    · exact h0
    obtain ⟨z,_,hp,hm⟩ := meet_center hr 0
    have he : cen r z = 2 := by simp [cen,ind,hp,hm]; norm_num
    have hwz := hw z
    rw [expand,h1,he] at hwz
    have ht : 0 ≤ ∑ a, f a * ind (W r a) z := sum_nonneg fun a _ => nn a z
    linarith [le z]
  have hsum (z : ℤ) : w z = ∑ a, f a * ind (W r a) z := by
    rw [hw,expand,hx0,zero_mul,zero_add]
  have active : ∃ a, f a = 1 := by
    by_contra! h
    have hz (a : Fin 3) : f a = 0 := (bf a).resolve_right (h a)
    obtain ⟨z,hnz⟩ := hn
    exact hnz (by rw [hsum]; simp [hz])
  obtain ⟨a,ha⟩ := active
  have off (b : Fin 3) (hne : b ≠ a) : f b = 0 := by
    rcases bf b with hb0|hb1
    · exact hb0
    obtain ⟨z,hz1,hz2⟩ := meet_W hr a b
    have hsub : ({b,a} : Finset (Fin 3)) ⊆ univ := subset_univ _
    have ht : (∑ i ∈ ({b,a} : Finset (Fin 3)), f i * ind (W r i) z) ≤
        ∑ i, f i * ind (W r i) z :=
      sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => nn i z)
    rw [← hsum] at ht
    simp only [sum_insert (show b ∉ ({a} : Finset (Fin 3)) by simpa using hne),
      sum_singleton,hb1,ha,ind,ite_eq_left hz1,ite_eq_left hz2,one_mul] at ht
    linarith [le z]
  refine ⟨a,?_⟩
  funext z
  rw [hsum,sum_eq_single_of_mem a (mem_univ _),ha,one_mul]
  intro b _ hne
  rw [off b hne,zero_mul]

end GF8
end
