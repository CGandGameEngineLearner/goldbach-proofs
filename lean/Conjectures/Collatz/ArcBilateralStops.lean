import Mathlib

/-!
# Stopping rectangles in the odd Collatz graph

The backward congruence uses the one-step lift in the local ArcIndex proof,
here with the nearest letter first. Forward steps include oddness in the
binary modulus. We count arbitrary stopping rectangles by their common
period and bound their union by truncating both observed walks.
-/

open Finset
open scoped Classical

namespace Bilateral

abbrev Word := List ℕ
abbrev Pair := Word × Word
abbrev Edge := ℕ → ℕ → ℕ → Prop

def ok (w : Word) := ∀ a ∈ w, a = 1 ∨ a = 2
def pre (v w : Word) := ∃ u : Word, w = v ++ u
def comp (v w : Word) := pre v w ∨ pre w v
def back : Edge := fun a x y => 2^a * x = 3*y+1
def fwd : Edge := fun a x y => 2^a * y = 3*x+1

def walk (e : Edge) (x : ℕ) (w : Word) :=
  ∃ p : ℕ → ℕ, p 0 = x ∧ (∀ i ≤ w.length, Odd (p i)) ∧
    ∀ i < w.length, e (w.getD i 0) (p i) (p (i+1))

variable {e : Edge} {x a : ℕ} {u v : Word}

lemma odd (h : walk e x u) : Odd x := by
  obtain ⟨p,rfl,ho,_⟩ := h
  exact ho 0 (Nat.zero_le _)

lemma nil : walk e x [] ↔ Odd x :=
  ⟨odd,fun hx => ⟨fun _ => x,rfl,fun _ _ => hx,fun i hi => by simp at hi⟩⟩

lemma cons : walk e x (a :: u) ↔ Odd x ∧ ∃ y, walk e y u ∧ e a x y := by
  constructor
  · rintro ⟨p,rfl,ho,he⟩
    refine ⟨ho 0 (by simp),p 1,⟨fun i => p (i+1),rfl,fun i hi =>
      ho _ (by simpa),fun i hi => ?_⟩,?_⟩
    · simpa [List.getD] using he (i+1) (by simpa)
    · simpa [List.getD] using he 0 (by simp)
  rintro ⟨hx,_,⟨p,rfl,ho,he⟩,h⟩
  let q : ℕ → ℕ := fun | 0 => x | n+1 => p n
  refine ⟨q,rfl,?_,?_⟩
  · rintro (_|i) hi
    · exact hx
    · exact ho i (by simpa using hi)
  rintro (_|i) hi
  · simpa [q,List.getD] using h
  · simpa [q,List.getD] using he i (by simpa using hi)

lemma ok_cons : ok (a :: u) ↔ (a = 1 ∨ a = 2) ∧ ok u := by
  simp [ok]

lemma ok_short (h : ok u) (n : ℕ) : ok (u.take n) :=
  fun _ ha => h _ (List.mem_of_mem_take ha)

lemma shorten (h : walk e x u) (n : ℕ) : walk e x (u.take n) := by
  induction n generalizing u x with
  | zero => simpa using (nil.mpr (odd h) : walk e x [])
  | succ n ih =>
    cases u with
    | nil => exact h
    | cons a u =>
      obtain ⟨hx,y,hy,eq⟩ := cons.mp h
      exact cons.mpr ⟨hx,y,ih hy,eq⟩

def forced (e : Edge) : Prop :=
  ∀ a b x y z, (a = 1 ∨ a = 2) → (b = 1 ∨ b = 2) → Odd y → Odd z →
    e a x y → e b x z → a = b ∧ y = z

lemma back_forced : forced back := by
  rintro a b x y z (rfl|rfl) (rfl|rfl) _ _ h k <;>
    norm_num [back] at h k ⊢ <;> omega

lemma fwd_forced : forced fwd := by
  rintro a b x y z (rfl|rfl) (rfl|rfl) ⟨i,hi⟩ ⟨j,hj⟩ h k <;>
    norm_num [fwd] at h k ⊢ <;> omega

lemma compatible (fe : forced e) (hu : ok u) (hv : ok v)
    (pu : walk e x u) (pv : walk e x v) : comp u v := by
  induction u generalizing v x with
  | nil => exact Or.inl ⟨v,rfl⟩
  | cons a u ih =>
    cases v with
    | nil => exact Or.inr ⟨_,rfl⟩
    | cons b v =>
      obtain ⟨ha,hu⟩ := ok_cons.mp hu
      obtain ⟨hb,hvt⟩ := ok_cons.mp hv
      obtain ⟨_,y,hy,ay⟩ := cons.mp pu
      obtain ⟨_,z,hz,bz⟩ := cons.mp pv
      obtain ⟨rfl,rfl⟩ := fe a b x y z ha hb (odd hy) (odd hz) ay bz
      rcases ih hu hvt hy hz with ⟨t,rfl⟩ | ⟨t,rfl⟩
      · exact Or.inl ⟨t,rfl⟩
      · exact Or.inr ⟨t,rfl⟩

lemma past {w : Word} (hw : ok w) :
    ∃ r : ℕ, ∀ x : ℕ, walk back x w ↔ Odd x ∧ x ≡ r [MOD 3 ^ w.length] := by
  induction w with
  | nil => exact ⟨0,fun x => by simpa [Nat.modEq_one] using (nil (x := x) (e := back))⟩
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := ok_cons.mp hw
    obtain ⟨r,hr⟩ := ih hw
    have hc := (show Nat.Coprime 2 3 by decide).pow a (w.length+1)
    obtain ⟨s,_,hs⟩ := Nat.exists_mul_mod_eq_of_coprime (3*r+1) hc (by positivity)
    have hpos : 0 < a := by omega
    refine ⟨s,fun x => ?_⟩
    rw [cons,List.length_cons]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro ⟨y,hy,he⟩
      apply Nat.ModEq.cancel_left_of_coprime hc.symm
      apply Nat.ModEq.trans _ (show 2^a*s ≡ 3*r+1 [MOD 3^(w.length+1)] from hs).symm
      unfold back at he
      rw [he,pow_succ']
      exact (((hr y).mp hy).2.mul_left' 3).add_right 1
    intro hx
    have h : 2^a*x ≡ 3*r+1 [MOD 3^(w.length+1)] := (hx.mul_left _).trans hs
    rw [pow_succ'] at h
    have h3 : 2^a*x % 3 = 1 :=
      (Nat.ModEq.of_mul_right _ h).trans Nat.ModEq.modulus_mul_add
    let y := 2^a*x/3
    have he : 2^a*x = 3*y+1 := by unfold y; omega
    have ev : 2 ∣ 2^a*x := dvd_mul_of_dvd_left (dvd_pow_self _ hpos.ne') _
    refine ⟨y,(hr y).mpr ⟨by rw [Nat.odd_iff]; omega,?_⟩,he⟩
    rw [he] at h
    exact Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (Nat.ModEq.add_right_cancel' 1 h)

lemma future {w : Word} (hw : ok w) :
    ∃ r : ℕ, ∀ x : ℕ, walk fwd x w ↔ x ≡ r [MOD 2 ^ (w.sum+1)] := by
  induction w with
  | nil =>
    refine ⟨1,fun x => ?_⟩
    rw [nil,Nat.odd_iff]
    rfl
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := ok_cons.mp hw
    obtain ⟨r,hr⟩ := ih hw
    have rp : 0 < r := by
      obtain ⟨i,hi⟩ := odd ((hr r).mpr Nat.ModEq.rfl)
      omega
    have hc := (show Nat.Coprime 3 2 by decide).pow_right (a + (w.sum+1))
    obtain ⟨s,_,hs⟩ := Nat.exists_mul_mod_eq_of_coprime (2^a*r-1) hc (by positivity)
    have hm : 3*s + 1 ≡ 2^a*r [MOD 2^(a+(w.sum+1))] := by
      have hv : 0 < 2^a*r := by positivity
      rw [← Nat.sub_add_cancel hv]
      exact (show 3*s ≡ 2^a*r-1 [MOD 2^(a+(w.sum+1))] from hs).add_right 1
    refine ⟨s,fun x => ?_⟩
    rw [cons,List.sum_cons,add_assoc]
    constructor
    · rintro ⟨_,y,hy,he⟩
      apply Nat.ModEq.cancel_left_of_coprime hc.symm
      apply Nat.ModEq.add_right_cancel' 1
      apply Nat.ModEq.trans _ hm.symm
      unfold fwd at he
      rw [← he,pow_add]
      exact ((hr y).mp hy).mul_left' _
    intro hx
    have h := ((hx.mul_left 3).add_right 1).trans hm
    rw [pow_add] at h
    have div : 2^a ∣ 3*x+1 :=
      Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.of_mul_right _ h).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
    obtain ⟨y,hy⟩ := div
    have hpos : 0 < a := by omega
    have ev : 2 ∣ 3*x+1 := by rw [hy]; exact dvd_mul_of_dvd_left (dvd_pow_self _ hpos.ne') _
    refine ⟨by rw [Nat.odd_iff]; omega, y, (hr y).mpr ?_,hy.symm⟩
    rw [hy] at h
    exact Nat.ModEq.mul_left_cancel' (by positivity : 2^a ≠ 0) h


def meets (x : ℕ) (z : Pair) := walk back x z.1 ∧ walk fwd x z.2

noncomputable def cell (M : ℕ) (z : Pair) := (range (2*M)).filter fun x => meets x z

def wt (z : Pair) : ℚ := 1 / ((3 : ℚ) ^ z.1.length * 2 ^ z.2.sum)

lemma both {z : Pair} (hu : ok z.1) (hv : ok z.2) :
    ∃ t : ℕ, ∀ x : ℕ, meets x z ↔ x ≡ t [MOD 3^z.1.length * 2^(z.2.sum+1)] := by
  obtain ⟨a,ha⟩ := past hu
  obtain ⟨b,hb⟩ := future hv
  have hc := (show Nat.Coprime 3 2 by decide).pow z.1.length (z.2.sum+1)
  let t := Nat.chineseRemainder hc a b
  refine ⟨t,fun x => ?_⟩
  unfold meets
  rw [ha,hb]
  constructor
  · exact fun h => Nat.chineseRemainder_modEq_unique hc h.1.2 h.2
  intro h
  have fx := (Nat.ModEq.of_mul_left _ h).trans t.property.2
  exact ⟨⟨odd ((hb _).mpr fx),(Nat.ModEq.of_mul_right _ h).trans t.property.1⟩,fx⟩

lemma count (d r m : ℕ) (hd : 0 < d) (dv : d ∣ m) :
    ((range m).filter fun x => x ≡ r [MOD d]).card * d = m := by
  obtain ⟨k,rfl⟩ := dv
  have eq : ((range (d*k)).filter fun x => x ≡ r [MOD d]) =
      (range k).image (fun i => d*i + r % d) := by
    ext x
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨lt,h⟩
      refine ⟨x/d,(Nat.div_lt_iff_lt_mul hd).mpr (by rwa [mul_comm]),?_⟩
      rw [← (show x % d = r % d from h),add_comm,Nat.mod_add_div]
    rintro ⟨i,hi,rfl⟩
    refine ⟨?_,?_⟩
    · calc
        _ < d*i+d := Nat.add_lt_add_left (Nat.mod_lt _ hd) _
        _ = d*(i+1) := (Nat.mul_succ _ _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ hi
    · exact Nat.ModEq.modulus_mul_add.trans (by simp [Nat.ModEq])
  rw [eq,card_image_of_injective,card_range,mul_comm]
  exact fun i j e => Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel e)

lemma sum_bound (h : ok u) : u.sum ≤ 2*u.length := by
  induction u with
  | nil => simp
  | cons a u ih =>
    obtain ⟨ha,hu⟩ := ok_cons.mp h
    simp only [List.sum_cons,List.length_cons]
    specialize ih hu
    omega

def valid (R S : ℕ) (z : Pair) :=
  ok z.1 ∧ ok z.2 ∧ z.1.length ≤ R ∧ z.2.length ≤ S

lemma card_cell {R S : ℕ} {z : Pair} (h : valid R S z) :
    ((cell (3^R*2^(2*S)) z).card : ℚ) = ↑(3^R*2^(2*S) : ℕ) * wt z := by
  obtain ⟨hu,hv,ur,vs⟩ := h
  have d1 : 3^z.1.length ∣ (3:ℕ)^R := pow_dvd_pow _ ur
  have d2 : 2^z.2.sum ∣ (2:ℕ)^(2*S) :=
    pow_dvd_pow _ ((sum_bound hv).trans (Nat.mul_le_mul_left 2 vs))
  have dv : 3^z.1.length * 2^(z.2.sum+1) ∣ 2*(3^R*2^(2*S) : ℕ) := by
    rw [pow_succ,← mul_assoc,mul_comm 2 (3^R*2^(2*S))]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul d1 d2) (dvd_refl 2)
  obtain ⟨r,hr⟩ := both hu hv
  have ce : (cell (3^R*2^(2*S)) z).card * (3^z.1.length * 2^(z.2.sum+1)) =
      2*(3^R*2^(2*S)) := by
    unfold cell
    simp_rw [hr]
    exact count _ _ _ (by positivity) dv
  rw [pow_succ,← mul_assoc (3^z.1.length),← mul_assoc,mul_comm 2 (3^R*2^(2*S))] at ce
  have ce' := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) ce
  unfold wt
  rw [← mul_div_assoc,mul_one,eq_div_iff (by positivity)]
  exact_mod_cast ce'


def words : ℕ → Finset Word
  | 0 => {[]}
  | n+1 => (words n).image (List.cons 1) ∪ (words n).image (List.cons 2)

lemma mem_words {n : ℕ} : u ∈ words n ↔ ok u ∧ u.length = n := by
  induction n generalizing u with
  | zero => cases u <;> simp [words,ok]
  | succ n ih =>
    cases u with
    | nil => simp [words]
    | cons a u =>
      simp only [words,mem_union,mem_image,ih,List.cons.injEq,ok_cons,List.length_cons,
        Nat.succ.injEq]
      constructor
      · rintro (⟨_,⟨h,e⟩,rfl,rfl⟩|⟨_,⟨h,e⟩,rfl,rfl⟩)
        · exact ⟨⟨Or.inl rfl,h⟩,e⟩
        · exact ⟨⟨Or.inr rfl,h⟩,e⟩
      rintro ⟨⟨(rfl|rfl),h⟩,e⟩
      · exact Or.inl ⟨u,⟨h,e⟩,rfl,rfl⟩
      · exact Or.inr ⟨u,⟨h,e⟩,rfl,rfl⟩

lemma word_mass (f : Word → ℚ) (a b : ℚ) (base : f [] = 1)
    (one : ∀ w, f (1 :: w) = a * f w) (two : ∀ w, f (2 :: w) = b * f w) (n : ℕ) :
    ∑ w ∈ words n, f w = (a+b)^n := by
  induction n with
  | zero => simp [words,base]
  | succ n ih =>
    have dis : Disjoint ((words n).image (List.cons 1)) ((words n).image (List.cons 2)) := by
      refine disjoint_left.mpr ?_
      intro w h k
      obtain ⟨u,_,rfl⟩ := mem_image.mp h
      simp at k
    rw [words,sum_union dis,sum_image (by simp [Set.InjOn]),sum_image (by simp [Set.InjOn])]
    simp_rw [one,two]
    rw [← mul_sum,← mul_sum,ih,pow_succ',add_mul]

lemma exact_mass (r s : ℕ) :
    ∑ z ∈ words r ×ˢ words s, wt z = ((2 : ℚ)/3)^r * ((3 : ℚ)/4)^s := by
  let f : Word → ℚ := fun u => 1/3^u.length
  let g : Word → ℚ := fun u => 1/2^u.sum
  have a : ∑ w ∈ words r, f w = ((2 : ℚ)/3)^r := by
    rw [word_mass f (1/3) (1/3) (by simp [f]) (by intro w; simp [f,pow_succ])
      (by intro w; simp [f,pow_succ])]
    norm_num
  have b : ∑ w ∈ words s, g w = ((3 : ℚ)/4)^s := by
    rw [word_mass g (1/2) (1/4) (by simp [g]) (by intro w; simp [g,pow_add]; ring)
      (by intro w; simp [g,pow_add]; ring)]
    norm_num
  rw [← a,← b,sum_product,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun v _ => by simp [wt,f,g,mul_comm]

lemma total {R S : ℕ} {B : Finset Pair} (hv : ∀ z ∈ B, valid R S z) :
    (∑ z ∈ B, ↑((cell (3^R*2^(2*S)) z).card) : ℚ) =
      ↑(3^R*2^(2*S) : ℕ) * ∑ z ∈ B, wt z := by
  rw [mul_sum]
  exact sum_congr rfl fun z hz => card_cell (hv z hz)

lemma union_exact {R S : ℕ} {B : Finset Pair} (hv : ∀ z ∈ B, valid R S z)
    (anti : ∀ z ∈ B, ∀ w ∈ B, comp z.1 w.1 → comp z.2 w.2 → z = w) :
    ((B.biUnion (cell (3^R*2^(2*S)))).card : ℚ) =
      ↑(3^R*2^(2*S) : ℕ) * ∑ z ∈ B, wt z := by
  have dis : (↑B : Set Pair).PairwiseDisjoint (cell (3^R*2^(2*S))) := by
    intro z hz w hw ne
    refine disjoint_left.mpr fun x hx hy => ne ?_
    obtain ⟨pu,pv⟩ := (mem_filter.mp hx).2
    obtain ⟨qu,qv⟩ := (mem_filter.mp hy).2
    exact anti z hz w hw
      (compatible back_forced (hv z hz).1 (hv w hw).1 pu qu)
      (compatible fwd_forced (hv z hz).2.1 (hv w hw).2.1 pv qv)
  rw [card_biUnion dis,Nat.cast_sum,total hv]


lemma bound {r s R S : ℕ} {B : Finset Pair} (hr : r ≤ R) (hs : s ≤ S)
    (hv : ∀ z ∈ B, valid R S z)
    (low : ∀ z ∈ B, r ≤ z.1.length ∧ s ≤ z.2.length)
    (anti : ∀ z ∈ B, ∀ w ∈ B, comp z.1 w.1 → comp z.2 w.2 → z = w) :
    ∑ z ∈ B, wt z ≤ ((2 : ℚ)/3)^r * ((3 : ℚ)/4)^s := by
  let M := 3^R*2^(2*S)
  let C := words r ×ˢ words s
  have cv : ∀ z ∈ C, valid R S z := by
    intro z hz
    obtain ⟨u,v⟩ := mem_product.mp hz
    obtain ⟨ho,he⟩ := mem_words.mp u
    obtain ⟨go,ge⟩ := mem_words.mp v
    exact ⟨ho,go,he ▸ hr,ge ▸ hs⟩
  have sub : B.biUnion (cell M) ⊆ C.biUnion (cell M) := by
    intro x hx
    obtain ⟨z,hz,seen⟩ := mem_biUnion.mp hx
    obtain ⟨ran,pu,pv⟩ := mem_filter.mp seen
    refine mem_biUnion.mpr ⟨(z.1.take r,z.2.take s),mem_product.mpr ⟨?_,?_⟩,
      mem_filter.mpr ⟨ran,shorten pu r,shorten pv s⟩⟩
    · exact mem_words.mpr ⟨ok_short (hv z hz).1 r,by
        rw [List.length_take,min_eq_left (low z hz).1]⟩
    · exact mem_words.mpr ⟨ok_short (hv z hz).2.1 s,by
        rw [List.length_take,min_eq_left (low z hz).2]⟩
  apply le_of_mul_le_mul_left _ (show (0 : ℚ) < (M : ℚ) by unfold M; positivity)
  rw [← exact_mass,← union_exact hv anti,← total cv]
  exact_mod_cast (card_le_card sub).trans card_biUnion_le

end Bilateral

open Bilateral

theorem Conjectures.Collatz.ArcBilateralStops : (by
  classical
  exact (let ok : List ℕ → Prop := fun w => ∀ a ∈ w, a = 1 ∨ a = 2;
    let pre : List ℕ → List ℕ → Prop := fun v w => ∃ u : List ℕ, w = v ++ u;
    let comp : List ℕ → List ℕ → Prop := fun v w => pre v w ∨ pre w v;
    let hit : ℕ → List ℕ × List ℕ → Prop := fun x z =>
      ∃ p q : ℕ → ℕ, p 0 = x ∧ q 0 = x ∧
      (∀ i : ℕ, i ≤ z.1.length → Odd (p i)) ∧ (∀ i : ℕ, i ≤ z.2.length → Odd (q i)) ∧
      (∀ i : ℕ, i < z.1.length → 2 ^ (z.1.getD i 0) * p i = 3 * p (i+1) + 1) ∧
      (∀ i : ℕ, i < z.2.length → 2 ^ (z.2.getD i 0) * q (i+1) = 3 * q i + 1);
    ∀ (r s R S : ℕ) (B : Finset (List ℕ × List ℕ)),
      r ≤ R → s ≤ S →
      (∀ z ∈ B, ok z.1 ∧ ok z.2 ∧ r ≤ z.1.length ∧ z.1.length ≤ R ∧ s ≤ z.2.length ∧ z.2.length ≤ S) →
      (∀ z ∈ B, ∀ w ∈ B, comp z.1 w.1 → comp z.2 w.2 → z = w) →
      let M : ℕ := 3 ^ R * 2 ^ (2*S);
      let X := (Finset.range (2*M)).filter (fun x => Odd x ∧ ∃ z ∈ B, hit x z);
      let P : ℚ := ∑ z ∈ B, 1 / ((3 : ℚ) ^ z.1.length * 2 ^ z.2.sum);
      (X.card : ℚ) = M * P ∧ P ≤ ((2 : ℚ)/3) ^ r * ((3 : ℚ)/4) ^ s)) := by
  intro ok₀ pre₀ comp₀ hit₀ r s R S B hr hs data anti M X P
  have vh : ∀ z ∈ B, valid R S z := by
    intro z hz
    obtain ⟨hu,hv,_,ur,_,vs⟩ := data z hz
    exact ⟨hu,hv,ur,vs⟩
  have low : ∀ z ∈ B, r ≤ z.1.length ∧ s ≤ z.2.length := by
    intro z hz
    obtain ⟨_,_,ur,_,vs,_⟩ := data z hz
    exact ⟨ur,vs⟩
  have eq : X = B.biUnion (cell M) := by
    ext x
    constructor
    · intro hx
      obtain ⟨ran,_,z,hz,p,q,hp,hq,op,oq,ep,eq⟩ := mem_filter.mp hx
      exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr
        ⟨ran,⟨p,hp,op,ep⟩,⟨q,hq,oq,eq⟩⟩⟩
    intro hx
    obtain ⟨z,hz,hc⟩ := mem_biUnion.mp hx
    obtain ⟨ran,pu,pv⟩ := mem_filter.mp hc
    have ho := odd pu
    obtain ⟨p,hp,op,ep⟩ := pu
    obtain ⟨q,hq,oq,eq⟩ := pv
    exact mem_filter.mpr ⟨ran,ho,z,hz,p,q,hp,hq,op,oq,ep,eq⟩
  rw [eq]
  exact ⟨union_exact vh anti,bound hr hs vh low anti⟩
