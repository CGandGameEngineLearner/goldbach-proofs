import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

/-! Two matchings with no closed set of four or six points. -/

namespace Sts19Six

open Finset

abbrev P := Fin 21
abbrev Points := Finset P

structure Circuit where
  X : Points
  size : X.card = 16
  f : P → P
  g : P → P
  fc : ∀ p ∈ X, f p ∈ X
  gc : ∀ p ∈ X, g p ∈ X
  fi : ∀ p ∈ X, f (f p) = p
  gi : ∀ p ∈ X, g (g p) = p
  fn : ∀ p ∈ X, f p ≠ p
  gn : ∀ p ∈ X, g p ≠ p
  sep : ∀ p ∈ X, f p ≠ g p
  barrier : ∀ S ⊆ X, (∀ p ∈ S, f p ∈ S ∧ g p ∈ S) →
    S.card ≠ 4 ∧ S.card ≠ 6

namespace Circuit

variable {L : Circuit} {r : P} {n m i j : Nat}

def seq (D : Circuit) (a : P) : Nat → P :=
  Nat.rec (motive := fun _ => P) a (fun k p => if k % 2 = 0 then D.f p else D.g p)

def Distinct (D : Circuit) (a : P) (l : Nat) : Prop :=
  ∀ {u v}, u < l → v < l → D.seq a u = D.seq a v → u = v


theorem advance (D : Circuit) (a : P) (k : Nat) :
    D.seq a (k+1) = if k % 2 = 0 then D.f (D.seq a k) else D.g (D.seq a k) := rfl

theorem inside (hr : r ∈ L.X) (k : Nat) : L.seq r k ∈ L.X := by
  induction k with
  | zero => exact hr
  | succ k ih =>
    rw [advance]
    split
    · exact L.fc _ ih
    · exact L.gc _ ih

theorem adj (hr : r ∈ L.X) (k : Nat) :
    (L.f (L.seq r k) = L.seq r (k+1) ∧ L.f (L.seq r (k+1)) = L.seq r k) ∨
    (L.g (L.seq r k) = L.seq r (k+1) ∧ L.g (L.seq r (k+1)) = L.seq r k) := by
  rw [advance]
  split
  · exact .inl ⟨rfl, L.fi _ (inside hr k)⟩
  · exact .inr ⟨rfl, L.gi _ (inside hr k)⟩

theorem next_ne (hr : r ∈ L.X) (k : Nat) : L.seq r (k+1) ≠ L.seq r k := by
  rw [advance]
  split
  · exact L.fn _ (inside hr k)
  · exact L.gn _ (inside hr k)

theorem neighbours (hr : r ∈ L.X) (k : Nat) :
    (L.f (L.seq r (k+1)) = L.seq r k ∧ L.g (L.seq r (k+1)) = L.seq r (k+2)) ∨
    (L.g (L.seq r (k+1)) = L.seq r k ∧ L.f (L.seq r (k+1)) = L.seq r (k+2)) := by
  by_cases hk : k % 2 = 0
  · left
    rw [advance L r (k+1), ite_eq_right (by omega), advance L r k, ite_eq_left hk]
    exact ⟨L.fi _ (inside hr k), rfl⟩
  · right
    rw [advance L r (k+1), ite_eq_left (by omega), advance L r k, ite_eq_right hk]
    exact ⟨L.gi _ (inside hr k), rfl⟩

theorem no_back (hr : r ∈ L.X) (k : Nat) : L.seq r (k+2) ≠ L.seq r k := by
  intro h
  rcases neighbours hr k with ⟨hf,hg⟩ | ⟨hg,hf⟩
  · exact L.sep _ (inside hr (k+1)) (hf.trans (hg.trans h).symm)
  · exact L.sep _ (inside hr (k+1)) ((hf.trans h).trans hg.symm)

theorem repeat_at_zero (hr : r ∈ L.X) (hd : L.Distinct r (m+1))
    (hi : i < m+1) (hh : L.seq r (m+1) = L.seq r i) : i = 0 := by
  cases i with
  | zero => rfl
  | succ i =>
    exfalso
    have hlt : i + 1 < m := by
      by_contra! hle
      have he : i+1=m := by omega
      rw [he] at hh
      exact next_ne hr m hh
    have back := adj hr m
    rw [hh] at back
    have hprev : L.seq r m = L.seq r i ∨ L.seq r m = L.seq r (i+2) := by
      rcases back with hf | hg <;> rcases neighbours hr i with h | h <;>
        first | exact Or.inl (hf.2.symm.trans h.1)
              | exact Or.inr (hf.2.symm.trans h.2)
              | exact Or.inl (hg.2.symm.trans h.1)
              | exact Or.inr (hg.2.symm.trans h.2)
    rcases hprev with h | h
    · have := hd (by omega) (by omega) h
      omega
    · have he := hd (by omega) (by omega) h
      rw [he] at hh
      exact no_back hr (i+1) hh


def part (D : Circuit) (a : P) (l : Nat) : Points := (range l).image (D.seq a)

theorem part_le (hr : r ∈ L.X) (n : Nat) : L.part r n ⊆ L.X := by
  intro p hp
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
  exact inside hr i

theorem part_size (hd : L.Distinct r n) : (L.part r n).card = n := by
  unfold part
  rw [card_image_of_injOn,card_range]
  intro i hi j hj h
  exact hd (mem_range.mp hi) (mem_range.mp hj) h

theorem closed_large (D : Circuit) {S : Points} (hs : S ⊆ D.X)
    (h : ∀ p ∈ S, D.f p ∈ S ∧ D.g p ∈ S) (hne : 0 < S.card) : 3 ≤ S.card := by
  obtain ⟨p,hp⟩ := card_pos.mp hne
  have hin : p ∈ D.X := hs hp
  have hsub : ({p, D.f p, D.g p} : Points) ⊆ S := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨hp, h p hp⟩
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem, card_pair (D.sep p hin)] at hcard
  · exact hcard
  · simp [Ne.symm (D.fn p hin), Ne.symm (D.gn p hin)]

theorem closed_rest (D : Circuit) {S : Points}
    (h : ∀ p ∈ S, D.f p ∈ S ∧ D.g p ∈ S) :
    ∀ p ∈ D.X \ S, D.f p ∈ D.X \ S ∧ D.g p ∈ D.X \ S := by
  intro p hp
  obtain ⟨hin,hout⟩ := mem_sdiff.mp hp
  constructor
  · refine mem_sdiff.mpr ⟨D.fc p hin, fun hc => hout ?_⟩
    simpa only [D.fi p hin] using (h _ hc).1
  · refine mem_sdiff.mpr ⟨D.gc p hin, fun hc => hout ?_⟩
    simpa only [D.gi p hin] using (h _ hc).2

theorem even_cycle (D : Circuit) {S : Points} (hs : S ⊆ D.X)
    (h : ∀ p ∈ S, D.f p ∈ S ∧ D.g p ∈ S) (hne : 0 < S.card)
    (he : S.card % 2 = 0) : 8 ≤ S.card := by
  have hv := D.closed_large hs h hne
  have hb := D.barrier S hs h
  omega

theorem cycle_length (hr : r ∈ L.X) (hd : L.Distinct r (m+1))
    (h : L.seq r (m+1) = r) : 8 ≤ m+1 := by
  have he : m % 2 ≠ 0 := by
    intro he
    have h1 : L.seq r m = L.seq r 1 := by
      change L.seq r m = L.f r
      have hret : L.f (L.seq r m) = r := by simpa [advance L r m, he] using h
      exact (L.fi _ (inside hr m)).symm.trans (congrArg L.f hret)
    have hm : m ≠ 0 := by
      rintro rfl
      exact next_ne hr 0 h
    have := hd (by omega) (by omega) h1
    omega
  have hlast : L.g r = L.seq r m := by
    have hh : L.g (L.seq r m) = r := by simpa [advance L r m, he] using h
    exact (congrArg L.g hh.symm).trans (L.gi _ (inside hr m))
  have hmem : ∀ i, i ≤ m+1 → L.seq r i ∈ L.part r (m+1) := by
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with hl | rfl
    · exact mem_image.mpr ⟨i,mem_range.mpr hl,rfl⟩
    · exact mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),h.symm⟩
  have hs := part_size hd
  have hclose : ∀ p ∈ L.part r (m+1),
      L.f p ∈ L.part r (m+1) ∧ L.g p ∈ L.part r (m+1) := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have hi' := mem_range.mp hi
    cases i with
    | zero =>
      change L.f r ∈ _ ∧ L.g r ∈ _
      rw [hlast]
      exact ⟨hmem 1 (by omega),hmem m (by omega)⟩
    | succ i =>
      rcases neighbours hr i with ⟨hf,hg⟩ | ⟨hg,hf⟩
      · rw [hf,hg]
        exact ⟨hmem i (by omega), hmem (i+2) (by omega)⟩
      · rw [hf,hg]
        exact ⟨hmem (i+2) (by omega), hmem i (by omega)⟩
  have hsize := L.even_cycle (part_le hr _) hclose (by omega) (by omega)
  rwa [hs] at hsize


theorem distinct (hr : r ∈ L.X) (n : Nat) (hn : n ≤ 8) : L.Distinct r n := by
  induction n with
  | zero => intro i j hi; omega
  | succ n ih =>
    have hd : L.Distinct r n := ih (by omega)
    have hnew : ∀ i < n, L.seq r n ≠ L.seq r i := by
      intro i hi h
      cases n with
      | zero => omega
      | succ m =>
        have he := repeat_at_zero hr hd hi h
        rw [he] at h
        have hl := cycle_length hr hd h
        omega
    intro i j hi hj he
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl <;>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
    · exact hd hi' hj' he
    · exact (hnew _ hi' he.symm).elim
    · exact (hnew _ hj' he).elim
    · rfl

/-- An invariant set of size eight is exactly one alternating circuit. -/
def Octet (D : Circuit) (S : Points) : Prop :=
  S ⊆ D.X ∧ S.card = 8 ∧ ∀ p ∈ S, D.f p ∈ S ∧ D.g p ∈ S

variable {S : Points}

theorem Octet.other (hs : L.Octet S) : L.Octet (L.X \ S) :=
  ⟨sdiff_subset, by rw [card_sdiff_of_subset hs.1,L.size,hs.2.1], L.closed_rest hs.2.2⟩

theorem inside_octet (hs : L.Octet S) (hr : r ∈ S) (n : Nat) : L.seq r n ∈ S := by
  induction n with
  | zero => exact hr
  | succ n ih =>
    rw [advance]
    split
    · exact (hs.2.2 _ ih).1
    · exact (hs.2.2 _ ih).2

theorem cover (hs : L.Octet S) (hr : r ∈ S) : L.part r 8 = S := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact inside_octet hs hr i
  · rw [part_size (distinct (L := L) (hs.1 hr) 8 le_rfl),hs.2.1]

theorem returns (hs : L.Octet S) (hr : r ∈ S) : L.seq r 8 = r := by
  have hp : L.seq r 8 ∈ L.part r 8 := by rw [cover hs hr]; exact inside_octet hs hr 8
  obtain ⟨i,hi,h⟩ := mem_image.mp hp
  have he := repeat_at_zero (L := L) (m := 7) (hs.1 hr) (distinct (hs.1 hr) 8 le_rfl)
    (mem_range.mp hi) h.symm
  rw [he] at h
  exact h.symm

theorem long (hr : r ∈ L.X) :
    let step := fun u => L.f (L.g u)
    let u := step (L.f r)
    u ≠ L.g r ∧ step u ≠ L.g r := by
  have hn : ∀ i, 0 < i → i < 8 → L.seq r i ≠ r := by
    intro i hp hi he
    have := distinct hr 8 le_rfl hi (show 0 < 8 by decide) he
    omega
  have h1 := hn 4 (by decide) (by decide)
  have h2 := hn 6 (by decide) (by decide)
  exact ⟨fun h => h1 ((congrArg L.g h).trans (L.gi _ hr)),
    fun h => h2 ((congrArg L.g h).trans (L.gi _ hr))⟩

end Circuit

/-- A derived triple system with the two small closed sizes excluded. -/
structure Space where
  V : Points
  size : V.card = 19
  f : P → P → P
  comm : ∀ {x y}, x ∈ V → y ∈ V → x ≠ y → f x y = f y x
  pair : ∀ {x y}, x ∈ V → y ∈ V → x ≠ y →
    f x y ∈ V ∧ f x y ≠ x ∧ f x y ≠ y ∧ f x (f x y) = y
  barrier : ∀ {x y}, x ∈ V → y ∈ V → x ≠ y →
    ∀ S ⊆ V \ {x,y,f x y}, (∀ p ∈ S, f x p ∈ S ∧ f y p ∈ S) →
      S.card ≠ 4 ∧ S.card ≠ 6

namespace Space

def part (D : Space) (x y : P) : Points := D.V \ {x,y,D.f x y}

variable {D : Space} {x y p : P}

theorem part_mem : p ∈ D.part x y ↔ p ∈ D.V ∧ p ≠ x ∧ p ≠ y ∧ p ≠ D.f x y := by
  simp [part]

theorem part_card (hx : x ∈ D.V) (hy : y ∈ D.V) (hne : x ≠ y) :
    (D.part x y).card = 16 := by
  obtain ⟨hz,hzx,hzy,_⟩ := D.pair hx hy hne
  have hs : ({x,y,D.f x y} : Points) ⊆ D.V := by
    simp [insert_subset_iff,hx,hy,hz]
  unfold part
  rw [card_sdiff_of_subset hs, D.size, card_insert_of_notMem, card_pair hzy.symm]
  simp [hne,hzx.symm]

theorem part_symm (hx : x ∈ D.V) (hy : y ∈ D.V) (hne : x ≠ y) :
    D.part y x = D.part x y := by
  ext p
  rw [part_mem,part_mem,D.comm hx hy hne]
  exact ⟨fun h => ⟨h.1,h.2.2.1,h.2.1,h.2.2.2⟩,
    fun h => ⟨h.1,h.2.2.1,h.2.1,h.2.2.2⟩⟩

theorem image_mem (hx : x ∈ D.V) (hy : y ∈ D.V) (hne : x ≠ y)
    (hp : p ∈ D.part x y) : D.f x p ∈ D.part x y := by
  obtain ⟨h,hpx,hpy,hpz⟩ := part_mem.mp hp
  obtain ⟨hr,hrx,_,hi⟩ := D.pair hx h hpx.symm
  refine part_mem.mpr ⟨hr,hrx,fun he => hpz ?_, fun he => hpy ?_⟩
  · exact hi.symm.trans (congrArg (D.f x) he)
  · exact hi.symm.trans ((congrArg (D.f x) he).trans (D.pair hx hy hne).2.2.2)

def circuit (D : Space) {x y : P} (hx : x ∈ D.V) (hy : y ∈ D.V) (hne : x ≠ y) : Circuit where
  X := D.part x y
  size := part_card hx hy hne
  f := D.f x
  g := D.f y
  fc := fun _ => image_mem hx hy hne
  gc := by
    rw [part_symm hy hx hne.symm]
    exact fun _ => image_mem hy hx hne.symm
  fi := fun _ h =>
    (D.pair hx (part_mem.mp h).1 (part_mem.mp h).2.1.symm).2.2.2
  gi := fun _ h =>
    (D.pair hy (part_mem.mp h).1 (part_mem.mp h).2.2.1.symm).2.2.2
  fn := fun _ h =>
    (D.pair hx (part_mem.mp h).1 (part_mem.mp h).2.1.symm).2.2.1
  gn := fun _ h =>
    (D.pair hy (part_mem.mp h).1 (part_mem.mp h).2.2.1.symm).2.2.1
  sep := by
    intro p hp he
    obtain ⟨h,hpx,hpy,_⟩ := part_mem.mp hp
    rw [D.comm hx h hpx.symm, D.comm hy h hpy.symm] at he
    exact hne ((D.pair h hx hpx).2.2.2.symm.trans
      ((congrArg (D.f p) he).trans (D.pair h hy hpy).2.2.2))
  barrier := D.barrier hx hy hne

theorem long (hx : x ∈ D.V) (ha : p ∈ D.V) (hne : x ≠ p) (hy : y ∈ D.V)
    (hyx : y ≠ x) (hyp : y ≠ p) (hyb : y ≠ D.f x p) :
    let step := fun u => D.f y (D.f x u)
    let u := step (D.f y p)
    u ≠ D.f x p ∧ step u ≠ D.f x p := by
  have hp : p ∈ D.part y x := by
    rw [part_symm hx hy hyx.symm]
    refine part_mem.mpr ⟨ha,hne.symm,hyp.symm,fun h => hyb ?_⟩
    rw [h,(D.pair hx hy hyx.symm).2.2.2]
  exact Circuit.long (L := D.circuit hy hx hyx) hp

end Space

end Sts19Six
