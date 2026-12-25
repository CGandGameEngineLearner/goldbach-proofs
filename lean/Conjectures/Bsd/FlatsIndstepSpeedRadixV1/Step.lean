import Mathlib
import Conjectures.Bsd.FlatsIndstepSpeedRadixV1.Mixer

/-!
Sparse color repair and one radix digit stripping step (Repair, Step)
for FlatsIndstepSpeedRadixV1.
-/

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Radix

open scoped Classical BigOperators Conjectures.Bsd.ShaFlatsIndstepV1.RadixWire
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Speed
open Conjectures.Bsd.ShaFlatsIndstepV1.RadixWire

variable {I α C : Type}

/-! ## 1. Sparse Color Repair (Repair) -/

section zone

variable (P : I → Prop) [Finite I] [Bus C] [Finite (Bus.Pin C)]

def zone (want has : I → C) (x : I → α) : I → α :=
  let y := gatherColor (fun i : Subtype P => want i) (fun i => has i) (fun i => x i)
  fun i => if h : P i then y ⟨i, h⟩ else x i

lemma zone_same (want has : I → C) (x : I → α) : Same (zone P want has x) x := by
  let e := matchColor (fun i : Subtype P => want i) (fun i => has i)
  refine ⟨Equiv.Perm.ofSubtype e, fun i => ?_⟩
  by_cases h : P i
  · simp only [Equiv.Perm.ofSubtype_apply_of_mem e h, zone, dite_eq_left h]; rfl
  · simp only [Equiv.Perm.ofSubtype_apply_of_not_mem e h, zone, dite_eq_right h]

private lemma pop_sub (p : I → Prop) :
    pop (fun i : Subtype P => p i) + pop (fun i => ¬ P i ∧ p i) = pop p := by
  rw [show pop (fun i : Subtype P => p i) = pop (fun i => P i ∧ p i) from
    Nat.card_congr ⟨fun i => ⟨i.1, i.1.2, i.2⟩, fun i => ⟨⟨i.1, i.2.1⟩, i.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩]
  let _ := Fintype.ofFinite I
  rw [pop_eq, pop_eq, pop_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : P i <;> simp [h]

lemma zone_ok (want : I → C) (color : α → C) (x : I → α)
    (h : Same (fun i => color (x i)) want)
    (outside : ∀ i, ¬ P i → color (x i) = want i) (i : I) :
    color (zone P want (fun j => color (x j)) x i) = want i := by
  by_cases pi : P i
  case neg =>
    simp only [zone, dite_eq_right pi]; exact outside _ pi
  simp only [zone, dite_eq_left pi, gatherColor]
  refine matchColor_eq (fun j : Subtype P => want j) (fun j => color (x j)) ?_ ⟨i, pi⟩
  intro c
  have out : (fun i => ¬ P i ∧ want i = c) = (fun i => ¬ P i ∧ color (x i) = c) := by
    ext i
    by_cases p : P i
    · simp [p]
    · rw [outside _ p]
  apply Nat.add_right_cancel (m := pop (fun i => ¬ P i ∧ want i = c))
  rw [pop_sub P (fun i => want i = c), out, pop_sub P (fun i => color (x i) = c)]
  exact (h.pop (· = c)).symm

lemma zone_gates [Bus α] [Finite (Bus.Pin α)] :
    Gates (fun p : (I → C) × (I → C) × (I → α) => zone P p.1 p.2.1 p.2.2)
      (pairCost (Subtype P) C α) := by
  let Q := (I → C) × (I → C) × (I → α)
  have hsub : Cost (.own Q)
      (fun p => ((fun i : Subtype P => p.1 i.1), (fun i : Subtype P => p.2.1 i.1),
        (fun i : Subtype P => p.2.2 i.1))) 0 :=
    (Cost.piZero (fun i : Subtype P => (Cost.own Q).fst.eval i.1)).pair
      ((Cost.piZero (fun i : Subtype P => (Cost.own Q).snd.fst.eval i.1)).pair
       (Cost.piZero (fun i : Subtype P => (Cost.own Q).snd.snd.eval i.1)))
  have hy := hsub.map (gatherColor_gates (I := Subtype P) (C := C) (α := α))
  rw [zero_add] at hy
  refine (hy.bind (Cost.piZero (fun i : I => ?_))).le (by omega)
  by_cases hi : P i
  · exact ((Cost.last _ _).eval ⟨i, hi⟩).congr (fun p => by simp [zone, hi])
  · exact (((Cost.own Q).weaken _).snd.snd.eval i).congr (fun p => by simp [zone, hi])

end zone

section repairSec
variable [Finite I] [Bus C] [Finite (Bus.Pin C)]

def repair (k : ℕ) (want has : I → C) (x : I → α) : I → α :=
  let m := fun i => has i ≠ want i
  unpack m (zone (fun j => j.val < k) (pack m want) (pack m has) (pack m x))

lemma repair_same (k : ℕ) (want has : I → C) (x : I → α) : Same (repair k want has x) x :=
  let m := fun i => has i ≠ want i
  (Same.pull _ (compact m)).trans
    ((zone_same (fun j : Fin (Nat.card I) => j.val < k) (pack m want) (pack m has) (pack m x)).trans
      (Same.pull x (compact m).symm))

lemma repair_ok (k : ℕ) (want : I → C) (color : α → C) (x : I → α)
    (h : Same (fun i => color (x i)) want)
    (err : pop (fun i => color (x i) ≠ want i) ≤ k) (i : I) :
    color (repair k want (fun j => color (x j)) x i) = want i := by
  let m := fun i => color (x i) ≠ want i
  have eq : pack m want (compact m i) = want i := congrArg want ((compact m).symm_apply_apply _)
  refine (zone_ok (fun j : Fin (Nat.card I) => j.val < k) (pack m want) color (pack m x)
    ?_ ?_ _).trans eq
  · exact (Same.pull (fun j => color (x j)) (compact m).symm).trans
      (h.trans (Same.pull want (compact m).symm).symm)
  · intro j out
    by_contra bad
    exact out (((compact_symm m _).mp bad).trans_le err)

lemma repair_gates [Bus α] [Finite (Bus.Pin α)] (k : ℕ) :
    Gates (fun p : (I → C) × (I → C) × (I → α) => repair k p.1 p.2.1 p.2.2)
      (Nat.card I * (2 * width C + 1) +
        (2 * compactCost I C + compactCost I α +
          pairCost {j : Fin (Nat.card I) // j.val < k} C α + compactCost I α)) := by
  let Q := (I → C) × (I → C) × (I → α)
  let m (p : Q) (i : I) : Prop := p.2.1 i ≠ p.1 i
  have hm : Cost (.own Q) m (Nat.card I * (2 * width C + 1)) :=
    Cost.piConst (fun i =>
      (((((Cost.own Q).snd.fst.eval i).pair ((Cost.own Q).fst.eval i)).map Gates.eq_pin).notProp).le
        (by omega))
  apply hm.bind
  let D1 := (Deck.own Q).add m
  have hm1 : Cost D1 m 0 := Cost.last _ _
  have hq1 : Cost D1 (id : Q → Q) 0 := (Cost.own Q).weaken _
  have hpw : Cost D1 (fun p => pack (m p) p.1) (compactCost I C) :=
    ((hm1.pair hq1.fst).map (pack_gates (I := I) (α := C))).le (by omega)
  have hph : Cost D1 (fun p => pack (m p) p.2.1) (compactCost I C) :=
    ((hm1.pair hq1.snd.fst).map (pack_gates (I := I) (α := C))).le (by omega)
  have hpx : Cost D1 (fun p => pack (m p) p.2.2) (compactCost I α) :=
    ((hm1.pair hq1.snd.snd).map (pack_gates (I := I) (α := α))).le (by omega)
  have hz : Cost D1
      (fun p => zone (fun j : Fin (Nat.card I) => j.val < k)
        (pack (m p) p.1) (pack (m p) p.2.1) (pack (m p) p.2.2))
      (2 * compactCost I C + compactCost I α +
        pairCost {j : Fin (Nat.card I) // j.val < k} C α) :=
    ((hpw.pair (hph.pair hpx)).map
      (zone_gates (I := Fin (Nat.card I)) (C := C) (α := α) (fun j => j.val < k))).le (by omega)
  exact ((hm1.pair hz).map (unpack_gates (I := I) (α := α))).le (by omega)

lemma prefix_size (n k : ℕ) : Nat.card {j : Fin n // j.val < k} ≤ k := by
  refine le_trans ?_ (Nat.card_fin k).le
  refine Nat.card_le_card_of_injective (fun j => (⟨j.1.val, j.2⟩ : Fin k)) (fun j j' h => ?_)
  dsimp only at h
  exact Subtype.ext (Fin.ext (congrArg (fun x : Fin k => x.val) h))

end repairSec

/-! ## 2. Frame and Digit-Stripping Step (Step) -/

abbrev Slots (B b : ℕ) := Fin B × Fin b

structure Frame (t b B m n : ℕ) where
  split : Fin n ≃ Slots t m
  high : Monotone fun i => (split i).1
  split_cost : Gates (fun i => split i) 0
  place : Slots B b ≃ Slots t m
  color : Fin b → Fin t
  sorted : Monotone color
  place_color (p) : (place p).1 = color p.2
  weave : Equiv.Perm (Slots B b)
  mixing : Mixer t weave

variable {t b B m n w : ℕ}

private lemma high_split (t m : ℕ) :
    Monotone (fun i : Fin (t * m) => (finProdFinEquiv.symm i).1) := by
  intro i j h
  exact Nat.div_le_div_right h

private lemma split_cost_pow (t m : ℕ) (pm : 0 < m) (hm : Binary m) :
    Gates (fun i : Fin (t * m) => finProdFinEquiv.symm i) 0 := by
  obtain ⟨k, rfl⟩ := hm.resolve_left pm.ne'
  refine (Gates.fin_split_pow t k).congr ?_
  intro i
  ext <;> simp [finProdFinEquiv]

lemma frame {s : ℕ} (ht : 256 ≤ t) (hb : b = t ^ 128) (pb : b = t * s)
    (hB : 0 < B) (hm : m = B * s) (bm : Binary m) (hn : n = t * m) :
    Nonempty (Frame t b B m n) := by
  subst n; subst m
  rw [pb] at hb ⊢
  have hs_pos : 0 < s := by
    by_contra! h0
    have hs0 : s = 0 := by omega
    rw [hs0, mul_zero] at hb
    have hpow : 0 < t ^ 128 := pow_pos (by omega) 128
    omega
  have hm_pos : 0 < B * s := Nat.mul_pos hB hs_pos
  have : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  obtain ⟨σ, hσ⟩ := mixer (I := Fin B) ht hb
  let swap : (Fin B × Slots t s) ≃ (Fin t × Slots B s) :=
    ⟨(fun x => (x.2.1, x.1, x.2.2)), (fun x => (x.2.1, x.1, x.2.2)), fun _ => rfl, fun _ => rfl⟩
  exact ⟨{
    split := finProdFinEquiv.symm
    high := high_split _ _
    split_cost := split_cost_pow _ _ hm_pos bm
    place := (Equiv.prodCongr (.refl _) finProdFinEquiv.symm).trans
      (swap.trans (Equiv.prodCongr (.refl _) finProdFinEquiv))
    color := fun i => (finProdFinEquiv.symm i).1
    sorted := high_split _ _
    place_color := fun _ => rfl
    weave := σ
    mixing := hσ }⟩

namespace Frame
variable (f : Frame t b B m n)

def readKey (x : Fin n) : Slots t m := f.split x

lemma read_gates : Gates f.readKey 0 := f.split_cost

def key (x : Rec n w) : Fin t := (f.readKey x.1).1

def input (c : Call n w) : Rows B b n w :=
  fun p =>
    let i := f.split.symm (f.place p)
    (c.dst i, c.src i)

def target (c : Call n w) : Slots t m → Rec n w :=
  fun p => (f.split.symm p, c.tgt (f.split.symm p))

lemma valid_iff (c : Call n w) : c.Valid ↔ Same (f.input c) (f.target c) := by
  suffices h : c.Valid ↔ Same (fun i => (c.dst i, c.src i)) (fun i => (i, c.tgt i)) by
    have inEq : Same (f.input c) _ := Same.pull (fun i => (c.dst i, c.src i))
      (f.place.trans f.split.symm)
    have targEq : Same (f.target c) _ := Same.pull (fun i => (i, c.tgt i)) f.split.symm
    exact h.trans ⟨fun s => inEq.trans (s.trans targEq.symm), fun s =>
      inEq.symm.trans (s.trans targEq)⟩
  constructor
  · exact fun v => ⟨Equiv.ofBijective _ v.1, fun i => Prod.ext rfl (v.2 i).symm⟩
  · rintro ⟨e, g⟩
    have d : c.dst = ⇑e := funext fun i => congrArg Prod.fst (g i)
    unfold Call.Valid; rw [d]
    exact ⟨e.bijective, fun i => congrArg Prod.snd (g i).symm⟩

lemma key_target (c : Call n w) (p) : f.key (f.target c p) = p.1 :=
  congrArg Prod.fst (f.split.apply_symm_apply p)

lemma want_same (c : Call n w) :
    Same (fun p => f.key (f.target c p)) (fun p : Slots B b => f.color p.2) :=
  Same.symm ⟨f.place, fun p => (f.place_color p).symm.trans (f.key_target c _).symm⟩

section Child
variable (c : Call n w) (z : Slots t m → Rec n w)

def child (i : Fin t) : Call m w :=
  ⟨(fun j => (f.readKey (z (i, j)).1).2),
    (fun j => (z (i, j)).2),
    (fun j => c.tgt (f.split.symm (i, j)))⟩

def buck : Prop := ∀ p, f.key (z p) = p.1

lemma child_iff (ok : f.buck z) :
    (∀ i, (f.child c z i).Valid) ↔ Same z (f.target c) := by
  let d i := (f.child c z i).dst
  constructor
  · intro good
    refine Same.row (fun i => ⟨Equiv.ofBijective (d i) (good i).1, fun j => Prod.ext ?_ ?_⟩)
    · change (z (i, j)).1 = f.split.symm (i, d i j)
      exact f.split.eq_symm_apply.mpr (Prod.ext (ok _) rfl)
    · exact ((good i).2 j).symm
  · rintro ⟨e, r⟩
    intro i
    have eij j : e (i, j) = (i, d i j) := by
      suffices e (i, j) = f.split (z (i, j)).1 from this.trans (Prod.ext (ok _) rfl)
      rw [r]; exact (f.split.apply_symm_apply _).symm
    constructor
    · refine Finite.injective_iff_bijective.mp (fun j k eq => ?_)
      change d i j = d i k at eq
      have g : e (i, j) = e (i, k) := by rw [eij, eij, eq]
      exact congrArg Prod.snd (e.injective g)
    · intro j
      have h := r (i, j)
      rw [eij] at h
      exact congrArg Prod.snd h.symm

end Child

abbrev Witness (B b n w : ℕ) := Table B b n w × Table B b n w

def woven (s : Table B b n w) (p : Slots B b) : Rec n w :=
  s.1 (f.weave p)

def first (c : Call n w) : Table B b n w := Local.sort (f.input c)

def second (c : Call n w) : Table B b n w := Local.sort (f.woven (f.first c))

def witness (c : Call n w) : Witness B b n w := (f.first c, f.second c)

lemma second_same (c : Call n w) : Same (f.second c).1 (f.input c) :=
  (Local.same _).trans
    ((Same.pull (f.first c).1 f.weave).trans (Local.same _))

lemma sorted_key (x : Rows B b n w) :
    Sorted (fun p => f.key ((Local.sort x).1 p)) :=
  fun i => f.high.comp (Local.sorted x i)

def correct (y : Rows B b n w) : Slots t m → Rec n w :=
  let z := repair (Nat.card (Slots B b) / t ^ 8)
    (fun p => f.color p.2) (fun p => f.key (y p)) y
  fun p => z (f.place.symm p)

lemma correct_same (y : Rows B b n w) : Same (f.correct y) y :=
  (Same.pull _ f.place.symm).trans
    (repair_same (Nat.card (Slots B b) / t ^ 8)
      (fun p : Slots B b => f.color p.2) (fun p => f.key (y p)) y)

lemma buck_correct (c : Call n w) (h : c.Valid) :
    f.buck (f.correct (f.second c).1) := by
  have s := (((f.second_same c).trans ((f.valid_iff _).mp h)).map f.key).trans (f.want_same c)
  have err : pop (fun p => f.key ((f.second c).1 p) ≠ f.color p.2) ≤
      Nat.card (Slots B b) / t ^ 8 :=
    f.mixing (f.sorted_key (f.input c)) (f.sorted_key _) f.sorted
      (fun i => (Local.row (f.woven (f.first c)) i).map f.key) s
  intro p
  exact (repair_ok _ _ _ _ s err (f.place.symm p)).trans
    ((f.place_color _).symm.trans (congrArg Prod.fst (f.place.apply_symm_apply p)))

lemma buckets_iff (c : Call n w) :
    let z := f.correct (f.second c).1
    f.buck z ∧ (∀ i, (f.child c z i).Valid) ↔ c.Valid := by
  have s := (f.correct_same _).trans (f.second_same c)
  constructor
  · rintro ⟨b, v⟩
    exact (f.valid_iff c).mpr (s.symm.trans ((f.child_iff _ _ b).mp v))
  · intro v
    have b := f.buck_correct c v
    exact ⟨b, (f.child_iff _ _ b).mpr (s.trans ((f.valid_iff c).mp v))⟩

end Frame

section Join
variable {α : Type} {n m : ℕ}

def concat (x : Fin n → α) (y : Fin m → α) : Fin (n + m) → α :=
  fun i => if h : i.val < n then x ⟨_, h⟩ else y ⟨i.val - n, by omega⟩

lemma concat_gates [Bus α] :
    Gates (fun p : (Fin n → α) × (Fin m → α) => concat p.1 p.2) 0 := by
  apply Cost.piZero
  intro i
  by_cases hi : i.val < n
  · exact ((Cost.own _).fst.eval ⟨i.val, hi⟩).congr (fun p => by simp [concat, hi])
  · exact ((Cost.own _).snd.eval ⟨i.val - n, by omega⟩).congr (fun p => by simp [concat, hi])

lemma concat_all {P : α → Prop} (x : Fin n → α) (y : Fin m → α) :
    (∀ i, P (concat x y i)) ↔ (∀ i, P (x i)) ∧ ∀ i, P (y i) := by
  unfold concat
  constructor
  · intro h
    constructor
    · intro i; simpa using h ⟨i, by omega⟩
    · intro i; simpa using h ⟨n + i, by omega⟩
  · rintro ⟨hx, hy⟩ i
    split
    · exact hx _
    · exact hy _

end Join

namespace Frame
variable (f : Frame t b B m n)

def run (c : Call n w) (u : Witness B b n w) :
    Prop × (Fin (B + B) → Call b (4 * w)) × (Fin t → Call m w) :=
  let z := f.correct u.2.1
  (Local.check u.1 ∧ Local.check u.2 ∧ f.buck z,
    concat (Local.socket (f.input c) u.1) (Local.socket (f.woven u.1) u.2),
    f.child c z)

lemma run_verify (h : Nat.clog 2 n ≤ w) (c : Call n w) (u : Witness B b n w) :
    ((f.run c u).1 ∧ (∀ i, ((f.run c u).2.1 i).Valid) ∧ (∀ i, ((f.run c u).2.2 i).Valid))
      ↔ u = f.witness c ∧ c.Valid := by
  simp only [run, concat_all]
  constructor
  · obtain ⟨a, b⟩ := u
    rintro ⟨⟨h1, h2, ok⟩, ⟨v1, v2⟩, v⟩
    have ea : a = f.first c := (Local.verify _ _ h).mp ⟨h1, v1⟩
    subst a
    have eb : b = f.second c := (Local.verify _ _ h).mp ⟨h2, v2⟩
    subst b
    exact ⟨rfl, (f.buckets_iff c).mp ⟨ok, v⟩⟩
  · rintro ⟨rfl, v⟩
    obtain ⟨h1, v1⟩ := (Local.verify (f.input c) _ h).mpr rfl
    obtain ⟨h2, v2⟩ := (Local.verify (f.woven (f.first c)) _ h).mpr rfl
    obtain ⟨ok, g⟩ := (f.buckets_iff c).mpr v
    exact ⟨⟨h1, h2, ok⟩, ⟨v1, v2⟩, g⟩

private lemma correct_gates (ht : 256 ≤ t) (hb : b = t ^ 128)
    (hB : 0 < B) (hn : n = B * b) (hw : Nat.clog 2 n ≤ w) :
    Gates (fun y : Rows B b n w => f.correct y) (2 ^ shield 1001000 * n * w) := by
  have hc : Nat.card (Slots B b) = n := by
    rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, hn]
  have hb_ge_t : t ≤ b := by
    rw [hb]; exact le_self_pow₀ (by omega) (by omega)
  have ht_le_n : t ≤ n := by
    have : b ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_left b hB
    omega
  have hn_ge2 : 2 ≤ n := by omega
  have hclog_pos : 1 ≤ Nat.clog 2 n := by
    have := Nat.clog_mono_right 2 hn_ge2
    have h2 : Nat.clog 2 2 = 1 := by decide
    omega
  have hw_pos : 1 ≤ w := le_trans hclog_pos hw
  have hclog_t : Nat.clog 2 t ≤ w := (Nat.clog_mono_right 2 ht_le_n).trans hw
  have hprep : Cost (.own (Rows B b n w))
      (fun y => ((fun p : Slots B b => f.color p.2), (fun p => f.key (y p)), y)) 0 :=
    (Cost.const _ (fun p : Slots B b => f.color p.2)).pair
      ((Cost.piZero (fun p => (((Cost.own _).eval p).fst.map f.read_gates).fst)).pair
        (Cost.own _))
  have hrep := hprep.map (repair_gates (I := Slots B b) (C := Fin t) (α := Rec n w)
    (Nat.card (Slots B b) / t ^ 8))
  rw [zero_add] at hrep
  have hfin : Cost (.own (Rows B b n w)) f.correct
      (Nat.card (Slots B b) * (2 * width (Fin t) + 1) +
        (2 * compactCost (Slots B b) (Fin t) + compactCost (Slots B b) (Rec n w) +
          pairCost {j : Fin (Nat.card (Slots B b)) // j.val < Nat.card (Slots B b) / t ^ 8}
            (Fin t) (Rec n w) +
          compactCost (Slots B b) (Rec n w))) :=
    (hrep.bind (Cost.piZero (fun p : Slots t m => (Cost.last _ _).eval (f.place.symm p)))).le
      (by omega)
  refine hfin.le ?_
  rw [hc, width_fin]
  have hpref : Nat.card {j : Fin n // j.val < n / t ^ 8} ≤ n / t ^ 8 := prefix_size n (n / t ^ 8)
  have ht8_le_n : t ^ 8 ≤ n := by
    have h1 : t ^ 8 ≤ b := by rw [hb]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : b ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_left b hB
    omega
  have hdiv_pos : 1 ≤ n / t ^ 8 := Nat.div_pos ht8_le_n (by positivity)
  have hcard1 : 1 + Nat.card {j : Fin n // j.val < n / t ^ 8} ≤ 2 * (n / t ^ 8) := by omega
  have ht1_8 : (1 + t) ^ 8 ≤ 256 * t ^ 8 := by
    have h1 : 1 + t ≤ 2 * t := by omega
    have h2 : (1 + t) ^ 8 ≤ (2 * t) ^ 8 := Nat.pow_le_pow_left h1 8
    have h3 : (2 * t) ^ 8 = 256 * t ^ 8 := by ring
    omega
  have hprod_t : (1 + t) ^ 8 * (1 + Nat.card {j : Fin n // j.val < n / t ^ 8}) ≤ 512 * n := by
    have h1 := Nat.mul_le_mul ht1_8 hcard1
    have h2 : 256 * t ^ 8 * (2 * (n / t ^ 8)) = 512 * (t ^ 8 * (n / t ^ 8)) := by ring
    have h3 : t ^ 8 * (n / t ^ 8) ≤ n := Nat.mul_div_le n (t ^ 8)
    omega
  have hclog_sub : Nat.clog 2 (Nat.card {j : Fin n // j.val < n / t ^ 8}) ≤ w :=
    (Nat.clog_mono_right 2 (hpref.trans (Nat.div_le_self n (t ^ 8)))).trans hw
  have hw_rec : width (Rec n w) ≤ 2 * w := by
    rw [width_prod, width_fin, width_bits]; omega
  have hpair_bd :
      pairCost {j : Fin n // j.val < n / t ^ 8} (Fin t) (Rec n w) ≤
        2 ^ shield 1000000 * 512 * 6 * (n * w) := by
    unfold pairCost
    rw [Nat.card_fin, width_fin]
    have hW : 1 + Nat.clog 2 t + width (Rec n w) +
        Nat.clog 2 (Nat.card {j : Fin n // j.val < n / t ^ 8}) ≤ 6 * w := by omega
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ shield 1000000) hprod_t) hW
    calc
      2 ^ shield 1000000 * (1 + t) ^ 8 * (1 + Nat.card {j : Fin n // j.val < n / t ^ 8}) *
          (1 + Nat.clog 2 t + width (Rec n w) +
            Nat.clog 2 (Nat.card {j : Fin n // j.val < n / t ^ 8}))
        = 2 ^ shield 1000000 * ((1 + t) ^ 8 * (1 + Nat.card {j : Fin n // j.val < n / t ^ 8})) *
            (1 + Nat.clog 2 t + width (Rec n w) +
              Nat.clog 2 (Nat.card {j : Fin n // j.val < n / t ^ 8})) := by ring
      _ ≤ 2 ^ shield 1000000 * (512 * n) * (6 * w) := hmul
      _ = 2 ^ shield 1000000 * 512 * 6 * (n * w) := by ring
  have hcomp_t : compactCost (Slots B b) (Fin t) ≤ 2 ^ shield 1000100 * 6 * (n * w) := by
    unfold compactCost
    rw [hc, width_fin]
    have hN : 1 + n ≤ 2 * n := by omega
    have hW : 1 + Nat.clog 2 t + Nat.clog 2 n ≤ 3 * w := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ shield 1000100) hN) hW
    exact this.trans_eq (by ring)
  have hcomp_r : compactCost (Slots B b) (Rec n w) ≤ 2 ^ shield 1000100 * 8 * (n * w) := by
    unfold compactCost
    rw [hc]
    have hN : 1 + n ≤ 2 * n := by omega
    have hW : 1 + width (Rec n w) + Nat.clog 2 n ≤ 4 * w := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ shield 1000100) hN) hW
    exact this.trans_eq (by ring)
  have hlin : n * (2 * Nat.clog 2 t + 1) ≤ 3 * (n * w) := by
    have : 2 * Nat.clog 2 t + 1 ≤ 3 * w := by omega
    nlinarith
  have hbig : 3 + 2 * (2 ^ shield 1000100 * 6) + 2 * (2 ^ shield 1000100 * 8) +
      2 ^ shield 1000000 * 512 * 6 ≤ 2 ^ shield 1001000 := by
    have h3 : 3 ≤ 2 ^ shield 1000100 := le_pow_shield 2 (by norm_num) (by omega)
    have h0 : 2 ^ shield 1000000 ≤ 2 ^ shield 1000100 := pow_shield_le (by omega)
    have hmul : 4000 * 2 ^ shield 1000100 ≤ 2 ^ shield 1001000 :=
      mul_pow_shield_le (d := 12) (by norm_num) (by omega)
    generalize 2 ^ shield 1000000 = s0 at h0 ⊢
    generalize 2 ^ shield 1000100 = s1 at h3 h0 hmul ⊢
    generalize 2 ^ shield 1001000 = s2 at hmul ⊢
    omega
  have hfin_mul := Nat.mul_le_mul_right (n * w) hbig
  have hsum :
      n * (2 * Nat.clog 2 t + 1) +
        (2 * compactCost (Slots B b) (Fin t) + compactCost (Slots B b) (Rec n w) +
          pairCost {j : Fin n // j.val < n / t ^ 8} (Fin t) (Rec n w) +
          compactCost (Slots B b) (Rec n w)) ≤
      (3 + 2 * (2 ^ shield 1000100 * 6) + 2 * (2 ^ shield 1000100 * 8) +
        2 ^ shield 1000000 * 512 * 6) * (n * w) := by
    generalize 2 ^ shield 1000000 = s0 at hpair_bd ⊢
    generalize 2 ^ shield 1000100 = s1 at hcomp_t hcomp_r ⊢
    nlinarith [hlin, hcomp_t, hcomp_r, hpair_bd]
  calc
    n * (2 * Nat.clog 2 t + 1) +
        (2 * compactCost (Slots B b) (Fin t) + compactCost (Slots B b) (Rec n w) +
          pairCost {j : Fin n // j.val < n / t ^ 8} (Fin t) (Rec n w) +
          compactCost (Slots B b) (Rec n w))
      ≤ (3 + 2 * (2 ^ shield 1000100 * 6) + 2 * (2 ^ shield 1000100 * 8) +
          2 ^ shield 1000000 * 512 * 6) * (n * w) := hsum
    _ ≤ 2 ^ shield 1001000 * (n * w) := hfin_mul
    _ = 2 ^ shield 1001000 * n * w := by rw [mul_assoc]

lemma run_gates (ht : 256 ≤ t) (hb : b = t ^ 128)
    (hB : 0 < B) (hn : n = B * b) (hm : n = t * m) (hw : Nat.clog 2 n ≤ w) :
    Gates (fun p : Call n w × Witness B b n w => f.run p.1 p.2) (2 ^ shield 1002000 * n * w) := by
  let P := Call n w × Witness B b n w
  have hb_le_n : b ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_left b hB
  have ht_le_b : t ≤ b := by rw [hb]; exact le_self_pow₀ (by omega) (by omega)
  have ht_le_n : t ≤ n := ht_le_b.trans hb_le_n
  have hclog_pos : 1 ≤ Nat.clog 2 n := by
    have := Nat.clog_mono_right 2 (show 2 ≤ n by omega)
    have h2 : Nat.clog 2 2 = 1 := by decide
    omega
  have hw_pos : 1 ≤ w := le_trans hclog_pos hw
  have hclog_b : Nat.clog 2 b ≤ w := (Nat.clog_mono_right 2 hb_le_n).trans hw
  have hclog_t : Nat.clog 2 t ≤ w := (Nat.clog_mono_right 2 ht_le_n).trans hw
  have hz : Cost (.own P) (fun p => f.correct p.2.2.1) (2 ^ shield 1001000 * n * w) :=
    ((Cost.own P).snd.snd.fst.map (f.correct_gates ht hb hB hn hw)).le (Nat.le_of_eq (zero_add _))
  let D1 := (Deck.own P).add (fun p => f.correct p.2.2.1)
  have hp1 : Cost D1 (id : P → P) 0 := (Cost.own P).weaken _
  have hz1 : Cost D1 (fun p => f.correct p.2.2.1) 0 := Cost.last _ _
  have hc1 : Cost D1 (fun p => Local.check p.2.1)
      (2 ^ 40 * B * b * (1 + Nat.clog 2 n + Nat.clog 2 b)) :=
    (hp1.snd.fst.map Local.check_gates).le (by omega)
  have hc2 : Cost D1 (fun p => Local.check p.2.2)
      (2 ^ 40 * B * b * (1 + Nat.clog 2 n + Nat.clog 2 b)) :=
    (hp1.snd.snd.map Local.check_gates).le (by omega)
  have hbuck : Cost D1 (fun p => f.buck (f.correct p.2.2.1))
      (n * (2 * Nat.clog 2 t) + n) := by
    have hper : Cost D1 (fun p => fun q : Slots t m => f.key (f.correct p.2.2.1 q) = q.1)
        (Nat.card (Slots t m) * (2 * width (Fin t))) :=
      Cost.piConst (fun q =>
        (((((hz1.eval q).fst.map f.read_gates).fst).pair (Cost.const _ q.1)).map Gates.eq_pin).le
          (by omega))
    have hcard : Nat.card (Slots t m) = n := by rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, hm]
    rw [hcard, width_fin] at hper
    have hall := hper.map (Gates.allFin (ι := Slots t m))
    rw [hcard] at hall
    exact hall
  have hprop : Cost D1 (fun p => Local.check p.2.1 ∧ Local.check p.2.2 ∧ f.buck (f.correct p.2.2.1))
      (2 * (2 ^ 40 * B * b * (1 + Nat.clog 2 n + Nat.clog 2 b)) + (n * (2 * Nat.clog 2 t) + n) + 2) :=
    (hc1.andProp (hc2.andProp hbuck)).le (by omega)
  have hcall_zero : ∀ (g : P → Fin b → Fin b) (s t' : P → Fin b → Bits (4 * w)),
      Cost D1 g 0 → Cost D1 s 0 → Cost D1 t' 0 →
      Cost D1 (fun p => (⟨g p, s p, t' p⟩ : Call b (4 * w))) 0 := by
    intro g s t' hg hs ht'
    exact (hg.pair (hs.pair ht')).le (by omega)
  have hsock1 : Cost D1 (fun p => Local.socket (f.input p.1) p.2.1) 0 := by
    apply Cost.piZero; intro i
    apply hcall_zero
    · exact hp1.snd.fst.snd.eval i
    · exact Cost.piZero (fun j => ((hp1.snd.fst.fst.eval (i, j)).map (pad_gates (4 * w) (Rec n w))))
    · exact Cost.piZero (fun j => by
        let q := f.split.symm (f.place (i, j))
        have hdst : Cost D1 (fun p => p.1.dst q) 0 := hp1.fst.fst.eval q
        have hsrc : Cost D1 (fun p => p.1.src q) 0 := hp1.fst.snd.fst.eval q
        exact ((hdst.pair hsrc).map (pad_gates (4 * w) (Rec n w))))
  have hsock2 : Cost D1 (fun p => Local.socket (f.woven p.2.1) p.2.2) 0 := by
    apply Cost.piZero; intro i
    apply hcall_zero
    · exact hp1.snd.snd.snd.eval i
    · exact Cost.piZero (fun j => ((hp1.snd.snd.fst.eval (i, j)).map (pad_gates (4 * w) (Rec n w))))
    · exact Cost.piZero (fun j => ((hp1.snd.fst.fst.eval (f.weave (i, j))).map (pad_gates (4 * w) (Rec n w))))
  have hsocks : Cost D1
      (fun p => concat (Local.socket (f.input p.1) p.2.1) (Local.socket (f.woven p.2.1) p.2.2)) 0 :=
    ((hsock1.pair hsock2).map concat_gates).le (by omega)
  have hchild : Cost D1 (fun p => f.child p.1 (f.correct p.2.2.1)) 0 := by
    apply Cost.piZero; intro i
    have hdst : Cost D1 (fun p => fun j : Fin m => (f.readKey (f.correct p.2.2.1 (i, j)).1).2) 0 :=
      Cost.piZero (fun j => (((hz1.eval (i, j)).fst.map f.read_gates).snd))
    have hsrc : Cost D1 (fun p => fun j : Fin m => (f.correct p.2.2.1 (i, j)).2) 0 :=
      Cost.piZero (fun j => (hz1.eval (i, j)).snd)
    have htgt : Cost D1 (fun p => fun j : Fin m => p.1.tgt (f.split.symm (i, j))) 0 :=
      Cost.piZero (fun j => hp1.fst.snd.snd.eval (f.split.symm (i, j)))
    exact (hdst.pair (hsrc.pair htgt)).le (by omega)
  have hcomb := hprop.pair (hsocks.pair hchild)
  refine (hz.bind hcomb).le ?_
  have hBb : B * b = n := hn.symm
  have hc_bd : 2 * (2 ^ 40 * B * b * (1 + Nat.clog 2 n + Nat.clog 2 b)) ≤ 2 ^ 40 * 6 * (n * w) := by
    have h1 : 1 + Nat.clog 2 n + Nat.clog 2 b ≤ 3 * w := by omega
    have h2 : 2 ^ 40 * B * b = 2 ^ 40 * n := by rw [mul_assoc, hBb]
    rw [h2]
    nlinarith
  have hbk_bd : n * (2 * Nat.clog 2 t) + n + 2 ≤ 5 * (n * w) := by
    have : 2 * Nat.clog 2 t + 1 ≤ 3 * w := by omega
    have hnw : 1 ≤ n * w := Nat.mul_pos (by omega) hw_pos
    nlinarith
  have hbig : 2 ^ shield 1001000 + 2 ^ 40 * 6 + 5 ≤ 2 ^ shield 1002000 := by
    have h2 : 2 ^ 40 * 6 + 5 ≤ 2 ^ shield 1001000 := le_pow_shield 44 (by norm_num) (by omega)
    have hmul : 2 * 2 ^ shield 1001000 ≤ 2 ^ shield 1002000 :=
      mul_pow_shield_le (d := 1) (by norm_num) (by omega)
    generalize 2 ^ shield 1001000 = s1 at h2 hmul ⊢
    generalize 2 ^ shield 1002000 = s2 at hmul ⊢
    omega
  have hmul := Nat.mul_le_mul_right (n * w) hbig
  have hstep :
      2 ^ shield 1001000 * n * w +
        (2 * (2 ^ 40 * B * b * (1 + Nat.clog 2 n + Nat.clog 2 b)) +
          (n * (2 * Nat.clog 2 t) + n) + 2 + (0 + 0)) ≤
      (2 ^ shield 1001000 + 2 ^ 40 * 6 + 5) * (n * w) := by
    generalize 2 ^ shield 1001000 = s1
    nlinarith [hc_bd, hbk_bd]
  calc
    2 ^ shield 1001000 * n * w +
        (2 * (2 ^ 40 * B * b * (1 + Nat.clog 2 n + Nat.clog 2 b)) +
          (n * (2 * Nat.clog 2 t) + n) + 2 + (0 + 0))
      ≤ (2 ^ shield 1001000 + 2 ^ 40 * 6 + 5) * (n * w) := hstep
    _ ≤ 2 ^ shield 1002000 * (n * w) := hmul
    _ = 2 ^ shield 1002000 * n * w := by rw [mul_assoc]

end Frame

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Radix
