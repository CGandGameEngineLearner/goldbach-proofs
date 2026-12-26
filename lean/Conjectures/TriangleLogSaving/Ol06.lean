import Mathlib
import Conjectures.TriangleLogSaving.Oi01
import Conjectures.TriangleLogSaving.Oi05

/- JG13 with six deletions. We use the mask, color and positive bias
   lemmas of OI01 and the XOR digits of OI05. A partition describes
   an entire cube of repairs, with two distinguished opposite parts.
   All calculations below are checked by the kernel. -/
namespace Repair
open Finset Orchard Orchard.Book Orchard.Classify
open scoped Classical
noncomputable section

abbrev Cut := Finset ℕ
abbrev Gap := ℕ × ℕ × ℕ × ℕ
def del : Cut := {21,22,44,96,102,122}
def K := I \ del
def ids := (List.range 175).filter (fun i => decide (i ∉ del))
theorem ids_eq (i : ℕ) : i ∈ ids ↔ i ∈ K := by simp [ids,K,I]
def rows := K.image r
def laws := D.powerset.filter fun W => Even W.card ∧ ∀ U ∈ rows, Even (U ∩ W).card
def ok (U : Cut) := ∀ W ∈ laws, Even (U ∩ W).card
def risk (V : Cut) :=
  ∃ F ∈ rows.powersetCard 3, ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
    lin V m = 0 ∧ ∀ U ∈ F, lin U m = 0
def avail := D.powerset.filter fun V =>
  V.Nonempty ∧ V.card ≤ 85 ∧ V ∉ rows ∧ ok V ∧ ¬ risk V
def sep (U : Cut) (x y : ℕ) := x ∈ U ↔ y ∉ U
def hits (U : Cut) (a : Gap) :=
  let (x,y,z,t) := a
  sep U x y ∧ (if x = z then sep U z t else ¬ sep U z t)
def zs : List Gap := [(165,65,165,130), (11,57,4,34), (137,60,137,154),
  (114,9,114,10), (101,16,101,67), (26,112,5,121), (165,114,165,164), (27,70,27,81)]
def valid (z : Gap) := z.1 ∈ D ∧ z.2.1 ∈ D ∧ z.2.2.1 ∈ D ∧ z.2.2.2 ∈ D
theorem vs : ∀ z ∈ zs, valid z := by unfold valid; decide +kernel

theorem memK {i : ℕ} (h : i ∈ K) : i ∈ I := (mem_sdiff.mp h).1
theorem row {i : ℕ} (h : i ∈ K) : cells (rowCode i) ∈ rows := by
  rw [← actual i (memK h)]
  exact mem_image_of_mem r h
theorem allrow {A : Cut} (h : A ∈ rows) :
    ∃ i ∈ K, A = cells (rowCode i) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact ⟨i,hi,actual i (memK hi)⟩
theorem row_size {i : ℕ} (h : i ∈ K) :
    (Good.tag i < 14 ∧ Good.sized (rowCode i)) ∧
    ∀ j ∈ K, Good.pass (rowCode i,Good.tag i) (rowCode j,Good.tag j) := by
  have e {j : ℕ} (hj : j ∈ K) : (rowCode j,Good.tag j) ∈ Good.entries :=
    List.mem_map.mpr ⟨j,List.mem_range.mpr (mem_range.mp (memK hj)),rfl⟩
  have a := List.all_eq_true.mp Good.baseCheck _ (e h)
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at a
  exact ⟨a.1,fun j hj => a.2 _ (e hj)⟩

def Half (A : Cut) := D \ A
theorem rev {A : Cut} (h : A ⊆ D) : Half (Half A) = A := by
  ext x
  simp only [Half,mem_sdiff]
  exact ⟨fun e => by tauto,fun e => ⟨h e,fun a => a.2 e⟩⟩
theorem lin_rev (A : Cut) (m : ℕ → ℝ) : lin (Half A) m = -lin A m := by
  rw [lin,lin,← sum_neg_distrib]
  exact sum_congr rfl fun i hi => by by_cases a : i ∈ A <;> simp [Half,hi,a]
theorem ok_rev {A : Cut} (h : ok A) : ok (Half A) := by
  intro W hW
  have hw := mem_filter.mp hW
  have e : Half A ∩ W = W \ (A ∩ W) := by
    ext x
    have wx : x ∈ W → x ∈ D := fun hx => mem_powerset.mp hw.1 hx
    simp only [Half,mem_sdiff,mem_inter]
    exact ⟨fun a => ⟨a.2,fun c => a.1.2 c.1⟩, fun a => ⟨⟨wx a.1,fun c => a.2 ⟨c,a.1⟩⟩,a.1⟩⟩
  rw [e,card_sdiff_of_subset inter_subset_right]
  exact Nat.even_sub (card_le_card inter_subset_right) |>.mpr (iff_of_true hw.2.1 (h W hW))
theorem risk_rev {A : Cut} (h : ¬ risk A) : ¬ risk (Half A) := by
  rintro ⟨F,f,m,hm,a,b⟩
  rw [lin_rev,neg_eq_zero] at a
  exact h ⟨F,f,m,hm,a,b⟩
theorem hits_rev {z : Gap} (h : valid z) (A : Cut) : hits (Half A) z ↔ hits A z := by
  obtain ⟨x,y,u,v⟩ := z
  obtain ⟨hx,hy,hu,hv⟩ := h
  change x ∈ D at hx
  change y ∈ D at hy
  change u ∈ D at hu
  change v ∈ D at hv
  simp only [hits,sep,Half,mem_sdiff,hx,hy,hu,hv,true_and,not_not]
  split <;> tauto

structure Box where
  yes : ℕ
  no : ℕ
  free : List ℕ

def Fits (p : Box) (V : Cut) :=
  cells p.yes ⊆ V ∧ Disjoint (cells p.no) V ∧ ∀ u ∈ p.free, Orchard.mono (cells u) V
def inside (z : Gap) (V : Cut) :=
  V ⊆ D ∧ ok V ∧ ¬ risk V ∧ hits V z ∧ z.1 ∈ V
def toBits (m n : ℕ) := m &&& n != 0
def meet (m n : ℕ) := !apart m n
theorem meet_iff (m n : ℕ) : meet m n = true ↔ ¬ Disjoint (cells m) (cells n) := by
  rw [meet,Bool.not_eq_true',Bool.eq_false_iff,←apart_iff]

theorem hitmem {n x : ℕ} (hx : x ∈ D) : x ∈ cells n ↔ n.testBit x = true :=
  mem_cells.trans (and_iff_right hx)
theorem unit (x : ℕ) (hx : x ∈ D) : cells (2^x) = {x} := by
  ext y
  simp [mem_cells,Nat.testBit_two_pow,eq_comm]
  aesop
theorem may (u v : ℕ) : cells (u ||| v) = cells u ∪ cells v := cells_or _ _
theorem totalBits : cells allbits = D := by simpa [invBits,zero_c] using cells_inv 0
end
end Repair

namespace Repair
open Finset Orchard Orchard.Book Orchard.Classify
open scoped Classical
noncomputable section

def weigh (A : Cut) (u : ℕ) := ∑ x ∈ A, OI.Source.digit u x
theorem weigh_add (A : Cut) (u v : ℕ) :
    weigh A (u ^^^ v) = weigh A u + weigh A v := by
  simp only [weigh,OI.Source.digit_add,sum_add_distrib]
theorem weigh_nil (A : Cut) : weigh A 0 = 0 := by simp [weigh,OI.Source.digit_zero]
theorem weigh_even {A : Cut} (ha : A ⊆ D) (u : ℕ) :
    weigh A u = 0 ↔ Even (cells u ∩ A).card := by
  have e : A.filter (fun x => u.testBit x) = cells u ∩ A := by
    ext x
    simp only [mem_filter,mem_cells,mem_inter]
    exact ⟨fun h => ⟨⟨ha h.1,h.2⟩,h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩
  rw [weigh]
  simp only [OI.Source.digit,← sum_filter,e,sum_const,nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff,
    even_iff_two_dvd]

/- Fold 256 bits by iterated halves. Truncate to the actual ground
   set first, so no bound on the input mask is required. -/
def foldBits (v : ℕ) : ℕ → ℕ
  | 0 => v
  | k+1 => let w := foldBits v k; w ^^^ (w >>> (2^k))
theorem fold_spec (v k i : ℕ) : OI.Source.digit (foldBits v k) i =
    ∑ j ∈ range (2^k), OI.Source.digit v (i+j) := by
  induction k generalizing i with
  | zero => simp [foldBits]
  | succ k ih =>
    rw [foldBits,OI.Source.digit_add]
    have sh (w : ℕ) : OI.Source.digit (w >>> (2^k)) i = OI.Source.digit w (i+2^k) := by
      simp [OI.Source.digit,Nat.testBit_shiftRight,add_comm]
    rw [sh,ih,ih,pow_succ,mul_two,sum_range_add]
    simp only [add_assoc]
def parity (v : ℕ) := !(foldBits (v % 2^171) 8).testBit 0
theorem parity_iff (v : ℕ) : parity v = true ↔ Even (cells v).card := by
  have e : weigh D v = OI.Source.digit (foldBits (v % 2^171) 8) 0 := by
    rw [fold_spec,show (2:ℕ)^8 = 171+85 by decide,sum_range_add]
    have z : (∑ j ∈ range 85, OI.Source.digit (v % 2 ^ 171) (0+(171+j))) = 0 := by
      exact sum_eq_zero fun j _ => by
        simp only [OI.Source.digit,Nat.testBit_mod_two_pow]; simp
    rw [z,add_zero]
    exact sum_congr rfl fun j hj => by
      have hj' : j < 171 := mem_range.mp hj
      simp only [OI.Source.digit,Nat.testBit_mod_two_pow]; simp [hj']
  have q := weigh_even (A:=D) (Subset.rfl) v
  rw [inter_eq_left.mpr (small _),e] at q
  rw [← q,parity,OI.Source.digit]
  cases (foldBits (v % 2^171) 8).testBit 0 <;> simp

def goodLaw (w : ℕ) := parity w && ids.all (fun i => parity (rowCode i &&& w))
theorem law_sound {w : ℕ} (h : goodLaw w) : cells w ∈ laws := by
  rw [goodLaw,Bool.and_eq_true,parity_iff,List.all_eq_true] at h
  refine mem_filter.mpr ⟨mem_powerset.mpr (small _),h.1,?_⟩
  intro U hU
  obtain ⟨i,hi,rfl⟩ := allrow hU
  rw [← cells_and]
  exact (parity_iff _).mp (h.2 i ((ids_eq _).mpr hi))

def addrOK (l : List ℕ) := l.all fun i => i == 175 || decide (i ∈ K)
def comb : List ℕ → ℕ
  | [] => 0
  | j :: l => (if j == 175 then allbits else rowCode j) ^^^ comb l
theorem combine {l : List ℕ} (h : addrOK l) : ok (cells (comb l)) := by
  intro W hW
  have g := mem_filter.mp hW
  have s := mem_powerset.mp g.1
  rw [← weigh_even s]
  induction l with
  | nil => exact weigh_nil W
  | cons i l ih =>
    simp only [addrOK,List.all_cons,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
      decide_eq_true_eq] at h
    rw [comb,weigh_add,ih h.2,add_zero,weigh_even s]
    split
    · rw [totalBits,inter_eq_right.mpr s]
      exact g.2.1
    · exact g.2.2 _ (row (h.1.resolve_left (by simpa using ‹¬(i == 175) = true›)))

theorem ok_union {A B : Cut} (a : ok A) (b : ok B) (d : Disjoint A B) : ok (A ∪ B) := by
  intro W hW
  rw [union_inter_distrib_right,card_union_of_disjoint
    (Disjoint.mono inter_subset_left inter_subset_left d)]
  exact (a W hW).add (b W hW)

def scrub : List ℕ → ℕ → Bool
  | [], u => (u == 0)
  | c :: cs, u => parity (u &&& c) && scrub cs (u ^^^ (u &&& c))

theorem scrub_sound {V : Cut} (hV : V ⊆ D) (u : ℕ) (cs : List ℕ)
    (h : ∀ c ∈ cs, Orchard.mono (cells c) V) (s : scrub cs u) : weigh V u = 0 := by
  induction cs generalizing u with
  | nil =>
    simp only [scrub,beq_iff_eq] at s
    rw [s,weigh_nil]
  | cons c l ih =>
    rw [scrub,Bool.and_eq_true,parity_iff] at s
    have t := ih _ (fun d hd => h d (List.mem_cons_of_mem _ hd)) s.2
    rw [weigh_add] at t
    have d : weigh V (u &&& c) = 0 := by
      rw [weigh_even hV]
      have le : cells (u &&& c) ⊆ cells c := by rw [cells_and]; exact inter_subset_right
      rcases h c List.mem_cons_self with he|he
      · rw [inter_eq_left.mpr (le.trans he)]; exact s.1
      · rw [disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left le he),card_empty]
        exact Even.zero
    simpa [d] using t

theorem two {V : Cut} {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D)
    (h : weigh V (2^x ^^^ 2^y) = 0) :
    Orchard.mono (cells (2^x ||| 2^y)) V := by
  have single (i : ℕ) : weigh V (2^i) = if i ∈ V then 1 else 0 := by
    simp [weigh,OI.Source.digit_unit,Finset.sum_ite_eq]
  rw [weigh_add,single,single] at h
  rw [cells_or,unit x hx,unit y hy]
  by_cases a : x ∈ V <;> by_cases b : y ∈ V <;> simp_all [Orchard.mono,insert_subset_iff]

end
end Repair

namespace Repair
open Finset Orchard Orchard.Book Orchard.Classify
open scoped Classical
noncomputable section

/- If three rows can be oriented to expose all four odd atoms and
   atom zero, either one side of a row or a missing-atom majority
   is monochromatic. This works without any size bound on the cut. -/
def signed (i : ℕ) : ℕ := pick (rowCode (i % 175)) (decide (i < 175))
theorem restore (i : ℕ) (m : ℕ → ℝ) (h : lin (cells (signed i)) m = 0) :
    lin (cells (rowCode (i % 175))) m = 0 := by
  unfold signed pick at h
  split at h
  · exact h
  · rw [cells_inv] at h
    exact neg_eq_zero.mp ((lin_rev _ m).symm.trans h)

def diff (i j : ℕ) :=
  rowCode (i % 175) % 2^171 != rowCode (j % 175) % 2^171
def allowed (i j k : ℕ) :=
  decide (i % 175 ∈ K) && decide (j % 175 ∈ K) && decide (k % 175 ∈ K) &&
  diff i j && diff i k && diff j k
theorem obstruct {V : Cut} (h : ¬ risk V) {i j k : ℕ} (hc : allowed i j k)
    (m : ℕ → ℝ) (hm : ∀ x ∈ D, 0 < m x) (hv : lin V m = 0)
    (a : lin (cells (signed i)) m = 0) (b : lin (cells (signed j)) m = 0)
    (c : lin (cells (signed k)) m = 0) : False := by
  simp only [allowed,diff,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,ne_eq,← same] at hc
  obtain ⟨⟨⟨⟨⟨hi,hj⟩,hk⟩,ij⟩,ik⟩,jk⟩ := hc
  have ri := row hi
  have rj := row hj
  have rk := row hk
  apply h
  refine ⟨{cells (rowCode (i % 175)),cells (rowCode (j % 175)),cells (rowCode (k % 175))},
    mem_powersetCard.mpr ⟨?_,?_⟩,m,hm,hv,?_⟩
  · intro T hT
    simp only [mem_insert,mem_singleton] at hT
    rcases hT with rfl|rfl|rfl <;> assumption
  · simp [ij,ik,jk]
  · intro T hT
    simp only [mem_insert,mem_singleton] at hT
    rcases hT with rfl|rfl|rfl
    · exact restore i m a
    · exact restore j m b
    · exact restore k m c

def active (a b c : ℕ) :=
  occurs a b c 0 && occurs a b c 1 && occurs a b c 2 && occurs a b c 4 && occurs a b c 7
def clauses (a b c : ℕ) := [a,b,c,invBits a,invBits b,invBits c,
    if occurs a b c 3 then a else vote a b (invBits c),
    if occurs a b c 5 then a else vote a (invBits b) c,
    if occurs a b c 6 then a else vote (invBits a) b c]
def bag (i j k : ℕ) :=
  let a := signed i
  let b := signed j
  let c := signed k
  if allowed i j k && active a b c then clauses a b c else [0]

theorem crossing {U A : Cut} (h : ¬ Orchard.mono (D \ A) U) :
    (¬ U ⊆ A) ∧ (¬ D \ U ⊆ A) := by
  refine ⟨fun e => h (.inr (disjoint_left.mpr fun _ ha hu => (mem_sdiff.mp ha).2 (e hu))),
    fun e => h (.inl ?_)⟩
  intro x hx
  obtain ⟨hd,hn⟩ := mem_sdiff.mp hx
  exact by_contra fun n => hn (e (mem_sdiff.mpr ⟨hd,n⟩))

open Orchard.Tilt in
theorem bag_sound {U : Cut} (us : U ⊆ D) (hu : ¬ risk U) (i j k : ℕ) :
    ∃ v ∈ bag i j k, Orchard.mono (cells v) U := by
  let a := signed i
  let b := signed j
  let c := signed k
  change ∃ v ∈ (if allowed i j k && active a b c then clauses a b c else [0]),
    Orchard.mono (cells v) U
  split
  case isFalse => exact ⟨0,by simp,.inl (by simp [zero_c])⟩
  case isTrue h =>
    rw [Bool.and_eq_true] at h
    obtain ⟨hc,ac⟩ := h
    simp only [active,Bool.and_eq_true,occurs_iff] at ac
    obtain ⟨⟨⟨⟨h0,h1⟩,h2⟩,h4⟩,h7⟩ := ac
    by_contra! fail
    have na := fail a (by simp [clauses])
    have nb := fail b (by simp [clauses])
    have nc := fail c (by simp [clauses])
    have ua := fail (invBits a) (by simp [clauses])
    have ub := fail (invBits b) (by simp [clauses])
    have uc := fail (invBits c) (by simp [clauses])
    rw [cells_inv] at ua ub uc
    have d (n : ¬ hit (cells a) (cells b) (cells c) 3) :
        ¬ Orchard.mono (maj (cells a) (cells b) (D \ cells c)) U := by
      rw [← cells_inv,← vote_spec]
      apply fail
      rw [← occurs_iff] at n
      simp [clauses,n]
    have e (n : ¬ hit (cells a) (cells b) (cells c) 5) :
        ¬ Orchard.mono (maj (cells a) (D \ cells b) (cells c)) U := by
      rw [← cells_inv,← vote_spec]
      apply fail
      rw [← occurs_iff] at n
      simp [clauses,n]
    have f (n : ¬ hit (cells a) (cells b) (cells c) 6) :
        ¬ Orchard.mono (maj (D \ cells a) (cells b) (cells c)) U := by
      rw [← cells_inv,← vote_spec]
      apply fail
      rw [← occurs_iff] at n
      simp [clauses,n]
    have iu := side us (crossing ua).1 (crossing ub).1 (crossing uc).1
      (fun z => na (.inr z)) (fun z => nb (.inr z)) (fun z => nc (.inr z))
      (fun t z => d t (.inr z)) (fun t z => e t (.inr z)) (fun t z => f t (.inr z))
      h0 h1 h2 h4 h7
    have ou := side sdiff_subset (crossing ua).2 (crossing ub).2 (crossing uc).2
      (avoid (small _) na) (avoid (small _) nb) (avoid (small _) nc)
      (fun t => avoid (sub (small a) (small b)) (d t))
      (fun t => avoid (sub (small a) sdiff_subset) (e t))
      (fun t => avoid (sub sdiff_subset (small b)) (f t))
      h0 h1 h2 h4 h7
    obtain ⟨m,hm,mU,mA,mB,mC⟩ := Orchard.Tilt.join (base h1 h2 h4 h7) iu ou
    exact obstruct hu hc m hm mU mA mB mC

end
end Repair

namespace Repair
open Finset Orchard Orchard.Book Orchard.Classify
open scoped Classical
noncomputable section

def witness (i : ℕ) := ([0x831c707dca705ea4083b9cb1cde723c16dfcf422b,
  0xb7cb56c3390a85a5bb5b41c58abec076d24ca9feb0,
  0xbffa91c4e5ad804ffbd8f80e9660b24ac49366bc9b,
  0x2409fd8704d470dbf34a6c325a4e58e0734752e7421,
  0x248ae1f7791e0085574257aeeb83bfc3b22aae1360a,
  0x2f7548eb3744d881a8ffd82e02e5b4e71e639878a91,
  0x2ff6549b4a8ea8df0cf7e3b2b32853c4df0e648c8ba,
  0x5343217e09826640c5a628ccd5e61f4eafe2d5d5860,
  0x53c03d0e7448161e61ae1350642bf86d6e8f2921a4b,
  0x583f94123a12ce1a9e139cd08d4df349c2c61f4a6d0,
  0x58bc886247d8be443a1ba74c3c80146a03abe3be4fb,
  0x774adcf90d56169b36ec44fe8fa847aedca58732c41,
  0x77c9c089709c66c592e47f623e65a08d1dc87bc6e6a,
  0x7c3669953ec6bec16d59f0e2d703aba9b1814dad2f1,
  0x7cb575e5430cce9fc951cb7e66ce4c8a70ecb1590da] : List ℕ)[i]?.getD 0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem verified : ∀ i ∈ range 15, goodLaw (witness i) = true := by decide +kernel

end
end Repair

namespace Repair
open Finset Orchard Orchard.Book Orchard.Classify
open scoped Classical
noncomputable section

/- Proof checker for growing partitions. A mask meeting both marked
   parts cannot be monochromatic. Every surviving choice extends across
   all monochromatic parts that it meets. Hence the intersection of
   the extended choices is itself monochromatic. -/
def blocksOf (p : Box) := p.yes :: p.no :: p.free
def bloom : List ℕ → ℕ → ℕ
  | [], v => v
  | c::l, v => bloom l (if meet c v then c ||| v else v)
def expand (p : Box) (v : ℕ) := bloom (blocksOf p) v
def spare (p : Box) (v : ℕ) := p.free.filter (fun c => apart c v)
def attach (p : Box) (v : ℕ) : Box :=
  if meet p.yes v then ⟨p.yes ||| v,p.no,spare p v⟩
  else if meet p.no v then ⟨p.yes,p.no ||| v,spare p v⟩
  else ⟨p.yes,p.no,v :: spare p v⟩
def push (p : Box) (v : ℕ) : Box := attach p (expand p v)
def options (p : Box) : List ℕ → ℕ
  | [] => allbits
  | v :: l => if meet v p.yes && meet v p.no then options p l
      else expand p v &&& options p l

variable {V : Cut} {p : Box}

theorem known (h : Fits p V) : ∀ c ∈ blocksOf p, Orchard.mono (cells c) V := by
  intro c hc
  simp only [blocksOf,List.mem_cons] at hc
  rcases hc with rfl|rfl|hc
  · exact .inl h.1
  · exact .inr h.2.1
  · exact h.2.2 _ hc

theorem block_union {A B : Cut} (ha : Orchard.mono A V) (hb : Orchard.mono B V)
    (d : ¬ Disjoint A B) : Orchard.mono (A ∪ B) V := by
  rcases ha with a|a <;> rcases hb with b|b
  · exact .inl (union_subset a b)
  · exact (d (Disjoint.mono_left a b.symm)).elim
  · exact (d (Disjoint.mono_right b a)).elim
  · exact .inr (disjoint_union_left.mpr ⟨a,b⟩)

theorem enlarged (h : Fits p V) {v : ℕ} (m : Orchard.mono (cells v) V) :
    Orchard.mono (cells (expand p v)) V := by
  have H := known h
  unfold expand
  generalize blocksOf p = l at *
  induction l generalizing v with
  | nil => exact m
  | cons c l ih =>
    rw [bloom]
    refine ih ?_ (fun w hw => H w (List.mem_cons_of_mem _ hw))
    split
    · rw [cells_or]
      exact block_union (H _ List.mem_cons_self) m ((meet_iff _ _).mp (by assumption))
    · exact m

theorem forced (h : Fits p V) {v : ℕ} (m : Orchard.mono (cells v) V)
    (a : meet v p.yes) : cells v ⊆ V := by
  exact m.resolve_right fun d => (meet_iff _ _).mp a (Disjoint.mono_right h.1 d)
theorem banned (h : Fits p V) {v : ℕ} (m : Orchard.mono (cells v) V)
    (b : meet v p.no) : Disjoint (cells v) V := by
  exact m.resolve_left fun s => (meet_iff _ _).mp b (Disjoint.mono_left s h.2.1.symm)

theorem pushed (h : Fits p V) {v : ℕ} (m : Orchard.mono (cells v) V) :
    Fits (push p v) V := by
  have d := enlarged h m
  let w := expand p v
  have f : ∀ c ∈ spare p w, Orchard.mono (cells c) V :=
    fun c hc => h.2.2 _ (List.mem_filter.mp hc).1
  change Fits (attach p w) V
  rw [attach]
  split
  next y =>
    have s := d.resolve_right fun e => (meet_iff _ _).mp y (Disjoint.mono_left h.1 e.symm)
    exact ⟨by simp only [cells_or]; exact union_subset h.1 s,h.2.1,f⟩
  split
  next n =>
    have s := d.resolve_left fun e => (meet_iff _ _).mp n (Disjoint.mono_right e h.2.1)
    exact ⟨h.1,by simp only [cells_or]; exact disjoint_union_left.mpr ⟨h.2.1,s⟩,f⟩
  exact ⟨h.1,h.2.1,by simpa only [List.forall_mem_cons] using And.intro d f⟩

theorem monoOfSub {A B : Cut} (le : A ⊆ B) (hb : Orchard.mono B V) : Orchard.mono A V :=
  hb.imp (le.trans ·) (Disjoint.mono_left le)

theorem deduction (h : Fits p V) (l : List ℕ) (ex : ∃ v ∈ l, Orchard.mono (cells v) V) :
    Orchard.mono (cells (options p l)) V := by
  induction l with
  | nil => simp at ex
  | cons v l ih =>
    rw [options]
    obtain ⟨a,ha,m⟩ := ex
    rcases List.mem_cons.mp ha with rfl|ha
    · split
      next t =>
        rw [Bool.and_eq_true] at t
        exact ((meet_iff _ _).mp t.1 (Disjoint.mono_right h.1 (banned h m t.2))).elim
      · rw [cells_and]
        exact monoOfSub inter_subset_left (enlarged h m)
    · have q := ih ⟨a,ha,m⟩
      split
      · exact q
      · rw [cells_and]
        exact monoOfSub inter_subset_right q

def choose (p : Box) (x : ℕ) (b : Bool) := push p (2^x ||| (if b then p.yes else p.no))
theorem branch (h : Fits p V) (x : ℕ) : ∃ b, Fits (choose p x b) V := by
  by_cases hx : x ∈ V
  · refine ⟨true,pushed h (.inl ?_)⟩
    rw [cells_or]
    exact union_subset (by intro y hy; have e := (mem_cells.mp hy).2
                           simp [Nat.testBit_two_pow] at e; exact e ▸ hx) h.1
  · refine ⟨false,pushed h (.inr ?_)⟩
    rw [cells_or]
    refine disjoint_union_left.mpr ⟨disjoint_left.mpr ?_,h.2.1⟩
    intro y hy hV
    have e := (mem_cells.mp hy).2
    simp [Nat.testBit_two_pow] at e
    exact hx (e.symm ▸ hV)

end
end Repair

namespace Repair
open Finset Orchard Orchard.Book Orchard.Classify
open scoped Classical
noncomputable section

/- The second inference rule cancels even parts of a parity check.
   If two positions remain then they have equal membership. -/
def forceLaw (p : Box) (i x y : ℕ) :=
  if decide (i < 15) && decide (x < 171) && decide (y < 171) &&
      scrub (blocksOf p) (witness i ^^^ (2^x ^^^ 2^y))
  then 2^x ||| 2^y else 0

variable {V : Cut} {p : Box} {z : Gap}
theorem force_sound (c : inside z V) (h : Fits p V) (i x y : ℕ) :
    Orchard.mono (cells (forceLaw p i x y)) V := by
  rw [forceLaw]
  split
  next a =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at a
    obtain ⟨⟨⟨hi,hx⟩,hy⟩,q⟩ := a
    have e := c.2.1 _ (law_sound (verified i (mem_range.mpr hi)))
    rw [inter_comm,← weigh_even c.1] at e
    have d := scrub_sound c.1 _ _ (known h) q
    rw [weigh_add,e,zero_add] at d
    exact two (mem_range.mpr hx) (mem_range.mpr hy) d
  exact .inl (by simp [zero_c])

def rule (p : Box) (n : ℕ) : ℕ :=
  if n < 1048576 then forceLaw p (n / 65536) (n / 256 % 256) (n % 256)
  else
    let u := n-1048576
    options p (bag (u / 122500) (u / 350 % 350) (u % 350))

def run : List ℕ → Box → Box
  | [], p => p
  | n::ns,p => run ns (push p (rule p n))

theorem run_sound (c : inside z V) (l : List ℕ) (h : Fits p V) :
    Fits (run l p) V := by
  induction l generalizing p with
  | nil => exact h
  | cons n l ih =>
    rw [run]
    apply ih
    apply pushed h
    rw [rule]
    split
    · exact force_sound c h _ _ _
    · exact deduction h _ (bag_sound c.1 c.2.2.1 _ _ _)

def tiny (v : ℕ) : Bool := (v == 2 ^ v.log2)
theorem tiny_ok {v : ℕ} (e : tiny v) (V : Cut) : Orchard.mono (cells v) V := by
  rw [tiny,beq_iff_eq] at e
  have t : cells v ⊆ {v.log2} := by
    intro y hy
    have q := (mem_cells.mp hy).2
    rw [e,Nat.testBit_two_pow,decide_eq_true_eq] at q
    exact mem_singleton.mpr q.symm
  by_cases h : v.log2 ∈ V
  · exact .inl (t.trans (singleton_subset_iff.mpr h))
  · exact .inr (Disjoint.mono_left t (disjoint_singleton_left.mpr h))

def entails (p t : Box) :=
  below t.yes p.yes && below t.no p.no &&
    t.free.all fun v => tiny v || (blocksOf p).any (below v)

theorem entails_ok {t : Box} (h : Fits p V) (e : entails p t) : Fits t V := by
  simp only [entails,Bool.and_eq_true,below_iff,List.all_eq_true,Bool.or_eq_true,
    List.any_eq_true] at e
  refine ⟨e.1.1.trans h.1,Disjoint.mono_left e.1.2 h.2.1,?_⟩
  intro v hv
  rcases e.2 v hv with k|⟨w,hw,s⟩
  · exact tiny_ok k _
  · exact monoOfSub s (known h _ hw)

inductive Trace where
  | endAt (l : List ℕ) (n : ℕ)
  | fork (l : List ℕ) (x : ℕ) (a b : Trace)

def check (ts : List Box) : Trace → Box → Bool
  | .endAt l i,p =>
      let q := run l p
      meet q.yes q.no || (ts[i]?).any (entails q)
  | .fork l x a b,p =>
      let q := run l p
      check ts a (choose q x true) && check ts b (choose q x false)

def Found (ts : List Box) (V : Cut) := ∃ t ∈ ts, Fits t V

theorem sound (ts : List Box) (c : inside z V) (T : Trace)
    (h : Fits p V) (e : check ts T p) : Found ts V := by
  induction T generalizing p with
  | endAt l i =>
    have d := run_sound c l h
    rw [check] at e
    rw [Bool.or_eq_true,meet_iff] at e
    rcases e with bad|e
    · exact (bad (Disjoint.mono_left d.1 d.2.1.symm)).elim
    cases m : ts[i]? with
    | none => simp [m] at e
    | some t =>
      rw [m,Option.any_some] at e
      exact ⟨t,List.mem_of_getElem? m,entails_ok d e⟩
  | fork l x a b ia ib =>
    rw [check] at e
    rw [Bool.and_eq_true] at e
    obtain ⟨s,hs⟩ := branch (run_sound c l h) x
    cases s
    · exact ib hs e.2
    · exact ia hs e.1
end
end Repair

namespace Repair
open Finset Orchard Orchard.Book Orchard.Classify
open scoped Classical
noncomputable section

def boxes0 : List Box := [
  ⟨0x5b88080042001004000006002000000000080000000,0x2437f7f7bdefedf3efffb9ffd9effcfeef35dfbb7f1,[0x40000800100208100040000610030110c2204480e]⟩,
  ⟨0x7f9dfb32ff8f74a7c5f387f569c424ee8b39dfab351,0x2204c5006089502a0c380a902bd810640400104a0,[0x40000800100208100040000610030110c2204480e]⟩,
  ⟨0x300000000000000000000000000000000000000000,0x747ff7ffbdffeffbfffffdfffffffffffffffffffff,[0x40000000000002000000000000000000000,0x80000001000000000000000000000000000000,0x80000000000004000000000000000000000000000,0x800000002000000000000000000000000000000000]⟩]

def proof0_0 : Trace :=
  (.fork [22489271,22491344,22491345,1053850,1788846,1788849,1911351,22489944,22490295,22490300,1052095,1054196,1787794,22489596,22489946,22491701,1054546,22489950,1052094,1052445] 19 (.endAt [1297444,1053171,1540344,1052796,1054691,1054343,1421146,1051744,1053901,1052094] 1) (.fork [1174946,1297450,1052445,1175096,1175097,1175100,1297599,1419949,1540344,1540346] 168 (.endAt [1053171,1540344,1052796,1054546,1054196,1052445,1051744,2033496,1053850,1052094] 0) (.fork [1421146,1421149,1543501,1788525] 20 (.endAt [1297795,1053171,22613496] 0) (.fork [22490351,1787794,1052796,1297799,1420447,1665446,1665449,1910301,2032875] 29 (.endAt [1297096,1053171,22736149] 0) (.fork [1052095,1052094,1542246,1787167,1909669,2032247,2032249,2032250] 68 (.endAt [1054196,1053171,22613501] 0) (.fork [1176753,1911695,1911699,1911700] 26 (.endAt [1054546,1053171,22736149] 0) (.fork [1667049,2034544,2034545,2034550,2034551] 10 (.endAt [1095982,2157496,2280345,2279992,2402844,603429,283693,3014993,133632] 0) (.fork [2402846,3015696,3173249] 37 (.endAt [1052796,2525693,2302746,2404945,2279992,605199,3014994,144640] 0) (.fork [2404943,3014993,3172196] 47 (.endAt [1052796,2525692,2157496,2301343,2280345,605199,2402844,139776] 0) (.fork [2279992,2402842,3171847] 15 (.endAt [1052445,2402844,2157496,2171142,2301343,601101,2280345,134912] 0) (.fork [2159944,3014994,3138194] 44 (.endAt [1052095,530743,2280345,2157496] 0) (.fork [2404945,2560400,3014995,3138195] 55 (.endAt [22489271,2164145] 0) (.fork [22492063] 48 (.endAt [22489271,2171142] 0) (.fork [22491733] 9 (.endAt [1053171,1052445] 0) (.fork [1176148,1420448,1542248] 69 (.endAt [1052094,1053171,2288044] 0) (.fork [22492067] 25 (.endAt [1052094,1053171,2302746] 0) (.fork [22492109] 53 (.endAt [1052094,1053171,2301343] 0) (.fork [22492105,624039] 40 (.endAt [1053171,1052094] 0) (.fork [2033881] 2 (.endAt [1053171,1052094] 0) (.fork [2032521] 164 (.fork [22489271,99470,23227839,22982787,227479] 120 (.endAt [1422456,41838] 2) (.fork [] 133 (.endAt [1177414,35413] 2) (.fork [] 85 (.endAt [1422456,41838] 2) (.endAt [1298556,41838] 2)))) (.endAt [1053171,107890,22489271,29184] 0)))))))))))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem upper0_0 : check boxes0 proof0_0 ⟨0x200000000000000000000000000000000000000000,0x400000000000000020000000000000000,[]⟩ = true := by decide +kernel

def boxes1 : List Box := [
  ⟨0x7dffffffffbfffbefefffe7bfdbed57cfcdfdff5bff,0x800040200000002000400,[0x1000000020203000000000,0x10000000201000000200008000,0x1000000040000088100000002000,0x200000000400040000000000000000000000000000]⟩,
  ⟨0xa000000000000002000000000000000800,0x7ffffffdf5fbfffbf7ffffffdff7ffbffffbffdb6be,[0x100,0x8000000040020001,0x40004080000000000000000000004040,0x200000000000000000000004000000000000]⟩]

def proof1_0 : Trace :=
  (.fork [1100890,2402842,15310538,2402844,23840345] 10 (.endAt [15800890,342338,661842,1052445,66617] 0) (.fork [1095982,23594995,2402844,23839993,94885] 66 (.endAt [2157496,196618] 0) (.endAt [3014993,475731,264729,29314] 0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem upper1_0 : check boxes1 proof1_0 ⟨0x400000810,0x200000000000000,[]⟩ = true := by decide +kernel

def proof1_1 : Trace :=
  (.fork [1221290,23717849,2929286,3296770,2280350] 58 (.endAt [1174740,14848] 0) (.fork [] 41 (.endAt [1174740,207104] 0) (.fork [] 113 (.endAt [1174740,68356] 0) (.fork [] 133 (.fork [1174594,2280350,789321,73279] 135 (.fork [17,209549] 6 (.endAt [2157847] 1) (.fork [] 30 (.endAt [2157847] 1) (.endAt [2438596] 1))) (.fork [] 6 (.endAt [2157847,3585] 0) (.fork [] 30 (.endAt [2157847,1] 0) (.endAt [2438596,18705,23962497] 0)))) (.fork [] 6 (.endAt [805134,1174245,2159250,2157847,68356] 0) (.fork [16288089,789321,1174595] 30 (.endAt [66623,2157847] 0) (.endAt [68415,2892497] 0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem upper1_1 : check boxes1 proof1_1 ⟨0x800,0x200000400000010,[]⟩ = true := by decide +kernel

def boxes2 : List Box := [
  ⟨0x4012232318000a240a300350140040c8b319122140,0x7bfeddcdce7fff5dbf5cffcafebffbf374ce6eddebf,[]⟩,
  ⟨0x200000003007042284f10071408024ee8a119fab351,0x5bfeddcdce78fb5d3b0cff8abe3fdb1174ce6054cae,[0x401223201800080400200040140000001200000000]⟩,
  ⟨0x30000000000000000000000000000000000,0x7fffffffcfffffddff5effcefffffbf375ee6eddebf,[0x10000040000010002040,0x100000000000c00000000100,0x2000200000000082008000000,0x8000100000000000100120000,0x22000000000000000008001000000]⟩]

def proof2_0 : Trace :=
  (.fork [23346823,23349551,1540344,22977851,1909601,1911351,22734951,1909944,23224951,23347445,22857451,23347450,23349196,22491701,22612451,23348144,22858501,23348149] 9 (.endAt [1540344,22490373,1052445,1175782,1176148,1051744,1052094,563597,1053901,1054691,1054343] 1) (.fork [1174946] 33 (.endAt [1052796,1540344,1054343,1175782,1052445,1176148,89,852115,236389,89743,1051744] 0) (.fork [1176753,1666709,1789211,2034233] 1 (.endAt [1052796,22977996] 0) (.fork [2032521] 41 (.endAt [1052796,22977996] 0) (.fork [] 85 (.endAt [1910373,1052445,1175782,22977996] 0) (.fork [1543149,1053171,1788145] 31 (.endAt [1910373,1052445,1176148,1175644] 0) (.fork [1176148,1298140,1788525,2033527] 94 (.fork [23346823,566159,2157468,2157480] 89 (.fork [24452490,88421] 67 (.fork [23842378] 98 (.endAt [2403140,279297] 0) (.fork [] 107 (.endAt [196764,2403142] 0) (.endAt [219548,23842042] 0))) (.fork [] 98 (.endAt [2403128,2403140,287233] 0) (.fork [2894878] 107 (.endAt [196764,2403142] 0) (.endAt [219548,3017042] 0)))) (.fork [] 98 (.endAt [2403128,2402490,89701,2403140,287233] 0) (.fork [2894878] 107 (.endAt [2403142,196709,2402490,89604] 0) (.fork [236645,3017042] 102 (.endAt [131216,2403140] 0) (.endAt [155280,3016690] 0))))) (.fork [2305869] 89 (.fork [23346823,559523,2157480,24452490,88421] 67 (.fork [23842378] 98 (.endAt [2403140,279297] 0) (.fork [] 107 (.endAt [196764,2403142] 0) (.endAt [219548,23842042] 0))) (.fork [] 98 (.endAt [2403128,2403140,287233] 0) (.fork [2894878] 107 (.endAt [196764,2403142] 0) (.endAt [219548,3017042] 0)))) (.fork [3015330] 51 (.endAt [1057472,22490373] 0) (.fork [] 98 (.endAt [1910093,559523,2403128,2403140,418305] 0) (.fork [2904329] 45 (.endAt [1057471,22490373] 0) (.fork [1421763] 107 (.endAt [1910094,559523,2403142,196709,2403140,158464] 0) (.fork [3017042] 102 (.endAt [1910095,196709,590992,2403140] 0) (.fork [3016690] 67 (.endAt [1909944,887040] 0) (.fork [] 101 (.endAt [23346823,222464] 0) (.fork [] 155 (.endAt [2034551,1910373] 0) (.fork [] 159 (.endAt [1543501,1910373] 0) (.fork [] 163 (.endAt [1910665,172800] 0) (.fork [] 136 (.fork [23349201] 37 (.endAt [1055729,265526,1178227,1179628,6253,613423,1055726,93479,1302130] 2) (.fork [1179629,1347288,1469798,265526,1790029] 13 (.endAt [1101600,1179628,6253,613423,1055726,93479,1302130] 2) (.fork [1178227,1667877,1790027] 47 (.endAt [1055726,659732,1179628,6253,93479,1302130] 2) (.fork [1179626,1300376,1713746,659732] 17 (.endAt [1179628,6253,93479,1302130] 2) (.fork [1301778,1714449,6253,1790028,93479] 24 (.endAt [1302130] 2) (.endAt [1667880] 2)))))) (.fork [] 37 (.endAt [1055729,1052796,1178227,269057] 0) (.fork [1179629,1347288,1469798,1790029] 47 (.endAt [1055726,1052796,1178227,297217] 0) (.fork [1179626,1300376,1713746] 6 (.endAt [1178227,265604,22490294] 0) (.endAt [1101600,1302127,297348,1910373,492549] 0)))))))))))))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem upper2_0 : check boxes2 proof2_0 ⟨0x20000000000000000000000000000000000,0x400000000000000000000001000000000000000,[]⟩ = true := by decide +kernel

def boxes3 : List Box := [
  ⟨0x40080000000002800000000000000,0x7fffffffffffffbff7fffffffffd7ffffffffffffff,[]⟩,
  ⟨0x40000020000000000000000000000,0x7fffffffffffffbfffffdffffffffffffffffffffff,[]⟩,
  ⟨0x40000000001000000000000000000,0x7fffffffffffffbfffffffffeffffffffffffffffff,[]⟩,
  ⟨0x200000000400040000000000000000000000000000,0x7dffffffffbfffbefefffefbf5fef564fc9ff7f5fff,[0x800001800400800000,0x1000000020203000000000,0x10000000201000000200008000,0x1000000040000088100000002000]⟩,
  ⟨0x40080020001002800000000000000,0x7fffffffffdff6aff5fbcffdefdc37efbbfbffeffdf,[0x410000021000040040000000,0x100020000020000480000000010000,0x810000000000000001004000000020,0x200000000000000000000000000000000]⟩]

def proof3_0 : Trace :=
  (.fork [1051898,1302461,1463500,1585989,2075991,2302746,2402846,3015696,3173249] 72 (.fork [1051898,2035715,23473214,277309,552998,2035712,15193,80743] 59 (.endAt [] 4) (.endAt [1096698] 2)) (.fork [1096698] 61 (.endAt [1096698,196697,29243,80743] 0) (.fork [] 89 (.endAt [1096698,59,66663] 1) (.fork [] 103 (.endAt [1096698,157440] 0) (.fork [] 59 (.endAt [1096698,225792] 0) (.fork [] 27 (.endAt [1051898,334592] 0) (.fork [] 130 (.fork [1051898] 165 (.fork [] 37 (.endAt [2525693,2404945,410895,2159944,8727,71495,467503,2279992] 3) (.fork [2301343,2404943,3014993,3172196] 47 (.endAt [2525692,2280345,8508,467300,73999,222277] 3) (.fork [2171142,2279992,2402842,3171847] 15 (.endAt [2402844,11342,478775,76813,209772,2280345] 3) (.fork [2159944,601101,2288044,406380,3014994,11342,3138194,68919] 13 (.endAt [2164145] 3) (.endAt [2404945] 3))))) (.fork [] 37 (.endAt [2525693,2404945,2159944,402433] 0) (.fork [2301343,2404943,3014993,3172196] 47 (.endAt [2525692,2280345,8508,605199,222277,2402844,71428] 0) (.fork [2171142,2279992,2402842,3171847] 15 (.endAt [2402844,11342,601101,2280345,69380] 0) (.fork [2159944,601101,2288044,3014994,11342,3138194] 13 (.endAt [66615,23594995] 0) (.endAt [94775,2164145] 0)))))) (.fork [] 37 (.endAt [2525693,1051744,2404945,2159944,402597,83735,467503,2279992,9216] 0) (.fork [2301343,2404943,3014993,3172196] 47 (.endAt [2525692,1051744,2280345,605199,2402844,5888] 0) (.fork [2279992,2402842,3171847,8071812] 15 (.endAt [2402844,1051744,601101,2280345,8448] 0) (.fork [2288044,3014994,3138194,4152515] 44 (.endAt [18766,2280345,1051744] 0) (.endAt [622605,1051898,2404945,3014995,29257,355493,1051898,94724] 0))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem upper3_0 : check boxes3 proof3_0 ⟨0x40000000000000000000000000000,0x600,[]⟩ = true := by decide +kernel

def boxes4 : List Box := [
  ⟨0x80400020000000020000000000000000000000000,0x7f7ebf67df7fffff79bbdffffffffffffffffffffff,[0x800000000020000000000000000000000,0x800000000000400000000000000000000000,0x1000000000040000000000000000000000000,0x8000000000004000000000000000000000000,0x1000000000000800000000000000000000000000]⟩,
  ⟨0x21000020000000000000000200000008,0x7febfffffdfd6ff9fd5bdffb7ffffffffe5ff97fbf7,[0x8020040000000000800200000,0x8004002000000000000000000080400,0x2000002000400008000000001000400000,0x14000000000000000000000000000000000000000]⟩]

def proof4_0 : Trace :=
  (.fork [1912514,1052231,1176481,1420781,1787931,24452490,1909385,1909383] 3 (.fork [1297094,1909385,1909383,22734382] 33 (.endAt [1051882,222584,893,106654] 1) (.endAt [1297234,91396] 0)) (.fork [1954534] 58 (.endAt [1422864,14848] 0) (.fork [] 33 (.endAt [1054334,812289] 0) (.fork [] 77 (.endAt [1302464,347392] 0) (.fork [] 125 (.endAt [1787584,91396] 0) (.fork [] 120 (.endAt [1420784,30720] 0) (.fork [] 55 (.endAt [1061664,472837] 0) (.fork [] 116 (.endAt [1912514,91396] 0) (.fork [] 163 (.fork [678275,2157468,91529] 154 (.fork [] 89 (.fork [] 94 (.fork [] 98 (.endAt [2403128,224156,36966] 0) (.endAt [2894878,224156,36966] 0)) (.fork [] 98 (.endAt [2403128,224156,36966] 0) (.endAt [2894878,224156,36966] 0))) (.fork [] 94 (.fork [] 98 (.endAt [2403128,224156,36966] 0) (.endAt [2894878,224156,36966] 0)) (.fork [] 98 (.endAt [2403128,224156,36966] 0) (.endAt [2894878,224156,36966] 0)))) (.fork [] 89 (.fork [] 94 (.fork [] 98 (.endAt [2403128,2403140,287233] 0) (.fork [2894878] 107 (.endAt [196764,2403142] 0) (.endAt [219548,3017042] 0))) (.fork [] 98 (.endAt [2403128,2403140,287233] 0) (.fork [2894878] 107 (.endAt [196764,2403142] 0) (.endAt [219548,3017042] 0)))) (.fork [] 94 (.fork [] 98 (.endAt [2403128,2403140,287233] 0) (.fork [2894878] 107 (.endAt [196764,2403142] 0) (.endAt [222620,3017042] 0))) (.fork [] 98 (.endAt [2403128,2403140,287233] 0) (.fork [2894878] 107 (.endAt [196764,2403142] 0) (.endAt [222620,3017042] 0)))))) (.fork [] 94 (.endAt [12367385,524425,2157480,89604] 0) (.fork [559503,2157468] 89 (.endAt [66691,13836683] 0) (.endAt [91523,2157480] 0))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem upper4_0 : check boxes4 proof4_0 ⟨0x20000000000000000000000000,0x80000000000010000,[]⟩ = true := by decide +kernel

def boxes5 : List Box := [
  ⟨0x10004400080,0x7fffff9fffffeffffffff9fffbdb3fdfeff53a3ff7f,[0x200000000a0180000,0x2000400402000008000000,0x1000000004000004800000000040000,0x6000000000000000000000000000000000000]⟩,
  ⟨0x6ffb75feeffebcefefffa7ffffeffffffffffffffff,0x4080000000010000000000000000000000000000,[0x4000000008000000000000000000000,0x10000000000000010000000000000000,0x10000000000010000000000000000000000,0x100000000000040000000000000000000000,0x20000000100000000000000000000000000000,0x800000000000100000000000000000000000000,0x1000000000000200000000000000000000000000000]⟩]

def proof5_0 : Trace :=
  (.fork [2076343,14081694] 52 (.fork [] 66 (.fork [] 6 (.fork [] 38 (.fork [] 98 (.fork [] 48 (.fork [] 119 (.fork [] 151 (.fork [] 88 (.fork [2158174] 87 (.endAt [28794,2158144] 0) (.endAt [122,9425991] 0)) (.endAt [13102395,2158144,88] 0)) (.fork [2158144,22664,501877] 158 (.fork [] 87 (.fork [] 88 (.fork [] 117 (.fork [] 64 (.fork [23840670] 116 (.fork [23608233] 90 (.endAt [366476,2905031] 0) (.endAt [327820,2292649] 0)) (.fork [2170846] 90 (.endAt [366476,2905031] 0) (.endAt [327820,2292649] 0))) (.fork [2280670] 116 (.fork [23608233] 90 (.endAt [366476,23730031] 0) (.endAt [327820,2292649] 0)) (.fork [2170846] 90 (.endAt [366476,23730031] 0) (.endAt [327820,2292649] 0)))) (.fork [2280670] 64 (.fork [] 116 (.fork [23608233] 90 (.endAt [366476,23730031] 0) (.endAt [327820,2292649] 0)) (.fork [2170846] 90 (.endAt [366476,23730031] 0) (.endAt [327820,2292649] 0))) (.fork [] 116 (.fork [23608233] 90 (.endAt [366476,23730031] 0) (.endAt [327820,2292649] 0)) (.fork [2170846] 90 (.endAt [366476,23730031] 0) (.endAt [327820,2292649] 0))))) (.fork [] 117 (.fork [] 64 (.fork [23840670] 116 (.fork [23608233] 90 (.endAt [350348,2905031] 0) (.endAt [327820,2292649] 0)) (.fork [2170846] 90 (.endAt [350348,2905031] 0) (.endAt [327820,2292649] 0))) (.fork [2280670] 116 (.fork [23608233] 90 (.endAt [350348,23730031] 0) (.endAt [327820,2292649] 0)) (.fork [2170846] 90 (.endAt [350348,23730031] 0) (.endAt [327820,2292649] 0)))) (.fork [2280670] 64 (.fork [] 116 (.fork [23608233] 90 (.endAt [350348,23730031] 0) (.endAt [327820,2292649] 0)) (.fork [2170846] 90 (.endAt [350348,23730031] 0) (.endAt [327820,2292649] 0))) (.fork [] 116 (.fork [23608233] 90 (.endAt [350348,23730031] 0) (.endAt [327820,2292649] 0)) (.fork [2170846] 90 (.endAt [350348,23730031] 0) (.endAt [327820,2292649] 0)))))) (.fork [] 88 (.fork [] 117 (.fork [] 64 (.fork [23840670] 116 (.fork [23608233] 90 (.endAt [350092,2905031] 0) (.endAt [327820,2292649] 0)) (.fork [2170846] 90 (.endAt [350092,2905031] 0) (.endAt [327820,2292649] 0))) (.fork [2280670] 116 (.fork [23608233] 90 (.endAt [350092,23730031] 0) (.endAt [327820,2292649] 0)) (.fork [2170846] 90 (.endAt [350092,23730031] 0) (.endAt [327820,2292649] 0)))) (.fork [2280670] 64 (.fork [] 116 (.fork [23608233] 90 (.endAt [350092,23730031] 0) (.endAt [327820,2292649] 0)) (.fork [2170846] 90 (.endAt [350092,23730031] 0) (.endAt [327820,2292649] 0))) (.fork [] 116 (.fork [23608233] 90 (.endAt [350092,23730031] 0) (.endAt [327820,2292649] 0)) (.fork [2170846] 90 (.endAt [350092,23730031] 0) (.endAt [327820,2292649] 0))))) (.fork [] 117 (.fork [] 64 (.fork [23840670] 116 (.fork [23608233] 90 (.endAt [350092,2905031] 0) (.endAt [327820,2292649] 0)) (.fork [2170846] 90 (.endAt [350092,2905031] 0) (.endAt [327820,2292649] 0))) (.fork [2280670] 116 (.fork [23608233] 90 (.endAt [350092,23730031] 0) (.endAt [327820,2292649] 0)) (.fork [2170846] 90 (.endAt [350092,23730031] 0) (.endAt [327820,2292649] 0)))) (.fork [2280670] 64 (.fork [] 116 (.fork [23608233] 90 (.endAt [350092,23730031] 0) (.endAt [327820,2292649] 0)) (.fork [2170846] 90 (.endAt [350092,23730031] 0) (.endAt [327820,2292649] 0))) (.fork [] 116 (.fork [23608233] 90 (.endAt [350092,23730031] 0) (.endAt [327820,2292649] 0)) (.fork [2170846] 90 (.endAt [350092,23730031] 0) (.endAt [327820,2292649] 0))))))) (.fork [92315,219788] 87 (.fork [] 88 (.fork [] 117 (.fork [] 104 (.fork [] 90 (.fork [] 64 (.fork [23840670] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [2280670] 116 (.endAt [23608233] 1) (.endAt [2170846] 1))) (.fork [2280670] 64 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)))) (.fork [2280670] 64 (.fork [] 90 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1))) (.fork [] 90 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1))))) (.fork [2280670] 64 (.fork [] 104 (.fork [] 90 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1))) (.fork [] 90 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)))) (.fork [] 104 (.fork [] 90 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1))) (.fork [] 90 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)))))) (.fork [] 117 (.fork [] 104 (.fork [] 90 (.fork [] 64 (.fork [23840670] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [2280670] 116 (.endAt [23608233] 1) (.endAt [2170846] 1))) (.fork [2280670] 64 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)))) (.fork [2280670] 64 (.fork [] 90 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1))) (.fork [] 90 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1))))) (.fork [2280670] 64 (.fork [] 104 (.fork [] 90 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1))) (.fork [] 90 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)))) (.fork [] 104 (.fork [] 90 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1))) (.fork [] 90 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1))))))) (.fork [] 88 (.fork [] 117 (.fork [] 104 (.fork [] 90 (.fork [] 64 (.fork [23840670] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [2280670] 116 (.endAt [23608233] 1) (.endAt [2170846] 1))) (.fork [2280670] 64 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)))) (.fork [2280670] 64 (.fork [] 90 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1))) (.fork [] 90 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1))))) (.fork [2280670] 64 (.fork [] 104 (.fork [] 90 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1))) (.fork [] 90 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)))) (.fork [] 104 (.fork [] 90 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1))) (.fork [] 90 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)))))) (.fork [] 117 (.fork [] 104 (.fork [] 90 (.fork [] 64 (.fork [23840670] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [2280670] 116 (.endAt [23608233] 1) (.endAt [2170846] 1))) (.fork [2280670] 64 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)))) (.fork [2280670] 64 (.fork [] 90 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1))) (.fork [] 90 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1))))) (.fork [2280670] 64 (.fork [] 104 (.fork [] 90 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1))) (.fork [] 90 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)))) (.fork [] 104 (.fork [] 90 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1))) (.fork [] 90 (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)) (.fork [] 116 (.endAt [23608233] 1) (.endAt [2170846] 1)))))))))) (.endAt [1586349,112] 0)) (.endAt [2076343,112] 0)) (.endAt [1910093,112] 0)) (.endAt [1302462,112] 0)) (.endAt [1175443,112] 0)) (.endAt [1054343,66672] 0)) (.endAt [1297243,66672] 0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem upper5_0 : check boxes5 proof5_0 ⟨0x2000000000000000000000004000020,0x10000000000000000000000000000,[]⟩ = true := by decide +kernel

def proof5_1 : Trace :=
  (.fork [1453693,3138207,13712094,3138208] 52 (.endAt [1297243,72196] 0) (.fork [] 22 (.endAt [1419944,2402509,3138208,23840006,136711,203304,37266] 0) (.endAt [14203143,524294,6722,72199,22533500] 0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem upper5_1 : check boxes5 proof5_1 ⟨0x4000000,0x2010000000000000000000000000020,[]⟩ = true := by decide +kernel

def boxes6 : List Box := [
  ⟨0x200000000000000000000000020000000000000000,0x75e9b4ea60f06df9e55bddfa755775cfae0fc97db63,[0x100000000000000000000002090,0x10000000000000000000000000000004,0x40200000000000800000040001000000,0x80000000000000000000000002000000,0x8000000000000000000020000000000000,0x10000000000000000000800000000000000,0x100000000000000000000000010000000000,0x405000000000000000000000000000000000,0x10000000000000000000000080000000000000,0x20000000000000000000000001000000000000,0x400000000000000000000200000000000000000,0x1400000202900602a422058088000001e00680408,0x802081080000000080000000000002000100000000]⟩]

def proof6_0 : Trace :=
  (.fork [22490645,1297598,1420448,1542248,22489246,22489944,23225644,22735644,23348144,1052094,1176344,22490300,1051751,1054196,22489596,22489946,22491701,1054546,22489950,1053850,22858140] 16 (.endAt [1174246,1298140,1051898] 0) (.fork [1054196,1174946,1297096,1054546,1052796,1540346,1788846] 8 (.endAt [1179626,1298140,1051898] 0) (.fork [1297450,1053850,1786815,1787167,1911700,2034550] 38 (.endAt [1051751,1298140,22489246] 0) (.fork [1176753,1909669,1910301,1911351,2034551] 31 (.endAt [22490645,1052796,1054546,1052451,22858140,1298140,1051751,1053171] 0) (.fork [1175096,1176148,1297599,1586349,1542246,1543501,1665446,1665449,1788525,2031896,2032249,2033527] 37 (.endAt [1052796,2525693,2404945,2279992,3014994,923970,3015696,74756] 0) (.fork [2404943,3172196] 47 (.endAt [1052796,2525692,2525693,2280345,2157496,605199,2402844,71428] 0) (.fork [2402842] 15 (.endAt [1052445,2402844,2279992,2404943,2280345,923970,2157496,69380] 0) (.fork [2159944,3138194] 57 (.endAt [1052445,2402846,2279992,2402844,3014993,601101,2280345,68100] 0) (.fork [3015696,3173249] 44 (.endAt [1052095,2280345,2279992,592437,2157496,134530,270661,2159944,11300,23717493] 0) (.fork [2404945,3138195] 65 (.fork [22858140,1053901,1051744,22856749,22856897,1419400,1051763,1051783,1419325,99470,472455] 3 (.endAt [1052117,1052159,33926,206988,1419671] 0) (.fork [] 32 (.endAt [22492067,22492109,33926,206988,22857521] 0) (.fork [] 24 (.endAt [1052117,1052159,33926,206988,1419671] 0) (.fork [] 4 (.endAt [1052117,1052159,33926,206988,1419671] 0) (.fork [] 59 (.fork [] 48 (.fork [] 55 (.fork [22492067,22492109,33926,206988] 132 (.fork [] 25 (.endAt [1419671] 0) (.fork [] 53 (.endAt [1419671] 0) (.fork [] 69 (.endAt [1419671] 0) (.fork [] 40 (.endAt [1419671] 0) (.fork [] 2 (.endAt [1419671] 0) (.endAt [22857521] 0)))))) (.fork [] 25 (.endAt [1419671] 0) (.fork [] 53 (.endAt [1419671] 0) (.fork [] 69 (.endAt [1419671] 0) (.fork [] 40 (.endAt [1419671] 0) (.fork [] 2 (.endAt [1419671] 0) (.endAt [22857521] 0))))))) (.fork [] 53 (.endAt [1052117,1052159,33926,206988,1419671] 0) (.fork [] 132 (.fork [22858881] 40 (.endAt [1052117,206982,6527,1419671] 0) (.fork [] 69 (.endAt [236166,1052117,6527,1419671] 0) (.fork [22492067,233094,6527] 25 (.endAt [1419671] 0) (.fork [] 2 (.endAt [1419671] 0) (.endAt [22857521] 0))))) (.fork [] 69 (.endAt [1052117,1052159,134,206988,1419671] 0) (.fork [22492067] 25 (.endAt [1052159,134,206988,1419671] 0) (.fork [34431,22492109,206988] 40 (.endAt [1419671] 0) (.fork [] 2 (.endAt [1419671] 0) (.endAt [22857521] 0)))))))) (.fork [] 55 (.fork [22492067,22492109,33926,206988] 132 (.fork [] 25 (.endAt [1419671] 0) (.fork [] 53 (.endAt [1419671] 0) (.fork [] 69 (.endAt [1419671] 0) (.fork [] 40 (.endAt [1419671] 0) (.fork [] 2 (.endAt [1419671] 0) (.endAt [22857521] 0)))))) (.fork [] 25 (.endAt [1419671] 0) (.fork [] 53 (.endAt [1419671] 0) (.fork [] 69 (.endAt [1419671] 0) (.fork [] 40 (.endAt [1419671] 0) (.fork [] 2 (.endAt [1419671] 0) (.endAt [22857521] 0))))))) (.fork [] 53 (.endAt [1052117,1052159,33926,206988,1419671] 0) (.fork [] 132 (.fork [22858881] 40 (.endAt [1052117,206982,6527,1419671] 0) (.fork [] 69 (.endAt [236166,1052117,6527,1419671] 0) (.fork [22492067,233094,6527] 25 (.endAt [1419671] 0) (.fork [] 2 (.endAt [1419671] 0) (.endAt [22857521] 0))))) (.fork [] 69 (.endAt [1052117,1052159,134,206988,1419671] 0) (.fork [22492067] 25 (.endAt [1052159,134,206988,1419671] 0) (.fork [34431,22492109,206988] 40 (.endAt [1419671] 0) (.fork [] 2 (.endAt [1419671] 0) (.endAt [22857521] 0))))))))) (.fork [] 48 (.fork [] 55 (.fork [22492067,22492109,33926,206988] 132 (.fork [] 25 (.endAt [1419671] 0) (.fork [] 53 (.endAt [1419671] 0) (.fork [] 69 (.endAt [1419671] 0) (.fork [] 40 (.endAt [1419671] 0) (.fork [] 2 (.endAt [1419671] 0) (.endAt [22857521] 0)))))) (.fork [] 25 (.endAt [1419671] 0) (.fork [] 53 (.endAt [1419671] 0) (.fork [] 69 (.endAt [1419671] 0) (.fork [] 40 (.endAt [1419671] 0) (.fork [] 2 (.endAt [1419671] 0) (.endAt [22857521] 0))))))) (.fork [] 53 (.endAt [1052117,1052159,33926,206988,1419671] 0) (.fork [] 132 (.fork [22858881] 40 (.endAt [1052117,206982,6527,1419671] 0) (.fork [] 69 (.endAt [236166,1052117,6527,1419671] 0) (.fork [22492067,233094,6527] 25 (.endAt [1419671] 0) (.fork [] 2 (.endAt [1419671] 0) (.endAt [22857521] 0))))) (.fork [] 69 (.endAt [1052117,1052159,134,206988,1419671] 0) (.fork [22492067] 25 (.endAt [1052159,134,206988,1419671] 0) (.fork [34431,22492109,206988] 40 (.endAt [1419671] 0) (.fork [] 2 (.endAt [1419671] 0) (.endAt [22857521] 0)))))))) (.fork [] 55 (.fork [22492067,22492109,33926,206988] 132 (.fork [] 25 (.endAt [1419671] 0) (.fork [] 53 (.endAt [1419671] 0) (.fork [] 69 (.endAt [1419671] 0) (.fork [] 40 (.endAt [1419671] 0) (.fork [] 2 (.endAt [1419671] 0) (.endAt [22857521] 0)))))) (.fork [] 25 (.endAt [1419671] 0) (.fork [] 53 (.endAt [1419671] 0) (.fork [] 69 (.endAt [1419671] 0) (.fork [] 40 (.endAt [1419671] 0) (.fork [] 2 (.endAt [1419671] 0) (.endAt [22857521] 0))))))) (.fork [] 53 (.endAt [1052117,1052159,33926,206988,1419671] 0) (.fork [] 132 (.fork [22858881] 40 (.endAt [1052117,206982,6527,1419671] 0) (.fork [] 69 (.endAt [236166,1052117,6527,1419671] 0) (.fork [22492067,233094,6527] 25 (.endAt [1419671] 0) (.fork [] 2 (.endAt [1419671] 0) (.endAt [22857521] 0))))) (.fork [] 69 (.endAt [1052117,1052159,134,206988,1419671] 0) (.fork [22492067] 25 (.endAt [1052159,134,206988,1419671] 0) (.fork [34431,22492109,206988] 40 (.endAt [1419671] 0) (.fork [] 2 (.endAt [1419671] 0) (.endAt [22857521] 0)))))))))))))) (.endAt [1053171,2157496,2164145,2171142,2279992,2288044,2301343,2302746,2560400,3014993,3014994,501070,3014995] 0)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem upper6_0 : check boxes6 proof6_0 ⟨0x200000000000000000000000000000000000000000,0x100000000000040000000000000000000000000000,[]⟩ = true := by decide +kernel

def boxes7 : List Box := [
  ⟨0x100040000000002000000000008000200,0x7061144000604091c5529860155405480a024030140,[0x100000000000000000000002090,0x108000101000000000000080000001,0x800000044900000000000000001000,0x10000000000000000000000000000004,0x40200000000000800000040001000000,0x80000000000000000000000002000000,0x8000000000000000000020000000000000,0x10000000000000000000800000000000000,0x100000000000000000000000010000000000,0x405000000000000000000000000000000000,0x10000000000000000000000080000000000000,0x20000000000000000000000001000000000000,0x400000000000000000000200000000000000000,0x408a0aa20000000000000020003108204000000000,0xb960810c282b4262aac220dc0a86025a1f50fccc2a]⟩]

def proof7_0 : Trace :=
  (.fork [24981729,22862129,1420295,1300379,2157856,23717856,22490294,22856744,22857094,22612794,22735294,23840006,1790029,2647506,22856751,22490301,1420447,1421701,1910301,22858140,22858149] 37 (.endAt [1055729,206080] 0) (.fork [] 9 (.fork [1297450,1297444,1297795,22734951,1297799,1297599,1420447,22857521,22857875,22857596,22857946,22857600,22857950] 114 (.fork [1052950,22490096,22489396,1051763,22489271,1051783] 128 (.endAt [1542246,99470,472455,1052117,1052159,1419631,264521,33926,1298140] 0) (.endAt [1051898,67844] 0)) (.endAt [1297598,465669] 0)) (.fork [17027298] 58 (.endAt [936277,1419245,269057] 0) (.endAt [622635,1347288,209266,1051898,72545,1420448,6912] 0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem upper7_0 : check boxes7 proof7_0 ⟨0x8000000,0x200400000000000000000,[]⟩ = true := by decide +kernel

end
end Repair

namespace Repair
open Finset Orchard Orchard.Book Orchard.Classify
open scoped Classical
noncomputable section

def seed (z : Gap) (b : Bool) : Box :=
  let (x,y,s,t) := z
  if x = s then ⟨2^x, 2^y ||| 2^t, []⟩
  else if b then ⟨2^x ||| 2^s ||| 2^t,2^y,[]⟩
  else ⟨2^x,2^y ||| 2^s ||| 2^t,[]⟩

theorem initial {V : Cut} {z : Gap} (hz : valid z) (c : inside z V) :
    ∃ b, Fits (seed z b) V := by
  obtain ⟨x,y,s,t⟩ := z
  obtain ⟨hx,hy,hs,ht⟩ := hz
  obtain ⟨_,_,_,h,m⟩ := c
  change x ∈ D at hx
  change y ∈ D at hy
  change s ∈ D at hs
  change t ∈ D at ht
  change x ∈ V at m
  simp only [hits,sep] at h
  have n := h.1.mp m
  by_cases he : x = s
  · subst s
    have w := h.2
    rw [ite_eq_left rfl] at w
    exact ⟨true,by simp [seed,Fits,cells_or,unit x hx,unit y hy,unit t ht,m,n,w.mp m]⟩
  · have w := h.2
    rw [ite_eq_right he] at w
    by_cases k : s ∈ V
    · have ht' : t ∈ V := by tauto
      exact ⟨true,by simp [seed,he,Fits,cells_or,unit x hx,unit y hy,unit s hs,unit t ht,
        m,n,k,ht',insert_subset_iff]⟩
    · have ht' : t ∉ V := by tauto
      exact ⟨false,by simp [seed,he,Fits,cells_or,unit x hx,unit y hy,unit s hs,unit t ht,
        m,n,k,ht']⟩

def Exhausts (z : Gap) (ts : List Box) := ∀ V, inside z V → Found ts V
theorem finish {ts : List Box} {z : Gap} (hz : valid z) {a b : Trace}
    (e : check ts a (seed z true)) (f : check ts b (seed z false)) : Exhausts z ts := by
  intro V c
  obtain ⟨u,h⟩ := initial hz c
  cases u
  · exact sound ts c b h f
  · exact sound ts c a h e

end
end Repair

namespace Repair
open Finset Orchard Orchard.Book Orchard.Classify
open scoped Classical
noncomputable section

/- A color for a whole box. Any row which could be bisected along
   with such a cut must be adjacent to the color. -/
def colorTest (t : Box) (c : ℕ) := ids.all fun i =>
  Good.adj (Good.tag i) c ||
  (blocksOf t).any (fun v => below (rowCode i) v) ||
  below (invBits t.no) (rowCode i) || below (invBits t.yes) (rowCode i)

theorem sub_inv {V : Cut} (sv : V ⊆ D) {p : Box} (h : Fits p V) :
    V ⊆ cells (invBits p.no) ∧ Half V ⊆ cells (invBits p.yes) := by
  rw [cells_inv,cells_inv]
  exact ⟨fun _ hx => mem_sdiff.mpr ⟨sv hx,disjoint_left.mp h.2.1.symm hx⟩,
    fun _ hx => mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun he => (mem_sdiff.mp hx).2 (h.1 he)⟩⟩

theorem back_mono {V A : Cut} (sa : A ⊆ D) (h : Orchard.mono A (Half V)) :
    Orchard.mono A V := by
  rcases h with s|d
  · exact .inr (disjoint_left.mpr fun _ hx => (mem_sdiff.mp (s hx)).2)
  · exact .inl fun x hx => by_contra (fun n =>
      disjoint_left.mp d hx (mem_sdiff.mpr ⟨sa hx,n⟩))

theorem edgeColor {t : Box} {c i : ℕ} {V W : Cut} {m : ℕ → ℝ}
    (col : colorTest t c) (h : Fits t V) (sw : W ⊆ D) (cw : W.card ≤ 85)
    (ne : W ∉ rows) (hv : V = W ∨ V = Half W)
    (hm : ∀ x ∈ D, 0 < m x) (eq : lin W m = 0)
    (hi : i ∈ K) (e : lin (cells (rowCode i)) m = 0) :
    Good.adj (Good.tag i) c := by
  have ni : W ≠ cells (rowCode i) := fun q => ne (q.symm ▸ row hi)
  have si := Good.card (row_size hi).1.2
  have nn : ¬ W ⊆ cells (rowCode i) := Good.comparable hm (small _) eq e ni
  have nd : ¬ Half W ⊆ cells (rowCode i) := Tilt.other cw si
  have s : V ⊆ D := hv.elim (fun he => he.symm ▸ sw) (fun he => he.symm ▸ sdiff_subset)
  have g := List.all_eq_true.mp col i ((ids_eq _).mpr hi)
  simp only [Bool.or_eq_true,List.any_eq_true,below_iff] at g
  rcases g with ((a|⟨v,hv',le⟩)|a)|a
  · exact a
  · have mon := monoOfSub le (known h v hv')
    have u : Orchard.mono (cells (rowCode i)) W := by
      rcases hv with rfl|rfl
      · exact mon
      · exact back_mono (small _) mon
    rcases u with u|u
    · exact (Good.comparable hm sw e eq ni.symm u).elim
    · exact (Good.apart hm si cw e eq u).elim
  · have d := (sub_inv s h).1.trans a
    rcases hv with rfl|rfl
    · exact (nn d).elim
    · exact (nd d).elim
  · have d := (sub_inv s h).2.trans a
    rcases hv with rfl|rfl
    · exact (nd d).elim
    · rw [rev sw] at d
      exact (nn d).elim

theorem safe {t : Box} {c : ℕ} {V W : Cut}
    (col : colorTest t c) (h : Fits t V) (sw : W ⊆ D) (cw : W.card ≤ 85)
    (ne : W ∉ rows) (hv : V = W ∨ V = Half W) : ¬ risk W := by
  rintro ⟨F,hF,m,hm,eq,each⟩
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hF
  obtain ⟨a,ha,b,hb,d,hd,ab,ad,bd⟩ := two_lt_card.mp (show 2 < F.card by omega)
  obtain ⟨i,hi,rfl⟩ := allrow (hs ha)
  obtain ⟨j,hj,rfl⟩ := allrow (hs hb)
  obtain ⟨k,hk,rfl⟩ := allrow (hs hd)
  have x := row_size hi
  have y := row_size hj
  have z := row_size hk
  have A := each _ ha
  have B := each _ hb
  have C := each _ hd
  have link := fun i (hi : i ∈ K) => edgeColor col h sw cw ne hv hm eq hi
  have edge : ∀ i ∈ K, ∀ j ∈ K, lin (cells (rowCode i)) m = 0 →
      lin (cells (rowCode j)) m = 0 → cells (rowCode i) ≠ cells (rowCode j) →
      Good.adj (Good.tag i) (Good.tag j) := by
    intro u hu v hv' e f n
    exact (Good.edge (p:=(rowCode u,Good.tag u)) (q:=(rowCode v,Good.tag v)) hm
      (row_size hu).1.2 (row_size hv').1.2 ((row_size hu).2 v hv') e f n).1
  exact Good.noClique x.1.1 y.1.1 z.1.1 (edge i hi j hj A B ab) (edge i hi k hk A C ad)
    (link i hi A) (edge j hj k hk B C bd) (link j hj B) (link k hk C)

end
end Repair

namespace Repair
open Finset Orchard Orchard.Book Orchard.Classify
open scoped Classical
noncomputable section

/- Cardinalities are proved by splitting off a free part, without
   expanding either of the large powersets. -/
def cuts (p : Box) := D.powerset.filter (Fits p)
def partitioned : List ℕ → ℕ → Bool
  | [], a => a == allbits
  | v::l,a => (v % 2^171 != 0) && apart v a && partitioned l (v ||| a)
def partitionOK (p : Box) :=
  apart p.yes p.no && partitioned p.free (p.yes ||| p.no)
def parOK (p : Box) := ok (cells p.yes) ∧ ∀ u ∈ p.free, ok (cells u)

theorem cuts_mem {V : Cut} {p : Box} : V ∈ cuts p ↔ V ⊆ D ∧ Fits p V := by
  rw [cuts,mem_filter,mem_powerset]

theorem no_cells (u : ℕ) : (cells u).Nonempty ↔ u % 2^171 ≠ 0 := by
  rw [nonempty_iff_ne_empty,← zero_c,ne_eq,same]
  simp

theorem count {p : Box} (h : partitionOK p) (g : parOK p) :
    (cuts p).card = 2 ^ p.free.length ∧ ∀ V ∈ cuts p, ok V := by
  obtain ⟨a,b,l⟩ := p
  induction l generalizing a b with
  | nil =>
    simp only [partitionOK,Bool.and_eq_true,apart_iff,partitioned,beq_iff_eq] at h
    have all : cells a ∪ cells b = D := by rw [← cells_or,h.2,totalBits]
    have e : cuts ⟨a,b,[]⟩ = {cells a} := by
      ext V
      rw [mem_singleton,cuts_mem]
      constructor
      · rintro ⟨s,l,d,_⟩
        apply Subset.antisymm _ l
        intro x hx
        have q := s hx
        rw [← all,mem_union] at q
        exact q.resolve_right fun z => disjoint_left.mp d z hx
      · rintro rfl
        exact ⟨small _,Subset.rfl,h.1.symm,by simp⟩
    rw [e]
    simpa using g.1
  | cons v l ih =>
    simp only [partitionOK,Bool.and_eq_true,apart_iff,partitioned,bne_iff_ne,
      cells_or,disjoint_union_right] at h
    obtain ⟨d,⟨nz,da,db⟩,rest⟩ := h
    let X : Box := ⟨v ||| a,b,l⟩
    let Y : Box := ⟨a,v ||| b,l⟩
    have ex : partitionOK X := by
      simp only [partitionOK,X,Bool.and_eq_true,apart_iff,cells_or,disjoint_union_left]
      rw [Nat.or_assoc]
      exact ⟨⟨db,d⟩,rest⟩
    have ey : partitionOK Y := by
      simp only [partitionOK,Y,Bool.and_eq_true,apart_iff,cells_or,disjoint_union_right]
      rw [Nat.or_left_comm a]
      exact ⟨⟨da.symm,d⟩,rest⟩
    have ox : ok (cells (v ||| a)) := by
      rw [cells_or]
      exact ok_union (g.2 v List.mem_cons_self) g.1 da
    have each : ∀ u ∈ l, ok (cells u) :=
      fun u hu => g.2 _ (List.mem_cons_of_mem _ hu)
    have ix := ih _ _ ex ⟨ox,each⟩
    have iy := ih _ _ ey ⟨g.1,each⟩
    have split : cuts ⟨a,b,v::l⟩ = cuts X ∪ cuts Y := by
      ext V
      simp only [cuts_mem,X,Y,mem_union,Fits,cells_or,List.forall_mem_cons,
        Orchard.mono,union_subset_iff,disjoint_union_left]
      constructor
      · rintro ⟨s,m,n,(h|h),e⟩
        · exact .inl ⟨s,⟨h,m⟩,n,e⟩
        · exact .inr ⟨s,m,⟨h,n⟩,e⟩
      · rintro (⟨s,⟨h,m⟩,n,e⟩|⟨s,m,⟨h,n⟩,e⟩)
        · exact ⟨s,m,n,.inl h,e⟩
        · exact ⟨s,m,n,.inr h,e⟩
    have ds : Disjoint (cuts X) (cuts Y) := by
      refine disjoint_left.mpr fun V hx hy => ?_
      have lt := (cuts_mem.mp hx).2.1
      have de := (cuts_mem.mp hy).2.2.1
      simp only [X,Y,cells_or,union_subset_iff,disjoint_union_left] at lt de
      obtain ⟨x,hx'⟩ := (no_cells v).mpr nz
      exact disjoint_left.mp de.1 hx' (lt.1 hx')
    rw [split,card_union_of_disjoint ds,ix.1,iy.1]
    refine ⟨by simp [pow_succ,mul_two],fun V hv => ?_⟩
    exact (mem_union.mp hv).elim (ix.2 V) (iy.2 V)

def certPart (u : ℕ) (l : List ℕ) := addrOK l && comb l == u
def certOK : List ℕ → List (List ℕ) → Bool
  | [], _ => true
  | _::_, [] => false
  | u::r, l::s => certPart u l && certOK r s
theorem cert_ok {us : List ℕ} {ws : List (List ℕ)} (h : certOK us ws) :
    ∀ u ∈ us, ok (cells u) := by
  induction us generalizing ws with
  | nil => simp
  | cons u r ih =>
    cases ws with
    | nil => simp [certOK] at h
    | cons l s =>
      simp only [certOK,certPart,Bool.and_eq_true,beq_iff_eq] at h
      rw [List.forall_mem_cons]
      exact ⟨h.1.2 ▸ combine h.1.1,ih h.2⟩

end
end Repair

namespace Repair
open Finset Orchard Orchard.Book Orchard.Classify
open scoped Classical
noncomputable section

def turn (p : Box) : Box := ⟨p.no,p.yes,p.free⟩
theorem flip_fits {V : Cut} {p : Box} (h : Fits p (Half V)) : Fits (turn p) V := by
  refine ⟨?_,?_,fun v hv => back_mono (small _) (h.2.2 v hv)⟩
  · intro x hx
    exact by_contra (fun n => disjoint_left.mp h.2.1 hx (mem_sdiff.mpr ⟨small _ hx,n⟩))
  · exact disjoint_left.mpr fun _ hx => (mem_sdiff.mp (h.1 hx)).2

def clash (p q : Box) := let a := p.yes ||| q.yes
                         let b := p.no ||| q.no
                         meet a b || p.free.any (fun v => meet v a && meet v b)
theorem clash_ok {p q : Box} {V : Cut} (h : Fits p V) (g : Fits q V)
    (e : clash p q) : False := by
  let a := p.yes ||| q.yes
  let b := p.no ||| q.no
  have m : cells a ⊆ V := by rw [cells_or]; exact union_subset h.1 g.1
  have n : Disjoint (cells b) V := by
    rw [cells_or]; exact disjoint_union_left.mpr ⟨h.2.1,g.2.1⟩
  simp only [clash,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,meet_iff] at e
  rcases e with r|⟨v,hv,r,s⟩
  · exact r (Disjoint.mono_left m n.symm)
  rcases h.2.2 v hv with d|d
  · exact s (Disjoint.mono_left d n.symm)
  · exact r (Disjoint.mono_right m d)

def onlyOne (z : Gap) (p : Box) := zs.all fun w =>
  decide (w = z) || [true,false].all (fun b =>
    clash p (seed w b) && clash p (turn (seed w b)))
theorem unique {V : Cut} {p : Box} {z w : Gap} (hw : w ∈ zs) (e : onlyOne z p) (h : Fits p V)
    (u : inside w V ∨ inside w (Half V)) : w = z := by
  have t := List.all_eq_true.mp e w hw
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.and_eq_true] at t
  refine of_not_not fun g => ?_
  have d := t.resolve_left g
  rcases u with a|a
  · obtain ⟨b,hb⟩ := initial (vs w hw) a
    exact clash_ok h hb (d b (by cases b <;> simp)).1
  · obtain ⟨b,hb⟩ := initial (vs w hw) a
    exact clash_ok h (flip_fits hb) (d b (by cases b <;> simp)).2

theorem seed_mem {V : Cut} {z : Gap} (hz : valid z) {b : Bool}
    (e : Fits (seed z b) V) : hits V z ∧ z.1 ∈ V := by
  obtain ⟨x,y,s,t⟩ := z
  obtain ⟨hx,hy,hs,ht⟩ := hz
  change x ∈ D at hx
  change y ∈ D at hy
  change s ∈ D at hs
  change t ∈ D at ht
  by_cases d : x = s
  · subst s
    simp [seed,Fits,cells_or,unit x hx,unit y hy,unit t ht] at e
    simp [hits,sep,e.1,e.2.1,e.2.2]
  · cases b <;>
      simp [seed,Fits,d,cells_or,unit x hx,unit y hy,unit s hs,unit t ht,insert_subset_iff] at e <;>
      simp only [hits,sep,ite_eq_right d] <;> tauto

def targets (z : Gap) (p : Box) := entails p (seed z true) || entails p (seed z false)
theorem aims {V : Cut} {p : Box} {z : Gap} (hz : valid z) (h : Fits p V)
    (e : targets z p) : hits V z ∧ z.1 ∈ V := by
  rw [targets,Bool.or_eq_true] at e
  rcases e with e|e <;> exact seed_mem hz (entails_ok h e)

end
end Repair

namespace Repair
open Finset Orchard Orchard.Book Orchard.Classify
open scoped Classical
noncomputable section

abbrev Evidence := ℕ × List (List ℕ)
def green (z : Gap) : List Box → List Evidence → Bool
  | [],_ => true
  | _::_,[] => false
  | p::ps,(c,w)::l =>
    (partitionOK p && certOK (p.yes :: p.free) w) &&
    (targets z p && onlyOne z p) && colorTest p c &&
    ps.all (clash p) && green z ps l

def area : List Box → ℕ
  | [] => 0
  | p::ps => 2^p.free.length + area ps
def region : List Box → Finset Cut
  | [] => ∅
  | p::ps => cuts p ∪ region ps

theorem region_mem {V : Cut} {ps : List Box} :
    V ∈ region ps ↔ V ⊆ D ∧ Found ps V := by
  induction ps with
  | nil => simp [region,Found]
  | cons p ps ih =>
    rw [region,mem_union,cuts_mem,ih]
    constructor
    · rintro (⟨s,h⟩|⟨s,t,u,h⟩)
      · exact ⟨s,p,List.mem_cons_self,h⟩
      · exact ⟨s,t,List.mem_cons_of_mem _ u,h⟩
    · rintro ⟨s,t,u,h⟩
      rcases List.mem_cons.mp u with rfl|m
      · exact .inl ⟨s,h⟩
      · exact .inr ⟨s,t,m,h⟩

def Nice (z : Gap) (V : Cut) :=
  ok V ∧ (hits V z ∧ z.1 ∈ V) ∧
    (∀ w ∈ zs, inside w V ∨ inside w (Half V) → w = z) ∧
    ∀ W : Cut, W ⊆ D → W.card ≤ 85 → W ∉ rows → V = W ∨ V = Half W → ¬ risk W

theorem full {z : Gap} {ps : List Box} {xs : List Evidence} (hz : valid z)
    (e : green z ps xs) :
    (region ps).card = area ps ∧ ∀ V ∈ region ps, Nice z V := by
  induction ps generalizing xs with
  | nil => simp [area,region]
  | cons p ps ih =>
    cases xs with
    | nil => simp [green] at e
    | cons info xs =>
      obtain ⟨c,w⟩ := info
      simp only [green, Bool.and_eq_true, List.all_eq_true] at e
      obtain ⟨⟨⟨⟨⟨part,par⟩,target,only⟩,color⟩,apart⟩,more⟩ := e
      have a := cert_ok par
      rw [List.forall_mem_cons] at a
      have pc := count part a
      have l := ih more
      have d : Disjoint (cuts p) (region ps) := by
        refine disjoint_left.mpr fun V hv hw => ?_
        obtain ⟨q,hq,t⟩ := (region_mem.mp hw).2
        exact clash_ok (cuts_mem.mp hv).2 t (apart q hq)
      rw [region,card_union_of_disjoint d,pc.1,l.1,area]
      refine ⟨rfl,fun V hv => ?_⟩
      rcases mem_union.mp hv with hv|hv
      · have g := (cuts_mem.mp hv).2
        exact ⟨pc.2 _ hv,aims hz g target,fun _ hw => unique hw only g,
          fun _ sw cw n v => safe color g sw cw n v⟩
      · exact l.2 V hv
end
end Repair

namespace Repair
open Finset Orchard Orchard.Book Orchard.Classify
open scoped Classical
noncomputable section

def z0 : Gap := (165, 65, 165, 130)
def ev0 : List Evidence := [(3,[[0,1,2,3,4,5,6,7,8,9,10,11,12,15,16,17],[10]]),
  (3,[[9,10,15,175],[10]]),
  (5,[[13,26,38,42,80],[80],[42],[38],[26]])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem lower0 : green z0 boxes0 ev0 = true := by decide +kernel

def z1 : Gap := (11, 57, 4, 34)
def ev1 : List Evidence := [(0,[[0,116,175],[117],[118],[119],[0,116,117,118,119,120]]),
  (0,[[5,9,10,12,13,15,16,18,19,24,25,27,32,38,42,45,49,54,56,59,61,63,64,66,67,68,71,72,74,75,76,77,79,80,84,85,90,91,92,93,98,103,104,105,107,109,111,112,114,119,128,132,134,135,136,141,143,144,145,148,149,151,152,154,155,156,157,159,160,161,163,165,166,168,172,174],[9,89,135,136,137,138,139],[121],[124],[0,1,5,6,7,10,11,12,13,14,15,18,25,26,28,34,35,37,39,40,42,50,53,55,56,57,59,61,62,63,65,66,73,74,75,77,78,82,83,84,87,88,90,91,93,95,97,99,100,101,103,105,106,107,109,110,111,115,116,117,118,124,126,127,128,132,136,140,141,144,145,147,152,160,162,166,167,168,170,171,172]])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem lower1 : green z1 boxes1 ev1 = true := by decide +kernel

def z2 : Gap := (137, 60, 137, 154)
def ev2 : List Evidence := [(4,[[12,16]]),
  (4,[[11,12],[16]]),
  (4,[[12,150,151,152,153,154],[151],[150],[153],[152],[154]])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem lower2 : green z2 boxes2 ev2 = true := by decide +kernel

def z3 : Gap := (114, 9, 114, 10)
def ev3 : List Evidence := [(3,[[19,47,104,106,137,160,161,162,163,164]]),
  (3,[[6,7,8,9,10,11,12,13,15,16,18,20,25,27,29,30,35,37,40,45,49,50,51,52,54,55,62,63,64,65,69,71,74,78,79,80,82,83,85,86,87,88,89,90,91,93,97,98,99,100,106,109,110,119,123,127,129,130,131,133,134,136,138,139,142,144,145,146,148,152,160,161,163,164,165,169,170,173]]),
  (3,[[6,7,8,9,10,11,12,13,15,16,18,19,20,25,27,29,30,35,37,40,45,47,49,50,51,52,54,55,62,63,64,65,69,71,74,78,79,80,82,83,85,86,87,88,89,90,91,93,97,98,99,100,104,109,110,119,123,127,129,130,131,133,134,136,138,139,142,144,145,146,148,152,162,165,169,170,173]]),
  (0,[[0,116,117,118,119,120],[116],[117],[118],[119]]),
  (3,[[137],[139],[138],[136],[9,135,136,137,138,139]])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem lower3 : green z3 boxes3 ev3 = true := by decide +kernel

def z4 : Gap := (101, 16, 101, 67)
def ev4 : List Evidence := [(0,[[7,52,64,66,92,104,114],[104],[92],[64],[52],[66]]),
  (7,[[158],[157],[156],[159],[18,155,156,157,158,159]])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem lower4 : green z4 boxes4 ev4 = true := by decide +kernel

def z5 : Gap := (26, 112, 5, 121)
def ev5 : List Evidence := [(0,[[134],[133],[130],[132],[3,130,131,132,133,134]]),
  (0,[[8,106,175],[68],[94],[98],[54],[56],[72],[50]])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem lower5 : green z5 boxes5 ev5 = true := by decide +kernel

def z6 : Gap := (165, 114, 165, 164)
def ev6 : List Evidence := [(7,[[45],[174],[95],[171],[83],[79],[99],[55],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,23,24,25,37,41,45,55,57,79,83,95,99,170,171,172,173,174,175],[37],[57],[41],[18],[23]])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem lower6 : green z6 boxes6 ev6 = true := by decide +kernel

def z7 : Gap := (27, 70, 27, 81)
def ev7 : List Evidence := [(8,[[172],[174],[170],[173],[95],[171],[83],[79],[99],[55],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,23,24,25,37,41,45,55,57,79,83,95,99,170,171,172,173,174,175],[37],[57],[41],[25],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,23,45]])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem lower7 : green z7 boxes7 ev7 = true := by decide +kernel

end
end Repair

namespace Repair
open Finset Orchard Orchard.Book Orchard.Classify
open scoped Classical
noncomputable section

def orient (z : Gap) (V : Cut) := if z.1 ∈ V then V else Half V
def old (z : Gap) := rows.filter (fun V => hits V z)
def fresh (z : Gap) := avail.filter (fun V => hits V z)

def test (u : ℕ) (a : Gap) :=
  let (x,y,s,t) := a
  (u.testBit x != u.testBit y) &&
    ((u.testBit s != u.testBit t) == decide (x = s))

theorem test_ok {z : Gap} (h : valid z) (u : ℕ) :
    test u z = true ↔ hits (cells u) z := by
  obtain ⟨x,y,s,t⟩ := z
  obtain ⟨hx,hy,hs,ht⟩ := h
  change x ∈ D at hx
  change y ∈ D at hy
  change s ∈ D at hs
  change t ∈ D at ht
  have d (a b : ℕ) (ha : a ∈ D) (hb : b ∈ D) :
      (u.testBit a != u.testBit b) = true ↔ sep (cells u) a b := by
    rw [sep,hitmem ha,hitmem hb]
    cases u.testBit a <;> cases u.testBit b <;> decide
  simp only [test,hits,Bool.and_eq_true,d x y hx hy,beq_iff_eq]
  apply and_congr_right
  intro _
  split
  next he => rw [decide_eq_true he,d s t hs ht]
  next he => rw [decide_eq_false he,Bool.eq_false_iff,←d s t hs ht]

def normCode (z : Gap) (u : ℕ) := if u.testBit z.1 then u else invBits u
theorem norm_ok {z : Gap} (h : valid z) (u : ℕ) :
    cells (normCode z u) = orient z (cells u) := by
  simp only [normCode,orient,hitmem h.1]
  split
  · rfl
  · exact cells_inv u

def member (u : ℕ) (p : Box) :=
  below p.yes u && apart p.no u &&
    p.free.all (fun c => below c u || apart c u)
def legacy (z : Gap) (ps : List Box) (j : ℕ) :=
  (ids.filter (fun i => test (rowCode i) z) == [j]) &&
  ps.any (member (normCode z (rowCode j)))

theorem legacy_ok {z : Gap} {ps : List Box} {j : ℕ} (hz : valid z) (h : legacy z ps j) :
    old z = {cells (rowCode j)} ∧ Found ps (orient z (cells (rowCode j))) := by
  rw [legacy,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at h
  have eq (i : ℕ) : i ∈ K ∧ hits (cells (rowCode i)) z ↔ i = j := by
    have q : i ∈ ids.filter (fun k => test (rowCode k) z) ↔ i ∈ [j] := by rw [h.1]
    rw [List.mem_filter,ids_eq,test_ok hz,List.mem_singleton] at q
    exact q
  refine ⟨?_,?_⟩
  · ext V
    rw [old,mem_filter,mem_singleton]
    constructor
    · rintro ⟨g,u⟩
      obtain ⟨i,hi,rfl⟩ := allrow g
      rw [(eq i).mp ⟨hi,u⟩]
    · rintro rfl
      have a := (eq j).mpr rfl
      exact ⟨row a.1,a.2⟩
  · obtain ⟨p,hp,d⟩ := h.2
    simp only [member,Bool.and_eq_true,below_iff,apart_iff,List.all_eq_true,
      Bool.or_eq_true,norm_ok hz] at d
    exact ⟨p,hp,d.1.1,d.1.2,d.2⟩

end
end Repair

namespace Repair
open Finset Orchard Orchard.Book Orchard.Classify
open scoped Classical
noncomputable section

def short (V : Cut) := if V.card ≤ 85 then V else Half V

theorem hsize {V : Cut} (s : V ⊆ D) : (Half V).card = 171 - V.card := by
  rw [Half,card_sdiff_of_subset s,D,card_range]

theorem isSmall {V : Cut} (s : V ⊆ D) :
    short V ⊆ D ∧ (short V).card ≤ 85 ∧ (V = short V ∨ V = Half (short V)) := by
  unfold short
  split
  next h => exact ⟨s,h,.inl rfl⟩
  next h => exact ⟨sdiff_subset,by rw [hsize s]; omega,.inr (rev s).symm⟩

theorem so {z : Gap} {V : Cut} (s : V ⊆ D) (c : V.card ≤ 85) :
    short (orient z V) = V := by
  rw [orient]
  split
  · exact ite_eq_left c
  · have h : ¬ (Half V).card ≤ 85 := by rw [hsize s]; omega
    rw [short,ite_eq_right h,rev s]

theorem os {z : Gap} {V : Cut} (s : V ⊆ D) (m : z.1 ∈ V) :
    orient z (short V) = V := by
  rw [short]
  split
  · exact ite_eq_left m
  · have h : z.1 ∉ Half V := fun e => (mem_sdiff.mp e).2 m
    rw [orient,ite_eq_right h,rev s]

theorem nonempty_hit {z : Gap} {V : Cut} (h : hits V z) : V.Nonempty := by
  obtain ⟨x,y,s,t⟩ := z
  by_cases hx : x ∈ V
  · exact ⟨x,hx⟩
  · exact ⟨y,by_contra fun n => hx (h.1.mpr n)⟩

theorem fresh_in {z : Gap} {V : Cut} (hz : valid z) (h : V ∈ fresh z) :
    inside z (orient z V) := by
  obtain ⟨u,t⟩ := mem_filter.mp h
  obtain ⟨s,_,_,_,a,b⟩ := mem_filter.mp u
  have sub := mem_powerset.mp s
  rw [orient]
  split
  next m => exact ⟨sub,a,b,t,m⟩
  next n => exact ⟨sdiff_subset,ok_rev a,risk_rev b,(hits_rev hz V).mpr t,
    mem_sdiff.mpr ⟨hz.1,n⟩⟩

theorem short_in {z : Gap} {V : Cut} (hz : valid z) (s : V ⊆ D) (h : Nice z V) :
    short V ∈ fresh z ∪ old z := by
  obtain ⟨d,sz,b⟩ := isSmall s
  have ht : hits (short V) z := by
    rw [short]
    split
    · exact h.2.1.1
    · exact (hits_rev hz V).mpr h.2.1.1
  by_cases e : short V ∈ rows
  · exact mem_union_right _ (mem_filter.mpr ⟨e,ht⟩)
  have a : ok (short V) := by
    rw [short]
    split
    · exact h.1
    · exact ok_rev h.1
  exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr d,
    nonempty_hit ht,sz,e,a,h.2.2.2 _ d sz e b⟩,ht⟩)

theorem small_in {z : Gap} {V : Cut} (h : V ∈ fresh z ∪ old z) :
    V ⊆ D ∧ V.card ≤ 85 := by
  rcases mem_union.mp h with a|a
  · obtain ⟨s,_,sz,_⟩ := mem_filter.mp (mem_filter.mp a).1
    exact ⟨mem_powerset.mp s,sz⟩
  · obtain ⟨i,hi,rfl⟩ := allrow (mem_filter.mp a).1
    exact ⟨small _,Good.card (row_size hi).1.2⟩

def Result (z : Gap) (n : ℕ) :=
  (old z).card = 1 ∧ (fresh z).card = n ∧
  ∀ V ∈ fresh z, ∀ w ∈ zs, hits V w → w = z

theorem conclude {z : Gap} {n j : ℕ} {ps : List Box} {xs : List Evidence}
    (hz : valid z) (hi : legacy z ps j) (g : green z ps xs)
    (c : area ps = n+1) (cover : Exhausts z ps) : Result z n := by
  have a := full hz g
  obtain ⟨e,ext⟩ := legacy_ok hz hi
  have one : (old z).card = 1 := by rw [e,card_singleton]
  have dis : Disjoint (fresh z) (old z) :=
    disjoint_left.mpr fun _ hx hy =>
      (mem_filter.mp (mem_filter.mp hx).1).2.2.2.1 (mem_filter.mp hy).1
  have go (V : Cut) (hv : V ∈ fresh z) : orient z V ∈ region ps := by
    have u := fresh_in hz hv
    exact region_mem.mpr ⟨u.1,cover _ u⟩
  have countAll : (fresh z ∪ old z).card = (region ps).card := by
    refine card_bij' (fun V _ => orient z V) (fun V _ => short V) ?_ ?_ ?_ ?_
    · intro V hV
      rcases mem_union.mp hV with hV|hV
      · exact go _ hV
      · rw [e,mem_singleton] at hV
        subst V
        apply region_mem.mpr
        refine ⟨?_,ext⟩
        rw [orient]
        split
        · exact small _
        · exact sdiff_subset
    · exact fun _ h => short_in hz (region_mem.mp h).1 (a.2 _ h)
    · exact fun _ h => so (small_in h).1 (small_in h).2
    · exact fun _ h => os (region_mem.mp h).1 (a.2 _ h).2.1.2
  rw [card_union_of_disjoint dis,one,a.1,c] at countAll
  refine ⟨one,Nat.add_right_cancel countAll,?_⟩
  intro V hv w hw ht
  have o := a.2 _ (go V hv)
  apply o.2.2.1 w hw
  have b := fresh_in (vs w hw) (V:=V) (mem_filter.mpr ⟨(mem_filter.mp hv).1,ht⟩)
  have s := (small_in (z:=z) (mem_union_left _ hv)).1
  rw [orient] at b
  rw [orient]
  split <;> split at b
  · exact .inl b
  · exact .inr b
  · rw [rev s]; exact .inr b
  · exact .inl b

end
end Repair

namespace Repair
open Finset Orchard Orchard.Book Orchard.Classify
open scoped Classical
noncomputable section

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem result0 : Result z0 19 := by
  have h : valid z0 := by unfold valid; decide +kernel
  have e : legacy z0 boxes0 13 = true := by decide +kernel
  exact conclude h e lower0 (by decide +kernel)
    (finish (a:=proof0_0) (b:=proof0_0) h upper0_0 upper0_0)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem result1 : Result z1 31 := by
  have h : valid z1 := by unfold valid; decide +kernel
  have e : legacy z1 boxes1 120 = true := by decide +kernel
  exact conclude h e lower1 (by decide +kernel)
    (finish (a:=proof1_0) (b:=proof1_1) h upper1_0 upper1_1)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem result2 : Result z2 34 := by
  have h : valid z2 := by unfold valid; decide +kernel
  have e : legacy z2 boxes2 12 = true := by decide +kernel
  exact conclude h e lower2 (by decide +kernel)
    (finish (a:=proof2_0) (b:=proof2_0) h upper2_0 upper2_0)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem result3 : Result z3 34 := by
  have h : valid z3 := by unfold valid; decide +kernel
  have e : legacy z3 boxes3 137 = true := by decide +kernel
  exact conclude h e lower3 (by decide +kernel)
    (finish (a:=proof3_0) (b:=proof3_0) h upper3_0 upper3_0)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem result4 : Result z4 47 := by
  have h : valid z4 := by unfold valid; decide +kernel
  have e : legacy z4 boxes4 158 = true := by decide +kernel
  exact conclude h e lower4 (by decide +kernel)
    (finish (a:=proof4_0) (b:=proof4_0) h upper4_0 upper4_0)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem result5 : Result z5 143 := by
  have h : valid z5 := by unfold valid; decide +kernel
  have e : legacy z5 boxes5 134 = true := by decide +kernel
  exact conclude h e lower5 (by decide +kernel)
    (finish (a:=proof5_0) (b:=proof5_1) h upper5_0 upper5_1)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem result6 : Result z6 8191 := by
  have h : valid z6 := by unfold valid; decide +kernel
  have e : legacy z6 boxes6 45 = true := by decide +kernel
  exact conclude h e lower6 (by decide +kernel)
    (finish (a:=proof6_0) (b:=proof6_0) h upper6_0 upper6_0)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem result7 : Result z7 32767 := by
  have h : valid z7 := by unfold valid; decide +kernel
  have e : legacy z7 boxes7 172 = true := by decide +kernel
  exact conclude h e lower7 (by decide +kernel)
    (finish (a:=proof7_0) (b:=proof7_0) h upper7_0 upper7_0)

theorem results : ∀ z ∈ zs, ∃ n, Result z n := by
  rw [zs]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨_,result0⟩,
    ⟨_,result1⟩,
    ⟨_,result2⟩,
    ⟨_,result3⟩,
    ⟨_,result4⟩,
    ⟨_,result5⟩,
    ⟨_,result6⟩,
    ⟨_,result7⟩⟩
theorem uniqueHit (V : Cut) (hV : V ∈ avail) :
    (zs.toFinset.filter (hits V)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  obtain ⟨hb,hf⟩ := mem_filter.mp hb
  obtain ⟨_,u⟩ := results b (List.mem_toFinset.mp hb)
  exact u.2.2 V (mem_filter.mpr ⟨hV,hf⟩) _ (List.mem_toFinset.mp ha) he
end
end Repair

open Finset
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem Conjectures.TriangleLogSaving.Ol06 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 54746599855679912651685733722632347140997728338096719167556336130017400502713738083430194004153302011736869809812167123308899679099156269244821314666230228390551431421841225306793323903662497776984016751803423100555890997335082998491634892505063619706175210282831115530262657260705985009593820381796018164826189080098071626425489520872934157787841503564563923208638359270366780245143259556960083176045911592715155061550648598325559588608668434627839261128003343434098670435082476151360102981651971295550092193129713765507707285132690332604500169730867043813036712781266731231404832691405334023362013404529550884039496944925306195249404766792102028923909356571525648162102403917010718452789102240316090116828551875455184701730811277267523596034390510909931419477343593129695346623901329780818568726130391755063762203810575324981445854121821963960029579939834525249631021696310559340493895359014561925576420510854678229314939101711213100662489352685126733419498172372718611829603586878256994689660078461862826517368399174798798732032780987338324689801187552993684467595480476681310969073392220019030861329202627852679900909828290776719866443252922858237862423601746867899152126905434432988593975623349134618998591530431696930429533542102224375595287123062943554604203104455125998087185181278268104243779950552824459338944633791678968988667379744200092952040485586381328928027145540840531600177662486649117311334148790841354592187263811987294401046034679068738151703211304737767438438494964666213434294590423651959972889251570713864715219161058130438828066668303268788825558358683028360800570844712305921538484822704402527138027090421814842030489388477717132521464902159689190306192441587002062898508028035952212067185316969412418592086090751572318967976647147591670589926441258887821322217754325257184988159100295740887148841821145939396622261207898231176384162351330606772619496253830947392958058049128982352424698846081397268525193871869287255602539554091750580491802272923370730280565422645471496197656728367368941663471370150223146547593031423076748759746890141947501279865988407300275477934017884302230864398005159073456203993146288244910522367414057238203323999844451770546712571843963536192765651955176866368887046157167679556040302005137607146596639656513947577112269653648573066443003824251791226498692775491202071150326892357971015073909150961746486307065926421650654605197695914244236187739731973962227282015360030105209750207647123792940396852468084381191170
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let L : Finset ℕ := {21,22,44,96,102,122}
let B := (I \ L).image r
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ i ∈ D, if i ∈ U then -w i else w i
let laws := D.powerset.filter fun W => Even W.card ∧ ∀ U ∈ B, Even (U ∩ W).card
let ok := fun U : Finset ℕ => ∀ W ∈ laws, Even (U ∩ W).card
let risk := fun V : Finset ℕ =>
  ∃ F ∈ B.powersetCard 3, ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧ lin V m = 0 ∧ ∀ U ∈ F, lin U m = 0
let pool := D.powerset.filter fun V => V.Nonempty ∧ V.card ≤ 85 ∧ V ∉ B ∧ ok V ∧ ¬ risk V
let sep := fun (U : Finset ℕ) (x y : ℕ) => (x ∈ U ↔ y ∉ U)
let hit := fun (V : Finset ℕ) (a : ℕ × ℕ × ℕ × ℕ) =>
  let (x,y,z,w) := a
  sep V x y ∧ (if x = z then sep V z w else ¬ sep V z w)
let Z : Finset (ℕ × ℕ × ℕ × ℕ) := {(165,65,165,130), (11,57,4,34), (137,60,137,154), (114,9,114,10), (101,16,101,67), (26,112,5,121), (165,114,165,164), (27,70,27,81)}
(∀ a ∈ Z, (B.filter fun V => hit V a).card = 1) ∧
  (∀ V ∈ pool, (Z.filter fun a => hit V a).card ≤ 1) ∧
  (pool.filter fun V => hit V (165,65,165,130)).card = 19 ∧
  (pool.filter fun V => hit V (11,57,4,34)).card = 31 ∧
  (pool.filter fun V => hit V (137,60,137,154)).card = 34 ∧
  (pool.filter fun V => hit V (114,9,114,10)).card = 34 ∧
  (pool.filter fun V => hit V (101,16,101,67)).card = 47 ∧
  (pool.filter fun V => hit V (26,112,5,121)).card = 143 ∧
  (pool.filter fun V => hit V (165,114,165,164)).card = 8191 ∧
  (pool.filter fun V => hit V (27,70,27,81)).card = 32767) := by
  intro d i t g l b lin0 laws0 ok0 risk0 pool0 sep0 hit0 zset
  classical
  have er : g = Orchard.r := by
    funext j
    ext x
    simp only [g, Orchard.r, mem_filter]
    rfl
  have eb : b = Repair.rows := by
    ext u
    simp only [b,Repair.rows,er,Repair.K,l,Repair.del,mem_image,mem_sdiff,mem_insert,mem_singleton]
    rfl
  have el : lin0 = Orchard.lin := by
    funext U w
    unfold lin0 Orchard.lin
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ U <;> simp only [hx,ite_true,ite_false]
  have ei (U V : Finset ℕ) :
      @Min.min _ (@Finset.instMin ℕ fun a b => Classical.propDecidable (a = b)) U V =
      @Min.min _ (@Finset.instMin ℕ instDecidableEqNat) U V := by
    ext x
    simp only [mem_inter]
  have ew : laws0 = Repair.laws := by
    ext W
    simp only [laws0,Repair.laws,mem_filter,eb,ei]
    rfl
  have eo : ok0 = Repair.ok := by
    funext U
    simp only [ok0,Repair.ok,ew,ei]
  have eq : risk0 = Repair.risk := by
    funext U
    simp only [risk0,Repair.risk,eb,el,mem_powersetCard,Finset.subset_iff]
    rfl
  have ep : pool0 = Repair.avail := by
    ext V
    simp only [pool0,Repair.avail,mem_filter,eb,eo,eq]
    rfl
  have eh : hit0 = Repair.hits := by
    funext V q
    obtain ⟨x,y,s,u⟩ := q
    by_cases h : x = s <;> simp only [hit0,Repair.hits,sep0,Repair.sep,h,ite_true,ite_false]
  have ez : zset = Repair.zs.toFinset := by
    ext z
    simp only [zset,Repair.zs,mem_insert,mem_singleton,List.mem_toFinset,List.mem_cons,
      List.not_mem_nil,or_false]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro q hq
    rw [ez,List.mem_toFinset] at hq
    obtain ⟨_,f⟩ := Repair.results _ hq
    apply Eq.trans _ f.1
    apply congrArg card
    ext V
    simp only [Repair.old,mem_filter,eb,eh]
  · intro V hV
    rw [ep] at hV
    apply le_trans _ (Repair.uniqueHit V hV)
    apply le_of_eq
    apply congrArg card
    ext a
    simp only [mem_filter,ez,eh]
  · apply Eq.trans _ Repair.result0.2.1
    apply congrArg card
    ext V
    have e : V ∈ Repair.fresh Repair.z0 ↔ V ∈ Repair.avail ∧ Repair.hits V Repair.z0 := Finset.mem_filter
    apply Iff.trans _ e.symm
    simp only [mem_filter,ep,eh,Repair.z0]
  · apply Eq.trans _ Repair.result1.2.1
    apply congrArg card
    ext V
    have e : V ∈ Repair.fresh Repair.z1 ↔ V ∈ Repair.avail ∧ Repair.hits V Repair.z1 := Finset.mem_filter
    apply Iff.trans _ e.symm
    simp only [mem_filter,ep,eh,Repair.z1]
  · apply Eq.trans _ Repair.result2.2.1
    apply congrArg card
    ext V
    have e : V ∈ Repair.fresh Repair.z2 ↔ V ∈ Repair.avail ∧ Repair.hits V Repair.z2 := Finset.mem_filter
    apply Iff.trans _ e.symm
    simp only [mem_filter,ep,eh,Repair.z2]
  · apply Eq.trans _ Repair.result3.2.1
    apply congrArg card
    ext V
    have e : V ∈ Repair.fresh Repair.z3 ↔ V ∈ Repair.avail ∧ Repair.hits V Repair.z3 := Finset.mem_filter
    apply Iff.trans _ e.symm
    simp only [mem_filter,ep,eh,Repair.z3]
  · apply Eq.trans _ Repair.result4.2.1
    apply congrArg card
    ext V
    have e : V ∈ Repair.fresh Repair.z4 ↔ V ∈ Repair.avail ∧ Repair.hits V Repair.z4 := Finset.mem_filter
    apply Iff.trans _ e.symm
    simp only [mem_filter,ep,eh,Repair.z4]
  · apply Eq.trans _ Repair.result5.2.1
    apply congrArg card
    ext V
    have e : V ∈ Repair.fresh Repair.z5 ↔ V ∈ Repair.avail ∧ Repair.hits V Repair.z5 := Finset.mem_filter
    apply Iff.trans _ e.symm
    simp only [mem_filter,ep,eh,Repair.z5]
  · apply Eq.trans _ Repair.result6.2.1
    apply congrArg card
    ext V
    have e : V ∈ Repair.fresh Repair.z6 ↔ V ∈ Repair.avail ∧ Repair.hits V Repair.z6 := Finset.mem_filter
    apply Iff.trans _ e.symm
    simp only [mem_filter,ep,eh,Repair.z6]
  · apply Eq.trans _ Repair.result7.2.1
    apply congrArg card
    ext V
    have e : V ∈ Repair.fresh Repair.z7 ↔ V ∈ Repair.avail ∧ Repair.hits V Repair.z7 := Finset.mem_filter
    apply Iff.trans _ e.symm
    simp only [mem_filter,ep,eh,Repair.z7]
