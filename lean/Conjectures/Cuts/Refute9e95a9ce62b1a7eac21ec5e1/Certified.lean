import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.CertifiedPart01
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.FourPlan

/- StripeSyndrome -/
section

/- Each lost row with a unique owner inherits exactly the binary color
   of that owner's gap. The six upper bits of the column calculation
   therefore impose six equations on the lost gap colors alone. -/
noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Stripe


open JG11
variable {f : ℕ → ℕ} {L : Block} {H : Family} {i : ℕ}

def ck2 (i : ℕ) : ℕ :=
  (0x17babcf029852b6f33093364923f3162ac917ae61fed624b940d2eb3db0b51af0e6eb6e2a8143335b850126f9e4018c77f7ae9d13352a28adeabea82adae4d6e9399ddad8b75d75d8a8b084f3f59e276d1516f6e5231b28f93c8b6322d4f9f0514fcab739275eef1d536af92984752f28c87e535508d5609a66aa43e7370908ef204081
    >>> (6*i)) % 64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma ck2_checked : ∀ i ∈ rows, ck2 i = code i >>> 171 := by decide +kernel

lemma binary_flip {a b : ℕ → K} (h : a + b = 0) : b = a := by
  funext k
  exact (by decide : ∀ u v : K, u+v=0 → v=u) (a k) (b k) (congrFun h k)

lemma row_charge (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ)) (hi : i ∈ L) :
    (∑ x ∈ row i, label f x) = label f (gap (owner i)) := by
  have old {j : ℕ} (hj : j ∈ rows) (e : owner j = owner i) (ne : j ≠ i) :
      (∑ x ∈ row j, label f x) = 0 :=
    g.laws _ (g.ret _ hj (fun h => ne (su h hi e)))
  rcases all_rows (g.lost hi) with hp|hk
  · rw [own_par hp,kids_total _ hp]
    have h : ∀ j ∈ below i, (∑ x ∈ row j, label f x) = 0 := by
      intro j hj
      obtain ⟨hj',e⟩ := unchild hj
      exact old (kids_rows hj') (e.trans (own_par hp).symm)
        (fun he => (mem_range.mp hp).not_ge (he ▸ (mem_Ico.mp hj').1))
    rw [sum_eq_zero h,add_zero]
  · have e : owner i ≠ i := fun he =>
      (mem_range.mp (own i)).not_ge (he.symm ▸ (mem_Ico.mp hk).1)
    have z := old (par_rows (own i)) (own_par (own i)) e
    rw [kids_total _ (own i),sum_eq_single_of_mem i (child hk)
      (fun j hj ne => old (kids_rows (unchild hj).1) (unchild hj).2 ne)] at z
    exact binary_flip z

lemma color_row (f : ℕ → ℕ) (k : ℕ) (hi : i ∈ rows) :
    ((colored f k ∩ row i).card : K) = (∑ x ∈ row i, label f x) k := by
  have hi' : colored f k ∩ row i = (row i).filter (fun x => f x ∈ RGTwo.stripe k) := by
    ext x
    simp only [colored,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨rowSub hi h.1,h.2⟩,h.1⟩⟩
  rw [hi',Finset.sum_apply]
  change _ = ∑ x ∈ row i, if f x ∈ RGTwo.stripe k then (1 : K) else 0
  rw [sum_boole]

lemma row_select (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (hi : i ∈ L) (j k : ℕ) :
    dig (takeRow (colored f k) i) j =
      (if (code i).testBit j then label f (gap (owner i)) else 0) k := by
  have e := (color_row f k (g.lost hi)).trans (congrFun (row_charge g su hi) k)
  simp only [takeRow,e]
  by_cases h : label f (gap (owner i)) k = 0
  · rw [ite_eq_left h,digit_zero]
    split <;> simp [h]
  rw [ite_eq_right h]
  have t := (by decide : ∀ a : K, a ≠ 0 → a = 1) _ h
  rw [dig]
  split <;> simp [t]

lemma reconstructed (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (j k : ℕ) :
    (∑ i ∈ L, if (code i).testBit j then label f (gap (owner i)) else 0) k =
      dig (pack (colored f k) ^^^ adjust (colored f k)) j := by
  rw [← rewrite_word (color_admissible g k),mix_digit _ _ List.nodup_range,
    List.toFinset_range,Finset.sum_apply]
  calc
    _ = ∑ i ∈ L, dig (takeRow (colored f k) i) j :=
        sum_congr rfl (fun i hi => (row_select g su hi j k).symm)
    _ = ∑ i ∈ rows, dig (takeRow (colored f k) i) j :=
      sum_subset g.lost (fun i hi hn => by
        rw [takeRow,ite_eq_left ((color_admissible g k).2.2 _ hi hn),digit_zero])

lemma syndrome (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ)) (j : ℕ) (_hj : j < 6) :
    (∑ i ∈ L, if (ck2 i).testBit j then label f (gap (owner i)) else 0) = 0 := by
  have h : (∑ i ∈ L, if (ck2 i).testBit j then label f (gap (owner i)) else 0) =
      ∑ i ∈ L, if (code i).testBit (171+j) then label f (gap (owner i)) else 0 := by
    apply sum_congr rfl
    intro i hi
    rw [ck2_checked i (g.lost hi),Nat.testBit_shiftRight]
  rw [h]
  funext k
  rw [reconstructed g su,dig,adjusted_lt (color_admissible g k) (by omega)]
  rfl

def spare (j : ℕ) := ([159,160,161,163,166,167,169] : List ℕ).getD j 0

set_option maxRecDepth 8192 in
lemma spare_checked : ∀ j ∈ range 7, spare j ∈ pts ∧ rootWord.testBit (spare j) = false ∧
    spare j ∉ par.image gap ∧ spare j ∉ pairs.image tip := by decide +kernel

lemma spare_reconstruct (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (j : ℕ) (hj : j < 7) :
    (∑ i ∈ L, if (code i).testBit (spare j) then label f (gap (owner i)) else 0) =
      label f (spare j) := by
  obtain ⟨pt,z,_⟩ := spare_checked j (mem_range.mpr hj)
  funext k
  have dz : dig (adjust (colored f k)) (spare j) = 0 := by
    rw [adjust]
    split <;> simp [dig,z]
  rw [reconstructed g su,digit_xor,dz,add_zero,dig]
  simp only [pack_spec,colored,mem_filter,pt,true_and]
  rfl

lemma spare_lit (c : FourPlan.Core f L) (j : ℕ) (hj : j < 7) :
    label f (spare j) ≠ 0 := by
  classical
  obtain ⟨pt,_,np,nt⟩ := spare_checked j (mem_range.mpr hj)
  intro z
  have e : spare j ∈ fixed L := c.fixedEq ▸
    (mem_filter.mpr ⟨pt,z⟩ : spare j ∈ blank (label f))
  rcases mem_union.mp e with u | u
  · exact np (image_mono gap (show clean L ⊆ par from fun _ h => clean_sub h) u)
  · exact nt (image_mono tip (show links L \ L ⊆ pairs from
      fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).1) u)

def tag14 (i : ℕ) := (0x21798b82ab3acd830f62be18e653dab226f033b830489de33336d049f12243f1332614322d0ace8968154babee76a1fafe4ad2a60e2488ba914480c01254ea833a2d88b09ab7891daaf93022e432ee6b4daebe2be28c816883c0314b5bcbae050200212b26e83968e5a00a81ac0c5c74ebf5a7842e089f21154323b50a2bfa2768afad7cebeab9ae9e28102842d34ac42442d442ea290a39d09de1d32ae418f6b78350ad6835c8d948aee89430e88498fc23c335689f6a2f074c2da0168919a6dd3652e5012283001bca2be8f489343ce68b23618338a222d7c0fe69c330da5259428ff10a16b52b3a891c27ca5dc2e34f229d82500b618ac3b96c29e18e2472b59d2f8f2a38dc48d17fae57f359d55308bcd7f55960c59a2e6796beeae342efeff71c77cb08050018f2ef01200440108041 >>> (14*i)) % 16384

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma tag14_checked : ∀ i ∈ rows,
    (∀ j ∈ range 6, (tag14 i).testBit j = (ck2 i).testBit j) ∧
    ((tag14 i).testBit 6 = true ↔ i ∈ par) ∧
    ∀ j ∈ range 7, (tag14 i).testBit (7+j) = (code i).testBit (spare j) := by
  decide +kernel

def charge (f : ℕ → ℕ) (i : ℕ) := label f (gap (owner i))

def reading (f : ℕ → ℕ) (L : Block) (j : ℕ) :=
  ∑ i ∈ L, if (tag14 i).testBit j then charge f i else 0

lemma zero_reading (g : State f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    {j : ℕ} (h : j < 7) : reading f L j = 0 := by
  rcases lt_or_eq_of_le (show j ≤ 6 by omega) with hj | rfl
  · refine Eq.trans ?_ (syndrome g su j hj)
    apply sum_congr rfl
    intro i hi
    rw [(tag14_checked i (g.lost hi)).1 _ (mem_range.mpr hj)]
    rfl
  have e : L.filter (· ∈ par) = par ∩ L := by ext; simp [and_comm]
  have eq : reading f L 6 = ∑ i ∈ L, if i ∈ par then label f (gap i) else 0 := by
    apply sum_congr rfl
    intro i hi
    have ex := (tag14_checked i (g.lost hi)).2.1
    by_cases pi : i ∈ par
    · rw [ite_eq_left (ex.mpr pi),ite_eq_left pi,charge,own_par pi]
    rw [ite_eq_right (mt ex.mp pi),ite_eq_right pi]
  rw [eq,← sum_filter,e,label_gap_total g su]

lemma lit_reading (g : State f L H) (c : FourPlan.Core f L)
    {j : ℕ} (h : j < 7) : reading f L (7+j) ≠ 0 := by
  have e : reading f L (7+j) = label f (spare j) := by
    refine Eq.trans ?_ (spare_reconstruct g c.su j h)
    apply sum_congr rfl
    intro i hi
    rw [(tag14_checked i (g.lost hi)).2.2 _ (mem_range.mpr h)]
    rfl
  rw [e]
  exact spare_lit c j h

end TapeRigidity.JD04.Stripe
end

end

/- StripeMask -/
section

/- Every position of a 1024-bit lane represents one binary coloring
   of the ten lost rows. A lane records the color sum on a selected
   subset of losses, for all colorings simultaneously. -/
noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Stripe


open JG11

def assignment (f : ℕ → ℕ) (l : List ℕ) (k : ℕ) :=
  l.foldr (fun i a => 2*a + if charge f i k ≠ 0 then 1 else 0) 0

lemma assignment_lt (f : ℕ → ℕ) (l : List ℕ) (k : ℕ) :
    assignment f l k < 2^l.length := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons i l ih =>
    change 2 * assignment f l k + (if charge f i k ≠ 0 then 1 else 0) < _
    rw [List.length_cons,pow_succ]
    split <;> omega

lemma assignment_spec (f : ℕ → ℕ) (l : List ℕ) (k i : ℕ) (hi : i < l.length) :
    (assignment f l k).testBit i = true ↔ charge f l[i] k ≠ 0 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    have lo : (if charge f a k ≠ 0 then 1 else 0) < 2^1 := by split <;> decide
    change (2^1 * assignment f l k + (if charge f a k ≠ 0 then 1 else 0)).testBit i = true ↔ _
    rw [Nat.testBit_two_pow_mul_add _ lo]
    cases i with
    | zero => by_cases h : charge f a k ≠ 0 <;> simp [h]
    | succ i =>
      rw [ite_eq_right (by omega),Nat.add_sub_cancel,List.getElem_cons_succ]
      exact ih i (by simpa using hi)

lemma assignment_bit (f : ℕ → ℕ) (l : List ℕ) (k i : ℕ) (hi : i < l.length) :
    (assignment f l k).testBit i = true ↔ label f (gap (owner l[i]!)) k ≠ 0 := by
  rw [getElem!_pos l i hi]
  exact assignment_spec f l k i hi

def one (n : ℕ) : ℕ := 2^n - 1
def tiles (w n : ℕ) : ℕ := one (w*n) / one w
def perm (j : ℕ) := ([
  0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
  0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
  0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
  0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
  0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
  0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
  0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
  0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  ] : List ℕ).getD j 0

def scatter (i : ℕ) := tag14 i * tiles 1023 14 &&& tiles 1024 14

def fields (j : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: l => scatter i * perm j ^^^ fields (j+1) l


set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
lemma selector_checked : ∀ j ∈ range 10, perm j < 2^1024 ∧
    scan (fun a => (perm j).testBit a == a.testBit j) 1024 = true := by
  decide +kernel

lemma perm_spec {a j : ℕ} (ha : a < 1024) (hj : j < 10) :
    (perm j).testBit a = a.testBit j :=
  beq_iff_eq.mp (scan_all (selector_checked j (mem_range.mpr hj)).2 ha)

def paint (u m : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => 2^1024 * paint (u >>> 1) m d + (if u.testBit 0 then m else 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma spread_checked : ∀ i ∈ rows, scatter i = paint (tag14 i) 1 14 := by
  decide +kernel

lemma paint_scale (u m d : ℕ) : paint u 1 d * m = paint u m d := by
  induction d generalizing u with
  | zero => simp [paint]
  | succ d ih =>
    rw [paint,paint,Nat.add_mul,Nat.mul_assoc,ih]
    split <;> simp only [one_mul,zero_mul]

lemma paint_bit {a m d j : ℕ} (ha : a < 1024) (hm : m < 2^1024) (hj : j < d)
    (u : ℕ) :
    (paint u m d).testBit (1024*j+a) = (u.testBit j && m.testBit a) := by
  induction d generalizing u j with
  | zero => omega
  | succ d ih =>
    have h : (if u.testBit 0 then m else 0) < 2^1024 := by split <;> omega
    rw [paint,Nat.testBit_two_pow_mul_add _ h]
    cases j with
    | zero =>
      rw [ite_eq_left (by omega)]
      cases e : u.testBit 0 <;> simp
    | succ j =>
      rw [ite_eq_right (by omega),show 1024 * (j+1)+a-1024 = 1024*j+a by omega,
        ih (show j < d by omega),Nat.testBit_shiftRight,add_comm 1]

lemma scatter_bit {i s j a : ℕ} (hi : i ∈ rows) (hs : s < 10)
    (hj : j < 14) (ha : a < 1024) :
    (scatter i * perm s).testBit (1024*j+a) = ((tag14 i).testBit j && a.testBit s) := by
  rw [spread_checked _ hi,paint_scale,paint_bit ha (selector_checked s (mem_range.mpr hs)).1 hj,
    perm_spec ha hs]

end TapeRigidity.JD04.Stripe
end

end

/- Charges -/
section

/- Mark, in parallel, the assignments that violate at least one
   equality forced by a split. Only four parent offsets are searched. -/
noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.Scan
open FourPlan Stripe Matching

def mismatch (P : List ℕ) (s i : ℕ) :=
  perm s ^^^ perm (P.idxOf (near i))

def mixedBase (P : List ℕ) (i : ℕ) :=
  perm (P.idxOf (base (base i + 28))) ^^^ perm (P.idxOf (base (base i + 56)))

def badBits (P : List ℕ) (s n : ℕ) :=
  let i := n % 56 + 28
  match n / 56 with
  | 1 | 3 => mismatch P s i
  | 2 => mismatch P (s+1) (mate i)
  | 4 => mixedBase P i
  | 5 => mismatch P s i ||| mismatch P (s+1) (mate i)
  | _ => 0

def errors (P : List ℕ) (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | n :: A => badBits P s n ||| errors P (s + (atoms n).length) A

def charges (P A : List ℕ) : ℕ := one 1024 ^^^ errors P 4 A

variable {f : ℕ → ℕ} {L : Block} {H : Family} {P A B : List ℕ}
  {w k i j n p s : ℕ} {a : Alt}

def Reads (f : ℕ → ℕ) (k w s : ℕ) (P : List ℕ) :=
  ∀ j, ∀ h : j < P.length,
    (perm (s+j)).testBit w = true ↔ label f (gap (owner P[j])) k ≠ 0

lemma Reads.append (r : Reads f k w s (A ++ B)) :
    Reads f k w s A ∧ Reads f k w (s+A.length) B := by
  constructor
  · intro j h
    have a := r j (by simp only [List.length_append];omega)
    rw [List.getElem_append_left h] at a
    exact a
  · intro j h
    have a := r (A.length+j) (by simp only [List.length_append];omega)
    simp only [List.getElem_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
      ← Nat.add_assoc] at a
    exact a

lemma Reads.find (r : Reads f k w 0 P) (ep : P.toFinset = par ∩ L)
    (h : p ∈ par ∩ L) :
    (perm (P.idxOf p)).testBit w = true ↔ label f (gap p) k ≠ 0 := by
  have m : p ∈ P := List.mem_toFinset.mp (ep.symm ▸ h)
  have a := r _ (List.idxOf_lt_length_of_mem m)
  rw [zero_add,List.getElem_idxOf,own_par (mem_inter.mp h).1] at a
  exact a

lemma Reads.first {R : List ℕ} (r : Reads f k w s (i :: R)) :
    (perm s).testBit w = true ↔ label f (gap (owner i)) k ≠ 0 :=
  r 0 (by simp)

lemma Reads.second (r : Reads f k w s [i,j]) :
    (perm (s+1)).testBit w = true ↔ label f (gap (owner j)) k ≠ 0 :=
  r 1 (by simp)

lemma distinct : ∀ i ∈ pairs, near i ≠ near (mate i) ∧
    base (base i + 28) ≠ base (base i + 56) := by decide +kernel

lemma arms_inj (v : Valid L H a) (hi : i ∈ a.arms) (hj : j ∈ a.arms)
    (e : near i = near j) : i = j := by
  unfold Alt.arms at hi hj
  split at hi
  · rename_i t
    rw [ite_eq_left t,mem_insert,mem_singleton] at hj
    rw [mem_insert,mem_singleton] at hi
    have d := (distinct _ v.shape.1).1
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · rfl
    · exact (d e).elim
    · exact (d e.symm).elim
    · rfl
  · rename_i t
    rw [ite_eq_right t] at hj
    exact (mem_singleton.mp hi).trans (mem_singleton.mp hj).symm

lemma mismatch_off (g : State f L H) (c : Core f L) (r : Reads f k w 0 P)
    (ep : P.toFinset = par ∩ L) (v : Valid L H a)
    (h : ¬ (a.two = false ∧ a.weak.card = 2))
    (hi : i ∈ a.arms) (hm : near i ∈ a.weak)
    (b : (perm s).testBit w = true ↔ label f (gap (owner i)) k ≠ 0) :
    (mismatch P s i).testBit w = false := by
  obtain ⟨j,hj,e,U,t⟩ := v.active h hm
  have ij := arms_inj v hj hi e
  subst j
  have eq := t.labels g c (v.sub hi)
  have m := r.find ep (v.shape.2.2.2.1 hm)
  have u := Bool.eq_iff_iff.mpr (b.trans (by rw [eq];exact m.symm))
  rw [mismatch,Nat.testBit_xor,u]
  simp

lemma base_off (g : State f L H) (c : Core f L) (r : Reads f k w 0 P)
    (ep : P.toFinset = par ∩ L) (v : Valid L H (cleanWeak (par ∩ L) i)) :
    (mixedBase P i).testBit w = false := by
  have d := (distinct _ v.shape.1).2
  change base (base i + 28) ≠ base (base i + 56) at d
  obtain ⟨_,U,t⟩ := v.baseSplit rfl (by simp [cleanWeak,baseWeak,d])
  have eq := t.labels g c (mem_filter.mp v.root).1
  change label f (gap (base (base i + 28))) = label f (gap (base (base i + 56))) at eq
  have sub : baseWeak i ⊆ par ∩ L := v.shape.2.2.2.1
  have a := r.find ep (sub (mem_insert_self _ _))
  have b := r.find ep (sub (mem_insert_of_mem (mem_singleton_self _)))
  have e := Bool.eq_iff_iff.mpr (a.trans (by rw [eq];exact b.symm))
  rw [mixedBase,Nat.testBit_xor,e]
  simp

lemma badBits_off (g : State f L H) (c : Core f L) (r : Reads f k w 0 P)
    (ep : P.toFinset = par ∩ L) (v : Valid L H (choice (par ∩ L) n))
    (b : Reads f k w s (atoms n)) : (badBits P s n).testBit w = false := by
  unfold choice at v
  unfold atoms at b
  unfold badBits
  dsimp only at v b ⊢
  generalize n / 56 = t at v b ⊢
  generalize n % 56 + 28 = i at v b ⊢
  rcases t with _|(_|(_|(_|(_|(_|t)))))
  · exact Nat.zero_testBit w
  · exact mismatch_off g c r ep v (by simp [twinFree]) (i := i) (Alt.first _)
      (mem_singleton_self _) b.first
  · exact mismatch_off g c r ep v (by simp [twinFree]) (i := mate i)
      (mem_insert_of_mem (mem_singleton_self _)) (mem_singleton_self _) b.second
  · exact mismatch_off g c r ep v (by simp [singleWeak]) (i := i) (Alt.first _)
      (mem_singleton_self _) b.first
  · exact base_off g c r ep v
  · have x := mismatch_off g c r ep v (by simp [twinWeak]) (i := i) (Alt.first _)
      (mem_insert_self _ _) b.first
    have y := mismatch_off g c r ep v (by simp [twinWeak]) (i := mate i)
      (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _)) b.second
    change (mismatch P s i ||| mismatch P (s+1) (mate i)).testBit w = false
    rw [Nat.testBit_or,x,y]
    rfl
  · exact Nat.zero_testBit w

lemma errors_off (g : State f L H) (c : Core f L) (r : Reads f k w 0 P)
    (ep : P.toFinset = par ∩ L) (v : ∀ n ∈ A, n < 392 ∧ Valid L H (choice (par ∩ L) n))
    (b : Reads f k w s (A.flatMap atoms)) : (errors P s A).testBit w = false := by
  induction A generalizing s with
  | nil => exact Nat.zero_testBit w
  | cons n A ih =>
    rw [List.flatMap_cons] at b
    rw [errors,Nat.testBit_or,badBits_off g c r ep (v n (by simp)).2 b.append.1,
      ih (fun i h => v i (List.mem_cons_of_mem _ h)) b.append.2]
    rfl

theorem charges_valid (g : State f L H) (c : Core f L) (ep : P.toFinset = par ∩ L)
    (np : P.length = 4) (v : ∀ n ∈ A, n < 392 ∧ Valid L H (choice (par ∩ L) n))
    (len : (P ++ A.flatMap atoms).length = 10) (k : ℕ) :
    (charges P A).testBit (assignment f (P ++ A.flatMap atoms) k) = true := by
  let R := P ++ A.flatMap atoms
  let x := assignment f R k
  have hx : x < 1024 := by
    have h := assignment_lt f R k
    change R.length = 10 at len
    rw [len] at h
    exact h
  have r : Reads f k x 0 (P ++ A.flatMap atoms) := by
    intro j hj
    rw [zero_add,perm_spec hx (by omega)]
    exact assignment_spec f R k j hj
  have t := r.append.2
  rw [zero_add,np] at t
  rw [charges,Nat.testBit_xor,errors_off g c r.append.1 ep v t,one,
    Nat.testBit_two_pow_sub_one,decide_eq_true hx]
  rfl

end TapeRigidity.JD04.Scan
end

end

/- Limits -/
section

/- One lane test for each arm marks all choice numbers using it
   as an active local representative. The five offsets cover the
   three direct uses and the two uses as second arm. -/
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04.Scan
open FourPlan Wide Matching

def activeCodes (j : ℕ) :=
  2^(j+28) ||| 2^(j+140) ||| 2^(j+252) |||
    2^(mate j+84) ||| 2^(mate j+252)

def limits (k i : ℕ) : ℕ :=
  join (fun d => if (block i (d+28)).testBit k then activeCodes (d+28) else 0)
    (List.range 56)

variable {f : ℕ → ℕ} {L K : Block} {H : Family} {i j k n : ℕ}

lemma activeCodes_at (h : j ∈ pairs) (t : (activeCodes j).testBit n = true) :
    j ∈ (choice K n).arms ∧ near j ∈ (choice K n).weak ∧
      ¬ ((choice K n).two = false ∧ (choice K n).weak.card = 2) := by
  obtain ⟨a,b⟩ := mem_Ico.mp h
  obtain ⟨x,y⟩ := mem_Ico.mp (mateP h)
  simp only [activeCodes,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
    decide_eq_true_eq] at t
  unfold choice
  rcases t with (((e|e)|e)|e)|e
  · rw [show n / 56 = 1 by omega,show n % 56 + 28 = j by omega]
    simp [twinFree,Alt.arms]
  · rw [show n / 56 = 3 by omega,show n % 56 + 28 = j by omega]
    simp [singleWeak,Alt.arms]
  · rw [show n / 56 = 5 by omega,show n % 56 + 28 = j by omega]
    simp [twinWeak,Alt.arms]
  · rw [show n / 56 = 2 by omega,show n % 56 + 28 = mate j by omega]
    simp [twinFree,Alt.arms,mate2 h]
  · rw [show n / 56 = 5 by omega,show n % 56 + 28 = mate j by omega]
    simp [twinWeak,Alt.arms,mate2 h]

lemma code_active (v : Valid L H (choice (par ∩ L) n))
    (h : j ∈ pairs) (t : (activeCodes j).testBit n = true) :
    j ∈ broken L ∧ ∃ U, Active L H j U := by
  obtain ⟨a,w,c⟩ := activeCodes_at (K := par ∩ L) h t
  obtain ⟨r,m,e,U,u⟩ := v.active c w
  have eq := arms_inj v m a e
  exact ⟨v.sub a,U,eq ▸ u⟩

theorem limits_exclude (g : State f L H) (c : Core f L) (l : Lane L k)
    (m : Miss L H i) (_a : n < 392) (v : Valid L H (choice (par ∩ L) n))
    (t : LocalCost L H) : ¬ (limits k i).testBit n = true := by
  rw [limits,joinAt]
  rintro ⟨d,hd,w⟩
  have h := List.mem_range.mp hd
  have pj : d+28 ∈ pairs := mem_Ico.mpr (by omega)
  split at w
  next e =>
    obtain ⟨b,U,x⟩ := code_active v pj w
    exact block_impossible g c l m b x t e
  · simp at w

end TapeRigidity.JD04.Scan
end

end

/- Numbering -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


namespace Scan
open FourPlan Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}
variable {n m a b : ℕ} {P : List ℕ} {S : Finset Alt}


def first (n : ℕ) := n % 56 + 28

lemma first_eq (K : Block) (n : ℕ) : (choice K n).i = first n := by
  unfold choice first
  dsimp only
  generalize n / 56 = y
  rcases y with _|(_|(_|(_|(_|(_|y))))) <;> rfl

lemma encode {u : Alt} (v : Shape K u) :
    ∃ n < 392, choice K n = u := by
  have p := mem_Ico.mp v.1
  have e : ∀ c : ℕ, c < 7 → ∃ n < 392, n % 56 + 28 = u.i ∧ n / 56 = c := by
    intro c hc
    exact ⟨u.i - 28 + c*56,by omega,by omega,by omega⟩
  have a := v.2.2.2.2
  rcases a with h|h|h|h|h|h|h
  · obtain ⟨n,bn,s,t⟩ := e 3 (by decide)
    exact ⟨n,bn,by simp only [choice,s,t];exact h.symm⟩
  · obtain ⟨n,bn,s,t⟩ := e 4 (by decide)
    exact ⟨n,bn,by simp only [choice,s,t];exact h.symm⟩
  · obtain ⟨n,bn,s,t⟩ := e 6 (by decide)
    exact ⟨n,bn,by simp only [choice,s,t];exact h.symm⟩
  · obtain ⟨n,bn,s,t⟩ := e 5 (by decide)
    exact ⟨n,bn,by simp only [choice,s,t];exact h.symm⟩
  · obtain ⟨n,bn,s,t⟩ := e 0 (by decide)
    exact ⟨n,bn,by simp only [choice,s,t];exact h.symm⟩
  · obtain ⟨n,bn,s,t⟩ := e 1 (by decide)
    exact ⟨n,bn,by simp only [choice,s,t];exact h.symm⟩
  · obtain ⟨n,bn,s,t⟩ := e 2 (by decide)
    exact ⟨n,bn,by simp only [choice,s,t];exact h.symm⟩

def places (n : ℕ) := base (first n) :: (atoms n).map owner

def fees (n : ℕ) : List ℕ :=
  let i := first n
  match n / 56 with
  | 1 | 3 => [Matching.near i]
  | 2 => [Matching.near (mate i)]
  | 4 => [base (base i + 28),base (base i + 56)]
  | 5 => [Matching.near i,Matching.near (mate i)]
  | _ => []

lemma fees_eq (K : Block) (n : ℕ) : (fees n).toFinset = (choice K n).weak := by
  unfold fees first choice
  dsimp only
  generalize n / 56 = y
  rcases y with _|(_|(_|(_|(_|(_|y))))) <;>
    simp [singleFree,twinFree,singleWeak,cleanWeak,carried,twinWeak,baseWeak]

lemma places_eq (K : Block) (n : ℕ) : (places n).toFinset = (choice K n).occ := by
  rw [places,Alt.occ,first_eq,← atoms_eq K]
  ext r
  simp

lemma shape_eq (K : Block) (n : ℕ) :
    (choice K n).two = (choice ∅ n).two ∧
    (choice K n).free = (choice ∅ n).free ∧
    (choice K n).carrier = (choice ∅ n).carrier ∧
    ((choice K n).free = true ↔ n < 168) ∧
    ((choice K n).carrier = true ↔ 336 ≤ n) := by
  unfold choice
  dsimp only
  generalize e : n / 56 = y
  rcases y with _|(_|(_|(_|(_|(_|y))))) <;>
    simp [singleFree,twinFree,singleWeak,cleanWeak,carried,twinWeak] <;> omega

def qIndex (n : ℕ) := owner (mate (first n))

lemma host_rule (K : Block) (n : ℕ) :
    (choice K n).hosts = (choice ∅ n).hosts ∨
      ((choice ∅ n).hosts = {qIndex n} ∧ (choice K n).hosts = par ∧ qIndex n ∈ K) := by
  unfold choice qIndex first
  dsimp only
  generalize n / 56 = y
  rcases y with _|(_|(_|(_|(_|(_|y))))) <;>
    simp [singleFree,twinFree,singleWeak,cleanWeak,carried,twinWeak,mateHosts] <;>
    tauto

lemma unrestricted (K : Block) (n : ℕ) (nf : (choice K n).free = false)
    (h : (choice K n).hosts ≠ par) :
    (choice ∅ n).hosts = {qIndex n} ∧ (choice K n).hosts = {qIndex n} := by
  unfold choice qIndex first at *
  dsimp only at *
  generalize n / 56 = y at *
  rcases y with _|(_|(_|(_|(_|(_|y))))) <;>
    simp [singleFree,twinFree,singleWeak,cleanWeak,carried,twinWeak,mateHosts] at * <;>
    tauto

lemma fees_par (n : ℕ) : ∀ r ∈ fees n, r ∈ par := by
  have a : first n ∈ pairs := by simp [first,pairs];omega
  have b := mateP a
  have c := baseP a
  have d := baseP b
  have z : ∀ i ∈ pairs, Matching.near i ∈ par := by
    intro i h
    exact baseP (Matching.otherData h).1
  have y := mem_range.mp c
  have e := baseP (show base (first n)+28 ∈ pairs from mem_Ico.mpr (by omega))
  have f := baseP (show base (first n)+56 ∈ pairs from mem_Ico.mpr (by omega))
  unfold fees
  dsimp only
  generalize n / 56 = v
  rcases v with _|(_|(_|(_|(_|(_|v))))) <;> simp [z _ a,z _ b,e,f]

lemma places_par (n : ℕ) : ∀ r ∈ places n, r ∈ par := by
  intro r h
  have a : first n ∈ pairs := by simp [first,pairs];omega
  rcases List.mem_cons.mp h with h|h
  · exact h.symm ▸ baseP a
  · obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
    exact own y

end Scan

end TapeRigidity.JD04
end

end

/- Palette -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


namespace Scan
open FourPlan Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}
variable {n m a b : ℕ} {P : List ℕ} {S : Finset Alt}


/- Static data for the seven choices per arm. The first four masks
   test orientation, zero or at most one paid gap, and two-arm choices.
   Each of the remaining three groups tests one parent index. -/
def ink (z : ℕ) : ℕ :=
  ([
    0xffffffffffffff0000000fffffffffffffffffffffffffffffffffff0000000fffffff0000000fffffffffffffffffffff,
    0xffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff,
    0xffffffffffffff0000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0xffffffffffffff0000000000000000000000000000ffffffffffffffffffffffffffff00000000000000,
    0x50000101000800500021010000005000010100000050000101000800500021010008005000210100000050000101,
    0xa0000202001000a0000282000000a0000202000000a0000202001000a0000282001000a0000282000000a0000202,
    0x140000404002001400005040000014000040400000140000404002001400005040020014000050400000140000404,
    0x28000080800400280000a08000002800008080000028000080800400280000a0800400280000a0800000280000808,
    0x500001010008005000014100000050000101000000500001010008005000014100080050000141000000500001010,
    0x210002020010002100028200000021000202000000210002020010002100028200100021000282000000210002020,
    0x4200000c0000404200010c0000004200000c0000004200000c0000404200010c0000404200010c0000004200000c0,
    0x8000800008080080008280080800800080000808008000800008080080008280080800800082800808008000800008080,
    0x10001000010100100010402101001000100001010010001000010100100010402101001000104021010010001000010100,
    0x20002000020200200020804202002000200002020020002000020200200020804202002000208042020020002000020200,
    0x40004000040400400041008404004000400004040040004000040400400041008404004000410084040040004000040400,
    0x80008000080800800082010808008000800008080080008000080800800082010808008000820108080080008000080800,
    0x2010000101000020104021010000201000010100002010000101000020104021010000201040210100002010000101000,
    0x4020000006000040200140060000402000000600004020000006000040200140060000402001400600004020000006000,
    0x140000004002041400000040420014000000400200140000004002041400000040420414000000404200140000004002,
    0x280000008004082800000080050028000000800400280000008004082800000080050828000000800500280000008004,
    0x5000000100081050000001000a00500000010008005000000100081050000001000a1050000001000a00500000010008,
    0xa0000002001020a0000002001400a0000002001000a0000002001020a0000002001420a0000002001400a00000020010,
    0x1400000040020414000000400280140000004002001400000040020414000000400284140000004002801400000040020,
    0x840000080040808400000800500084000008004000840000080040808400000800508084000008005000840000080040,
    0x1080000100001030800001000210108000010000101080000100001030800001000210308000010002101080000100001,
    0x2002000600000020030007000000200200060000002002000600000020030007000000200300070000002002000600000,
    0x4004000c0000004006000c0400004004000c0000004004000c0000004006000c0400004006000c0400004004000c00000,
    0x80080018000000800c00180800008008001800000080080018000000800c0018080000800c00180800008008001800000,
    0x10010003000000100180030100001001000300000010010003000000100180030100001001800301000010010003000000,
    0x20020006000000200300060200002002000600000020020006000000200300060200002003000602000020020006000000,
    0x4000080c0000004002080c0400004000080c0000004000080c0000004002080c0400004002080c0400004000080c000000,
    0x80001008200000800018082800008000100820000080001008200000800018082800008000180828000080001008200000,
    0x2010002000041000010001040000001000000004002000002000000000100000000400000000000000,
    0x4020004000082000020002080000002000000008004000004000000000200000000800000000000000,
    0x8040008000104000040004100000004000000010008000008000000000400000001000000000000000,
    0x10080010000208000001008200000008000000020010000010000000000800000002000000000000000,
    0x500020000400200002010008000010000000040000400020000000001000000004000000000000000,
    0xa00040000010400004000410000020000000001000800040000000002000000000100000000000000,
    0x1008080000020800008000820000000800000002001000080000000000080000000200000000000000,
    0x840008000010020800100000400080000800000000040000000010008000080000000000000000000,
    0x1080010000020041000200000800100001000000000080000000020010000100000000000000000000,
    0x2100020000040082000400001000200002000000000100000000040020000200000000000000000000,
    0x4200040000080100080800002000400004000000000200000000080040000400000000000000000000,
    0x8008080000100004100020004000800008000000000008000000100080000800000000000000000000,
    0x10010002000200008200040000101000000200000000010000000200100000020000000000000000000,
    0x420004000400010400080000200040000400000000020000000400004000040000000000000000000,
    0x100000200100800040008000020800000020010000100000000000800000002001000000000000000000,
    0x200000400201000080010000041000000040020000200000000001000000004002000000000000000000,
    0x400000800402000100020000082000000080040000400000000002000000008004000000000000000000,
    0x800001000804000004040000104000000100080000800000000004000000010008000000000000000000,
    0x20002001008000008001000200100000200100000020000000008000000020010000000000000000000,
    0x40004000050000010002000008200000400004000040000000010000000040000400000000000000000,
    0x800001000a0000020004000010400000010008000080000000020000000001000800000000000000000,
    0x40000800042002000400082000004000000000200000000800040000400000000020000000000000000,
    0x80001000084004000800104000008000000000400000001000080000800000000040000000000000000,
    0x100002000108008001000208000010000000000800000002000100001000000000080000000000000000,
    0x200004000210000202000410000020000000001000000004000200002000000000100000000000000000,
    0x400000100420000400080800400040000000002000000000100400004000000000200000000000000000,
    0x800000200800800800100020800080000000000080000000200800008000000000008000000000000000,
    0x20000401001001000200041000002000000000100000000401000000200000000010000000000000000,
    0x80000002000ffffffffffffff00080000002000ffffffffffffff000800500021010008005000210100000050000101,
    0x100000000080ffffffffffffff00100000000080ffffffffffffff001000a0000282001000a0000282000000a0000202,
    0x200000000100ffffffffffffff00200000000100ffffffffffffff002001400005040020014000050400000140000404,
    0x400000000200ffffffffffffff00400000000200ffffffffffffff00400280000a0800400280000a0800000280000808,
    0x800000000400ffffffffffffff00800000000400ffffffffffffff008005000014100080050000141000000500001010,
    0x1000000000800ffffffffffffff01000000000800ffffffffffffff010002100028200100021000282000000210002020,
    0x40000001000ffffffffffffff00040000001000ffffffffffffff000404200010c0000404200010c0000004200000c0,
    0x28000000ffffffffffffff00000028000000ffffffffffffff080008280080800800082800808008000800008080,
    0x40200000ffffffffffffff00000040200000ffffffffffffff100010402101001000104021010010001000010100,
    0x80400000ffffffffffffff00000080400000ffffffffffffff200020804202002000208042020020002000020200,
    0x100800000ffffffffffffff00000100800000ffffffffffffff400041008404004000410084040040004000040400,
    0x201000000ffffffffffffff00000201000000ffffffffffffff800082010808008000820108080080008000080800,
    0x402000000ffffffffffffff00000402000000ffffffffffffff020104021010000201040210100002010000101000,
    0x14000000ffffffffffffff00000014000000ffffffffffffff040200140060000402001400600004020000006000,
    0x4000000000040ffffffffffffff04000000000040ffffffffffffff041400000040420414000000404200140000004002,
    0x8000000000001ffffffffffffff08000000000001ffffffffffffff082800000080050828000000800500280000008004,
    0x10000000000002ffffffffffffff10000000000002ffffffffffffff1050000001000a1050000001000a00500000010008,
    0x20000000000004ffffffffffffff20000000000004ffffffffffffff20a0000002001420a0000002001400a00000020010,
    0x40000000000008ffffffffffffff40000000000008ffffffffffffff414000000400284140000004002801400000040020,
    0x80000000000010ffffffffffffff80000000000010ffffffffffffff808400000800508084000008005000840000080040,
    0x2000000000020ffffffffffffff02000000000020ffffffffffffff030800001000210308000010002101080000100001,
    0x1000100000ffffffffffffff00001000100000ffffffffffffff020030007000000200300070000002002000600000,
    0x2000004000ffffffffffffff00002000004000ffffffffffffff04006000c0400004006000c0400004004000c00000,
    0x4000008000ffffffffffffff00004000008000ffffffffffffff0800c0018080000800c00180800008008001800000,
    0x8000010000ffffffffffffff00008000010000ffffffffffffff100180030100001001800301000010010003000000,
    0x10000020000ffffffffffffff00010000020000ffffffffffffff200300060200002003000602000020020006000000,
    0x20000040000ffffffffffffff00020000040000ffffffffffffff4002080c0400004002080c0400004000080c000000,
    0x800080000ffffffffffffff00000800080000ffffffffffffff800018082800008000180828000080001008200000
  ] : List ℕ)[z]?.getD 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem ink_valid : ∀ n ∈ range 392,
    ((ink 0).testBit n = true ↔ ((choice ∅ n).two = true → first n < mate (first n))) ∧
    ((ink 1).testBit n = true ↔ (choice ∅ n).weak = ∅) ∧
    ((ink 2).testBit n = true ↔ (choice ∅ n).weak.card ≤ 1) ∧
    ((ink 3).testBit n = true ↔ (atoms n).length = 2) ∧
    ∀ p ∈ par, ((ink (4+p)).testBit n = true ↔ p ∈ (choice ∅ n).occ) ∧
      ((ink (32+p)).testBit n = true ↔ p ∈ (choice ∅ n).weak) ∧
      ((ink (60+p)).testBit n = true ↔ p ∈ (choice ∅ n).hosts) := by
  decide +kernel

def occupied (p : ℕ) := ink (4+p)
def paid (p : ℕ) := ink (32+p)
def accepts (p : ℕ) := ink (60+p)

def budget (P : List ℕ) :=
  ink 1 ||| (ink 2 &&& join paid P) ||| clash paid P

def broad (P : List ℕ) :=
  ink 0 &&& invert (join occupied P) &&& budget P

def flexible (P : List ℕ) :=
  join accepts P &&& invert (2^168-1)

def carriers (M : ℕ → ℕ → ℕ) (k : ℕ) (localSlot : Bool) :=
  (2^336-1) ||| join (fun j =>
    if (M (28+j) (if localSlot then 35 else 34)).testBit k
    then 1 <<< (336+j) else 0) (List.range 56)

def seeds (M : ℕ → ℕ → ℕ) (k : ℕ) (P : List ℕ) (localSlot : Bool) :=
  let t := broad P &&& carriers M k localSlot
  if localSlot then t else t &&& flexible P

def prior (n : ℕ) :=
  (2^n-1) &&& invert (join occupied (places n) ||| join paid (fees n))

def further (flex n : ℕ) :=
  if flex.testBit n then prior n
  else prior n &&& (flex ||| accepts (qIndex n))

def stage (r : ℕ) :=
  if r = 1 then invert (ink 3)
  else invert (if r = 2 then 2^56-1 else 2^168-1)

end Scan

end TapeRigidity.JD04
end

end

/- Traverse -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


namespace Scan
open FourPlan Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}
variable {n m a b : ℕ} {P : List ℕ} {S : Finset Alt}


def every (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, v => v == 0
  | n+1, v =>
    if v = 0 then true else
    let a := v.log2
    f a && every f n (v ^^^ (1 <<< a))

def walk (finish : List ℕ → Bool) (flex : ℕ) (deny : ℕ → ℕ) :
    ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, r, _, A => (r == 0) && finish A
  | z+1, r, B, A =>
    if r = 0 then finish A else
    every (fun n => walk finish flex deny z (r - (atoms n).length)
      (B &&& further flex n &&& deny n) (n :: A)) 392 (B &&& stage r)

def column (k : ℕ) : List ℕ :=
  (List.range 28).filter fun p => (missing p).testBit k

def examine (M : ℕ → ℕ → ℕ) (finish : List ℕ → List ℕ → Bool)
    (deny : ℕ → ℕ → ℕ) (k : ℕ) :=
  let P := column k
  let free := flexible P
  let core := seeds M k P true
  walk (finish P) free (deny k) 6 6 core [] &&
    walk (finish P) free (fun _ => 2^392-1) 6 6 (seeds M k P false) []

def allCodes : ℕ := 2^392-1

end Scan

end TapeRigidity.JD04
end

end

/- Compact -/
section

/- At most four parents are missing and each can be the near parent
   of just two active arms. Store one mask per slot in this ordering,
   then expand all matching choice numbers at once. -/
noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open FourPlan Wide Matching

def activeArm (p u : ℕ) :=
  Nat.mod (Nat.shiftRight
    0x4d2453235229512850274f264e25382b3e2a3d303c2f3b2e3a2d392c46324c314b374a364935483447333f1d451c442243214220411f401e
    (Nat.add (Nat.mul 16 p) (Nat.mul 8 u))) 256

def tally : ℕ → ℕ → ℕ
  | 0, t => if t = 0 then total else 0
  | p+1, t => (invert (missing p) &&& tally p t) |||
      (if t = 0 then 0 else missing p &&& tally p (t-1))

def atSlot (p t : ℕ) := missing p &&& tally p t

def blockWord (i h : ℕ) :=
  join (fun p => atSlot p (h/2) &&& block i (activeArm p (h % 2))) (List.range 28)

def compressed (P : List ℕ) (k _i : ℕ) (W : ℕ → ℕ) :=
  join (fun h => if (W h).testBit k then
      activeCodes (activeArm (P.getD (h/2) 0) (h % 2)) else 0) (List.range 8)

variable {f : ℕ → ℕ} {L : Block} {H : Family} {i j k n p h t : ℕ}
  {P : List ℕ} {W : ℕ → ℕ}

lemma activeArms : ∀ p ∈ par, ∀ u ∈ range 2,
    activeArm p u ∈ pairs ∧ near (activeArm p u) = p ∧
    (u = 0 ↔ activeArm p u < 56) := by decide +kernel

def earlier (k p : ℕ) := (List.range p).filter fun q => (missing q).testBit k

lemma tally_bit (l : Lane L k) (p t : ℕ) :
    (tally p t).testBit k = true ↔ (earlier k p).length = t := by
  induction p generalizing t with
  | zero =>
    cases t with
    | zero =>
      rw [tally,ite_eq_left rfl,total,Nat.testBit_two_pow_sub_one,decide_eq_true l.small]
      simp [earlier]
    | succ t => simp [tally,earlier]
  | succ p ih =>
    have e : earlier k (p+1) = earlier k p ++
        (if (missing p).testBit k then [p] else []) := by
      rw [earlier,earlier,List.range_succ,List.filter_append,List.filter_cons]
      simp
    rw [e,List.length_append,tally,Nat.testBit_or,Bool.or_eq_true,
      Nat.testBit_and,Bool.and_eq_true,l.neg,ih t]
    cases t with
    | zero =>
      cases b : (missing p).testBit k <;> simp
    | succ t =>
      rw [ite_eq_right (Nat.succ_ne_zero _),Nat.testBit_and,Bool.and_eq_true,ih]
      cases b : (missing p).testBit k <;> simp

lemma slot_column (l : Lane L k) (hp : p ∈ par) (m : (atSlot p t).testBit k = true) :
    (column k).getD t 0 = p := by
  rw [atSlot,Nat.testBit_and,Bool.and_eq_true,tally_bit l] at m
  have r : ∃ A, List.range 28 = List.range p ++ p :: A := by
    have d := mem_range.mp hp
    refine ⟨(List.range (28-(p+1))).map (p+1 + ·),?_⟩
    conv => lhs; rw [show 28 = (p+1)+(28-(p+1)) by omega,List.range_add,List.range_succ]
    rw [List.append_assoc,List.singleton_append]
  obtain ⟨A,e⟩ := r
  have eq : column k = earlier k p ++ p :: (A.filter fun q => (missing q).testBit k) := by
    rw [column,e,List.filter_append,List.filter_cons,ite_eq_left m.1]
    rfl
  rw [eq,← m.2,List.getD_eq_getElem?_getD,List.getElem?_append_right le_rfl,
    Nat.sub_self]
  rfl

lemma compressed_sub (l : Lane L k) (ep : P = column k)
    (hw : ∀ h < 8, W h = blockWord i h) (e : (compressed P k i W).testBit n = true) :
    (limits k i).testBit n = true := by
  obtain ⟨h,m,w⟩ := joinAt.mp e
  split at w
  next wh =>
    rw [hw h (List.mem_range.mp m),blockWord,joinAt] at wh
    obtain ⟨p,hp,u⟩ := wh
    rw [Nat.testBit_and,Bool.and_eq_true] at u
    have a : p ∈ par := mem_range.mpr (List.mem_range.mp hp)
    rw [ep,slot_column l a u.1] at w
    have j := (activeArms p a _ (mem_range.mpr (Nat.mod_lt h (by decide : 0 < 2)))).1
    obtain ⟨lo,hi⟩ := mem_Ico.mp j
    rw [limits,joinAt]
    refine ⟨activeArm p (h % 2) - 28,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel lo,ite_eq_left u.2]
    exact w
  · simp at w

theorem comp_exclude (g : State f L H) (c : Core f L) (l : Lane L k)
    (m : Miss L H i) (a : n < 392) (v : Valid L H (choice (par ∩ L) n))
    (t : LocalCost L H) (ep : P = column k) (hw : ∀ h < 8, W h = blockWord i h) :
    ¬ (compressed P k i W).testBit n = true :=
  fun e => limits_exclude g c l m a v t (compressed_sub l ep hw e)

end TapeRigidity.JD04.Scan
end

end

/- Certified -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


namespace Wide

/- One set of certificates checks the initial face analysis, orientation
   probes and the eight possible blockers. Each computation uses exactly
   the same propagation at all 24,129 positions. -/
def Certified (D : ℕ → ℕ → ℕ) (i : ℕ) :=
  Verified D i ∧ ProbeVerified D i ∧ ∀ h ∈ range 8, D i (40+h) = Scan.blockWord i h

instance (D : ℕ → ℕ → ℕ) (i : ℕ) : Decidable (Certified D i) := by
  unfold Certified
  infer_instance

lemma transfer {D E : ℕ → ℕ → ℕ} {i : ℕ}
    (h : Certified D i) (e : E i = D i) : Certified E i := by
  unfold Certified Verified ProbeVerified at *
  rw [e]
  exact h

end Wide

end TapeRigidity.JD04
end

end
