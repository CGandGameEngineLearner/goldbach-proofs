import Conjectures.TriangleLogSaving.Ol02.Units
import Conjectures.TriangleLogSaving.Oh02

namespace Shells
open Finset OE
def paint (p : Q4) (x : ℕ) : Fin 16 :=
  OHOne.pack (p.1.testBit x) (p.2.1.testBit x) (p.2.2.1.testBit x) (p.2.2.2.testBit x)

lemma isoBit {x : ℕ} (hx : x ∈ D) (u : ℕ) (b : Bool) :
    (isolate u b).testBit x = true ↔ (u.testBit x = true ↔ b = true) := by
  have h : x < 171 := mem_range.mp hx
  cases b <;> simp only [isolate,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one,decide_eq_true h] <;> simp

lemma paint_size (p : Q4) (a b c d : Bool) :
    sizesAt p a b c d = (D.filter fun x => paint p x = OHOne.pack a b c d).card := by
  rw [sizesAt,pop_eq,wt]
  congr 1
  ext x
  rw [mem_filter,mem_filter]
  refine and_congr_right fun hx => ?_
  simp only [paint,OHOne.pack_eq,Nat.testBit_and,Bool.and_eq_true,isoBit hx,and_assoc]

lemma match_size {p : Q4} (h : balance p = true) (i : Fin 16) :
    (D.filter fun x => paint p x = i).card =
    (PhaseRows.rowset.filter fun x => OHOne.cb x = i).card := by
  have packed : ∀ j : Fin 16, ∃ a b c d : Bool, j = OHOne.pack a b c d := by decide +kernel
  have base_eq (x) (hx : x ∈ D) : paint base x = OHOne.ca x := by
    change x ∈ JR11Code.D at hx
    simp [OHOne.ca,OHOne.col,OHOne.pattern,hx,paint,base]
  rw [← OHOne.fiberEq]
  have e : D.filter (fun x => paint base x = i) = D.filter (fun x => OHOne.ca x = i) :=
    filter_congr (fun x hx => by rw [base_eq x hx])
  change _ = (D.filter fun x => OHOne.ca x = i).card
  rw [← e]
  obtain ⟨a,b,c,d,rfl⟩ := packed i
  have m (q : Bool) : q ∈ [false,true] := by cases q <;> simp
  simp only [balance,List.all_eq_true,beq_iff_eq] at h
  rw [← paint_size,← paint_size]
  exact h a (m a) b (m b) c (m c) d (m d)

lemma fiberCount (A : Finset ℕ) (g : ℕ → Fin 16) (i : Fin 16) :
    Fintype.card {x : A // g x = i} = (A.filter fun x => g x = i).card := by
  rw [Fintype.card_subtype]
  change (A.attach.filter (fun x : A => (fun y => g y = i) x.val)).card = _
  rw [filter_attach (fun y => g y = i) A,card_map,card_attach]

lemma paint_bij {p : Q4} (h : balance p = true) :
    ∃ f : ℕ → ℕ, OHOne.Bij f ∧ ∀ x ∈ D, paint p x = OHOne.cb (f x) := by
  let f (x : D) := paint p x
  let g (y : PhaseRows.rowset) := OHOne.cb y
  let e (i : Fin 16) : {x // f x = i} ≃ {y // g y = i} :=
    Fintype.equivOfCardEq ((fiberCount D (paint p) i).trans
      ((match_size h i).trans (fiberCount PhaseRows.rowset OHOne.cb i).symm))
  let z := Equiv.ofFiberEquiv e
  let k (x : ℕ) := if hx : x ∈ D then (z ⟨x,hx⟩).val else 0
  have val (x) (hx : x ∈ D) : k x = (z ⟨x,hx⟩).val := dite_eq_left hx
  refine ⟨k,⟨?_,?_,?_⟩,?_⟩
  · intro x hx
    rw [val x hx]
    exact (z _).property
  · intro x hx y hy eq
    rw [val x hx,val y hy] at eq
    exact congrArg Subtype.val (z.injective (Subtype.ext eq))
  · intro y hy
    obtain ⟨x,hx⟩ := z.surjective ⟨y,hy⟩
    exact ⟨x,x.property,(val x x.property).trans (congrArg Subtype.val hx)⟩
  · intro x hx
    rw [val x hx]
    exact (Equiv.ofFiberEquiv_map e ⟨x,hx⟩).symm

end Shells

namespace Shells
open Finset OE
open scoped Classical
abbrev Fields := Finset (Finset ℕ)
def stripe (u : ℕ) := D.filter (fun x => u.testBit x)
def table (p : Q4) := D.powerset.filter fun U =>
  ∀ j ∈ range 4, Even (U ∩ stripe (poleAt p j)).card
def wrong (F : Fields) := kept.filter (fun i => row i ∉ F)
def returned (F : Fields) := (old.filter (fun i => row i ∈ F)).card

lemma view_eq {p : Q4} {f : ℕ → ℕ} (eq : ∀ x ∈ D, paint p x = OHOne.cb (f x)) :
    ∀ j ∈ range 4, OHOne.pb f j = stripe (poleAt p j) := by
  intro j hj
  ext x
  rw [OHOne.pb,stripe,mem_filter,mem_filter]
  change (x ∈ D ∧ f x ∈ OHOne.stripe j) ↔ _
  refine and_congr_right fun hx => ?_
  have e := eq x hx
  simp only [paint,OHOne.cb,OHOne.col,OHOne.pack_eq,decide_eq_true_eq] at e
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by have := mem_range.mp hj; omega)
    with rfl|rfl|rfl|rfl
  · exact e.1.symm
  · exact e.2.1.symm
  · exact e.2.2.1.symm
  exact e.2.2.2.symm

lemma dotRow {i : ℕ} (hi : i ∈ I) (u : ℕ) :
    Even (row i ∩ stripe u).card ↔ oddDot i u = false := by
  have eq : row i ∩ stripe u = D.filter fun x => (B i &&& u).testBit x := by
    ext x
    by_cases hx : x ∈ D
    · simp only [mem_inter,stripe,mem_filter,hx,true_and,Nat.testBit_and,Bool.and_eq_true,
        mem_row (mem_range.mp hi) (mem_range.mp hx)]
    simp [stripe,hx]
  rw [eq,oddDot,pop_eq,wt,Nat.testBit_zero,decide_eq_false_iff_not,Nat.even_iff]
  omega

lemma present (p : Q4) {i : ℕ} (hi : i ∈ I) : row i ∈ table p ↔ bad p i = false := by
  rw [table,mem_filter,mem_powerset,and_iff_right (row_sub i)]
  simp only [dotRow hi,bad,Bool.or_eq_false_iff,and_assoc]
  constructor
  · intro h
    exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)⟩
  rintro ⟨a,b,c,d⟩ j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by have := mem_range.mp hj; omega)
    with rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  exact d

lemma signature (p : Q4) : wrong (table p) = failSet p := by
  apply filter_congr
  intro i hi
  simp only [present p (mem_sdiff.mp hi).1,Bool.not_eq_false]

lemma gain (p : Q4) : returned (table p) = recover p := by
  unfold returned recover
  refine congrArg Finset.card ?_
  apply filter_congr
  intro i hi
  have o : old ⊆ I := by decide +kernel
  simp only [present p (o hi),Bool.not_eq_true']


end Shells

namespace Shells
open Finset OE
open JG13KPrime
open scoped Classical
noncomputable section

def colOK (f : ℕ → ℕ) (U : Finset ℕ) :=
  ∃ V ∈ firstCols.powerset, cut0 V = U.image f ∨ cut0 V = Q0 \ U.image f
def family (f : ℕ → ℕ) := D.powerset.filter (colOK f)
def shell (n : ℕ) := D.powerset.powerset.filter fun F =>
  ∃ f, bij f ∧ (miss f ∩ kept).card = n ∧ family f = F
def freq (t : ℕ) := ((shell 5).filter fun F => returned F = t).card

-- Statement transport and stripe criterion after OH02 and OH01.
lemma endpoints : Q0 = PhaseRows.rowset := by
  ext x
  simp only [Q0,rowsQ,PhaseRows.rowset,mem_filter]

lemma colOK_iff {f : ℕ → ℕ} (hf : OHOne.Bij f) {U : Finset ℕ} (hU : U ⊆ D) :
    colOK f U ↔ ∀ j ∈ range 4, Even (U ∩ OHOne.pb f j).card := by
  have col_eq (q j : ℕ) : bit0 q j = PhaseRows.bit q j := by
    unfold bit0 nonres0 PhaseRows.bit
    split_ifs <;> rfl
  have cu (V : Finset ℕ) : cut0 V = JR11Code.cut V := by
    ext q
    simp only [cut0,JR11Code.cut,mem_filter,endpoints,col_eq]
  have e : colOK f U ↔ OHOne.Realized (U.image f) := by
    simp only [colOK,firstCols,OHOne.Realized,cu,endpoints]
  rw [e]
  constructor
  · rintro ⟨V,hV,d⟩ j _
    rw [OHOne.pbCard hf hU,even_iff_two_dvd,← ZMod.natCast_eq_zero_iff]
    exact OHOne.nullCut (mem_powerset.mp hV) d j
  · intro h
    apply OHOne.decodeAll (m := range 166) (fun _ h => h) (card_range 166)
    · intro q hq
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
      exact hf.mapsTo (hU hx)
    intro j hj
    rw [← OHOne.pbCard hf hU]
    exact h j hj

lemma realization {p : Q4} (h : balance p = true) : ∃ f, bij f ∧ family f = table p := by
  obtain ⟨f,hf,hc⟩ := paint_bij h
  refine ⟨f,?_,?_⟩
  · unfold bij
    rw [endpoints]
    exact hf
  apply filter_congr
  intro U hU
  rw [colOK_iff hf (mem_powerset.mp hU)]
  exact forall_congr' fun j => forall_congr' fun hj => by rw [view_eq hc j hj]

lemma misses (f : ℕ → ℕ) : miss f ∩ kept = wrong (family f) := by
  ext i
  simp only [mem_inter,miss,mem_filter,wrong,family,mem_powerset,row_sub,true_and,hit,colOK]
  have hi : i ∈ kept → i ∈ I := fun h => (mem_sdiff.mp h).1
  tauto

lemma mem_shell (F : Fields) (n : ℕ) :
    F ∈ shell n ↔ (∃ f, bij f ∧ family f = F) ∧ (wrong F).card = n := by
  constructor
  · intro h
    obtain ⟨f,hf,hc,rfl⟩ := (mem_filter.mp h).2
    exact ⟨⟨f,hf,rfl⟩,by rwa [← misses]⟩
  rintro ⟨⟨f,hf,rfl⟩,h⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),f,hf,by rwa [misses],rfl⟩

end
end Shells

namespace Shells
open Finset OE
open scoped Classical
noncomputable section

def field (i : ℕ) := table (entry i)
def known (n : ℕ) := (batch n).image field
def listed := ∀ i ∈ range 259, witnessed i

lemma key_inj (i j : ℕ) (hi : i ∈ range 259) (hj : j ∈ range 259)
    (h : targetKey i = targetKey j) : i = j := by
  have inc : StrictMono (fun a : Fin (258+1) => targetKey a.val) :=
    Fin.strictMono_iff_lt_succ.mpr fun a => schedule.1 a (mem_range.mpr a.isLt)
  exact congrArg Fin.val (inc.injective
    (a₁ := ⟨i,mem_range.mp hi⟩) (a₂ := ⟨j,mem_range.mp hj⟩) h)

variable (hw : listed)
include hw

lemma unique : Set.InjOn field (↑(range 259) : Set ℕ) := by
  intro i hi j hj h
  refine key_inj i j hi hj ?_
  rw [← (hw i hi).2.2.2,← (hw j hj).2.2.2]
  have s (a : ℕ) : weightKey (wrong (field a)) = markKey a := by
    rw [field,signature]; rfl
  rw [← s,h,s]

lemma witnessed_in (n : ℕ) : known n ⊆ shell n := by
  intro F h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨h1,h2⟩ := mem_filter.mp hi
  obtain ⟨b,k,_⟩ := hw i h1
  rw [mem_shell,field,signature]
  exact ⟨realization b,k.trans h2⟩

lemma size_known (n : ℕ) : (known n).card = (batch n).card :=
  card_image_of_injOn ((unique hw).mono fun _ h => (mem_filter.mp h).1)

lemma count_known (n t : ℕ) : ((known n).filter fun F => returned F = t).card = bin n t := by
  rw [known,filter_image,batch,card_image_of_injOn
    ((unique hw).mono fun _ h => (mem_filter.mp (mem_filter.mp h).1).1)]
  unfold bin
  refine congrArg Finset.card (filter_congr ?_)
  intro i hi
  have e : returned (field i) = resc i := (gain _).trans (hw i (mem_filter.mp hi).1).2.2.1
  rw [e]

lemma facts :
    (known 0).card = 1 ∧ (known 1).card = 0 ∧ (known 2).card = 0 ∧ (known 3).card = 0 ∧
    (known 4).card = 6 ∧ (∀ F ∈ known 4, returned F = 0) ∧ (known 5).card = 252 ∧
    ((known 5).filter fun F => returned F = 0).card = 235 ∧
    ((known 5).filter fun F => returned F = 1).card = 3 ∧
    ((known 5).filter fun F => returned F = 2).card = 10 ∧
    ((known 5).filter fun F => returned F = 3).card = 3 ∧
    ((known 5).filter fun F => returned F = 4).card = 1 := by
  obtain ⟨_,a,b,c,d,e,f,g,h⟩ := schedule
  simp only [count_known hw,size_known hw]
  refine ⟨a,b,c,d,e,?_,g,h⟩
  intro F hF
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hF
  exact (gain (entry i)).trans ((hw i (mem_filter.mp hi).1).2.2.1.trans (f i hi))

theorem lower :
    1 ≤ (shell 0).card ∧ 6 ≤ (shell 4).card ∧ 252 ≤ (shell 5).card ∧
    235 ≤ freq 0 ∧ 3 ≤ freq 1 ∧ 10 ≤ freq 2 ∧ 3 ≤ freq 3 ∧ 1 ≤ freq 4 := by
  have e (n : ℕ) := card_le_card (witnessed_in hw n)
  have b (t : ℕ) : ((known 5).filter fun F => returned F = t).card ≤ freq t :=
    card_le_card (filter_subset_filter _ (witnessed_in hw 5))
  obtain ⟨h,_,_,_,i,_,j,k,l,m,n,r⟩ := facts hw
  exact ⟨h.ge.trans (e 0),i.ge.trans (e 4),j.ge.trans (e 5),k.ge.trans (b 0),l.ge.trans (b 1),
    m.ge.trans (b 2),n.ge.trans (b 3),r.ge.trans (b 4)⟩

end
end Shells

namespace Shells
open Finset OE
open scoped Classical
noncomputable section

def Covers := ∀ f, bij f → (miss f ∩ kept).card ≤ 5 →
  ∃ i ∈ range 259, family f = field i

lemma shell_eq (hw : listed) (up : Covers) {n} (hn : n ≤ 5) : shell n = known n := by
  apply Subset.antisymm _ (witnessed_in hw n)
  intro F h
  obtain ⟨⟨f,hf,rfl⟩,hc⟩ := (mem_shell F n).mp h
  obtain ⟨i,hi,h⟩ := up f hf (by rw [misses,hc]; exact hn)
  refine mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,?_⟩,h.symm⟩
  rw [h,field,signature] at hc
  exact (hw i hi).2.1.symm.trans hc

theorem consequence (hw : listed) (up : Covers) :
    (shell 0).card = 1 ∧ (shell 1).card = 0 ∧ (shell 2).card = 0 ∧
    (shell 3).card = 0 ∧ (shell 4).card = 6 ∧ (∀ F ∈ shell 4, returned F = 0) ∧
    (shell 5).card = 252 ∧ freq 0 = 235 ∧ freq 1 = 3 ∧ freq 2 = 10 ∧
    freq 3 = 3 ∧ freq 4 = 1 := by
  unfold freq
  simp only [shell_eq hw up (by decide : 0 ≤ 5),shell_eq hw up (by decide : 1 ≤ 5),
    shell_eq hw up (by decide : 2 ≤ 5),shell_eq hw up (by decide : 3 ≤ 5),
    shell_eq hw up (by decide : 4 ≤ 5),shell_eq hw up le_rfl]
  exact facts hw
end
end Shells

namespace Shells
open Finset OE
open scoped Classical
noncomputable section

lemma quota {f : ℕ → ℕ} (h : (wrong (family f)).card ≤ 2) :
    (OH.keep \ miss f).card ≥ 167 := by
  have eq := card_sdiff_add_card_inter OH.keep (miss f)
  rw [OH.keep_card,inter_comm] at eq
  change (_ : ℕ) + (miss f ∩ kept).card = 169 at eq
  rw [misses] at eq
  omega

lemma within_two {F G : Fields} {m n : ℕ} (hm : m ≤ 2) (hn : n ≤ 2)
    (h : F ∈ shell m) (hg' : G ∈ shell n) : F = G := by
  obtain ⟨⟨f,hf,rfl⟩,hc⟩ := (mem_shell F m).mp h
  obtain ⟨⟨g,hg,rfl⟩,hd⟩ := (mem_shell G n).mp hg'
  apply filter_congr
  intro V hV
  exact OH.answer.2 f g hf hg (quota (f:=f) (hc.le.trans hm)) (quota (f:=g) (hd.le.trans hn)) V hV

lemma small (hw : listed) {n : ℕ} (h : n ≤ 2) : shell n = known n := by
  obtain ⟨G,hG⟩ := card_pos.mp ((facts hw).1.symm ▸ Nat.zero_lt_one : 0 < (known 0).card)
  apply Subset.antisymm _ (witnessed_in hw n)
  intro F hF
  have hg := witnessed_in hw 0 hG
  have eq := within_two h (by decide) hF hg
  subst F
  have hn : n = 0 := ((mem_shell G n).mp hF).2.symm.trans ((mem_shell G 0).mp hg).2
  rw [hn]
  exact hG
end
end Shells
