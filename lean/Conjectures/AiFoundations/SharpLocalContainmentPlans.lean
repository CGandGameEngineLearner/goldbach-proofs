import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Combinatorics.SetFamily.DualVC
import Mathlib.Data.Nat.Log
import Conjectures.AiFoundations.SharpLocalContainmentPlans.PartB

section
namespace LinearTests
open Finset PairWitness SmallWitness BatchBarrier
open scoped Classical
noncomputable section

variable {I X : Type*} [Fintype I] [Fintype X] {N L a b k : ℕ}

theorem invert (R : I → X → Prop) :
    dim (fun i x => ¬R i x) ≤ dim R := by
  unfold dim vcDim
  apply Finset.sup_le_iff.mpr
  intro S hs
  have sh : (traces R id).Shatters S := by
    intro U sub
    obtain ⟨B,hB,cut⟩ := (mem_shatterer.mp hs) (show S \ U ⊆ S from sdiff_subset)
    obtain ⟨i,rfl⟩ := mem_traces.mp hB
    refine ⟨marks (R i),mem_traces.mpr ⟨i,rfl⟩,?_⟩
    ext x
    have hx := congrArg (fun V => x ∈ V) cut
    by_cases seen : x ∈ S
    · simp only [mem_inter,mem_marks,mem_sdiff,seen,true_and,id_eq,eq_iff_iff] at hx ⊢
      exact not_iff_not.mp hx
    have miss : x ∉ U := fun h => seen (sub h)
    simp [miss,seen]
  exact sh.card_le_vcDim

def omitRows (P : Finset (Holes N L)) (i : Fin N) := marks fun A : ↥P => i ∉ A.val.val

variable {P : Finset (Holes N L)}

lemma mem_omit {i : Fin N} {A : ↥P} : A ∈ omitRows P i ↔ i ∉ A.val.val := mem_marks

theorem both (ok : Spread N L a b k P) :
    primal (omitRows P) ≤ 2 ∧ dual (omitRows P) ≤ 2 := by
  let E := fun A : ↥P => A.val.val
  have thin (A B : ↥P) (ne : A ≠ B) : (E A ∩ E B).card < 2 :=
    ok.thin _ A.property _ B.property (fun eq => ne (Subtype.ext eq))
  have first : (fun i A => A ∈ omitRows P i) = fun i A => i ∉ E A := by
    funext i A; exact propext mem_omit
  have second : (fun A i => A ∈ omitRows P i) = fun A i => i ∉ E A := by
    funext A i; exact propext mem_omit
  unfold primal dual
  rw [first,second]
  have back : dual E ≤ 2 := by
    apply thin_dual E (d:=2) (by decide) (by decide)
    intro A B ne
    convert! thin A B ne using 4
  have front : primal E ≤ 2 := by
    apply thin_primal E
    intro A B ne
    convert! thin A B ne using 4
  exact ⟨(invert _).trans back,(invert _).trans front⟩

end
end LinearTests
end

section
namespace LinearTests
open Finset PairWitness SmallWitness BatchBarrier
open scoped Classical
noncomputable section

variable {N L a b k n r : ℕ} {P : Finset (Holes N L)}

def Pass {I X : Type*} (E : I → Finset X) (i : I) (U : Finset X) := U ⊆ E i

theorem local_all (ok : Spread N L a b k P) (hl : 0 < L)
    (W : Finset (Fin N)) (small : W.card+k+a ≤ N) :
    ∃ U : Finset ↥P, U.card = k ∧ ∀ i ∈ W, Pass (omitRows P) i U := by
  let S := marks fun A : ↥P => Disjoint A.val.val W
  have many : k ≤ S.card := by
    by_contra! low
    have non (A : ↥S) : A.val.val.val.Nonempty := card_pos.mp (by rw [holes_size]; exact hl)
    choose f inA using non
    let Z := W ∪ univ.image f
    have bound : Z.card ≤ W.card+S.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans
        ((card_univ.trans (Fintype.card_coe _)).le)) _)
    have enough : a ≤ (Zᶜ).card := by rw [card_compl,Fintype.card_fin]; omega
    obtain ⟨A,hA,sub⟩ := ok.inside _ enough
    have yes : (⟨A,hA⟩ : ↥P) ∈ S := by
      apply mem_marks.mpr
      exact disjoint_left.mpr (fun _ hx hy => mem_compl.mp (sub hx) (mem_union_left _ hy))
    let z : ↥S := ⟨⟨A,hA⟩,yes⟩
    exact mem_compl.mp (sub (inA z)) (mem_union_right _ (mem_image_of_mem f (mem_univ z)))
  obtain ⟨U,sub,sz⟩ := exists_subset_card_eq many
  refine ⟨U,sz,fun i hi A hA => mem_omit.mpr ?_⟩
  have dis := mem_marks.mp (sub hA)
  exact fun h => disjoint_left.mp dis h hi

theorem failure (ok : Spread N L a b k P)
    (U : Finset ↥P) (sz : U.card = k) :
    b < qty (fun i => ¬Pass (omitRows P) i U) := by
  let T := U.image Subtype.val
  have sub : T ⊆ P := by
    intro E hE
    obtain ⟨A,_,rfl⟩ := mem_image.mp hE
    exact A.property
  have size : T.card = k := (card_image_of_injective U Subtype.val_injective).trans sz
  apply lt_of_lt_of_le (ok.growth _ sub size)
  apply card_le_card
  intro i hi
  obtain ⟨E,hE,inside⟩ := mem_biUnion.mp hi
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hE
  exact mem_marks.mpr (fun all => (mem_omit.mp (all hA)) inside)

theorem impossible {I X : Type*} [Fintype I] (E : I → Finset X)
    (large : ∀ U : Finset X, U.card = k → b < qty (fun i => ¬Pass E i U))
    (total : Fintype.card I * r ≤ n*b) (hn : 0 < n) (f : Fin n → Finset X)
    (uses : ∀ z, (f z).card = k) :
    ∃ i, r ≤ qty (fun z => ¬Pass E i (f z)) := by
  by_contra! low
  let Q (z : Fin n) (i : I) := ¬Pass E i (f z)
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have high := sum_lt_sum_of_nonempty (s:=univ) (f:=fun _ => b) (g:=fun z => qty (Q z))
    univ_nonempty (fun z _ => large _ (uses z))
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_fin,qty_swap Q] at high
  have le := sum_le_sum (s:=univ) fun i _ => (low i).le
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ] at le
  exact high.not_ge (le.trans total)

end
end LinearTests
end

section
namespace LinearTests
open Finset PairWitness SmallWitness BatchBarrier
open scoped Classical
noncomputable section

variable {n r k m t N : ℕ}

def Barrier (n r k N : ℕ) :=
  ∃ (X : Type) (_ : Fintype X) (E : Fin N → Finset X),
    primal E ≤ 2 ∧ dual E ≤ 2 ∧
    (∀ W : Finset (Fin N), W.card ≤ N/16 →
      ∃ U : Finset X, U.card = k ∧ ∀ i ∈ W, Pass E i U) ∧
    ∀ f : Fin n → Finset X, (∀ z, (f z).card = k) →
      ∃ i, r ≤ qty (fun z => ¬Pass E i (f z))

theorem lower_at (ht : 16 ≤ t) (hm : 0 < m) (hk : 0 < k) (size : 2^(128*t) ≤ k*m)
    (hn : 0 < n) (enough : 2*r*m ≤ n) :
    Barrier n r k (lengthN k m t) := by
  let N := lengthN k m t
  obtain ⟨P,ok⟩ := balanced ht hm hk size (show N = _ from rfl)
  obtain ⟨one,two⟩ := both ok
  have heavy : 32*k ≤ N := by
    unfold N lengthN
    rw [show 2*m*(k*t)=2*(m*t)*k by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  refine ⟨↥P,inferInstance,omitRows P,one,two,fun W sz => local_all ok (by omega) W ?_,?_⟩
  · change W.card ≤ N/16 at sz
    omega
  apply impossible _ (failure ok) _ hn
  rw [Fintype.card_fin]
  exact (show N*r=2*r*m*(k*t) by unfold N lengthN; ring).trans_le
    (Nat.mul_le_mul_right _ enough)

def slots (n r : ℕ) := n/(2*r)
def amplitude (n r k : ℕ) := Nat.log 2 (k*slots n r)/128
def totalRows (n r k : ℕ) := lengthN k (slots n r) (amplitude n r k)

theorem sharp (hn : 2*r ≤ n) (hr : 0 < r) (hk : 0 < k)
    (large : 16 ≤ amplitude n r k) :
    Barrier n r k (totalRows n r k) := by
  have hm : 0 < slots n r := Nat.div_pos hn (by omega)
  have size : 2^(128*amplitude n r k) ≤ k*slots n r :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_div_le _ 128)).trans
      (Nat.pow_log_le_self _ (Nat.mul_pos hk hm).ne')
  exact lower_at large hm hk size (by omega) (Nat.mul_div_le _ _)

end
end LinearTests
end

section
namespace ShallowSamples
open Finset PairWitness SmallWitness ThresholdWitness
open scoped Classical
noncomputable section

open LinearTests

universe u
variable {I : Type u} {X A L : Type*} [LinearOrder L] {k d e n r s z : ℕ}
variable [Fintype X] [Fintype I] (E : I → Finset X) (x : A → Fin k → X)

def budget (n r : ℕ) := 64*slots n r
def bits (n r z : ℕ) := Nat.log 2 (256*budget n r*(z+2)+1)+1
def limit (n r z : ℕ) := lengthBound (budget n r) 1 (bits n r z) z
def enough (d n r k : ℕ) := 4*(n*8*k+1)^d < 2^(r/2)

lemma room (hr : 0 < r) (hn : 2*r ≤ n) :
    0 < budget n r ∧ n*8 ≤ (r-r/2+1)*budget n r := by
  have m : 0 < slots n r := Nat.div_pos hn (by omega)
  have le : n ≤ 2*r*(slots n r+1) := (Nat.lt_mul_div_succ _ (by omega)).le
  have cmp := le.trans (Nat.mul_le_mul (by omega : 2*r ≤ 4*(r-r/2+1))
    (by omega : slots n r+1 ≤ 2*slots n r))
  unfold budget
  constructor
  · positivity
  exact (Nat.mul_le_mul_right _ cmp).trans_eq (by ring)

lemma gap (ok : enough d n r k) :
    2*(n*8*k+1)^d * (r/2+(r-r/2)).choose (r/2) < 8^(r/2) := by
  rw [Nat.add_sub_of_le (Nat.div_le_self _ _)]
  have small : r.choose (r/2) ≤ 2^r := by
    have sub : powersetCard (r/2) (univ : Finset (Fin r)) ⊆ univ.powerset :=
      fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
    have le := card_le_card sub
    rwa [card_powersetCard,card_powerset,card_fin] at le
  have size : r.choose (r/2) ≤ 2*4^(r/2) := by
    apply small.trans
    rw [show 4=2^2 from rfl,← pow_mul,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2*(n*8*k+1)^d * (2*4^(r/2)) := Nat.mul_le_mul_left _ size
    _ = 4*(n*8*k+1)^d * 4^(r/2) := by ring
    _ < 2^(r/2)*4^(r/2) := Nat.mul_lt_mul_of_pos_right ok (by positivity)
    _ = 8^(r/2) := (mul_pow 2 4 _).symm

variable (score : A → Finset (Fin k) → L) (q : I → L)

theorem uniform (vc : primal E ≤ d) (du : dual E ≤ e) (cost : ScoreBound.{u} score s)
    (hr : 0 < r) (hn : 2*r ≤ n) (ok : enough d n r k)
    (good : LocalPass (failed E x score q) (limit n r (e*k+s))) :
    Many (failed E x score q) n r := by
  obtain ⟨pos,ratio⟩ := room hr hn
  have fit : 256*budget n r*(e*k+s+2)+1 ≤ 2^(bits n r (e*k+s)) :=
    (Nat.lt_pow_succ_log_self (by decide) _).le
  have actual := criterion E x score q vc du cost (by decide) (gap ok) pos ratio fit good
  rwa [Nat.add_sub_of_le (Nat.div_le_self _ _)] at actual

end
end ShallowSamples
end

section
namespace ShallowSamples
open Finset PairWitness SmallWitness ThresholdWitness
open scoped Classical
noncomputable section

open LinearTests

variable {X I : Type} [Fintype X] [Fintype I] {n r k d e : ℕ}
variable (E : I → Finset X)

abbrev Plan (X : Type) (k : ℕ) := {U : Finset X // U.card = k}

def pick (U : Plan X k) (i : Fin k) := ((equivFinOfCardEq U.property).symm i).val
def complete (S : Finset (Fin k)) : ℕ := if S = univ then 1 else 0

omit [Fintype X] [Fintype I] in
lemma accepts (i : I) (U : Plan X k) :
    failed E pick (fun _ => complete) (fun _ => 1) i U ↔ ¬Pass E i U.val := by
  have eq : pattern E pick i U = univ ↔ Pass E i U.val := by
    constructor
    · intro h v hv
      let j := equivFinOfCardEq U.property ⟨v,hv⟩
      have hj : j ∈ pattern E pick i U := h.symm ▸ mem_univ _
      simpa [pattern,pick,j] using hj
    intro h
    apply eq_univ_of_forall
    intro j
    exact mem_marks.mpr (h ((equivFinOfCardEq U.property).symm j).property)
  simp [failed,complete,eq]

theorem upper (vc : primal E ≤ d) (du : dual E ≤ e)
    (hr : 0 < r) (hn : 2*r ≤ n) (ok : enough d n r k)
    (good : ∀ W : Finset I, W.card ≤ limit n r (e*k) →
      ∃ U : Finset X, U.card = k ∧ ∀ i ∈ W, Pass E i U) :
    ∃ f : Fin n → Finset X, (∀ z, (f z).card = k) ∧
      ∀ i, qty (fun z => ¬Pass E i (f z)) < r := by
  let R := failed E (pick (k:=k)) (fun _ => complete) (fun _ => 1)
  have enough_local : LocalPass R (limit n r (e*k)) := by
    intro W hW
    obtain ⟨U,sz,all⟩ := good W hW
    exact ⟨⟨U,sz⟩,fun i hi h => (accepts E i ⟨U,sz⟩).mp h (all i hi)⟩
  obtain ⟨f,all⟩ := uniform E pick (fun _ => complete) (fun _ => 1) vc du
    (fixed complete) hr hn ok enough_local
  refine ⟨fun z => (f z).val,fun z => (f z).property,fun i => ?_⟩
  exact lt_of_le_of_lt (qty_mono (fun z h => (accepts E i (f z)).mpr h)) (all i)

end
end ShallowSamples
end

set_option maxHeartbeats 4000000 in
theorem Conjectures.AiFoundations.SharpLocalContainmentPlans :
  (by
  classical
  exact ∀ n r k : ℕ, 0 < r → 2*r ≤ n → 0 < k →
    let m := n/(2*r)
    let t := Nat.log 2 (k*m)/128
    let N := 2*m*(k*t)
    let dim := fun (I X : Type) [Fintype I] [Fintype X] (H : I → X → Prop) =>
      (Finset.univ.image (fun i => Finset.univ.filter (H i))).vcDim
    let localOK := fun (I X : Type) (E : I → Finset X) (L : ℕ) =>
      ∀ W : Finset I, W.card ≤ L → ∃ U : Finset X, U.card = k ∧ ∀ i ∈ W, U ⊆ E i
    let count := fun (P : Fin n → Prop) => (Finset.univ.filter P).card
    let fails := fun (X : Type) (f : Fin n → Finset X) (e : Finset X) =>
      count (fun z => ¬f z ⊆ e)
    (∀ (I X : Type) [Fintype I] [Fintype X] (E : I → Finset X) (d e : ℕ),
      dim I X (fun i x => x ∈ E i) ≤ d → dim X I (fun x i => x ∈ E i) ≤ e →
      4*(n*8*k+1)^d < 2^(r/2) →
      let j := 64*m
      let h := Nat.log 2 (256*j*(e*k+2)+1)+1
      localOK I X E (32*(j*1)*(4*((e*k)*1*(2*h+2)+2))) →
        ∃ f : Fin n → Finset X, (∀ z, (f z).card = k) ∧ ∀ i, fails X f (E i) < r) ∧
    (16 ≤ t → ∃ (X : Type) (_ : Fintype X) (E : Fin N → Finset X),
      dim (Fin N) X (fun i x => x ∈ E i) ≤ 2 ∧ dim X (Fin N) (fun x i => x ∈ E i) ≤ 2 ∧
      localOK (Fin N) X E (N/16) ∧
      ∀ f : Fin n → Finset X, (∀ z, (f z).card = k) → ∃ i, r ≤ fails X f (E i))) := by
  classical
  intro n r k hr hn hk m t N dim localOK count fails
  constructor
  · intro I X _ _ E d e front back room j h ok
    obtain ⟨f,sz,good⟩ := ShallowSamples.upper (k:=k) (d:=d) (e:=e) E front back hr hn room ok
    refine ⟨f,sz,fun i => ?_⟩
    exact good i
  · intro big
    obtain ⟨X,fin,E,one,two,localAll,h⟩ := LinearTests.sharp (k:=k) hn hr hk big
    refine ⟨X,fin,E,one,two,localAll,?_⟩
    intro f sz
    obtain ⟨i,hi⟩ := h f sz
    refine ⟨i,?_⟩
    exact hi
