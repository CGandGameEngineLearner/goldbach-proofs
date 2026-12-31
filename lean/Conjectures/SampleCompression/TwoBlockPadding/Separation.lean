import Mathlib
import Conjectures.SampleCompression.TwoBlockPadding.Free
import Conjectures.SampleCompression.TwoBlockPadding.Model

namespace PairHoles

open Finset
open scoped Classical

/-- Every sequence of block choices has a cut before the first right
choice, allowing either endpoint. -/
theorem switchLevel (k : ℕ) (d : ℕ → Bool) :
    ∃ s ≤ k+1, (∀ j, j+1 = s → d j = false) ∧ (s ≤ k → d s = true) := by
  classical
  by_cases yes : ∃ j ≤ k, d j = true
  · have spec := Nat.find_spec yes
    refine ⟨Nat.find yes,by omega,?_,fun _ => spec.2⟩
    intro j hj
    have absent := Nat.find_min yes (show j < Nat.find yes by omega)
    exact Bool.eq_false_iff.mpr fun h => absent ⟨by omega,h⟩
  · exact ⟨k+1,le_rfl,fun j hj => Bool.eq_false_iff.mpr fun h => yes ⟨j,by omega,h⟩,
      fun h => False.elim (by omega)⟩

/-- On the very first level above the key size, every table has an
all-negative sample whose successful answers have many zeros on both sides. -/
theorem obstruction (k : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (X : Type) [Fintype X] (m : ℕ),
      C * (m+1) < Fintype.card X → ∀ g : Sample X → Site X → Bool,
      ∃ U V : Finset X, U.card + V.card = k+1 ∧
        ∀ T ∈ (zeros U V).powersetCard k, Fits (g T) (zeros U V) →
          ∀ j, m < (blank (g T) j).card := by
  classical
  obtain ⟨C,pos,free⟩ := PairAvoid.free_levels k (k+1)
  refine ⟨C,pos,?_⟩
  intro X _ m room g
  let Z (P Q : Finset X) := blank (g (zeros P Q))
  let c (P Q : Finset X) : Bool := if (Z P Q false).card ≤ m then false else true
  let D (P Q : Finset X) : Finset X :=
    if (Z P Q (c P Q)).card ≤ m then Z P Q (c P Q) else ∅
  have size (P Q) : (D P Q).card ≤ m := by
    unfold D
    split
    · assumption
    · exact Nat.zero_le _
  obtain ⟨A,B,d,hA,hB,hfree,hcol⟩ := free X m room D size c
  obtain ⟨s,le,hleft,hright⟩ := switchLevel k d
  obtain ⟨U,u,lenU⟩ := exists_subset_card_eq (show s ≤ A.card by omega)
  obtain ⟨V,v,lenV⟩ := exists_subset_card_eq (show k+1-s ≤ B.card by omega)
  refine ⟨U,V,by omega,?_⟩
  intro T t ok j
  by_contra! low
  obtain ⟨sub,count⟩ := mem_powersetCard.mp t
  obtain ⟨P,p,Q,q,rfl⟩ := split_zeros _ sub
  rw [zeros_card] at count
  have p' := p.trans u
  have q' := q.trans v
  have col := hcol P p' Q q' count
  have fine : (Z P Q (c P Q)).card ≤ m := by
    dsimp only [c]
    split
    · assumption
    · cases j
      · change (Z P Q false).card ≤ m at low
        contradiction
      · exact low
  have avoid : ∀ x ∈ Z P Q (c P Q), (x ∈ A → x ∈ P) ∧ (x ∈ B → x ∈ Q) := by
    rw [← show D P Q = Z P Q (c P Q) from ite_eq_left fine]
    exact hfree _ p' _ q'
  cases e : c P Q with
  | false =>
    have eq : P = U := Subset.antisymm p fun x hx =>
      (avoid x (by rw [e]; exact (fits_zeros _ |>.mp ok).1 hx)).1 (u hx)
    have sizeP : P.card = s := by rw [eq,lenU]
    have yes := hright (by omega)
    rw [sizeP,yes] at col
    exact Bool.false_ne_true (e.symm.trans col)
  | true =>
    have eq : Q = V := Subset.antisymm q fun x hx =>
      (avoid x (by rw [e]; exact (fits_zeros _ |>.mp ok).2 hx)).2 (v hx)
    have sizeQ : Q.card = k+1-s := by rw [eq,lenV]
    have no := hleft P.card (by omega)
    exact Bool.false_ne_true (no.symm.trans (col.symm.trans e))

end PairHoles

namespace PairHoles

open Finset
open scoped Classical

variable {X : Type} [Fintype X] {r : ℕ}

noncomputable def dist (v w : Site X → Bool) : ℕ :=
  (univ.filter fun x => v x ≠ w x).card

theorem far {t : ℕ} {v : Site X → Bool}
    (big : ∀ j, r + t < (blank v j).card) (w : Site X → Bool) (hw : w ∈ family r) :
    t < dist v w := by
  obtain ⟨j,hj⟩ := few_blanks hw
  let link (x : X) : Site X := (j,x)
  let diff := univ.filter (fun x => v x ≠ w x)
  have sub : (blank v j).image link ⊆ (blank w j).image link ∪ diff := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    by_cases e : v (j,i) = w (j,i)
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr
        ⟨mem_univ _,e.symm.trans (mem_filter.mp hi).2⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩)
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have inj : Function.Injective link := by intro x y h; exact congrArg Prod.snd h
  rw [card_image_of_injective _ inj,card_image_of_injective _ inj] at bound
  change t < diff.card
  have := big j
  omega

/-- A small negative sample certifies the deviation of every successful
answer from every member of the class. -/
def Forced (r k t : ℕ) (g : Sample X → Site X → Bool) : Prop :=
  ∃ S : Sample X, Realizes (family r) S ∧ (∀ p ∈ S, p.2 = false) ∧
    S.card = k+1 ∧
    ∀ T ∈ S.powersetCard k, Fits (g T) S → ∀ w ∈ family r, t < dist (g T) w

/-- One denominator works for every key length at most 2r. -/
theorem forced_dist (r : ℕ) :
    ∃ D N : ℕ, 0 < D ∧ ∀ (X : Type) [Fintype X], N ≤ Fintype.card X →
      ∀ k ≤ 2*r, ∀ g : Sample X → Site X → Bool, Forced r k (Fintype.card X / D) g := by
  choose C _ goodC using obstruction
  let K := (range (2*r+1)).sup C + 1
  refine ⟨2*K, 2*K*(r+1)+1, Nat.mul_pos (by decide) (Nat.succ_pos _),?_⟩
  intro X _ room k h g
  let n := Fintype.card X
  have le : C k ≤ K :=
    Nat.le_succ_of_le (Finset.le_sup (f := C) (mem_range.mpr (by omega)))
  have space : C k * (r + n / (2*K) + 1) < n := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ le)
    change 2*K*(r+1)+1 ≤ n at room
    nlinarith [Nat.mul_div_le n (2*K)]
  obtain ⟨U,V,shape,big⟩ := goodC k X _ space g
  refine ⟨zeros U V,real_zeros (by omega),?_,(zeros_card _ _).trans shape,
    fun T t ok => far (big T t ok)⟩
  · intro p hp
    rcases mem_union.mp hp with x | x <;> obtain ⟨i,_,rfl⟩ := mem_image.mp x <;> rfl

theorem no_proper {k t : ℕ} (forced : ∀ g : Sample X → Site X → Bool, Forced r k t g) :
    ¬ Exact (family (X := X) r) k true := by
  rintro ⟨g,ok⟩
  obtain ⟨S,real,_,low,bad⟩ := forced g
  obtain ⟨T,tS,fit,good⟩ := ok S real (by omega)
  have := bad T tS fit (g T) (good rfl)
  simp [dist] at this

end PairHoles
