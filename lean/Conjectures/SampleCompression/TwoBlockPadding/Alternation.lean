import Mathlib
import Conjectures.SampleCompression.TwoBlockPadding.Free
import Conjectures.SampleCompression.TwoBlockPadding.Model

namespace PairHoles

open Finset
open scoped Classical

namespace Alternating

variable {r : ℕ} {X : Type}

def odd (i : Fin r) : Fin (2*r+1) := ⟨2*i.val+1, by omega⟩
def even (i : Fin (r+1)) : Fin (2*r+1) := ⟨2*i.val, by omega⟩

/-- The sole vertex cover of size at most r of a path with 2r+1
vertices consists precisely of the odd positions. -/
theorem path {W : Finset (Fin (2*r+1))} (bound : W.card ≤ r)
    (hit : ∀ t : ℕ, t < 2*r → ∃ i ∈ W, i.val = t ∨ i.val = t+1) :
    W = univ.image odd ∧ W.card = r := by
  have noEven (j : Fin (r+1)) : even j ∉ W := by
    intro hj
    let start (i : Fin r) := if i.val < j.val then 2*i.val else 2*i.val+1
    choose a ha ea using fun i : Fin r => hit (start i) (by unfold start; split <;> omega)
    have away (i : Fin r) : a i ≠ even j := by
      have hi := ea i
      unfold start at hi
      intro he
      have hv := congrArg Fin.val he
      dsimp [even] at hv
      split at hi <;> omega
    have inj : Function.Injective a := by
      intro x y he
      have hx := ea x
      have hy := ea y
      unfold start at hx hy
      split at hx <;> split at hy <;> omega
    have low : r ≤ (W.erase (even j)).card := by
      let b (i : Fin r) : ↥(W.erase (even j)) := ⟨a i,mem_erase.mpr ⟨away i,ha i⟩⟩
      simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective b
        (fun i j h => inj (congrArg Subtype.val h))
    have := Finset.card_erase_lt_of_mem hj
    omega
  have sub : univ.image (odd (r := r)) ⊆ W := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,ey⟩ := hit (2*x.val) (by omega)
    rcases ey with h | h
    · have e : y = even (r := r) ⟨x.val,by omega⟩ := Fin.ext h
      exact False.elim (noEven _ (e ▸ hy))
    · exact (show y = odd x from Fin.ext h) ▸ hy
  have size : (univ.image (odd (r := r))).card = r := by
    have inj : Function.Injective (odd (r := r)) := by
      intro x y h
      have hv := congrArg Fin.val h
      dsimp [odd] at hv
      omega
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have eq := Finset.eq_of_subset_of_card_le sub (size.symm ▸ bound)
  exact ⟨eq.symm,eq ▸ size⟩

/-- The position skipped in a tuple can be moved by two, keeping every
position but the intervening edge fixed. -/
def skip (p t : ℕ) : Fin p ↪o Fin (p+2) :=
  OrderEmbedding.ofStrictMono
    (fun i => (⟨if i.val < t then i.val else i.val+1, by split <;> omega⟩ : Fin (p+2)))
    (by intro i j h; rw [Fin.mk_lt_mk]; split_ifs <;> omega)

/-- Insert one positive site at a designated odd position, skipping
its two neighbors in the longer order. -/
def gap (j : Fin (r+1)) : Fin (2*r+1) ↪o Fin (2*r+3) :=
  OrderEmbedding.ofStrictMono
    (fun i => (⟨if i.val < 2*j.val then i.val
      else if i.val = 2*j.val then i.val+1 else i.val+2,
      by split_ifs <;> omega⟩ : Fin (2*r+3)))
    (by intro i k h; rw [Fin.mk_lt_mk]; split_ifs <;> omega)

end Alternating

end PairHoles

namespace PairHoles

open Finset
open scoped Classical

namespace Alternating

variable {r : ℕ} {X : Type}

def letter (i : Fin (2*r+1)) : Bool := decide (i.val % 2 = 0)

def obs (d : Bool) (f : Fin (2*r+1) ↪ X) : Fin (2*r+1) ↪ (Site X × Bool) where
  toFun i := ((d, f i), letter i)
  inj' := by
    intro i j he
    exact f.injective (congrArg (fun p : Site X × Bool => p.1.2) he)

theorem real (d : Bool) (f : Fin (2*r+1) ↪ X) :
    Realizes (side r d) (univ.map (obs d f)) := by
  let A := univ.image (fun i : Fin r => f (odd i))
  have small : A.card ≤ r := card_image_le.trans (by simp)
  refine ⟨row d A,⟨A,small,rfl⟩,?_⟩
  intro x y h
  obtain ⟨i,_,he⟩ := mem_map.mp h
  change ((d, f i), letter i) = (x,y) at he
  cases he
  have mem : f i ∈ A ↔ i.val % 2 ≠ 0 := by
    constructor
    · intro hi
      obtain ⟨j,_,hj⟩ := mem_image.mp hi
      have hji := congrArg Fin.val (f.injective hj)
      dsimp [odd] at hji
      omega
    · intro hi
      exact mem_image.mpr ⟨⟨i.val / 2,by omega⟩,mem_univ _,
        congrArg f (Fin.ext (by dsimp [odd]; omega))⟩
  simp [row,letter,mem]

def Works (d : Bool) (g : Sample X → Site X → Bool)
    (f : Fin (2*r+1) ↪ X) (W : Finset (Fin (2*r+1))) : Prop :=
  ∀ i, g (W.map (obs d f)) (d,f i) = letter i

/-- If a fixed set of retained positions decodes every ordered realization
of the alternating pattern, it hits every pair of consecutive positions. -/
theorem hit {d : Bool} {g : Sample X → Site X → Bool}
    {f : Fin (2*r+3) ↪ X} {W : Finset (Fin (2*r+1))}
    (ok : ∀ e : Fin (2*r+1) ↪o Fin (2*r+3), Works d g (e.toEmbedding.trans f) W)
    (t : ℕ) (ht : t < 2*r) : ∃ i ∈ W, i.val = t ∨ i.val = t+1 := by
  let a := skip (2*r+1) t
  let b := skip (2*r+1) (t+2)
  let i : Fin (2*r+1) := ⟨t,by omega⟩
  let j : Fin (2*r+1) := ⟨t+1,by omega⟩
  have eq : a i = b j := by
    apply Fin.ext
    change (if t < t then t else t+1) = if t+1 < t+2 then t+1 else t+1+1
    split_ifs <;> omega
  by_contra! miss
  have same : W.map (obs d (a.toEmbedding.trans f)) =
      W.map (obs d (b.toEmbedding.trans f)) := by
    rw [map_eq_image,map_eq_image]
    apply Finset.image_congr
    intro x hx
    have xx : a x = b x := by
      have := miss x hx
      apply Fin.ext
      change (if x.val < t then x.val else x.val+1) =
        if x.val < t+2 then x.val else x.val+1
      split_ifs <;> omega
    change ((d,f (a x)), letter x) = ((d,f (b x)), letter x)
    rw [xx]
  have h := ok a i
  rw [same, show (a.toEmbedding.trans f) i = (b.toEmbedding.trans f) j
    from congrArg f eq, ok b j] at h
  simp only [letter,decide_eq_decide,i,j] at h
  omega

end Alternating

end PairHoles

namespace PairHoles

open Finset
open scoped Classical

namespace Alternating

variable {r : ℕ} {X : Type}

def lowSite (f : Fin (2*r+3) ↪ X) (j : Fin (r+1)) : X :=
  f ⟨2*j.val+1,by omega⟩

theorem low_inj (f : Fin (2*r+3) ↪ X) :
    Function.Injective (lowSite f) := by
  intro i j he
  have e := congrArg Fin.val (f.injective he)
  dsimp at e
  omega

theorem low_gap (f : Fin (2*r+3) ↪ X) (j : Fin (r+1)) :
    f (gap j (even j)) = lowSite f j := by
  apply congrArg f
  apply Fin.ext
  change (if 2*j.val < 2*j.val then 2*j.val else
    if 2*j.val = 2*j.val then 2*j.val+1 else 2*j.val+2) = 2*j.val+1
  simp

theorem off_gap (f : Fin (2*r+3) ↪ X) (j : Fin (r+1)) (i : Fin r) :
    ∃ u, u ≠ j ∧ f (gap j (odd i)) = lowSite f u := by
  let u : Fin (r+1) := ⟨if i.val < j.val then i.val else i.val+1,by split <;> omega⟩
  refine ⟨u, ?_, ?_⟩
  · intro e
    have h := congrArg Fin.val e
    dsimp [u] at h
    split at h <;> omega
  · apply congrArg f
    apply Fin.ext
    change (if 2*i.val+1 < 2*j.val then 2*i.val+1 else
      if 2*i.val+1 = 2*j.val then 2*i.val+1+1 else 2*i.val+1+2) = 2*u.val+1
    dsimp only [u]
    split_ifs <;> omega

/-- A common alternating key cannot also decode the sample of r+1
negative sites between the positive sites from an exact r-element key. -/
theorem missed [Fintype X] {g : Sample X → Site X → Bool}
    {f : Fin (2*r+3) ↪ X} {W : Finset (Fin (2*r+1))}
    (ok : ∀ e : Fin (2*r+1) ↪o Fin (2*r+3), Works false g (e.toEmbedding.trans f) W)
    (hw : W = univ.image odd) (size : W.card = r) :
    ∃ S, Realizes (family r) S ∧ S.card = r+1 ∧ ∀ T ∈ S.powersetCard r, ¬Fits (g T) S := by
  let U := univ.image (lowSite f)
  let S := zeros U ∅
  have len : S.card = r+1 := by
    rw [zeros_card, card_image_of_injective _ (low_inj f)]
    simp
  have inside (i) : left (lowSite f i) ∈ S :=
    mem_union_left _ (mem_image_of_mem _ (mem_image_of_mem _ (mem_univ i)))
  refine ⟨S,real_zeros (.inr (by simp)), len, ?_⟩
  intro T ht fit
  obtain ⟨sub,count⟩ := mem_powersetCard.mp ht
  obtain ⟨j,hj⟩ : ∃ j, left (lowSite f j) ∉ T := by
    by_contra! full
    have rev : S ⊆ T := by
      intro z hz
      rcases mem_union.mp hz with h | h
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact full i
      · simp at h
    have := card_le_card rev
    omega
  let D := S.erase (left (lowSite f j))
  have dSize : D.card = r := by
    rw [Finset.card_erase_of_mem (inside j),len,Nat.add_sub_cancel]
  have td : T = D := eq_of_subset_of_card_le
    (fun z hz => mem_erase.mpr ⟨by rintro rfl; contradiction, sub hz⟩) (dSize.trans count.symm).le
  let gapped := (gap j).toEmbedding.trans f
  have kd : W.map (obs false gapped) = D := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_map,size,dSize])
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
    rw [hw] at hi
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    obtain ⟨u,ne,eq⟩ := off_gap f j i
    have id : obs false gapped (odd i) = left (lowSite f u) := by
      change ((false,f (gap j (odd i))),letter (odd i)) = _
      rw [eq]
      simp [left,letter,odd]
    rw [id]
    exact mem_erase.mpr ⟨fun he => ne (low_inj f (congrArg (fun p : Site X × Bool => p.1.2) he)),
      inside u⟩
  have forced := ok (gap j) (even j)
  change g (W.map (obs false gapped)) (false,f (gap j (even j))) = letter (even j) at forced
  have bit := fit (false,lowSite f j) false (inside j)
  rw [kd,← td,low_gap,bit] at forced
  simp [letter,even] at forced

end Alternating

end PairHoles

namespace PairHoles

open Finset
open scoped Classical

/-- On a long ordered subsequence every decoder using at most r sites
on the alternating level must spend r sites, and then on the left side some realizable
sample on r+1 negative sites cannot be decoded at exact length r. -/
theorem alternating_test (r : ℕ) :
    ∃ N : ℕ, ∀ (X : Type) [Fintype X], N ≤ Fintype.card X →
      ∀ (d : Bool), ∀ k ≤ r, ∀ g : Sample X → Site X → Bool,
        (∀ S, Realizes (side r d) S → S.card = 2*r+1 →
          ∃ T ⊆ S, T.card ≤ k ∧ Fits (g T) S) →
        k = r ∧ (d = false → ∃ S, Realizes (family r) S ∧ S.card = r+1 ∧
          ∀ T ∈ S.powersetCard r, ¬ Fits (g T) S) := by
  classical
  obtain ⟨N,uniform⟩ := PairRamsey.uniform_choice (2*r+1) (2*r+3) (Finset (Fin (2*r+1)))
  refine ⟨N, ?_⟩
  intro X _ room d k bound g solves
  obtain ⟨f,W,ok⟩ := uniform X room
    (fun e W => W.card ≤ k ∧ Alternating.Works d g e W) (by
      intro e
      obtain ⟨T,hT,len,fit⟩ := solves _ (Alternating.real d e) (by rw [card_map]; simp)
      obtain ⟨W,_,rfl⟩ := PairAvoid.lift_sub _ hT
      rw [card_map] at len
      refine ⟨W,len,?_⟩
      intro i
      exact fit _ _ (mem_map_of_mem (Alternating.obs d e) (mem_univ i)))
  have small := (ok (Alternating.skip _ 0)).1
  have works := fun e => (ok e).2
  obtain ⟨hw,sz⟩ := Alternating.path (small.trans bound) (Alternating.hit works)
  refine ⟨by omega,?_⟩
  rintro rfl
  exact Alternating.missed works hw sz

/-- Sharp unrestricted lower bounds for both choices of key length. -/
theorem lower (r : ℕ) :
    ∃ N : ℕ, ∀ (X : Type) [Fintype X], N ≤ Fintype.card X → ∀ k,
      (∀ b a, Short (side (X := X) r b) k a → r ≤ k) ∧
      (∀ a, Exact (family (X := X) r) k a → r+1 ≤ k) := by
  obtain ⟨N,test⟩ := alternating_test r
  refine ⟨N,?_⟩
  intro X _ h k
  constructor
  · rintro d a ⟨g,solve⟩
    by_contra! lt
    have fail := test X h d k lt.le g (fun S real _ => by
      obtain ⟨T,t,size,ok,_⟩ := solve S real
      exact ⟨T,t,size,ok⟩)
    exact lt.ne fail.1
  · rintro a ⟨g,solve⟩
    by_contra! lt
    obtain ⟨eq,miss⟩ := test X h false k (by omega) g (fun S real size => by
      obtain ⟨w,hw,fit⟩ := real
      obtain ⟨T,t,ok,_⟩ := solve S ⟨w,⟨false,hw⟩,fit⟩ (by omega)
      obtain ⟨sub,count⟩ := mem_powersetCard.mp t
      exact ⟨T,sub,count.le,ok⟩)
    obtain ⟨S,real,len,bad⟩ := miss rfl
    subst k
    obtain ⟨T,t,ok,_⟩ := solve S real (by omega)
    exact bad T t ok

end PairHoles
