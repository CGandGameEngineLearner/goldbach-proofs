import Mathlib

namespace PI8EProofPI8Reduction
open Finset
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X]
abbrev Y (X : Type) := Finset (X × Bool)
abbrev F (X : Type) := X → Bool
abbrev Tab (X : Type) := Y X → F X → ℝ
abbrev fits (s : Y X) (h : F X) := ∀ z ∈ s, h z.1 = z.2
abbrev realS (H : Set (F X)) (s : Y X) := ∃ h ∈ H, fits s h
def W (H : Set (F X)) (k : ℕ) (w : Tab X) : Prop :=
  (∀ U h, 0 ≤ w U h) ∧ (∀ U, ∑ h, w U h = 1) ∧
  ∀ s, realS H s → (1:ℝ) ≤ ∑ U ∈ s.powerset.filter (fun U => U.card ≤ k),
    ∑ h, if fits s h then w U h else 0

variable {H : Set (F X)} {k : ℕ}
end
end PI8EProofPI8Reduction
namespace PI8EProofPI8Core
open Finset
open scoped Classical

variable {S T G : Type}
variable (hit : S → T → G → Prop) (ok : T → G → Prop)
def covers (A : Finset S) (D : T → G) :=
  (∀ t, ok t (D t)) ∧ ∀ s ∈ A, ∃ t, hit s t (D t)

def privateRow (A : Finset S) (D : T → G) (t : T) (s : S) :=
  s ∈ A ∧ hit s t (D t) ∧ ∀ u, hit s u (D u) → u = t

variable [DecidableEq S]

/-- Each possible single-message repair of the omitted row destroys a private row. -/
theorem privateBlock (A : Finset S) (s : S) (D : T → G)
    (bad : ¬ ∃ D, covers hit ok A D)
    (near : covers hit ok (A.erase s) D)
    (t : T) (g : G) (leg : ok t g) (fixes : hit s t g) :
    ∃ u, privateRow hit (A.erase s) D t u ∧ ¬ hit u t g := by
  classical
  by_contra! h
  let E := Function.update D t g
  have newt : E t = g := Function.update_self _ _ _
  have other (v : T) (hv : v ≠ t) : E v = D v := Function.update_of_ne hv _ _
  apply bad
  refine ⟨E, ?_, ?_⟩
  · intro v
    by_cases he : v = t
    · subst v
      rwa [newt]
    · rw [other v he]
      exact near.1 v
  · intro u hu
    by_cases e : u = s
    · subst u
      exact ⟨t,by rwa [newt]⟩
    have he := mem_erase.mpr ⟨e,hu⟩
    by_cases alt : ∃ v, v ≠ t ∧ hit u v (D v)
    · obtain ⟨v,hv,hv'⟩ := alt
      exact ⟨v,by rwa [other v hv]⟩
    have only (v : T) (hv : hit u v (D v)) : v = t := by
      by_contra ne
      exact alt ⟨v,ne,hv⟩
    obtain ⟨v,hv⟩ := near.2 u he
    have eq := only v hv
    subst v
    exact ⟨t,by rw [newt]; exact h u ⟨he,hv,only⟩⟩

/-- Any finite collection of active messages of a deleted row costs
    at least that many *distinct* other rows. -/
theorem privateCount (A : Finset S) (s : S) (hs : s ∈ A) (D : T → G)
    (bad : ¬ ∃ D, covers hit ok A D)
    (near : covers hit ok (A.erase s) D)
    (B : Finset T) (active : ∀ t ∈ B, ∃ g, ok t g ∧ hit s t g) :
    B.card + 1 ≤ A.card := by
  classical
  have pick (t : ↥B) : ∃ u, privateRow hit (A.erase s) D t.val u := by
    obtain ⟨g,hg,hg'⟩ := active t t.property
    obtain ⟨u,hu,_⟩ := privateBlock hit ok A s D bad near t g hg hg'
    exact ⟨u,hu⟩
  choose f hf using pick
  let map : ↥B → ↥(A.erase s) := fun t => ⟨f t,(hf t).1⟩
  have inj : Function.Injective map := by
    intro t v eq
    have ef : f t = f v := congrArg Subtype.val eq
    apply Subtype.ext
    exact (hf v).2.2 t.val (ef ▸ (hf t).2.1)
  have card := Fintype.card_le_of_injective map inj
  rw [Fintype.card_coe, Fintype.card_coe, card_erase_of_mem hs] at card
  have pos := Finset.card_pos.mpr ⟨s,hs⟩
  omega

end PI8EProofPI8Core
namespace PI8EProofPI8Expansion
open Finset PI8EProofPI8Reduction PI8EProofPI8Core
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {H : Set (F X)} {k r : ℕ}

def allowed (H : Set (F X)) (k r : ℕ) (t : Y X) (g : F X) :=
  t.card = r → realS H t → fits t g ∧
    ∃ U ⊆ t, U.card ≤ k ∧ ∃ h, (∃ w, W H k w ∧ 0 < w U h) ∧
      ∀ x, (∀ y : Bool, (x,y) ∉ t) → g x = h x
def hits (r : ℕ) (s t : Y X) (g : F X) := t.card = r ∧ t ⊆ s ∧ fits s g

theorem short {s : Y X} (hs : realS H s) {w} (hw : W H k w) :
    ∃ U ⊆ s, U.card ≤ k ∧ ∃ h, 0 < w U h ∧ fits s h := by
  by_contra! hh
  have hle := hw.2.2 s hs
  have he : (∑ U ∈ s.powerset.filter (fun U => U.card ≤ k),
      ∑ g, if fits s g then w U g else 0) = 0 := by
    apply sum_eq_zero
    intro U hU
    obtain ⟨hu,hk⟩ := mem_filter.mp hU
    apply sum_eq_zero
    intro g _
    split
    next hg =>
      apply le_antisymm _ (hw.1 U g)
      exact le_of_not_gt (fun hp => hh U (mem_powerset.mp hu) hk g hp hg)
    next => rfl
  linarith

theorem expansion {s : Y X} (hs : realS H s) (hw : ∃ w, W H k w)
    (kr : k ≤ r) (rs : r ≤ s.card)
    (A : Finset (Y X)) (ha : s ∈ A) (D : Y X → F X)
    (bad : ¬ ∃ D, covers (hits r) (allowed H k r) A D)
    (near : covers (hits r) (allowed H k r) (A.erase s) D) :
    (s.card-k).choose (r-k) + 1 ≤ A.card := by
  obtain ⟨w,hw⟩ := hw
  obtain ⟨U,hu,uk,g,hp,hg⟩ := short hs hw
  let P := powersetCard (r-U.card) (s \ U)
  let B := P.image (fun v => U ∪ v)
  have active : ∀ t ∈ B, ∃ f, allowed H k r t f ∧ hits r s t f := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    obtain ⟨sub,cv⟩ := mem_powersetCard.mp hv
    have ss : U ∪ v ⊆ s := union_subset hu (sub.trans sdiff_subset)
    have dj : Disjoint U v := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (sub hy)).2 hx
    refine ⟨g,fun _ _ => ⟨fun z hz => hg z (ss hz), U,subset_union_left,uk,
      g,⟨w,hw,hp⟩,fun _ _ => rfl⟩,?_,ss,hg⟩
    rw [card_union_of_disjoint dj,cv]
    omega
  have inj : Set.InjOn (fun v => U ∪ v) (P : Set (Y X)) := by
    intro v hv z hz e
    change U ∪ v = U ∪ z at e
    have sv := (mem_powersetCard.mp hv).1
    have sz := (mem_powersetCard.mp hz).1
    ext x
    by_cases h : x ∈ U
    · exact ⟨fun h' => False.elim ((mem_sdiff.mp (sv h')).2 h),
        fun h' => False.elim ((mem_sdiff.mp (sz h')).2 h)⟩
    · have eq : x ∈ U ∪ v ↔ x ∈ U ∪ z := by rw [e]
      simpa [h] using eq
  have c := privateCount (hits r) (allowed H k r) A s ha D bad near B active
  unfold B P at c
  rw [card_image_of_injOn inj,card_powersetCard,card_sdiff_of_subset hu] at c
  refine le_trans (Nat.add_le_add_right ?_ 1) c
  have eq (n : ℕ) (hn : n ≤ r) : (s.card-n).choose (r-n) =
      (s.card-n).choose (s.card-r) := by
    rw [← Nat.choose_symm (show r-n ≤ s.card-n by omega)]
    congr 1
    omega
  rw [eq k kr,eq U.card (uk.trans kr)]
  exact Nat.choose_le_choose _ (by omega)

end
end PI8EProofPI8Expansion

set_option maxHeartbeats 1900000 in
theorem Conjectures.SampleCompression.PrivateRowExpansion : (by
  classical
  exact ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (k : ℕ),
    let Y := Finset (X × Bool)
    let F := X → Bool
    let fit := fun (s : Y) (h : F) => ∀ z ∈ s, h z.1 = z.2
    let real := fun s : Y => ∃ h ∈ H, fit s h
    let W := fun w : Y → F → ℝ =>
      (∀ U h, 0 ≤ w U h) ∧ (∀ U, ∑ h, w U h = 1) ∧
      ∀ s, real s → (1:ℝ) ≤ ∑ U ∈ s.powerset.filter (fun U => U.card ≤ k),
        ∑ h, if fit s h then w U h else 0
    ∀ (s : Y), real s → (∃ w, W w) → ∀ r : ℕ, k ≤ r → r ≤ s.card →
      let ok := fun (t : Y) (g : F) => t.card = r → real t → fit t g ∧
        ∃ U ⊆ t, U.card ≤ k ∧ ∃ h, (∃ w, W w ∧ 0 < w U h) ∧
          ∀ x, (∀ y : Bool, (x,y) ∉ t) → g x = h x
      let covers := fun (A : Finset Y) (D : Y → F) =>
        (∀ t, ok t (D t)) ∧ ∀ u ∈ A, ∃ t, t.card = r ∧ t ⊆ u ∧ fit u (D t)
      ∀ (A : Finset Y), s ∈ A → ∀ D : Y → F, (¬∃ D, covers A D) →
        covers (A.erase s) D → (s.card-k).choose (r-k) + 1 ≤ A.card) := by
  classical
  intro X ix H k
  dsimp only
  intro s hs hw r hk hr A ha D bad near
  exact PI8EProofPI8Expansion.expansion (H:=H) (k:=k) (r:=r) hs hw hk hr A ha D bad near
