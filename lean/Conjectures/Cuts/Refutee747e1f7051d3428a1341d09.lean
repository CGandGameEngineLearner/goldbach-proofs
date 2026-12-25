import Mathlib

/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE.
Adapted from mjkang-estrella, Left to Solve, proofs/mo-210811.lean
https://lefttosolve.com/r/126576 and the statement by petepp2.
Changes here prove the exact rational version of MathOverflow 210811.
We impose equality on the size parameters and carry an upper bound on
toughness through edge minimization. For reciprocal toughness below two,
we use a split graph in place of a complete graph.
-/

namespace RationalTough


/-- The number of connected components after deleting the vertex set `S`. -/
noncomputable def comps {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  Nat.card (G.induce ((S : Set (Fin n))ᶜ)).ConnectedComponent

/-- `G` is `t`-tough. -/
def Tough {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℝ) : Prop :=
  ∀ S : Finset (Fin n), 2 ≤ comps G S → t * comps G S ≤ S.card

/-- `G` is minimally `t`-tough. -/
def MinTough {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℝ) : Prop :=
  Tough G t ∧ ∀ e ∈ G.edgeSet, ¬ Tough (G.deleteEdges {e}) t


open SimpleGraph Finset
noncomputable section
open scoped Classical

/-!
For reciprocal toughness r at least two, we use the two-sided incidence
construction of mjkang-estrella. Units have a cycle of length-two paths and
further length-two paths to a center. The exact cuts below rule out a leaf
even after minimization and witness the sharp upper bound on toughness.
-/

section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {k : ℕ}

def Respect (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) {α : Type} (c : Fin n → α) :=
  ∀ ⦃u v⦄, u ∉ S → v ∉ S → G.Adj u v → c u = c v

def palette (S : Finset (Fin n)) {α : Type} [DecidableEq α] (c : Fin n → α) :=
  (univ \ S).image c

theorem palette_le {α : Type} [DecidableEq α] {c : Fin n → α} (hc : Respect G S c) :
    (palette S c).card ≤ comps G S := by
  let U := ((S : Set (Fin n))ᶜ)
  let H := G.induce U
  let f : U → ↥(palette S c) := fun v =>
    ⟨c v, mem_image.mpr ⟨v, mem_sdiff.mpr ⟨mem_univ _, v.property⟩, rfl⟩⟩
  have hf : ∀ u v : U, H.Reachable u v → f u = f v := by
    intro u v huv
    obtain ⟨p⟩ := huv
    induction p with
    | nil => rfl
    | @cons a b d h p ih =>
      exact (show f a = f b from Subtype.ext (hc a.property b.property h)).trans ih
  let g : H.ConnectedComponent → ↥(palette S c) := Quot.lift f hf
  have hsur : Function.Surjective g := by
    rintro ⟨a, ha⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    exact ⟨H.connectedComponentMk ⟨v,(mem_sdiff.mp hv).2⟩, rfl⟩
  simpa only [comps, Nat.card_eq_fintype_card, Fintype.card_coe] using
    (Nat.card_le_card_of_surjective g hsur)

theorem coloring_exists (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    ∃ c : Fin n → Fin n, Respect G S c ∧ (palette S c).card = comps G S := by
  let U := ((S : Set (Fin n))ᶜ)
  let H := G.induce U
  let rep : H.ConnectedComponent → U := Quot.out
  have hrep (x : H.ConnectedComponent) : H.connectedComponentMk (rep x) = x :=
    Quot.out_eq x
  let c : Fin n → Fin n := fun v =>
    if h : v ∈ U then rep (H.connectedComponentMk ⟨v,h⟩) else v
  have hc (u : U) : c u = (rep (H.connectedComponentMk u)).val := by
    simp only [c, dif_pos u.property]
  have h : Respect G S c := by
    intro a b ha hb hab
    let u : U := ⟨a,ha⟩
    let v : U := ⟨b,hb⟩
    change c u = c v
    rw [hc,hc,ConnectedComponent.connectedComponentMk_eq_of_adj
      (show H.Adj u v from hab)]
  refine ⟨c,h,le_antisymm (palette_le h) ?_⟩
  let g : H.ConnectedComponent → ↥(palette S c) := fun a =>
    ⟨c (rep a), mem_image.mpr ⟨rep a, mem_sdiff.mpr ⟨mem_univ _, (rep a).property⟩, rfl⟩⟩
  have hi : Function.Injective g := by
    intro a b e
    have eq : c (rep a) = c (rep b) := congrArg Subtype.val e
    rw [hc,hc,hrep,hrep] at eq
    exact (hrep a).symm.trans ((congrArg H.connectedComponentMk
      (show rep a = rep b from Subtype.ext eq)).trans (hrep b))
  simpa only [comps, Nat.card_eq_fintype_card, Fintype.card_coe] using
    (Nat.card_le_card_of_injective g hi)

variable {V W A B : Type}

def wt (P : Prop) : ℝ := if P then 1 else 0
@[simp] theorem wt_true : wt True = 1 := if_pos trivial
@[simp] theorem wt_false : wt False = 0 := if_neg id
theorem wt_pos {P : Prop} (h : P) : wt P = 1 := if_pos h
theorem wt_neg {P : Prop} (h : ¬P) : wt P = 0 := if_neg h
theorem wt_nonneg (P : Prop) : 0 ≤ wt P := by unfold wt; split <;> norm_num
theorem wt_le (P : Prop) : wt P ≤ 1 := by unfold wt; split <;> norm_num

def count [Fintype V] (S : V → Prop) : ℝ := ∑ v, wt (S v)

def ink [Fintype V] (S : V → Prop) (c : V → A) : Finset A :=
  (univ.filter fun v => ¬ S v).image c

@[simp] theorem mem_ink [Fintype V] {S : V → Prop} {c : V → A} {a : A} :
    a ∈ ink S c ↔ ∃ v, ¬ S v ∧ c v = a := by simp [ink]

theorem count_eq [Fintype V] (S : V → Prop) :
    count S = ((univ.filter S).card : ℝ) := by
  unfold count wt
  rw [sum_boole]

theorem count_ge [Fintype V] {S : V → Prop} {v : V} (hv : S v) : 1 ≤ count S := by
  rw [count_eq, Nat.one_le_cast]
  exact card_pos.mpr ⟨v,by simp [hv]⟩

theorem count_nn [Fintype V] (S : V → Prop) : 0 ≤ count S :=
  sum_nonneg fun _ _ => wt_nonneg _

def Fits (L : V → V → Prop) (S : V → Prop) (c : V → A) :=
  ∀ ⦃x y⦄, ¬S x → ¬S y → L x y → c x = c y

def Sound [Fintype V] (r : ℝ) (L : V → V → Prop) :=
  ∀ (S : V → Prop) {A : Type} (c : V → A), Fits L S c →
    ((ink S c).card : ℝ) ≤ max 1 (r * count S)

theorem sound_move [Fintype V] [Fintype W] {r : ℝ} {L : W → W → Prop}
    (e : V ≃ W) (h : Sound r L) : Sound r (fun x y => L (e x) (e y)) := by
  intro S A c hc
  have h' := h (S ∘ e.symm) (c ∘ e.symm) (by
    intro x y hx hy hxy
    exact hc hx hy (by simpa using hxy))
  have hi : ink (S ∘ e.symm) (c ∘ e.symm) = ink S c := by
    ext a
    rw [mem_ink,mem_ink]
    exact ⟨fun ⟨v,hv,hc'⟩ => ⟨e.symm v,hv,hc'⟩,
      fun ⟨v,hv,hc'⟩ => ⟨e v,by simpa,by simpa⟩⟩
  have hs : count (S ∘ e.symm) = count S := e.symm.sum_comp fun x => wt (S x)
  rwa [hi,hs] at h'

theorem tough_equiv {r : ℝ} (hr : 0 < r) :
    Tough G (1/r) ↔ Sound r G.Adj := by
  constructor
  · intro h P A c hc
    let T := univ.filter P
    have hd : Respect G T c := by
      intro a b ha hb hab
      exact hc (by simpa [T] using ha) (by simpa [T] using hb) hab
    have hi : ink P c = palette T c := by
      apply congrArg (fun s : Finset _ => s.image c)
      ext x
      simp [T]
    rw [hi,count_eq]
    refine le_trans (Nat.cast_le.mpr (palette_le hd)) ?_
    by_cases hs : 2 ≤ comps G T
    · have hn := h T hs
      rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hr,mul_comm] at hn
      exact le_max_of_le_right hn
    · exact le_max_of_le_left (Nat.cast_le_one.mpr (by omega))
  · intro h T hT
    obtain ⟨c,hc,he⟩ := coloring_exists G T
    have h' := h (fun v => v ∈ T) c hc
    have hi : ink (fun v => v ∈ T) c = palette T c := by
      ext a; rw [mem_ink]; simp [palette]
    have hw : count (fun v => v ∈ T) = (T.card : ℝ) := by
      rw [count_eq]; congr 2; ext; simp
    rw [hi,hw,he] at h'
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hr,mul_comm]
    exact (le_max_iff.mp h').resolve_left (by exact_mod_cast show ¬ comps G T ≤ 1 by omega)


def Sharp [Fintype V] (r : ℝ) (L : V → V → Prop) :=
  ∀ z : ℝ, 0 < z → z < r → ¬ Sound z L

def Counter (r : ℝ) := ∃ (n : ℕ), 2 ≤ n ∧ ∃ (G : SimpleGraph (Fin n))
    (_ : DecidableRel G.Adj), MinTough G (1/r) ∧ (∀ s : ℝ, 1/r < s → ¬ Tough G s) ∧ ∀ v, G.degree v ≠ 1

theorem minimize [Fintype V] {r : ℝ} {L : V → V → Prop} (hr : 0 < r)
    (hn : 2 ≤ Fintype.card V) (h : Sound r L) (htop : Sharp r L)
    (hdeg : ∀ H : SimpleGraph V, (∀ ⦃x y⦄, H.Adj x y → L x y ∨ L y x) →
      Sound r H.Adj → ∀ x, ¬ ∃! y, H.Adj x y) : Counter r := by
  let e := Fintype.equivFin V
  let F := fromRel (fun x y => L (e.symm x) (e.symm y))
  have ht : Tough F (1/r) := by
    apply (tough_equiv hr).mpr
    intro S A c hc
    apply sound_move e.symm h S c
    intro x y hx hy hxy
    by_cases he : x = y
    · rw [he]
    exact hc hx hy ((fromRel_adj _ _ _).mpr ⟨he,.inl hxy⟩)
  let U := {G : SimpleGraph (Fin (Fintype.card V)) | G ≤ F ∧ Tough G (1/r)}
  obtain ⟨G,⟨hG,hT⟩,hm⟩ := Set.Finite.exists_minimalFor id U
    (Set.toFinite _) ⟨F,le_rfl,ht⟩
  refine ⟨_,hn,G,inferInstance,⟨hT,?_⟩,?_,?_⟩
  · rintro ⟨x,y⟩ hxy he
    have hs : G ≤ G.deleteEdges {s(x,y)} :=
      hm ⟨le_trans (deleteEdges_le _) hG,he⟩ (deleteEdges_le _)
    exact (deleteEdges_adj.mp (hs (G.mem_edgeSet.mp hxy))).2 rfl
  · intro s hs hsG
    have hs0 : 0 < s := lt_trans (by positivity : 0 < 1/r) hs
    have hz : 0 < 1/s := by positivity
    have hz' : 1/s < r := by
      rw [div_lt_iff₀ hs0, mul_comm]
      exact (div_lt_iff₀ hr).mp hs
    have hh : Sound (1/s) G.Adj := (tough_equiv hz).mp (by simpa using hsG)
    apply htop _ hz hz'
    intro S A c hc
    apply sound_move e hh S c
    intro x y hx hy hxy
    obtain ⟨_,hxy'⟩ := (fromRel_adj _ _ _).mp (hG hxy)
    simp only [Equiv.symm_apply_apply] at hxy'
    rcases hxy' with he | he
    · exact hc hx hy he
    · exact (hc hy hx he).symm
  · intro v hv
    obtain ⟨y,hy,hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
    refine hdeg (G.comap e) ?_ (sound_move e ((tough_equiv hr).mp hT)) (e.symm v) ?_
    · intro x y hxy
      have hu' := ((fromRel_adj _ _ _).mp (hG hxy)).2
      simpa using hu'
    · refine ⟨e.symm y,?_,?_⟩
      · change G.Adj (e (e.symm v)) (e (e.symm y)); simpa
      · intro z hz
        change G.Adj (e (e.symm v)) (e z) at hz
        apply e.injective
        simpa using hu _ (by simpa using hz : G.Adj v (e z))

def Tight [Fintype V] (r : ℝ) (L : V → V → Prop) (S : V → Prop) :=
  2 ≤ count S ∧ ∃ (A : Type) (c : V → A), Fits L S c ∧
      r * count S ≤ ((ink S c).card : ℝ)

theorem Tight.no_leaf [Fintype V] {r : ℝ} {L : V → V → Prop} {S : V → Prop}
    {H : SimpleGraph V} (hr : 2 ≤ r) (h : Tight r L S)
    (hle : ∀ ⦃x y⦄, H.Adj x y → L x y ∨ L y x)
    (hs : Sound r H.Adj) {v u : V} (hu : ∀ y, H.Adj v y → y = u)
    (hv : S v) : False := by
  obtain ⟨hS,A,c,hc,hgt⟩ := h
  let T := fun x => S x ∧ x ≠ v
  let d := fun x => if x = v then c u else c x
  have hcnt : count S = count T + 1 := by
    have eq : ∀ x, wt (S x) = wt (T x) + (if v = x then 1 else 0 : ℝ) := by
      intro x
      by_cases eq : x = v
      · subst x; simp [T,hv]
      · simp [T,eq,Ne.symm eq]
    unfold count
    simp_rw [eq]
    rw [sum_add_distrib]
    simp
  have hf : Fits H.Adj T d := by
    intro x y hx hy hxy
    by_cases h₁ : x = v
    · subst x
      simp [d,hu y hxy]
    by_cases h₂ : y = v
    · subst y
      simp [d,hu x hxy.symm]
    have nx : ¬S x := fun h' => hx ⟨h',h₁⟩
    have ny : ¬S y := fun h' => hy ⟨h',h₂⟩
    simp only [d,if_neg h₁,if_neg h₂]
    rcases hle hxy with h|h
    · exact hc nx ny h
    · exact (hc ny nx h).symm
  have sub : ink S c ⊆ ink T d := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_ink.mp hx
    exact mem_ink.mpr ⟨z,fun h' => hz h'.1,if_neg (by rintro rfl; contradiction)⟩
  have h' := hs T d hf
  rw [max_eq_right (show 1 ≤ r * count T by nlinarith)] at h'
  have hh : ((ink S c).card : ℝ) ≤ (ink T d).card := Nat.cast_le.mpr (card_le_card sub)
  nlinarith

theorem Tight.isolated [Fintype V] {r : ℝ} {L : V → V → Prop} {S : V → Prop}
    {H : SimpleGraph V} (hr : 2 ≤ r) (h : Tight r L S)
    (hle : ∀ ⦃x y⦄, H.Adj x y → L x y ∨ L y x)
    (hs : Sound r H.Adj) {v u w : V} (hu : ∀ y, H.Adj v y → y = u)
    (hv : ¬S v) (hd : S u) (hw : ¬S w) (hne : w ≠ v) (he : L v w) : False := by
  obtain ⟨hS,A,c,hc,hgt⟩ := h
  let d : V → Option A := fun x => if x = v then none else some (c x)
  have hf : Fits H.Adj S d := by
    intro x y hx hy hxy
    have ex : x ≠ v := by rintro rfl; exact hy ((hu y hxy).symm ▸ hd)
    have ey : y ≠ v := by rintro rfl; exact hx ((hu x hxy.symm).symm ▸ hd)
    simp only [d,if_neg ex,if_neg ey,Option.some.injEq]
    rcases hle hxy with h|h
    · exact hc hx hy h
    · exact (hc hy hx h).symm
  have sub : insert none ((ink S c).image some) ⊆ ink S d := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact mem_ink.mpr ⟨v,hv,if_pos rfl⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_ink.mp ha
    by_cases e : z = v
    · subst z; exact mem_ink.mpr ⟨w,hw,by simp [d,hne,hc hv hw he]⟩
    exact mem_ink.mpr ⟨z,hz,if_neg e⟩
  have h' := hs S d hf
  rw [max_eq_right (show 1 ≤ r * count S by nlinarith)] at h'
  have hk := card_le_card sub
  rw [card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective A)] at hk
  exact (not_lt.mpr ((show ((ink S c).card : ℝ) + 1 ≤ (ink S d).card by
    exact_mod_cast hk).trans h')) (by linarith)

end

/-! ## Adding vertices of degree two

A net specifies the core relation and the endpoints of each added path.
The endpoints are already adjacent. A surviving path interior contributes
a new component precisely when both endpoints are removed. The price of a
core cut subtracts these isolated vertices from the budget r times its size.
-/

section
variable {V P A B : Type}

structure Net (V P : Type) where
  L : V → V → Prop
  a : P → V
  b : P → V
  linked : ∀ p, L (a p) (b p)

namespace Net
variable (G : Net V P)

def arc : V ⊕ P → V ⊕ P → Prop
  | .inl x, .inl y => G.L x y
  | .inr p, .inl x => x = G.a p ∨ x = G.b p
  | _, _ => False

def closed (S : V → Prop) (p : P) := S (G.a p) ∧ S (G.b p)

variable [Fintype V] [Fintype P]

def price (r : ℝ) (S : V → Prop) := r * count S - count (G.closed S)

def Valid (r : ℝ) :=
  ∀ (S : V → Prop) {A : Type} (c : V → A), Fits G.L S c →
    ((ink S c).card : ℝ) + count (G.closed S) ≤ max 1 (r * count S)

def Pay (r : ℝ) (S : V → Prop) :=
  2 ≤ count S ∧ ∃ (A : Type) (c : V → A), Fits G.L S c ∧
    G.price r S ≤ ((ink S c).card : ℝ)

theorem sound {r : ℝ} (hr : 2 ≤ r) (h : G.Valid r) : Sound r G.arc := by
  intro S A c hc
  let T := S ∘ Sum.inl
  let d := c ∘ Sum.inl
  let M := univ.filter (G.closed T)
  have hf : Fits G.L T d := fun _ _ hx hy hxy => hc hx hy hxy
  have sub : ink S c ⊆ ink T d ∪ M.image (c ∘ Sum.inr) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_ink.mp hx
    cases v with
    | inl y => exact mem_union_left _ (mem_ink.mpr ⟨y,hv,rfl⟩)
    | inr p =>
      by_cases h₁ : T (G.a p)
      · by_cases h₂ : T (G.b p)
        · exact mem_union_right _ (mem_image.mpr ⟨p,mem_filter.mpr
            ⟨mem_univ _,h₁,h₂⟩,rfl⟩)
        · exact mem_union_left _ (mem_ink.mpr ⟨G.b p,h₂,
            (hc hv h₂ (show G.arc (.inr p) (.inl (G.b p)) from .inr rfl)).symm⟩)
      · exact mem_union_left _ (mem_ink.mpr ⟨G.a p,h₁,
          (hc hv h₁ (show G.arc (.inr p) (.inl (G.a p)) from .inl rfl)).symm⟩)
  have hle := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  have hcnt : count T ≤ count S := by
    unfold count; rw [Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => wt_nonneg _)
  refine le_trans ?_ ((h T d hf).trans (max_le_max le_rfl
    (mul_le_mul_of_nonneg_left hcnt (by linarith))))
  rw [count_eq]
  exact_mod_cast hle

def pad (S : V → Prop) : V ⊕ P → Prop := Sum.elim S (fun _ => False)

theorem near {r : ℝ} {S : V → Prop} (h : G.Pay r S) :
    Tight r G.arc (pad (P := P) S) := by
  obtain ⟨hn,A,c,hc,hgt⟩ := h
  let d : V ⊕ P → A ⊕ P := Sum.elim (Sum.inl ∘ c) fun p =>
    if S (G.a p) then (if S (G.b p) then .inr p else .inl (c (G.b p)))
      else .inl (c (G.a p))
  have hcnt : count (pad (P := P) S) = count S := by
    simp [count,pad,Fintype.sum_sum_type]
  rw [Tight,hcnt]
  refine ⟨hn,A ⊕ P,d,?_,?_⟩
  · intro x y hx hy hxy
    cases x <;> cases y
    · exact congrArg Sum.inl (hc hx hy hxy)
    · contradiction
    · rename_i p y
      change ¬S y at hy
      rcases hxy with rfl|rfl
      · simp [d,hy]
      · by_cases ha : S (G.a p)
        · simp [d,ha,hy]
        · simp [d,ha,hc ha hy (G.linked p)]
    · contradiction
  · let M := univ.filter (G.closed S)
    have hsub : (ink S c).disjSum M ⊆ ink (pad S) d := by
      intro x hx
      cases x with
      | inl a =>
        obtain ⟨v,hv,rfl⟩ := mem_ink.mp (inl_mem_disjSum.mp hx)
        exact mem_ink.mpr ⟨.inl v,hv,rfl⟩
      | inr p =>
        obtain ⟨ha,hb⟩ := (mem_filter.mp (inr_mem_disjSum.mp hx)).2
        exact mem_ink.mpr ⟨.inr p,id,by simp [d,ha,hb]⟩
    have hle := card_le_card hsub
    rw [card_disjSum] at hle
    have hle' : ((ink S c).card : ℝ) + count (G.closed S) ≤ (ink (pad S) d).card := by
      rw [count_eq]; exact_mod_cast hle
    unfold price at hgt; linarith

theorem finish {r : ℝ} (hr : 2 ≤ r) (hn : 2 ≤ Fintype.card V)
    (valid : G.Valid r) (core : ∀ x, ∃ S, G.Pay r S ∧ S x)
    (sep : ∀ p, (∃ S, G.Pay r S ∧ S (G.a p) ∧ ¬ S (G.b p)) ∧
                 (∃ S, G.Pay r S ∧ S (G.b p) ∧ ¬ S (G.a p))) : Counter r := by
  refine minimize (by linarith) ?_ (G.sound hr valid) ?_ ?_
  · rw [Fintype.card_sum]; omega
  · intro z _ hz hs
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
    obtain ⟨S,hp,_⟩ := core x
    obtain ⟨hS,A,c,hc,hcard⟩ := G.near hp
    have hb := hs _ c hc
    rcases le_max_iff.mp hb with h | h
    · nlinarith
    · have hlt := mul_lt_mul_of_pos_right hz
        (show 0 < count (pad (P := P) S) by linarith)
      linarith
  intro H hle hs v hv
  obtain ⟨u,hu,huniq⟩ := hv
  cases v with
  | inl x =>
    obtain ⟨S,hp,hx⟩ := core x
    exact (G.near hp).no_leaf hr hle hs huniq hx
  | inr p =>
    cases u with
    | inr z => rcases hle hu with h|h <;> contradiction
    | inl y =>
      rcases hle hu with (h|h)|h
      · subst y
        obtain ⟨S,hp,ha,hb⟩ := (sep p).1
        exact (G.near hp).isolated hr hle hs huniq id ha
          (w := .inl (G.b p)) hb (by simp) (.inr rfl)
      · subst y
        obtain ⟨S,hp,hb,ha⟩ := (sep p).2
        exact (G.near hp).isolated hr hle hs huniq id hb
          (w := .inl (G.a p)) ha (by simp) (.inl rfl)
      · contradiction
end Net

end

/-! ## A cyclic distribution of paths

Write N = rt + β with 0 ≤ β ≤ 1/t. Node i receives one cycle path to its
successor and a number of spokes given by the increment of floor(iN/t)
minus one. The fee is the node cost less the isolated path count. Multiplying
the fee by t makes the residue terms telescope. For a nonempty proper subset,
a transition into the subset contributes at least one to the numerator,
enough to cover the total error β times the size of the subset.
-/

section
structure Good (r β : ℝ) (t N : ℕ) : Prop where
  hr : 2 ≤ r
  ht : 2 ≤ t
  he : (N : ℝ) = r * t + β
  hb : 0 ≤ β
  small : β * t ≤ 1

variable {t N : ℕ} {r β : ℝ}

def res (N : ℕ) (i : Fin t) := (i.val * N) % t
def spokes (N : ℕ) (i : Fin t) := (res N i + N) / t - 1
def fee (r : ℝ) (N : ℕ) (D : Fin t → Prop) (C : Prop) : ℝ :=
  ∑ i, (r * wt (D i) - (wt (D i ∧ D (finRotate t i)) + spokes N i * wt (D i ∧ C)))

@[simp] theorem fee_empty (r : ℝ) (N : ℕ) (C : Prop) :
    fee (t := t) r N (fun _ => False) C = 0 := by simp [fee]

theorem move_ne (ht : 2 ≤ t) (i : Fin t) : finRotate t i ≠ i := by
  apply Equiv.Perm.mem_support.mp
  rw [support_finRotate_of_le ht]
  simp

theorem fee_one (r : ℝ) (N : ℕ) (ht : 2 ≤ t) (x : Fin t) :
    fee r N (fun i => i = x) False = r := by
  unfold fee
  rw [sum_eq_single x]
  · simp [-finRotate_apply,move_ne ht x]
  · intro i _ hi; simp [hi]
  · simp

theorem fee_live {D : Fin t → Prop} (hr : 2 ≤ r) (ht : 2 ≤ t)
    (hD : ∃ i, D i) : r ≤ fee r N D False := by
  obtain ⟨i,hi⟩ := hD
  by_cases hun : ∀ j, D j → j = i
  · rw [show D = (fun j => j = i) from funext (fun j =>
      propext ⟨hun j,fun e => e.symm ▸ hi⟩),fee_one _ _ ht]
  push Not at hun
  obtain ⟨j,hj,hne⟩ := hun
  have hcnt : 2 ≤ count D := by
    have hsub : ({i,j} : Finset (Fin t)) ⊆ univ.filter D := by
      intro k hk; simp at hk; rcases hk with rfl|rfl <;> simp [*]
    have h := card_le_card hsub
    rw [count_eq]
    rw [card_pair hne.symm] at h
    exact_mod_cast h
  calc
    r ≤ (r-1) * count D := by nlinarith
    _ ≤ fee r N D False := by
      unfold count fee
      rw [mul_sum]
      apply sum_le_sum
      intro k _
      by_cases hk : D k
      · simp [-finRotate_apply,hk]; linarith [wt_le (D (finRotate t k))]
      · simp [hk]

theorem crossing {D : Fin t → Prop} {x y : Fin t} (hx : ¬D x) (hy : D y) :
    ∃ i, ¬D i ∧ D (finRotate t i) := by
  let := NeZero.of_pos x.pos
  by_contra! hn
  have hind : ∀ n : ℕ, ¬D ((finRotate t)^[n] x) := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact hn _ ih
  apply hind (y-x).val
  rw [← finCycle_eq_finRotate_iterate, finCycle_apply,add_sub_cancel]
  exact hy

theorem res_next (N : ℕ) (i : Fin t) :
    res N (finRotate t i) = (res N i + N) % t := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  simp only [res,coe_finRotate]
  split
  · rename_i h
    rw [Nat.mod_add_mod, zero_mul, Nat.zero_mod,
      show i.val * N + N = (t+1)*N by subst i; simp [Nat.succ_mul]]
    simp
  · rw [Nat.mod_add_mod, Nat.succ_mul]

theorem Good.sp (g : Good r β t N) (i : Fin t) :
    (t : ℝ) * (spokes N i : ℝ) + res N (finRotate t i) + t =
      (res N i : ℝ) + r * t + β := by
  have ht := g.ht
  have hN : t ≤ N := by exact_mod_cast show (t : ℝ) ≤ N by nlinarith [g.hr,g.hb,g.he]
  have h₁ : 1 ≤ (res N i + N)/t := (Nat.le_div_iff_mul_le i.pos).mpr (by omega)
  have h₂ := Nat.div_add_mod (res N i + N) t
  rw [add_assoc (res N i : ℝ),← g.he, res_next]
  have heq : t * spokes N i + (res N i + N) % t + t = res N i + N := by
    unfold spokes; rw [Nat.mul_sub,Nat.mul_one]; have := Nat.mul_le_mul_left t h₁
    omega
  exact_mod_cast heq

def gap (N : ℕ) (D : Fin t → Prop) (i : Fin t) : ℝ :=
  let j := finRotate t i
  ((t : ℝ) - res N j) * wt (D j) + res N j * wt (D i) - t * wt (D i ∧ D j)

theorem gap_pos (N : ℕ) (D : Fin t → Prop) (i : Fin t) : 0 ≤ gap N D i := by
  have h : (res N (finRotate t i) : ℝ) < t := by exact_mod_cast Nat.mod_lt _ i.pos
  by_cases hi : D i <;> by_cases hj : D (finRotate t i) <;>
    simp [-finRotate_apply,gap,hi,hj]
  linarith [show res N (finRotate t i) < t from Nat.mod_lt _ i.pos]

theorem Good.fee_eq (g : Good r β t N) (D : Fin t → Prop) :
    (t : ℝ) * fee r N D True = (∑ i, gap N D i) - β * count D := by
  let f (i : Fin t) := ((t : ℝ) - res N i) * wt (D i)
  have heq (i : Fin t) : (t : ℝ) *
      (r * wt (D i) - (wt (D i ∧ D (finRotate t i)) + spokes N i * wt (D i ∧ True))) =
      gap N D i - β * wt (D i) + (f i - f (finRotate t i)) := by
    unfold f gap
    simp only [and_true]
    linear_combination -wt (D i) * g.sp i
  unfold fee count
  rw [mul_sum]
  simp_rw [heq]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,Equiv.sum_comp (finRotate t) f,
    sub_self,add_zero,mul_sum]

theorem Good.full (g : Good r β t N) :
    fee (t := t) r N (fun _ => True) True = -β := by
  have h := g.fee_eq (fun _ => True)
  have hg : ∀ i : Fin t, gap N (fun _ => True) i = 0 := by
    intro i; simp [gap]
  simp [hg,count] at h
  apply mul_left_cancel₀ (show (t : ℝ) ≠ 0 by exact_mod_cast show t ≠ 0 by have := g.ht; omega)
  linarith

theorem Good.part (g : Good r β t N) {D : Fin t → Prop} {x : Fin t} (hx : ¬D x) :
    0 ≤ fee r N D True := by
  by_cases he : ∃ i, D i
  · obtain ⟨y,hy⟩ := he
    obtain ⟨i,hi,hj⟩ := crossing hx hy
    have hg : 1 ≤ gap N D i := by
      have h : (res N (finRotate t i) : ℝ) + 1 ≤ t := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt _ i.pos)
      simp [-finRotate_apply,gap,hi,hj]; linarith
    have hh := hg.trans (single_le_sum (s := univ) (f := gap N D)
      (fun z _ => gap_pos N D z) (mem_univ i))
    have hcnt : count D ≤ (t : ℝ) := by
      rw [count_eq, Nat.cast_le]; simpa using card_le_univ (univ.filter D)
    have hb := (mul_le_mul_of_nonneg_left hcnt g.hb).trans g.small
    apply nonneg_of_mul_nonneg_right _ (by exact_mod_cast i.pos : (0 : ℝ) < t)
    rw [g.fee_eq]
    linarith
  · push Not at he
    rw [show D = (fun _ => False) from funext (fun i => propext (iff_false_intro (he i)))]
    simp

end
/-! ## The incidence conditions and the core graph

The parameters I, U, Q, R, T index groups, units within one group, guards,
regular slots and special slots respectively. A unit p on side a can serve
a request (j,x) if it can be kept when node x of opposite group j is removed.
Every slot covers every request. Each special unit can serve at most one node
per group. Regular slots meeting two groups and the regular slots in reachable
groups obey the narrow and sparse bounds.

Only one direction sends for each pair of opposite groups. A unit touches
the opposite center when it cannot serve any request in that group. In the
sending direction it touches a node if every request it can serve there is for
that node, including the case of no possible requests. All nodes of a slot
form a clique, as do all centers and guards together.
-/

section
def sends (a i j : Bool) : Prop := (i == j) = a

theorem swap_sends (a i j : Bool) : sends (!a) j i ↔ ¬sends a i j := by
  cases a <;> cases i <;> cases j <;> unfold sends <;> decide

theorem send_exists (a j : Bool) : ∃ i, sends a i j := by
  cases a <;> cases j <;> unfold sends <;> decide

theorem send_to (a i : Bool) : ∃ j, sends a i j := by
  cases a <;> cases i <;> unfold sends <;> decide

structure Scheme (I U R T : Type) [Fintype R] (t l : ℕ) where
  hue : I → Bool
  slot : I × U → R ⊕ T
  can : Bool → I × U → I → U × Fin t → Prop
  dir : ∀ {a p j x}, can a p j x → sends a (hue p.1) (hue j)
  cover : ∀ a j x w, ∃ p, slot p = w ∧ can a p j x
  rev : ∀ a p, ∃ j x, can a p j x
  spec : ∀ {a p j x y z}, slot p = .inr z → can a p j x → can a p j y → x = y
  narrow : ∀ j k, j ≠ k → ∃ Z : Finset R, 2*Z.card ≤ Fintype.card R+1 ∧
    ∀ a p x y v, slot p = .inl v → can a p j x → can a p k y → v ∈ Z
  sparse : ∀ a p v, slot p = .inl v → ∃ Z : Finset R, Z.card ≤ l ∧
    ∀ j x u w, can a p j x → slot (j,u) = .inl w → w ∈ Z

abbrev Core (I U Q : Type) (t : ℕ) := Bool × ((I ⊕ Q) ⊕ ((I × U) × Fin t))
abbrev Rod (t N : ℕ) := Fin t ⊕ (Σ i : Fin t, Fin (spokes N i))
abbrev Paths (I U : Type) (t N : ℕ) := Bool × ((I × U) × Rod t N)

variable {I U Q R T A : Type} {t l N : ℕ}

def hub (a : Bool) (k : I ⊕ Q) : Core I U Q t := (a,.inl k)
def nd (a : Bool) (p : I × U) (i : Fin t) : Core I U Q t := (a,.inr (p,i))

namespace Scheme

variable [Fintype R] (D : Scheme I U R T t l)

inductive Link : Core I U Q t → Core I U Q t → Prop
  | clique (a b : Bool) (k j : I ⊕ Q) : Link (hub a k) (hub b j)
  | attach (a : Bool) (p : I × U) (i : Fin t) (k : I ⊕ Q) : Link (nd a p i) (hub a k)
  | slotEq {a : Bool} {p q : I × U} {i j : Fin t}
      (e : D.slot p = D.slot q) : Link (nd a p i) (nd a q j)
  | block {a : Bool} {p : I × U} {i : Fin t} {j : I}
      (h : ¬∃ x, D.can a p j x) : Link (nd a p i) (hub (!a) (.inl j))
  | point {a : Bool} {p : I × U} {i : Fin t} {j : I} {u : U} {z : Fin t}
      (h : sends a (D.hue p.1) (D.hue j))
      (e : ∀ x, D.can a p j x → x = (u,z)) :
      Link (nd a p i) (nd (!a) (j,u) z)

def net (Q : Type) (N : ℕ) : Net (Core I U Q t) (Paths I U t N) where
  L := D.Link
  a := fun
    | (s,p,.inl i) => nd s p i
    | (s,p,.inr ⟨i,_⟩) => nd s p i
  b := fun
    | (s,p,.inl i) => nd s p (finRotate t i)
    | (s,p,.inr _) => hub s (.inl p.1)
  linked := by
    rintro ⟨s,p,i|⟨i,z⟩⟩
    · exact .slotEq rfl
    · exact .attach _ _ _ _

variable [Fintype I] [Fintype U] [Fintype Q]

def piece (r : ℝ) (N : ℕ) (S : Core I U Q t → Prop) (s : Bool) (j : I) : ℝ :=
  r * wt (S (hub s (.inl j))) +
    ∑ u : U, fee r N (fun i => S (nd s (j,u) i)) (S (hub s (.inl j)))

def side (r : ℝ) (N : ℕ) (S : Core I U Q t → Prop) (s : Bool) : ℝ :=
  (∑ j, piece r N S s j) + ∑ k : Q, r * wt (S (hub s (.inr k)))

omit [Fintype I] [Fintype U] [Fintype Q] in
theorem rod_count (S : Core I U Q t → Prop) (s : Bool) (p : I × U) :
    (∑ z, wt ((D.net Q N).closed S (s,p,z))) =
    ∑ i, (wt (S (nd s p i) ∧ S (nd s p (finRotate t i))) +
      spokes N i * wt (S (nd s p i) ∧ S (hub s (.inl p.1)))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma,sum_add_distrib]
  simp only [Net.closed,net,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem price_eq (r : ℝ) (S : Core I U Q t → Prop) (a : Bool) :
    (D.net Q N).price r S = side r N S a + side r N S (!a) := by
  have aux (s : Bool) :
      r * (∑ v, wt (S (s,v))) - (∑ p : I × U, ∑ z, wt ((D.net Q N).closed S (s,p,z))) =
        side r N S s := by
    simp_rw [D.rod_count]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type (fun p : I × U => ∑ i, wt (S (s,.inr (p,i)))),
      Fintype.sum_prod_type]
    simp only [side,piece,fee,hub,nd,sum_add_distrib,sum_sub_distrib,
      mul_sum,mul_add]
    ring
  unfold Net.price count
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (fun z => wt ((D.net Q N).closed S z))]
  simp_rw [Fintype.sum_prod_type (fun z : (I × U) × Rod t N => _)]
  rw [mul_sum,← sum_sub_distrib]
  simp_rw [aux]
  cases a <;> simp [add_comm]

end Scheme

end

/-! ## Tight cuts

A choice selects one unit per slot serving a fixed request. The core colors
are one per slot plus a common color for the other side. Deleting all units
of a group together with its center costs r − bβ, where b is the number of
units per group. A selected unit increases this cost by β.
-/

section
def rate (r β : ℝ) (b : ℕ) : ℝ := r - b*β
def load (r β : ℝ) (h b q : ℕ) : ℝ := h * rate r β b + q*r

structure Margins (r β : ℝ) (h b q m s l : ℕ) : Prop where
  qbig : 2 ≤ q
  low : 1 ≤ rate r β b
  small : β ≤ 1
  all : 1 + (1-β)*(m+s) ≤ load r β h b q + h*rate r β b
  one : 1 + (1-β)*m ≤ load r β h b q + h*rate r β b - rate r β b
  half : 1 + (1-β)*(m+1)/2 ≤ load r β h b q
  both : 1 + (1-β)*(m+2*s+2*(l+1)) ≤ 2*load r β h b q
  tight : load r β h b q + h*rate r β b + b*β ≤ 1 + (1-β)*(m+s)

namespace Scheme
variable {I U Q R T A : Type} {t l N : ℕ} {r β : ℝ}
variable [Fintype R] [Fintype T] [Fintype I] [Fintype U] [Fintype Q]
variable {D : Scheme I U R T t l}

structure Choice (D : Scheme I U R T t l) (a : Bool) (j : I) (x : U × Fin t)
    (W : Finset (I × U)) : Prop where
  ready : ∀ p ∈ W, D.can a p j x
  uniq : Set.InjOn D.slot W
  size : W.card = Fintype.card R + Fintype.card T

omit [Fintype I] [Fintype U] in
theorem pick {a : Bool} {j : I} {x : U × Fin t} {p : I × U} (hp : D.can a p j x) :
    ∃ W, D.Choice a j x W ∧ p ∈ W := by
  choose f hf hg using D.cover a j x
  let g (v : R ⊕ T) := if v = D.slot p then p else f v
  have e (v) : D.slot (g v) = v := by unfold g; split <;> simp [*]
  refine ⟨univ.image g,⟨?_,?_,?_⟩,mem_image.mpr ⟨D.slot p,mem_univ _,if_pos rfl⟩⟩
  · intro z hz
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    unfold g; split
    · exact hp
    · exact hg v
  · intro y hy z hz h
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    rw [e,e] at h; rw [h]
  · rw [card_image_of_injective _ (Function.LeftInverse.injective (g := D.slot) e),
      card_univ,Fintype.card_sum]

def cut (a : Bool) (j : I) (x : U × Fin t) (W : Finset (I × U)) : Core I U Q t → Prop
  | (s,.inl (.inl k)) => s = a ∨ k ≠ j
  | (s,.inl (.inr _)) => s = a
  | (s,.inr (p,i)) => if s = a then p ∉ W else p.1 ≠ j ∨ (p.2,i) = x

def dye (D : Scheme I U R T t l) (a : Bool) : Core I U Q t → Option (R ⊕ T)
  | (s,.inr (p,_)) => if s = a then some (D.slot p) else none
  | _ => none

variable {a : Bool} {j : I} {x : U × Fin t} {W : Finset (I × U)}

omit [Fintype I] [Fintype U] [Fintype Q] in
theorem Choice.fits (h : D.Choice a j x W) :
    Fits (D.Link (Q := Q)) (cut a j x W) (D.dye a) := by
  intro v w hv hw he
  cases he with
  | clique => rfl
  | attach s p i k =>
    have ne : s ≠ a := by cases k <;> simp [hub,cut] at hw <;> tauto
    simp [nd,dye,ne,hub]
  | slotEq e => simp [nd,dye,e]
  | @block s p i k hd =>
    by_cases es : s = a
    · subst s
      simp [hub,cut] at hw
      simp [nd,cut] at hv
      subst k; exact (hd ⟨x,h.ready p hv⟩).elim
    simp [nd,hub,dye,es]
  | @point s p i k u z hd he =>
    by_cases es : s = a
    · subst a
      simp [nd,cut] at hv hw
      obtain ⟨rfl,hn⟩ := hw
      exact (hn (he x (h.ready p hv)).symm).elim
    · have es' : (!s) = a := by cases a <;> cases s <;> simp_all
      simp [nd,cut,es,es'] at hv hw
      obtain ⟨hp,_⟩ := hv
      have ht := D.dir (h.ready (k,u) hw)
      change sends a (D.hue k) (D.hue j) at ht
      rw [← es',← hp,swap_sends] at ht
      exact (ht hd).elim

theorem Choice.card (h : D.Choice a j x W) (Q : Type) [Fintype Q] (ht : 2 ≤ t) :
    Fintype.card R + Fintype.card T + 1 ≤
      (ink (cut (Q := Q) a j x W) (D.dye a)).card := by
  let f := fun p => some (D.slot p)
  have hi : Set.InjOn f W := fun _ hx _ hy e => h.uniq hx hy (Option.some.inj e)
  have hsub : insert none (W.image f) ⊆ ink (cut (Q := Q) a j x W) (D.dye a) := by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact mem_ink.mpr ⟨hub (!a) (.inl j),by simp [hub,cut],rfl⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact mem_ink.mpr ⟨nd a p ⟨0,by omega⟩,by simp [nd,cut,hp],by simp [nd,dye,f]⟩
  have hk := card_le_card hsub
  rwa [card_insert_of_notMem (by simp [f]),card_image_of_injOn hi,h.size] at hk

theorem cut_large (a : Bool) (j : I) (x : U × Fin t) (W : Finset (I × U)) :
    (Fintype.card Q : ℝ) ≤ count (cut (Q := Q) a j x W) := by
  rw [count_eq,Nat.cast_le,← card_univ]
  apply card_le_card_of_injOn (fun k => hub a (.inr k))
  · intro k _; exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  · intro k _ k' _ e; simpa [hub] using e

theorem cut_active (g : Good r β t N) (a : Bool) (j : I) (x : U × Fin t)
    (W : Finset (I × U)) :
    side r N (cut (Q := Q) a j x W) a =
      load r β (Fintype.card I) (Fintype.card U) (Fintype.card Q) + W.card*β := by
  have e (k : I) (u : U) :
      fee r N (fun i => cut (Q := Q) a j x W (nd a (k,u) i))
        (cut (Q := Q) a j x W (hub a (.inl k))) =
        -β + wt ((k,u) ∈ W)*β := by
    by_cases h : (k,u) ∈ W
    · simp [cut,nd,hub,h]
    · simp [cut,nd,hub,h,g.full]
  have hw : (∑ k, ∑ u, wt ((k,u) ∈ W)) = (W.card : ℝ) := by
    rw [← Fintype.sum_prod_type (fun p => wt (p ∈ W))]
    change count (fun p => p ∈ W) = _
    rw [count_eq]; congr 2; ext; simp
  unfold side piece
  simp_rw [e]
  simp only [cut,hub,true_or,wt_true,mul_one,sum_add_distrib,← sum_mul,hw,
    sum_const,card_univ,nsmul_eq_mul,load,rate]
  ring

theorem cut_passive (g : Good r β t N) (a : Bool) (j : I) (x : U × Fin t)
    (W : Finset (I × U)) :
    side r N (cut (Q := Q) a j x W) (!a) =
      Fintype.card I * rate r β (Fintype.card U) + Fintype.card U * β := by
  let S := cut (Q := Q) a j x W
  have ep (k : I) : piece r N S (!a) k =
      rate r β (Fintype.card U) + (if k = j then (Fintype.card U : ℝ)*β else 0) := by
    by_cases ek : k = j
    · subst k
      have ef (u : U) : fee r N (fun i => S (nd (!a) (j,u) i)) (S (hub (!a) (.inl j))) =
          if u = x.1 then r else 0 := by
        rcases x with ⟨v,z⟩
        by_cases e : u = v
        · subst u; simp [S,nd,cut,hub,fee_one _ _ g.ht]
        · simp [S,nd,cut,hub,e]
      unfold piece
      simp_rw [ef]
      rw [sum_ite_eq' _ _ (fun _ => r)]
      simp [S,hub,cut,rate]
    · simp [piece,S,hub,nd,cut,ek,g.full,rate]; ring
  change side r N S (!a) = _
  unfold side
  simp_rw [ep]
  rw [sum_add_distrib,sum_ite_eq' _ _ (fun _ => (Fintype.card U : ℝ)*β)]
  simp [S,hub,cut]

theorem Choice.pay (h : D.Choice a j x W) (g : Good r β t N)
    (m : Margins r β (Fintype.card I) (Fintype.card U) (Fintype.card Q)
      (Fintype.card R) (Fintype.card T) l) : (D.net Q N).Pay r (cut a j x W) := by
  refine ⟨le_trans (by exact_mod_cast m.qbig) (cut_large _ _ _ _),_,D.dye a,h.fits,?_⟩
  rw [D.price_eq _ _ a,cut_active g,cut_passive g,h.size]
  have hc : (Fintype.card R : ℝ) + Fintype.card T + 1 ≤
      (ink (cut (Q := Q) a j x W) (D.dye a)).card := by exact_mod_cast h.card Q g.ht
  push_cast; linarith [m.tight]
end Scheme

end

/-! ## Covering all vertices

The cuts can be chosen to include a specified compatible unit. Thus for each
path we can delete either endpoint while retaining the other. All that remains
for the abstract graph construction is the universal bound on colors.
-/

section
namespace Scheme
variable {I U Q R T : Type} {t l N : ℕ} {r β : ℝ}
variable [Fintype R] [Fintype T] [Fintype I] [Fintype U] [Fintype Q]
variable {D : Scheme I U R T t l}

omit [Fintype I] [Fintype U] in
theorem reach (D : Scheme I U R T t l) [Nonempty T] (a : Bool) (j : I) (x : U × Fin t) :
    ∃ W, D.Choice a j x W := by
  obtain ⟨z⟩ := (inferInstance : Nonempty T)
  obtain ⟨p,_,hp⟩ := D.cover a j x (.inr z)
  obtain ⟨W,hw,_⟩ := pick hp
  exact ⟨W,hw⟩

theorem result [Nonempty I] [Nonempty U] [Nonempty T] (D : Scheme I U R T t l)
    (g : Good r β t N)
    (m : Margins r β (Fintype.card I) (Fintype.card U) (Fintype.card Q)
      (Fintype.card R) (Fintype.card T) l) (hv : (D.net Q N).Valid r) : Counter r := by
  have ht := g.ht
  refine (D.net Q N).finish g.hr ?_ hv ?_ ?_
  · simp only [Core,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
    have := m.qbig; omega
  · rintro ⟨a,k|⟨⟨j,u⟩,i⟩⟩
    · obtain ⟨j⟩ := (inferInstance : Nonempty I)
      obtain ⟨u⟩ := (inferInstance : Nonempty U)
      obtain ⟨W,h⟩ := D.reach a j (u,⟨0,by omega⟩)
      refine ⟨_,h.pay g m,?_⟩
      cases k <;> simp [cut]
    · obtain ⟨W,h⟩ := D.reach (!a) j (u,i)
      exact ⟨_,h.pay g m,by simp [cut]⟩
  · rintro ⟨a,⟨j,u⟩,i|⟨i,z⟩⟩
    · obtain ⟨W,h⟩ := D.reach (!a) j (u,i)
      obtain ⟨V,h'⟩ := D.reach (!a) j (u,finRotate t i)
      have e := move_ne ht i
      refine ⟨⟨_,h.pay g m,?_,?_⟩,⟨_,h'.pay g m,?_,?_⟩⟩ <;>
        simp [-finRotate_apply,net,nd,cut,e,Ne.symm e]
    · obtain ⟨W,h⟩ := D.reach (!a) j (u,i)
      obtain ⟨j',x,hx⟩ := D.rev a (j,u)
      obtain ⟨V,h',hu⟩ := pick hx
      refine ⟨⟨_,h.pay g m,?_,?_⟩,⟨_,h'.pay g m,?_,?_⟩⟩ <;>
        simp [net,nd,hub,cut,hu]
end Scheme

end

/-! ## Components away from the clique

A component with a color absent from surviving centers and guards must have
lost every center and guard on its side. Such colors are bounded by surviving
units and also by slots. One full opposite group excludes special slots.
Two distinct full groups exclude at least half the regular slots, up to rounding.
-/

section
theorem cover_size {A X : Type} (V : Finset A) (W : Finset X)
    (E : A → X → Prop) (covers : ∀ y ∈ V, ∃ x ∈ W, E y x)
    (uniq : ∀ y z x, E y x → E z x → y = z) : V.card ≤ W.card := by
  have h : ∀ y : V, ∃ x : W, E y x := by
    intro y
    obtain ⟨x,hx,he⟩ := covers y y.property
    exact ⟨⟨x,hx⟩,he⟩
  choose f hf using h
  have inj : Function.Injective f := by
    intro y z e
    exact Subtype.ext (uniq y z (f z) (e ▸ hf y) (hf z))
  simpa using Fintype.card_le_of_injective f inj

namespace Scheme
variable {I U Q R T A : Type} {t l N : ℕ} {r β : ℝ}
variable [Fintype R] [Fintype T] [Fintype I] [Fintype U] [Fintype Q]
variable {D : Scheme I U R T t l}
variable (S : Core I U Q t → Prop) (c : Core I U Q t → A)

def mainInk := ink (fun v : Bool × (I ⊕ Q) => S (hub v.1 v.2)) (fun v => c (hub v.1 v.2))

omit [Fintype U] in
@[simp] theorem mem_main {z : A} : z ∈ mainInk S c ↔
    ∃ a k, ¬ S (hub a k) ∧ c (hub a k) = z := by simp [mainInk]

def away (a : Bool) (p : I × U) (i : Fin t) :=
  ¬ S (nd a p i) ∧ c (nd a p i) ∉ mainInk S c

def hues (a : Bool) (P : I × U → Prop) :=
  ink (fun v : (I × U) × Fin t => ¬(P v.1 ∧ away S c a v.1 v.2))
    (fun v => c (nd a v.1 v.2))

@[simp] theorem mem_hues {a : Bool} {P : I × U → Prop} {z : A} :
    z ∈ hues S c a P ↔ ∃ p i, P p ∧ away S c a p i ∧ c (nd a p i) = z := by
  rw [hues,mem_ink]
  simp only [not_not,Prod.exists]; grind

def free (a : Bool) := hues S c a (fun _ => True)

@[simp] theorem mem_free {a : Bool} {z : A} :
    z ∈ free S c a ↔ ∃ p i, away S c a p i ∧ c (nd a p i) = z := by
  simp [free,mem_hues]

def full (a : Bool) (j : I) :=
  ¬ S (hub a (.inl j)) ∧ ∀ u i, ¬ S (nd a (j,u) i)

def bare (a : Bool) := ∀ k, S (hub a k)

def live (a : Bool) (p : I × U) := ∃ i, ¬ S (nd a p i)

theorem total_le (a : Bool) :
    (ink S c).card ≤ (mainInk S c).card + (free S c a).card + (free S c (!a)).card := by
  have hsub : ink S c ⊆ mainInk S c ∪ free S c a ∪ free S c (!a) := by
    intro z hz
    obtain ⟨⟨s,k|⟨p,i⟩⟩,hs,rfl⟩ := mem_ink.mp hz
    · exact mem_union_left _ (mem_union_left _ ((mem_main S c).mpr ⟨s,k,hs,rfl⟩))
    by_cases h : c (nd s p i) ∈ mainInk S c
    · exact mem_union_left _ (mem_union_left _ h)
    have e := (mem_free S c (a := s) (z := c (nd s p i))).mpr ⟨p,i,⟨hs,h⟩,rfl⟩
    rcases show s = a ∨ s = !a by cases s <;> cases a <;> decide with h'|h'
    · rw [h'] at e; subst s; exact mem_union_left _ (mem_union_right _ e)
    · rw [h'] at e; subst s; exact mem_union_right _ e
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

variable {S c}
omit [Fintype T] [Fintype U] in
theorem main_le (hc : Fits (D.Link (Q := Q)) S c) : (mainInk S c).card ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  obtain ⟨a,k,h₁,rfl⟩ := (mem_main S c).mp hx
  obtain ⟨b,j,h₂,rfl⟩ := (mem_main S c).mp hy
  exact hc h₁ h₂ (.clique _ _ _ _)

omit [Fintype T] in
theorem away_bare (hc : Fits (D.Link (Q := Q)) S c) {a : Bool}
    (ha : (free S c a).Nonempty) : bare S a := by
  obtain ⟨z,hz⟩ := ha
  obtain ⟨p,i,⟨hp,hn⟩,_⟩ := (mem_free S c).mp hz
  intro k
  by_contra hk
  exact hn ((mem_main S c).mpr ⟨a,k,hk,(hc hp hk (.attach _ _ _ _)).symm⟩)

omit [Fintype T] in
theorem free_units (hc : Fits (D.Link (Q := Q)) S c) (a : Bool) :
    ((free S c a).card : ℝ) ≤ count (live S a) := by
  rw [count_eq,Nat.cast_le]
  apply cover_size _ _ (fun z p => ∃ i, away S c a p i ∧ c (nd a p i) = z)
  · intro z hz
    obtain ⟨p,i,hp,rfl⟩ := (mem_free S c).mp hz
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,i,hp.1⟩,i,hp,rfl⟩
  · rintro _ _ p ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
    exact hc hi.1 hj.1 (.slotEq rfl)

omit [Fintype T] [Fintype I] [Fintype U] [Fintype Q] in
theorem slot_bound (hc : Fits (D.Link (Q := Q)) S c)
    (a : Bool) (V : Finset A) (W : Finset (R ⊕ T))
    (h : ∀ z ∈ V, ∃ p i, ¬S (nd a p i) ∧ c (nd a p i) = z ∧ D.slot p ∈ W) :
    V.card ≤ W.card := by
  apply cover_size _ _ (fun z w => ∃ p i, ¬S (nd a p i) ∧ c (nd a p i) = z ∧ D.slot p = w)
  · intro z hz
    obtain ⟨p,i,hp,e,hw⟩ := h z hz
    exact ⟨D.slot p,hw,p,i,hp,e,rfl⟩
  · rintro _ _ w ⟨p,i,hp,rfl,he⟩ ⟨q,j,hq,rfl,he'⟩
    exact hc hp hq (.slotEq (he.trans he'.symm))

theorem free_max (hc : Fits (D.Link (Q := Q)) S c) (a : Bool) :
    (free S c a).card ≤ Fintype.card R + Fintype.card T := by
  rw [← Fintype.card_sum,← card_univ]
  apply slot_bound hc a
  intro z hz
  obtain ⟨p,i,hp,e⟩ := (mem_free S c).mp hz
  exact ⟨p,i,hp.1,e,mem_univ _⟩

omit [Fintype T] in
theorem full_hit (hc : Fits (D.Link (Q := Q)) S c) {a : Bool} {p : I × U} {i : Fin t}
    (hi : away S c a p i) {j : I} (hj : full S (!a) j) :
    (∃ x, D.can a p j x) ∧ (∃ v, D.slot p = .inl v) := by
  have hcan : ∃ x, D.can a p j x := by
    by_contra h
    exact hi.2 ((mem_main S c).mpr ⟨!a,.inl j,hj.1,(hc hi.1 hj.1 (.block h)).symm⟩)
  refine ⟨hcan,?_⟩
  obtain ⟨⟨u,z⟩,hx⟩ := hcan
  cases e : D.slot p with
  | inl v => exact ⟨_,rfl⟩
  | inr w =>
    have eq := hc hi.1 (hj.2 u z) (.point (D.dir hx) (fun _ hy => D.spec e hy hx))
    have eq' := hc (hj.2 u z) hj.1 (.attach _ _ _ _)
    exact (hi.2 ((mem_main S c).mpr ⟨_,_,hj.1,(eq.trans eq').symm⟩)).elim

omit [Fintype T] in
theorem free_one (hc : Fits (D.Link (Q := Q)) S c) {a : Bool} {j : I}
    (hj : full S (!a) j) : (free S c a).card ≤ Fintype.card R := by
  have h : (free S c a).card ≤ ((univ : Finset R).disjSum (∅ : Finset T)).card := by
    apply slot_bound hc a
    intro z hz
    obtain ⟨p,i,hp,e⟩ := (mem_free S c).mp hz
    obtain ⟨v,ev⟩ := (full_hit hc hp hj).2
    exact ⟨p,i,hp.1,e,by simp [ev]⟩
  simpa using h

omit [Fintype T] in
theorem free_two (hc : Fits (D.Link (Q := Q)) S c) {a : Bool} {j k : I}
    (hj : full S (!a) j) (hk : full S (!a) k) (hne : j ≠ k) :
    2*(free S c a).card ≤ Fintype.card R + 1 := by
  obtain ⟨Z,hZ,h⟩ := D.narrow j k hne
  have h' : (free S c a).card ≤ (Z.disjSum (∅ : Finset T)).card := by
    apply slot_bound hc a
    intro z hz
    obtain ⟨p,i,hp,e⟩ := (mem_free S c).mp hz
    obtain ⟨⟨x,hx⟩,v,ev⟩ := full_hit hc hp hj
    obtain ⟨y,hy⟩ := (full_hit hc hp hk).1
    exact ⟨p,i,hp.1,e,by rw [ev]; exact inl_mem_disjSum.mpr (h a p x y v ev hx hy)⟩
  simp at h'
  omega
end Scheme

end

/-! ## Cuts with components on both sides

If a regular unit survives, then in the receiving class every regular node
in a group it cannot serve shares its color. This leaves at most l + 1 colors
in that class. Two sides each exceeding the smaller bound would give a pair
of classes each with more than l + 1 colors. One sends to the other.
-/

section
namespace Scheme
variable {I U Q R T A : Type} {t l N : ℕ} {r β : ℝ}
variable [Fintype R] [Fintype T] [Fintype I] [Fintype U] [Fintype Q]
variable {D : Scheme I U R T t l}
variable {S : Core I U Q t → Prop} {c : Core I U Q t → A}
variable {a b d : Bool}

def regular (D : Scheme I U R T t l) (b : Bool) (p : I × U) :=
  D.hue p.1 = b ∧ ∃ v, D.slot p = .inl v

theorem reg_sum (hc : Fits (D.Link (Q := Q)) S c) (a : Bool) :
    (free S c a).card ≤ (hues S c a (D.regular false)).card +
      (hues S c a (D.regular true)).card + Fintype.card T := by
  let Z := hues S c a (fun p => ∃ w, D.slot p = .inr w)
  have hZ : Z.card ≤ ((∅ : Finset R).disjSum (univ : Finset T)).card := by
    apply slot_bound hc a
    intro z hz
    obtain ⟨p,i,⟨w,e⟩,hi,rfl⟩ := (mem_hues S c).mp hz
    exact ⟨p,i,hi.1,rfl,by simp [e]⟩
  simp only [card_disjSum,card_empty,zero_add,card_univ] at hZ
  have hsub : free S c a ⊆ hues S c a (D.regular false) ∪ hues S c a (D.regular true) ∪ Z := by
    intro z hz
    obtain ⟨p,i,hi,rfl⟩ := (mem_free S c).mp hz
    cases e : D.slot p with
    | inr w => exact mem_union_right _ ((mem_hues S c).mpr ⟨p,i,⟨w,e⟩,hi,rfl⟩)
    | inl v =>
      apply mem_union_left
      cases eb : D.hue p.1
      · exact mem_union_left _ ((mem_hues S c).mpr ⟨p,i,⟨eb,v,e⟩,hi,rfl⟩)
      · exact mem_union_right _ ((mem_hues S c).mpr ⟨p,i,⟨eb,v,e⟩,hi,rfl⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) hZ))

omit [Fintype T] in
theorem reg_small (hc : Fits (D.Link (Q := Q)) S c)
    (h : (hues S c a (D.regular b)).Nonempty) (hd : sends a b d) :
    (hues S c (!a) (D.regular d)).card ≤ l+1 := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨p,i,⟨hb,v,ev⟩,hi,rfl⟩ := (mem_hues S c).mp hz
  obtain ⟨Z,hZ,hs⟩ := D.sparse a p v ev
  let V := hues S c (!a) (D.regular d)
  have hu : (V.erase (c (nd a p i))).card ≤ (Z.disjSum (∅ : Finset T)).card := by
    apply slot_bound hc (!a)
    intro z hz
    obtain ⟨hn,he⟩ := mem_erase.mp hz
    obtain ⟨⟨j,u⟩,k,⟨hj,w,ew⟩,hk,rfl⟩ := (mem_hues S c).mp he
    have hx : ∃ x, D.can a p j x := by
      by_contra hm
      have hdir : sends a (D.hue p.1) (D.hue j) := by
        change D.hue j = d at hj
        rwa [hb,hj]
      exact hn (hc hi.1 hk.1 (.point hdir (fun x h' => (hm ⟨x,h'⟩).elim))).symm
    obtain ⟨x,hx⟩ := hx
    exact ⟨(j,u),k,hk.1,rfl,by rw [ew]; exact inl_mem_disjSum.mpr (hs _ _ _ _ hx ew)⟩
  simp only [card_disjSum,card_empty,add_zero] at hu
  have hle := card_le_card (show V ⊆ insert (c (nd a p i)) (V.erase (c (nd a p i))) by
    intro y hy; by_cases hey : y = c (nd a p i) <;> simp [hey,hy])
  have h' := card_insert_le (c (nd a p i)) (V.erase (c (nd a p i)))
  change V.card ≤ _
  omega

theorem rich (hc : Fits (D.Link (Q := Q)) S c)
    (h : 2*(l+1) + Fintype.card T < (free S c a).card) :
    ∃ b, l+1 < (hues S c a (D.regular b)).card := by
  by_contra! he
  have h₁ := reg_sum hc a
  have h₂ := he false
  have h₃ := he true
  omega

theorem mixed (hc : Fits (D.Link (Q := Q)) S c) (a : Bool) :
    (free S c a).card + (free S c (!a)).card ≤
      Fintype.card R + 2*Fintype.card T + 2*(l+1) := by
  have h₁ := free_max hc a
  have h₂ := free_max hc (!a)
  by_contra! h
  obtain ⟨b,hb⟩ := rich hc (a := a) (by omega)
  obtain ⟨d,hd⟩ := rich hc (a := !a) (by omega)
  by_cases e : sends a b d
  · exact (not_le.mpr hd) (reg_small hc (card_pos.mp (by omega)) e)
  · have hh := reg_small hc (a := !a) (b := d) (card_pos.mp (by omega))
      ((swap_sends a b d).mpr e)
    rw [Bool.not_not] at hh
    omega
end Scheme

end

/-! ## Lower bounds for the price on each side

A surviving center with at least one deleted node costs at least r. A deleted
center costs at least r − bβ, plus β per unit with surviving nodes. This last
term compensates for the β lost on each slot used in a tight cut.
-/

section
namespace Scheme
variable {I U Q R T A : Type} {t l N : ℕ} {r β : ℝ}
variable [Fintype R] [Fintype T] [Fintype I] [Fintype U] [Fintype Q]
variable {D : Scheme I U R T t l}
variable {S : Core I U Q t → Prop} {c : Core I U Q t → A}
variable {a : Bool} {j : I}

omit [Fintype I] [Fintype Q] in
theorem piece_bare (g : Good r β t N) (h : S (hub a (.inl j))) :
    rate r β (Fintype.card U) + β*(∑ u : U, wt (live S a (j,u))) ≤ piece r N S a j := by
  have hs (u : U) : -β + β * wt (live S a (j,u)) ≤
      fee r N (fun i => S (nd a (j,u) i)) (S (hub a (.inl j))) := by
    rw [show S (hub a (.inl j)) = True from propext (iff_true_intro h)]
    by_cases hu : live S a (j,u)
    · rw [wt_pos hu,mul_one,neg_add_cancel]
      obtain ⟨i,hi⟩ := hu; exact g.part (D := fun i => S (nd a (j,u) i)) hi
    rw [wt_neg hu,mul_zero,add_zero]
    have he : (fun i => S (nd a (j,u) i)) = (fun _ => True) := by
      ext i; exact iff_true_intro (by by_contra he; exact hu ⟨i,he⟩)
    rw [he,g.full]
  have he := sum_le_sum (s := univ) (fun u _ => hs u)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at he
  unfold piece rate
  rw [wt_pos h]
  linarith

omit [Fintype I] [Fintype Q] in
theorem piece_paid (g : Good r β t N) (h : ¬ S (hub a (.inl j))) (hn : ¬full S a j) :
    r ≤ piece r N S a j := by
  unfold full at hn
  push Not at hn
  obtain ⟨u,i,hi⟩ := hn h
  have hf (u : U) : 0 ≤ fee r N (fun i => S (nd a (j,u) i)) False := by
    by_cases hx : ∃ i, S (nd a (j,u) i)
    · exact le_trans (by linarith [g.hr]) (fee_live g.hr g.ht hx)
    push Not at hx; simp [hx]
  unfold piece
  simp only [h,wt_false,mul_zero,zero_add]
  exact le_trans (fee_live (N := N) (D := fun i => S (nd a (j,u) i)) g.hr g.ht ⟨i,hi⟩)
    (single_le_sum (s := univ) (fun v _ => hf v) (mem_univ u))

omit [Fintype I] [Fintype Q] in
theorem piece_ge (g : Good r β t N) (h : ¬full S a j) :
    rate r β (Fintype.card U) ≤ piece r N S a j := by
  by_cases e : S (hub a (.inl j))
  · exact le_trans (le_add_of_nonneg_right (mul_nonneg g.hb
      (sum_nonneg fun _ _ => wt_nonneg _))) (piece_bare g e)
  · exact le_trans (sub_le_self _ (mul_nonneg (by positivity) g.hb)) (piece_paid g e h)

omit [Fintype I] [Fintype Q] in
theorem piece_nn (g : Good r β t N) (low : 1 ≤ rate r β (Fintype.card U))
    (S : Core I U Q t → Prop) (a : Bool) (j : I) : 0 ≤ piece r N S a j := by
  by_cases e : full S a j
  · simp [piece,e.1,e.2]
  · exact le_trans zero_le_one (low.trans (piece_ge g e))

theorem side_nn (g : Good r β t N) (low : 1 ≤ rate r β (Fintype.card U))
    (S : Core I U Q t → Prop) (a : Bool) : 0 ≤ side r N S a := by
  exact add_nonneg (sum_nonneg fun _ _ => piece_nn g low S a _)
    (sum_nonneg fun _ _ => mul_nonneg (by linarith [g.hr]) (wt_nonneg _))

theorem side_no_full (g : Good r β t N) (h : ∀ j, ¬full S a j) :
    Fintype.card I * rate r β (Fintype.card U) ≤ side r N S a := by
  have he := sum_le_sum (s := univ) (fun j _ => piece_ge g (h j))
  rw [sum_const,card_univ,nsmul_eq_mul] at he
  exact he.trans (le_add_of_nonneg_right
    (sum_nonneg fun _ _ => mul_nonneg (by linarith [g.hr]) (wt_nonneg _)))

theorem side_one (g : Good r β t N) (low : 1 ≤ rate r β (Fintype.card U))
    (h : ∀ k, full S a k → k = j) :
    Fintype.card I * rate r β (Fintype.card U) - rate r β (Fintype.card U) ≤ side r N S a := by
  have hp (k : I) : rate r β (Fintype.card U) -
      (if k = j then rate r β (Fintype.card U) else 0) ≤ piece r N S a k := by
    by_cases hk : k = j
    · rw [if_pos hk,sub_self]; exact piece_nn g low S a k
    rw [if_neg hk,sub_zero]; exact piece_ge g (fun h' => hk (h k h'))
  have he := sum_le_sum (s := univ) (fun k _ => hp k)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq' _ _
    (fun _ => rate r β (Fintype.card U)),if_pos (mem_univ _)] at he
  exact he.trans (le_add_of_nonneg_right
    (sum_nonneg fun _ _ => mul_nonneg (by linarith [g.hr]) (wt_nonneg _)))

omit [Fintype T] in
theorem side_bare (g : Good r β t N) (hc : Fits (D.Link (Q := Q)) S c)
    (ha : (free S c a).Nonempty) :
    load r β (Fintype.card I) (Fintype.card U) (Fintype.card Q) +
      β * (free S c a).card ≤ side r N S a := by
  have h := away_bare hc ha
  have he := sum_le_sum (s := univ) (fun j _ => piece_bare g (h (.inl j)))
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,
    ← Fintype.sum_prod_type (fun p => wt (live S a p))] at he
  have hu := mul_le_mul_of_nonneg_left (free_units hc a) g.hb
  unfold count at hu
  have hq (k : Q) : wt (S (hub a (.inr k))) = 1 := wt_pos (h _)
  unfold side load
  simp_rw [hq,mul_one]
  rw [sum_const,card_univ,nsmul_eq_mul]
  linarith

theorem side_del (g : Good r β t N) (low : 1 ≤ rate r β (Fintype.card U))
    {x} (hx : S (a,x)) : 1 ≤ side r N S a := by
  have h₁ := fun (j : I) (_ : j ∈ (univ : Finset I)) => piece_nn g low S a j
  have h₂ := fun (k : Q) (_ : k ∈ (univ : Finset Q)) =>
    mul_nonneg (show 0 ≤ r by linarith [g.hr]) (wt_nonneg (S (hub a (.inr k))))
  have hs (j : I) (h : ¬full S a j) : 1 ≤ side r N S a :=
    (low.trans (piece_ge g h)).trans ((single_le_sum h₁ (mem_univ j)).trans
      (le_add_of_nonneg_right (sum_nonneg h₂)))
  rcases x with (j|k)|⟨⟨j,u⟩,i⟩
  · exact hs j (fun h => h.1 hx)
  · have h := single_le_sum h₂ (mem_univ k)
    rw [wt_pos (show S (hub a (.inr k)) from hx),mul_one] at h
    exact le_trans (by linarith [g.hr]) (h.trans (le_add_of_nonneg_left (sum_nonneg h₁)))
  · exact hs j (fun h => h.2 u i hx)

end Scheme

end

/-! ## The toughness inequality

Apply the price estimates and the bounds on colors according as zero, one
or two sides have colors absent from the clique. Together with the witness
cuts this proves the counterexample theorem for any suitable incidence scheme.
-/

section
namespace Scheme
variable {I U Q R T A : Type} {t l N : ℕ} {r β : ℝ}
variable [Fintype R] [Fintype T] [Fintype I] [Fintype U] [Fintype Q]
variable {D : Scheme I U R T t l}
variable {S : Core I U Q t → Prop} {c : Core I U Q t → A}
variable {a : Bool}

theorem solo (g : Good r β t N)
    (m : Margins r β (Fintype.card I) (Fintype.card U) (Fintype.card Q)
      (Fintype.card R) (Fintype.card T) l)
    (hc : Fits (D.Link (Q := Q)) S c) (h₁ : (free S c a).Nonempty)
    (h₂ : ¬(free S c (!a)).Nonempty) :
    ((ink S c).card : ℝ) ≤ (D.net Q N).price r S := by
  rw [D.price_eq _ _ a]
  have h := total_le S c a
  rw [not_nonempty_iff_eq_empty.mp h₂, card_empty,add_zero] at h
  have he : ((ink S c).card : ℝ) ≤ 1 + (free S c a).card := by
    exact_mod_cast h.trans (Nat.add_le_add_right (main_le hc) _)
  have hb := side_bare g hc h₁
  have hβ : 0 ≤ 1 - β := by linarith [m.small]
  by_cases e : ∃ j, full S (!a) j
  · obtain ⟨j,hj⟩ := e
    by_cases eu : ∀ k, full S (!a) k → k = j
    · have hcost := side_one g m.low eu
      have hnum := mul_le_mul_of_nonneg_left
        (Nat.cast_le (α := ℝ) |>.mpr (free_one hc hj)) hβ
      linarith [m.one]
    push Not at eu
    obtain ⟨k,hk,hn⟩ := eu
    have hnum : 2*((free S c a).card : ℝ) ≤ Fintype.card R + 1 := by
      exact_mod_cast free_two hc hk hj hn
    have hm := mul_le_mul_of_nonneg_left hnum hβ
    linarith [side_nn g m.low S (!a),m.half]
  push Not at e
  have hnum : ((free S c a).card : ℝ) ≤ (Fintype.card R : ℝ) + Fintype.card T := by
    exact_mod_cast free_max hc a
  linarith [mul_le_mul_of_nonneg_left hnum hβ,side_no_full g e,m.all]

theorem valid (D : Scheme I U R T t l) (g : Good r β t N)
    (m : Margins r β (Fintype.card I) (Fintype.card U) (Fintype.card Q)
      (Fintype.card R) (Fintype.card T) l) : (D.net Q N).Valid r := by
  intro S A c hc
  have h := total_le S c true
  have hk := main_le hc
  by_cases hne : ∃ v, S v
  · apply le_max_of_le_right
    rw [← le_sub_iff_add_le]
    change ((ink S c).card : ℝ) ≤ (D.net Q N).price r S
    by_cases h₁ : (free S c true).Nonempty
    · by_cases h₂ : (free S c (!true)).Nonempty
      · rw [D.price_eq _ _ true]
        have he : ((ink S c).card : ℝ) ≤ 1 + (free S c true).card + (free S c (!true)).card :=
          by exact_mod_cast h.trans (Nat.add_le_add_right (Nat.add_le_add_right hk _) _)
        have hf : ((free S c true).card : ℝ) + (free S c (!true)).card ≤
            (Fintype.card R : ℝ) + 2 * Fintype.card T + 2*((l : ℝ)+1) := by
          exact_mod_cast mixed hc true
        have hm := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr m.small)
        linarith [side_bare g hc h₁,side_bare g hc h₂,m.both]
      · exact solo g m hc h₁ h₂
    by_cases h₂ : (free S c false).Nonempty
    · exact solo g m hc h₂ h₁
    obtain ⟨⟨a,x⟩,hx⟩ := hne
    rw [D.price_eq _ _ a]
    rw [not_nonempty_iff_eq_empty.mp h₁, show (!true) = false by rfl,
      not_nonempty_iff_eq_empty.mp h₂,card_empty,add_zero,add_zero] at h
    exact (Nat.cast_le_one.mpr (h.trans hk)).trans ((side_del g m.low hx).trans
      (le_add_of_nonneg_right (side_nn g m.low S (!a))))
  push Not at hne
  have hzero (a : Bool) : free S c a = ∅ := by
    by_contra h'
    have hb := away_bare hc (nonempty_iff_ne_empty.mpr h')
    have hq : 0 < Fintype.card Q := by have := m.qbig; omega
    obtain ⟨k⟩ := Fintype.card_pos_iff.mp hq
    exact hne _ (hb (.inr k))
  apply le_max_of_le_left
  rw [hzero,hzero,card_empty,add_zero,add_zero] at h
  have he : count ((D.net Q N).closed S) = 0 := by simp [Net.closed,count,hne]
  rw [he,add_zero]; exact Nat.cast_le_one.mpr (h.trans hk)

theorem counter [Nonempty I] [Nonempty U] [Nonempty T] (D : Scheme I U R T t l)
    (g : Good r β t N)
    (m : Margins r β (Fintype.card I) (Fintype.card U) (Fintype.card Q)
      (Fintype.card R) (Fintype.card T) l) : Counter r :=
  D.result g m (D.valid g m)
end Scheme

end

/-! ## A finite realization of the scheme

Each class of groups is a d by d grid. Use a surjection from grid cells
times local indices onto regular slots. Each slot compares either row or
column, with d possible values. Two distinct groups of the same class differ
in at least one coordinate. For each special slot use a surjection from d³
indices onto the individual nodes of one group. The same map works for every
receiving group because the sending class is fixed by the request.
-/

section
theorem onto_of_card {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (h : Fintype.card Y ≤ Fintype.card X) : ∃ f : X → Y, Function.Surjective f := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨_,Function.invFun_surjective f.injective⟩

theorem sends_eq {a i j k : Bool} (hj : sends a i j) (hk : sends a i k) : j = k := by
  cases a <;> cases i <;> cases j <;> cases k <;> simp_all [sends]

namespace Grid
abbrev Cell (d : ℕ) := Fin d × Fin d
abbrev Group (d : ℕ) := Bool × Cell d
abbrev UnitId (d k s : ℕ) := (Fin k × Fin d) ⊕ (Fin s × Fin d)
abbrev Index (d k s : ℕ) := Group d × UnitId d k s

variable {d k s t m : ℕ}

def slot (f : Cell d × Fin k → Fin m) (p : Index d k s) : Fin m ⊕ Fin s :=
  match p.2 with
  | .inl w => .inl (f (p.1.2,w.1))
  | .inr w => .inr w.1

def valAt (F : Finset (Fin m)) (w : Fin m) (i : Cell d) : Fin d :=
  if w ∈ F then i.1 else i.2

def can (f : Cell d × Fin k → Fin m) (F : Finset (Fin m))
    (z : Cell d × Fin d → UnitId d k s × Fin t)
    (a : Bool) (p : Index d k s) (j : Group d) (x : UnitId d k s × Fin t) : Prop :=
  sends a p.1.1 j.1 ∧ match p.2 with
    | .inl w => valAt F (f (p.1.2,w.1)) j.2 = w.2
    | .inr w => z (p.1.2,w.2) = x

theorem row_bound (F : Finset (Fin m)) (hF : F.card = m/2)
    {i j : Cell d} (h : i ≠ j) : ∃ Z : Finset (Fin m), 2*Z.card ≤ m+1 ∧
      ∀ w, valAt F w i = valAt F w j → w ∈ Z := by
  by_cases e : i.1 = j.1
  · have hne : i.2 ≠ j.2 := fun h' => h (Prod.ext e h')
    refine ⟨F,by omega,?_⟩
    intro w hw
    by_contra hw'; simp [valAt,hw',hne] at hw
  · refine ⟨Fᶜ,by rw [card_compl,Fintype.card_fin]; omega,?_⟩
    intro w hw
    apply mem_compl.mpr
    intro hw'; simp [valAt,hw',e] at hw

theorem thin (f : Cell d × Fin k → Fin m) (F : Finset (Fin m))
    (v : Fin m) (u : Fin d) : ∃ Z : Finset (Fin m), Z.card ≤ d*k ∧
      ∀ j : Cell d, valAt F v j = u → ∀ b, f (j,b) ∈ Z := by
  let g : Fin d × Fin k → Fin m := fun w =>
    f ((if v ∈ F then (u,w.1) else (w.1,u)),w.2)
  refine ⟨univ.image g,card_image_le.trans (by simp),?_⟩
  rintro ⟨i,j⟩ h b
  by_cases e : v ∈ F
  · simp [valAt,e] at h; subst i
    exact mem_image.mpr ⟨(j,b),mem_univ _,by simp [g,e]⟩
  · simp [valAt,e] at h; subst j
    exact mem_image.mpr ⟨(i,b),mem_univ _,by simp [g,e]⟩

def template [Nonempty (UnitId d k s × Fin t)]
    (f : Cell d × Fin k → Fin m) (hf : Function.Surjective f)
    (F : Finset (Fin m)) (hF : F.card = m/2)
    (z : Cell d × Fin d → UnitId d k s × Fin t) (hz : Function.Surjective z) :
    Scheme (Group d) (UnitId d k s) (Fin m) (Fin s) t (d*k) where
  hue := Prod.fst
  slot := slot f
  can := can f F z
  dir := fun h => h.1
  cover := by
    intro a j x w
    obtain ⟨b,hb⟩ := send_exists a j.1
    cases w with
    | inl v =>
      obtain ⟨⟨i,u⟩,rfl⟩ := hf v
      exact ⟨((b,i),.inl (u,valAt F (f (i,u)) j.2)),rfl,hb,rfl⟩
    | inr v =>
      obtain ⟨⟨i,u⟩,rfl⟩ := hz x
      exact ⟨((b,i),.inr (v,u)),rfl,hb,rfl⟩
  rev := by
    rintro a ⟨⟨b,i⟩,⟨v,u⟩|⟨v,u⟩⟩
    · obtain ⟨j,hj⟩ := send_to a b
      obtain ⟨x⟩ := (inferInstance : Nonempty (UnitId d k s × Fin t))
      exact ⟨(j,(u,u)),x,hj,by simp [valAt]⟩
    · obtain ⟨j,hj⟩ := send_to a b
      exact ⟨(j,i),z (i,u),hj,rfl⟩
  spec := by
    rintro a ⟨g,v|v⟩ j x y u e hx hy
    · contradiction
    exact (show z (g.2,v.2) = x from hx.2).symm.trans hy.2
  narrow := by
    intro j i hn
    by_cases e : j.1 = i.1
    · obtain ⟨Z,hZ,he⟩ := row_bound F hF (show j.2 ≠ i.2 from fun h => hn (Prod.ext e h))
      refine ⟨Z,by simpa,?_⟩
      rintro a ⟨g,v|v⟩ x y w hw hx hy
      · have hw' : f (g.2,v.1) = w := Sum.inl.inj hw
        subst w
        exact he _ ((show valAt F (f (g.2,v.1)) j.2 = v.2 from hx.2).trans
          (show valAt F (f (g.2,v.1)) i.2 = v.2 from hy.2).symm)
      · contradiction
    · exact ⟨∅,by simp,fun a p x y v _ hx hy => (e (sends_eq hx.1 hy.1)).elim⟩
  sparse := by
    rintro a ⟨g,v|v⟩ w hw
    · obtain ⟨Z,hZ,h⟩ := thin f F (f (g.2,v.1)) v.2
      refine ⟨Z,hZ,?_⟩
      rintro j x (u|u) b hx he
      · have hb : f (j.2,u.1) = b := Sum.inl.inj he
        subst b
        exact h _ hx.2 _
      · contradiction
    · contradiction

theorem build {r β : ℝ} {N q : ℕ} (g : Good r β t N)
    (hd : 0 < d) (hs : 0 < s) (hm : 0 < m)
    (hf : m ≤ (d*d)*k) (hz : (k*d+s*d)*t ≤ d*d*d)
    (bounds : Margins r β (2*(d*d)) (k*d+s*d) q m s (d*k)) : Counter r := by
  let := NeZero.of_pos hd
  let := NeZero.of_pos hs
  let := NeZero.of_pos hm
  let := NeZero.of_pos (show 0 < t by have := g.ht; omega)
  obtain ⟨f,hf'⟩ := onto_of_card (X := Cell d × Fin k) (Y := Fin m)
    (by simpa [Cell] using hf)
  obtain ⟨z,hz'⟩ := onto_of_card (X := Cell d × Fin d) (Y := UnitId d k s × Fin t)
    (by simpa [Cell,UnitId] using hz)
  obtain ⟨F,_,hF⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m))) (n := m/2)
    (by rw [card_univ,Fintype.card_fin]; omega)
  let D := template f hf' F hF z hz'
  apply D.counter (Q := Fin q) g
  simpa only [Group,Cell,UnitId,Fintype.card_prod,Fintype.card_sum,
    Fintype.card_bool,Fintype.card_fin] using bounds
end Grid

end
section
variable {r β : ℝ} {b h q m s l t N : ℕ}

theorem set_margins (hr : 2 ≤ r) (hb : 0 ≤ β) (hs : β ≤ 1/100)
    (hw : 1 ≤ rate r β b) (hh : 10 ≤ (h : ℝ)) (hl : 2*r ≤ s)
    (hk : (s : ℝ)+2*((l : ℝ)+1) ≤ 4*h*r)
    (hq : 4*(h : ℝ) ≤ q)
    (hlo : 1 + (1-β)*(m+s) ≤ load r β h b q + h*rate r β b)
    (hhi : load r β h b q + h*rate r β b + b*β ≤ 1 + (1-β)*(m+s)) :
    Margins r β h b q m s l := by
  have hw' : rate r β b ≤ r := sub_le_self _ (mul_nonneg (by positivity) hb)
  have hq' := mul_le_mul_of_nonneg_right hq (show 0 ≤ r by linarith)
  have ht : 2 ≤ q := by exact_mod_cast show (2 : ℝ) ≤ q by linarith
  have hqr : 2 ≤ (q : ℝ)*r := by nlinarith [show (2 : ℝ) ≤ q by exact_mod_cast ht]
  refine ⟨ht,hw,by linarith,hlo,?_,?_,?_,hhi⟩
  · have hd : r ≤ (1-β)*s := by
      linarith [mul_nonneg (show 0 ≤ 1/100-β by linarith) (Nat.cast_nonneg (α := ℝ) s)]
    linarith
  · unfold load at *
    linarith [mul_nonneg (show 0 ≤ 1-β by linarith) (Nat.cast_nonneg (α := ℝ) s)]
  · unfold load at *
    linarith [mul_nonneg hb (show 0 ≤ (s : ℝ)+2*((l : ℝ)+1) by positivity)]

theorem dims {d R : ℕ} (hr : 2 ≤ r) (hr₂ : (R : ℝ) ≤ 2*r)
    (hd : 100 ≤ (d : ℝ)) :
    ((2*R : ℕ) : ℝ) + 2*((d*(32*R) : ℕ) + (1 : ℝ)) ≤
      4*((2*(d*d) : ℕ) : ℝ)*r := by
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left hr₂ (Nat.cast_nonneg (α := ℝ) d)
  have h₂ := mul_le_mul_of_nonneg_right hd (show 0 ≤ r by linarith)
  have h₃ := mul_le_mul_of_nonneg_right hd (show 0 ≤ d*r by nlinarith)
  linarith

theorem enough {d R : ℕ} (hd : 0 < d) (h : 34*R*t ≤ d*d) :
    (32*R*d+2*R*d)*t ≤ d*d*d := by
  linear_combination d * h


end
end
end RationalTough

/- The following arithmetic and split graph specialize the construction
to all positive rational parameters with an exact cut. The argument about
a third vertex adapts the leaf argument of mjkang-estrella. -/
namespace RationalTough
open SimpleGraph Finset
noncomputable section
open scoped Classical


section
/-- With no rounding error, the number of slots plus one equals the
    cost of the displayed cuts. -/
theorem exact_sizes {r : ℝ} {b h s l M : ℕ}
    (hr : 2 ≤ r) (hh : 10 ≤ (h : ℝ)) (hl : 2*r ≤ s) (hu : (s : ℝ) ≤ 4*r)
    (hk : (s : ℝ)+2*((l : ℝ)+1) ≤ 4*h*r)
    (he : (M : ℝ) = 6*h*r) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ 8*h*r ∧ Margins r 0 h b (4*h) m s l := by
  have hhr := mul_le_mul_of_nonneg_right hh (show 0 ≤ r by linarith)
  have hs : s + 1 < M := by
    exact_mod_cast (show (s : ℝ) + 1 < M by linarith)
  refine ⟨M - (s+1), by omega, ?_, ?_⟩
  · rw [Nat.cast_sub hs.le]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) s]
  · apply set_margins hr le_rfl (by norm_num) (by simp [rate]; linarith)
      hh hl hk (by push_cast; exact le_rfl)
    all_goals
      rw [Nat.cast_sub hs.le]
      simp only [load, rate, mul_zero, sub_zero]
      push_cast
      linarith
end

section
/-- Scale the cell side by b to make the total cost integral. -/
theorem large_ratio {r : ℝ} (hr : 2 ≤ r) (a b : ℕ)
    (hb : 0 < b) (ha : (a : ℝ) = r*b) : Counter r := by
  let R := ⌈r⌉₊
  have hR : r ≤ (R : ℝ) := Nat.le_ceil r
  have hr₂ : (R : ℝ) ≤ 2*r := by
    have h : (R : ℝ) < r+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hr₃ : 1 ≤ R := by exact_mod_cast show (1 : ℝ) ≤ R by linarith
  let t := 2*b
  have g : Good r 0 t (2*a) := by
    refine ⟨hr, by unfold t; omega, ?_, le_rfl, by simp⟩
    unfold t
    push_cast
    rw [ha]
    ring
  let u := 100 + 34*R*t
  let d := b*u
  have hu : u ≤ d := Nat.le_mul_of_pos_left _ hb
  have hd : 100 ≤ d := by unfold u at hu; omega
  have hd' : 34*R*t ≤ d*d := by
    exact le_trans (by unfold u at hu; omega : 34*R*t ≤ d)
      (Nat.le_mul_of_pos_right _ (by omega))
  have hd₁ : (100 : ℝ) ≤ d := by exact_mod_cast hd
  let h := 2*(d*d)
  have hh : 10 ≤ (h : ℝ) := by unfold h; push_cast; nlinarith
  let M := 12*d*u*a
  have he : (M : ℝ) = 6*h*r := by
    unfold M h d
    push_cast
    rw [ha]
    ring
  obtain ⟨m,hm,hlim,hmarg⟩ := exact_sizes (b := 32*R*d+2*R*d)
    (s := 2*R) (l := d*(32*R)) hr hh
    (by push_cast; linarith) (by push_cast; linarith) (dims hr hr₂ hd₁) he
  have hreg : m ≤ (d*d)*(32*R) := by
    have hp := mul_le_mul_of_nonneg_left hR (show 0 ≤ (d : ℝ)*d by positivity)
    have hrp := mul_nonneg (show 0 ≤ (d : ℝ)*d by positivity) (show 0 ≤ r by linarith)
    unfold h at hlim
    push_cast at hlim
    exact_mod_cast (show (m : ℝ) ≤ (d : ℝ)*d*(32*R) by linarith)
  exact Grid.build g (by omega : 0 < d) (by omega : 0 < 2*R) hm hreg
    (enough (by omega) hd') hmarg
end

section
/-- A leaf and a third vertex give two colors after deleting its neighbor. -/
theorem no_leaf_above_half {V : Type} [Fintype V] {r : ℝ}
    (hr' : r < 2) (hv3 : 3 ≤ Fintype.card V)
    (H : SimpleGraph V) (hs : Sound r H.Adj) (v : V) (hv : ∃! u, H.Adj v u) :
    False := by
  obtain ⟨u,hu,huniq⟩ := hv
  let T := fun x => x = u
  let c := fun x => x = v
  have hf : Fits H.Adj T c := by
    intro x y hx hy hxy
    have hx' : x ≠ v := by rintro rfl; exact hy (huniq y hxy)
    have hy' : y ≠ v := by rintro rfl; exact hx (huniq x hxy.symm)
    simp [c,hx',hy']
  have hn : count T = 1 := by
    rw [count_eq,Nat.cast_eq_one,card_eq_one]; exact ⟨u, by ext; simp [T]⟩
  have hp : ({u,v} : Finset V).card < (univ : Finset V).card := by
    rw [card_univ]
    have hle := card_insert_le u ({v} : Finset V)
    rw [card_singleton] at hle
    omega
  obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card hp
  simp only [mem_insert, mem_singleton, not_or] at hw
  obtain ⟨hwu, hwv⟩ := hw
  have hi : ({True,False} : Finset Prop) ⊆ ink T c := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact mem_ink.mpr ⟨v,hu.ne,by simp [c]⟩
    · exact mem_ink.mpr ⟨w,hwu,by simp [c,hwv]⟩
  have hh := hs T c hf
  have hh' := card_le_card hi
  simp at hh'
  rw [hn,mul_one] at hh
  exact (not_lt.mpr ((Nat.cast_le.mpr hh').trans hh)) (by norm_num; exact hr')
end

section
/-- For r = a/b, use a clique on 2b vertices joined to 2a isolated
vertices. Removing the whole clique realizes the prescribed ratio. -/
theorem split_graph {r : ℝ} (hr : 0 < r) (hr' : r < 2) (a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (he : (a : ℝ) = r*b) : Counter r := by
  let V := Fin (2*a) ⊕ Fin (2*b)
  let P : V → Prop := Sum.elim (fun _ => False) (fun _ => True)
  let L := fun x y : V => P x ∨ P y
  have hn : 3 ≤ Fintype.card V := by
    simp only [V, Fintype.card_sum, Fintype.card_fin]
    omega
  have hnP : count P = 2 * (b : ℝ) := by
    simp [P, V, count, Fintype.sum_sum_type]
  have hl : ∀ S : V → Prop, (∀ y, S (.inr y)) → 2 * (b : ℝ) ≤ count S := by
    intro S h
    unfold count
    rw [Fintype.sum_sum_type]
    apply le_add_of_nonneg_of_le (sum_nonneg fun _ _ => wt_nonneg _)
    simp [h]
  refine minimize (V := V) (L := L) hr (by omega) ?_ ?_ ?_
  · intro S A c hc
    by_cases h : ∀ y, S (.inr y)
    · have sub : ink S c ⊆ (univ : Finset (Fin (2*a))).image (fun x => c (.inl x)) := by
        intro u hu
        obtain ⟨x, hx, rfl⟩ := mem_ink.mp hu
        cases x with
        | inl i => exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
        | inr j => exact (hx (h j)).elim
      have hcard := (card_le_card sub).trans card_image_le
      rw [card_univ, Fintype.card_fin] at hcard
      apply le_max_of_le_right
      refine le_trans (Nat.cast_le.mpr hcard) ?_
      push_cast
      linarith [mul_le_mul_of_nonneg_left (hl S h) hr.le, congrArg (fun z : ℝ => 2*z) he]
    · obtain ⟨j,hj⟩ := not_forall.mp h
      apply le_max_of_le_left
      rw [Nat.cast_le_one, card_le_one]
      intro u hu v hv
      obtain ⟨x, hx, rfl⟩ := mem_ink.mp hu
      obtain ⟨y, hy, rfl⟩ := mem_ink.mp hv
      exact (hc hx hj (Or.inr trivial)).trans (hc hj hy (Or.inl trivial))
  · intro z _ hz hs
    have hc : Fits L P (id : V → V) := by
      intro x y hx hy hxy
      exact (hxy.elim hx hy).elim
    have sub : (univ : Finset (Fin (2*a))).image (Sum.inl : Fin (2*a) → V) ⊆
        ink P (id : V → V) := by
      intro u hu
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu
      exact mem_ink.mpr ⟨.inl i,id,rfl⟩
    have hc' := card_le_card sub
    rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin] at hc'
    have hbound := (Nat.cast_le.mpr hc').trans (hs P id hc)
    rw [hnP] at hbound
    push_cast at hbound
    have hpos : 1 ≤ (a : ℝ) := by exact_mod_cast ha
    have hlt := mul_lt_mul_of_pos_right hz (show 0 < (b : ℝ) by exact_mod_cast hb)
    rcases le_max_iff.mp hbound with hu | hu <;> linarith
  · intro H _ hs
    exact no_leaf_above_half hr' hn H hs
end

section
/-- Every positive rational occurs with its exact value. -/
theorem exact_rational (ε : ℚ) (hε : 0 < ε) :
    ∃ (n : ℕ), 2 ≤ n ∧ ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      MinTough G ε ∧ (∀ s : ℝ, (ε : ℝ) < s → ¬ Tough G s) ∧ ∀ v, G.degree v ≠ 1 := by
  let q := ε⁻¹
  have hq : 0 < q := inv_pos.mpr hε
  have hp := Rat.num_pos.mpr hq
  have hb := q.den_pos
  have hr : 0 < (q : ℝ) := by exact_mod_cast hq
  have he : (q.num.toNat : ℝ) = (q : ℝ)*q.den := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast (Int.toNat_of_nonneg hp.le)
  have hc : Counter (q : ℝ) := by
    rcases lt_or_ge (q : ℝ) 2 with hu | hl
    · exact split_graph hr hu _ _ (by omega) hb he
    · exact large_ratio hl _ _ hb he
  unfold Counter at hc
  simpa [q] using hc
end

section
/-- Transport the toughness bound between cuts by sets and by finite sets. -/
theorem by_sets {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℝ) :
    (∀ X : Set (Fin n), let c := Nat.card (G.induce Xᶜ).ConnectedComponent; 1 < c → s * (c : ℝ) ≤ (X.ncard : ℝ)) ↔ Tough G s := by
  constructor
  · intro h T hc
    have hi := h (T : Set (Fin n)) hc
    rw [Set.ncard_coe_finset] at hi
    exact hi
  · intro h X
    rw [← Set.coe_toFinset X, Set.ncard_coe_finset]
    exact h X.toFinset
end

end
end RationalTough

theorem Conjectures.Cuts.Refutee747e1f7051d3428a1341d09 : ¬ (by
  classical
  exact
    ∃ ε : ℚ, 0 < ε ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      let tough := fun (H : SimpleGraph V) (s : ℝ) =>
        ∀ X : Set V, let c := Nat.card (H.induce Xᶜ).ConnectedComponent; 1 < c → s * (c:ℝ) ≤ (X.ncard:ℝ)
      let minimal := fun t : ℝ =>
        (tough G t ∧ ∀ s : ℝ, t < s → ¬ tough G s) ∧
        ∀ e ∈ G.edgeSet, ¬ tough (G.deleteEdges {e}) t
      minimal (ε : ℝ) → ∃ v : V, G.degree v = 1) := by
  classical
  rintro ⟨ε,hε,h⟩
  obtain ⟨n,_,G,inst,⟨hG,hdel⟩,hsharp,hleaf⟩ :=
    RationalTough.exact_rational ε hε
  have hv := @h (Fin n) inferInstance G inst
  apply Exists.elim (hv ⟨⟨(RationalTough.by_sets G _).mpr hG, ?_⟩, ?_⟩)
  · exact hleaf
  · intro s hs ht
    exact hsharp s hs ((RationalTough.by_sets G s).mp ht)
  · intro e he ht
    exact hdel e he ((RationalTough.by_sets _ _).mp ht)
