import Conjectures.AntimagicGraphs.BiregularBipartiteStronglyAntimagic.Circuit

/-!
Signed ranks for Lemma 8 in Yunfei Li, Strongly antimagic biregular
bipartite graphs. Encode the two choices of half-rank ±(j - 1/2)
by the integers j and 1-j. The common translation cancels in differences.
-/
namespace BAM.Pairing
open BAM.Core Finset

def radius (z : ℤ) := max z (1-z)

def pole (j r : ℕ) : ℤ := if j % 2 = 0 then r else 1 - (r : ℤ)

def swing (j r : ℕ) : ℤ := if j % 2 = 0 then r else -(r : ℤ)

theorem pole_radius (j : ℕ) {r : ℕ} (hr : 1 ≤ r) : radius (pole j r) = r := by
  unfold radius pole
  split <;> omega

theorem consecutive {i j r s : ℕ} (hp : i % 2 ≠ j % 2) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    pole i r - pole j s = swing i (r + s - 1) := by
  unfold pole swing
  split <;> split <;> omega

variable {V : Type} {π : Equiv.Perm V} {S T : Finset V}

structure Gauge (π : Equiv.Perm V) (S : Finset V) where
  w : V → ℤ
  bound : ∀ x ∈ S, radius (w x) ≤ S.card
  ranks : Set.InjOn (fun v => radius (w v)) ↑S
  arcs : Set.InjOn (fun v => w v - w (π v)) ↑S

namespace Gauge
variable (G : Gauge π S)

theorem bound_arc (hs : Closed π S) {x : V} (hx : x ∈ S) :
    |G.w x - G.w (π x)| ≤ 2 * (S.card : ℤ) := by
  have h := G.bound x hx
  have h' := G.bound _ (hs x hx)
  unfold radius at h h'
  rw [abs_le]
  omega

include G in
theorem combine [DecidableEq V] (hs : Closed π S) (ht : Closed π T) (hd : Disjoint S T)
    (f : V → ℤ) (hb : ∀ x ∈ T, (S.card : ℤ) < radius (f x) ∧ radius (f x) ≤ S.card + T.card)
    (ha : ∀ x ∈ T, 2 * (S.card : ℤ) < |f x - f (π x)|)
    (hf : Set.InjOn (fun x => radius (f x)) ↑T)
    (he : Set.InjOn (fun x => f x - f (π x)) ↑T) : Nonempty (Gauge π (S ∪ T)) := by
  let w := fun v => if v ∈ S then G.w v else f v
  have hw : ∀ x ∈ S, w x = G.w x := fun _ hx => ite_eq_left hx
  have hw' : ∀ x ∈ T, w x = f x :=
    fun _ hx => ite_eq_right (fun h => disjoint_left.mp hd h hx)
  have hro : ∀ x ∈ S, radius (w x) ≤ S.card := by
    intro x hx
    rw [hw _ hx]; exact G.bound x hx
  have hrn : ∀ x ∈ T, (S.card : ℤ) < radius (w x) := by
    intro x hx
    rw [hw' _ hx]; exact (hb x hx).1
  have hao : ∀ x ∈ S, |w x - w (π x)| ≤ 2 * (S.card : ℤ) := by
    intro x hx
    rw [hw _ hx,hw _ (hs _ hx)]
    exact G.bound_arc hs hx
  have han : ∀ x ∈ T, 2 * (S.card : ℤ) < |w x - w (π x)| := by
    intro x hx
    rw [hw' _ hx,hw' _ (ht _ hx)]
    exact ha x hx
  refine ⟨⟨w,?_,?_,?_⟩⟩
  · intro x hx
    rw [card_union_of_disjoint hd, Nat.cast_add]
    rcases mem_union.mp hx with h|h
    · have := hro _ h
      omega
    · rw [hw' _ h]
      exact (hb x h).2
  · intro x hx y hy e
    change radius (w x) = radius (w y) at e
    rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with k|k
    · rw [hw _ h,hw _ k] at e; exact G.ranks h k e
    · exact ((lt_of_le_of_lt (hro _ h) (hrn _ k)).ne e).elim
    · exact ((lt_of_le_of_lt (hro _ k) (hrn _ h)).ne e.symm).elim
    · rw [hw' _ h,hw' _ k] at e; exact hf h k e
  · intro x hx y hy e
    change w x - w (π x) = w y - w (π y) at e
    rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with k|k
    · rw [hw _ h,hw _ (hs _ h),hw _ k,hw _ (hs _ k)] at e
      exact G.arcs h k e
    · exact ((lt_of_le_of_lt (hao _ h) (han _ k)).ne (congrArg abs e)).elim
    · exact ((lt_of_le_of_lt (hao _ k) (han _ h)).ne (congrArg abs e.symm)).elim
    · rw [hw' _ h,hw' _ (ht _ h),hw' _ k,hw' _ (ht _ k)] at e
      exact he h k e

theorem flat [Fintype V] (P : Gauge π univ) : Flat π := by
  let n := Fintype.card V
  let f := fun (v : V) (b : Bool) =>
    if b then ((n : ℤ) + 1 - P.w v).toNat else ((n : ℤ) + P.w v).toNat
  have hb : ∀ v, max (P.w v) (1-P.w v) ≤ (n : ℤ) :=
    fun v => by simpa [n,radius] using P.bound v (mem_univ _)
  have hr (v : V) (b : Bool) : 1 ≤ f v b ∧ f v b ≤ 2*n := by
    have := hb v
    unfold f
    split <;> omega
  have hi : Function.Injective (fun z : V × Bool => f z.1 z.2) := by
    rintro ⟨v,b⟩ ⟨u,c⟩ e
    have hv := hb v
    have hu := hb u
    have he : radius (P.w v) = radius (P.w u) := by
      unfold radius
      cases b <;> cases c <;> simp only [f,Bool.false_eq_true,ite_true,ite_false] at e <;> omega
    have h := P.ranks (mem_univ v) (mem_univ u) he
    subst u
    cases b <;> cases c <;> simp only [f,Bool.false_eq_true,ite_true,ite_false] at e <;>
      first | rfl | omega
  have ha : Function.Injective (fun v => f v false + f (π v) true) := by
    intro v u e
    have hv := hb v
    have hv' := hb (π v)
    have hu := hb u
    have hu' := hb (π u)
    apply P.arcs (mem_univ v) (mem_univ u)
    simp only [f,Bool.false_eq_true,ite_true,ite_false] at e
    dsimp only
    omega
  refine ⟨⟨f,hi,hr,ha⟩,?_⟩
  intro v
  have := hb v
  change f v false + f v true = 2*n+1
  simp only [f,Bool.false_eq_true,ite_true,ite_false]
  omega

end Gauge
end BAM.Pairing

/-! Sorted odd circuits and their coordinate functions. -/
namespace BAM.Pairing
open Finset BAM.Core
variable {V : Type} [DecidableEq V] {π : Equiv.Perm V} {S : Finset V}

structure Rows (π : Equiv.Perm V) (S : Finset V) where
  q : ℕ
  C : Fin q → Circuit π
  k : Fin q → ℕ
  len : ∀ i, (C i).n = 2*k i + 1
  mono : Monotone k
  sub : ∀ i, (C i).verts ⊆ S
  cover : ∀ v ∈ S, ∃ i, v ∈ (C i).verts
  part : ∀ i j, i ≠ j → Disjoint (C i).verts (C j).verts

namespace Rows
variable (D : Rows π S)

theorem pos (i : Fin D.q) : 1 ≤ D.k i := by
  have := D.len i
  have := (D.C i).size
  omega

def atV (i : Fin D.q) (t : ℕ) : V := (D.C i).f t

theorem mem (i : Fin D.q) {t : ℕ} (ht : t ≤ 2*D.k i) : D.atV i t ∈ S :=
  D.sub i ((D.C i).mem (by rw [D.len]; omega))

theorem step (i : Fin D.q) {t : ℕ} (ht : t < 2*D.k i) :
    π (D.atV i t) = D.atV i (t+1) := by
  unfold atV
  rw [(D.C i).step _ (by rw [D.len]; omega),D.len,ite_eq_left (by omega)]

theorem close (i : Fin D.q) : π (D.atV i (2*D.k i)) = D.atV i 0 := by
  unfold atV
  rw [(D.C i).step _ (by rw [D.len]; omega), D.len,ite_eq_right (by omega)]

theorem locate (v : V) (hv : v ∈ S) : ∃ (i : Fin D.q) (t : ℕ), t ≤ 2*D.k i ∧ D.atV i t = v := by
  obtain ⟨i,hi⟩ := D.cover v hv
  obtain ⟨t,ht,he⟩ := ((D.C i).mem_iff _).mp hi
  exact ⟨i,t,by rw [D.len] at ht; omega,he⟩

theorem unique {i j : Fin D.q} {t u : ℕ} (ht : t ≤ 2*D.k i) (hu : u ≤ 2*D.k j)
    (e : D.atV i t = D.atV j u) : i = j ∧ t = u := by
  have hi : D.atV i t ∈ (D.C i).verts := (D.C i).mem (by rw [D.len]; omega)
  have hj : D.atV j u ∈ (D.C j).verts := (D.C j).mem (by rw [D.len]; omega)
  have h : i = j := by
    by_contra hn
    exact disjoint_left.mp (D.part i j hn) hi (e.symm ▸ hj)
  subst j
  exact ⟨rfl, (D.C i).inj _ (by rw [D.len]; omega) _ (by rw [D.len]; omega) e⟩

theorem lift {M : Type} [Inhabited M] (a : Fin D.q → ℕ → M) :
    ∃ f : V → M, ∀ i, ∀ t ≤ 2*D.k i, f (D.atV i t) = a i t := by
  have h : ∀ v, ∃ m : M, ∀ i, ∀ t ≤ 2*D.k i, D.atV i t = v → m = a i t := by
    intro v
    by_cases hv : v ∈ S
    · obtain ⟨i,t,ht,rfl⟩ := D.locate _ hv
      refine ⟨a i t,?_⟩
      intro j u hu e
      obtain ⟨rfl,rfl⟩ := D.unique hu ht e
      rfl
    · exact ⟨default, fun i t ht he => (hv (he ▸ D.mem i ht)).elim⟩
  choose f hf using h
  exact ⟨f,fun i t ht => hf _ i t ht rfl⟩

end Rows
end BAM.Pairing

/-! Three initial ranks per odd circuit. The first two have prescribed
gap i+1, while all three columns increase strictly with the circuit index. -/
namespace BAM.Pairing
open Finset

def Chosen (q : ℕ) (a : ℕ → ℕ) : Prop := ∀ i < q,
    1 ≤ a i ∧ a i ≤ 2*i + 1 ∧
    (∀ j < i, a j < a i ∧ a j + j + 1 ≠ a i) ∧
    ∀ r, 1 ≤ r → r < a i → ∃ j < i, a j = r ∨ a j + j + 1 = r

theorem choose_first (q : ℕ) : ∃ a, Chosen q a := by
  induction q with
  | zero => exact ⟨fun _ => 0,fun i h => (Nat.not_lt_zero i h).elim⟩
  | succ q ih =>
    obtain ⟨a,ha⟩ := ih
    let B := (range q).image a ∪ (range q).image (fun j => a j + j + 1)
    have hB : ∀ r, r ∈ B ↔ ∃ j < q, a j = r ∨ a j + j + 1 = r := by
      intro r
      simp only [B,mem_union,mem_image,mem_range]
      constructor
      · rintro (⟨i,h,e⟩|⟨i,h,e⟩)
        · exact ⟨i,h,.inl e⟩
        · exact ⟨i,h,.inr e⟩
      · rintro ⟨i,h,e|e⟩
        · exact .inl ⟨i,h,e⟩
        · exact .inr ⟨i,h,e⟩
    have hb : B.card ≤ q + q := le_trans (card_union_le _ _)
      (Nat.add_le_add (card_image_le.trans (card_range q).le)
        (card_image_le.trans (card_range q).le))
    have hex : ∃ r : ℕ, 1 ≤ r ∧ r ≤ 2*q+1 ∧ r ∉ B := by
      obtain ⟨r,hr,hn⟩ := exists_mem_notMem_of_card_lt_card
        (show B.card < (Icc 1 (2*q+1)).card by rw [Nat.card_Icc]; omega)
      exact ⟨r,(mem_Icc.mp hr).1,(mem_Icc.mp hr).2,hn⟩
    let k := Nat.find hex
    have hk : 1 ≤ k ∧ k ≤ 2*q+1 ∧ k ∉ B := Nat.find_spec hex
    have hlo : ∀ j < q, a j < k ∧ a j + j + 1 ≠ k := by
      intro j hj
      constructor
      · rcases lt_trichotomy (a j) k with h|h|h
        · exact h
        · exact (hk.2.2 ((hB k).mpr ⟨j,hj,.inl h⟩)).elim
        · obtain ⟨l,hl,he⟩ := (ha j hj).2.2.2 k hk.1 h
          exact (hk.2.2 ((hB k).mpr ⟨l,hl.trans hj,he⟩)).elim
      · exact fun h => hk.2.2 ((hB k).mpr ⟨j,hj,.inr h⟩)
    have hgap : ∀ r, 1 ≤ r → r < k → ∃ j < q, a j = r ∨ a j + j + 1 = r := by
      intro r hr h
      apply (hB _).mp
      by_contra hn
      exact Nat.find_min hex h ⟨hr,by omega,hn⟩
    let a' := fun i => if i = q then k else a i
    have he : ∀ i < q, a' i = a i := fun i hi => ite_eq_right hi.ne
    refine ⟨a',?_⟩
    intro i hi
    have h' : ∀ j < i, a' j = a j := fun j hj => he j (by omega)
    have him : 1 ≤ a' i ∧ a' i ≤ 2*i+1 ∧
        (∀ j < i, a j < a' i ∧ a j + j + 1 ≠ a' i) ∧
        ∀ r, 1 ≤ r → r < a' i → ∃ j < i, a j = r ∨ a j + j + 1 = r := by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hh|rfl
      · rw [he i hh]
        exact ha i hh
      · rw [show a' i = k by simp [a']]
        exact ⟨hk.1,hk.2.1,hlo,hgap⟩
    refine ⟨him.1,him.2.1,?_,?_⟩
    · intro j hj
      rw [h' j hj]
      exact him.2.2.1 j hj
    · intro r hr hl
      obtain ⟨j,hj,e⟩ := him.2.2.2 r hr hl
      exact ⟨j,hj,by rw [h' j hj]; exact e⟩

structure Seeds (q : ℕ) where
  a : Fin q → ℕ
  b : Fin q → ℕ
  c : Fin q → ℕ
  a_mono : StrictMono a
  b_mono : StrictMono b
  c_mono : StrictMono c
  a_pos : ∀ i, 1 ≤ a i
  b_eq : ∀ i, b i = a i + i.val + 1
  ab : ∀ i j, a i ≠ b j
  ac : ∀ i j, a i < c j
  bc : ∀ i j, b i ≠ c j
  flank : ∀ i, b i < c i
  c_lo : ∀ i, q < c i
  c_hi : ∀ i, c i ≤ 3*q
  full : ∀ r, 1 ≤ r → r ≤ 3*q → ∃ i, a i = r ∨ b i = r ∨ c i = r

theorem mono_index {q r : ℕ} {f : Fin q → ℕ} (h : StrictMono f)
    (hr : ∀ i, r < f i) (i : Fin q) : r + i.val + 1 ≤ f i := by
  rcases i with ⟨i,hi⟩
  induction i with
  | zero => exact hr _
  | succ i ih =>
    have hm := h (show (⟨i,by omega⟩ : Fin q) < ⟨i+1,hi⟩ from Nat.lt_succ_self i)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) hm)

theorem seed_exists (q : ℕ) : Nonempty (Seeds q) := by
  obtain ⟨A,hA⟩ := choose_first q
  let a := fun i : Fin q => A i.val
  let b := fun i : Fin q => a i + i.val + 1
  have ha : StrictMono a := fun i j hij => ((hA j j.isLt).2.2.1 i hij).1
  have hb : StrictMono b := by
    intro i j hij
    have := ha hij
    unfold b
    omega
  have hab : ∀ i j, a i ≠ b j := by
    intro i j
    rcases lt_or_ge j i with h|h
    · exact ((hA i i.isLt).2.2.1 j h).2.symm
    · have := ha.monotone h
      unfold b
      omega
  have ha' : ∀ i, 1 ≤ a i ∧ a i ≤ 2*i.val+1 :=
    fun i => ⟨(hA i i.isLt).1,(hA i i.isLt).2.1⟩
  let T := (univ.image a) ∪ (univ.image b)
  let S := Icc 1 (3*q) \ T
  have haT : ∀ i, a i ∈ T := fun i => mem_union.mpr (.inl (mem_image_of_mem a (mem_univ i)))
  have hbT : ∀ i, b i ∈ T := fun i => mem_union.mpr (.inr (mem_image_of_mem b (mem_univ i)))
  have hd : Disjoint (univ.image a) (univ.image b) := by
    apply disjoint_left.mpr
    intro z hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,hj⟩ := mem_image.mp hy
    exact hab i j hj.symm
  have hs : T ⊆ Icc 1 (3*q) := by
    intro r h
    apply mem_Icc.mpr
    rcases mem_union.mp h with h'|h'
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h'
      have := ha' i
      omega
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h'
      have := ha' i
      unfold b
      omega
  have hc : S.card = q := by
    rw [show S = Icc 1 (3*q) \ T from rfl, card_sdiff_of_subset hs,Nat.card_Icc]
    unfold T
    rw [card_union_of_disjoint hd,card_image_of_injective _ ha.injective,
      card_image_of_injective _ hb.injective,card_univ,Fintype.card_fin]
    omega
  let c := S.orderEmbOfFin hc
  have hcm : ∀ i, c i ∈ S := S.orderEmbOfFin_mem hc
  have hcl : ∀ i, 1 ≤ c i ∧ c i ≤ 3*q := fun i => mem_Icc.mp (mem_sdiff.mp (hcm i)).1
  have hct : ∀ i, c i ∉ T := fun i => (mem_sdiff.mp (hcm i)).2
  have hbc : ∀ i j, b i ≠ c j := fun i j e => hct j (e ▸ hbT i)
  have hac : ∀ i j, a i < c j := by
    intro i j
    rcases lt_trichotomy (a i) (c j) with h|h|h
    · exact h
    · exact (hct j (h ▸ haT i)).elim
    obtain ⟨l,hl,he⟩ := (hA i i.isLt).2.2.2 _ (hcl j).1 h
    let z : Fin q := ⟨l,hl.trans i.isLt⟩
    apply (hct j _).elim
    rcases he with h'|h'
    · exact h' ▸ haT z
    · exact h' ▸ hbT z
  refine ⟨⟨a,b,c,ha,hb,c.strictMono,fun i => (ha' i).1,fun _ => rfl,hab,hac,hbc,?_,?_,
    fun i => (hcl i).2,?_⟩⟩
  · intro i
    have hh : b i ≤ c i := mono_index c.strictMono (hac i) i
    exact hh.lt_of_ne (hbc i i)
  · intro i
    let k : Fin q := ⟨q-1,by have := i.isLt; omega⟩
    have h := mono_index ha (r := 0) (fun j => (ha' j).1) k
    have := hac k i
    have : k.val = q-1 := rfl
    omega
  · intro r hr hu
    by_cases h : r ∈ T
    · rcases mem_union.mp h with h'|h'
      · obtain ⟨i,_,hi⟩ := mem_image.mp h'; exact ⟨i,.inl hi⟩
      · obtain ⟨i,_,hi⟩ := mem_image.mp h'; exact ⟨i,.inr (.inl hi)⟩
    · have h' : r ∈ Set.range c := by
        rw [show Set.range c = (↑S : Set ℕ) from S.range_orderEmbOfFin hc]
        exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hr,hu⟩,h⟩
      obtain ⟨i,hi⟩ := h'
      exact ⟨i,.inr (.inr hi)⟩

end BAM.Pairing

/-!
Order the first three entries per circuit by the chosen seed values.
For j ≥ 2, the j-th layer repeats the relative order of the first layer,
omitting all entries of circuits with radius less than j.
-/
namespace BAM.Pairing
open Finset BAM.Core

theorem slot_lt {q a b d e : ℕ} (hd : d ≤ 3*q) (he : 1 ≤ e) (h : a < b) :
    a*(3*q) + d < b*(3*q) + e := by
  have hu := Nat.mul_le_mul_right (3*q) h
  rw [Nat.succ_mul] at hu
  omega

theorem slot_eq {q a b d e : ℕ} (hd : 1 ≤ d ∧ d ≤ 3*q) (he : 1 ≤ e ∧ e ≤ 3*q)
    (h : a*(3*q)+d = b*(3*q)+e) : a = b ∧ d = e := by
  rcases lt_trichotomy a b with h'|rfl|h'
  · exact ((slot_lt hd.2 he.1 h').ne h).elim
  · exact ⟨rfl,Nat.add_left_cancel h⟩
  · exact ((slot_lt he.2 hd.1 h').ne h.symm).elim

variable {V : Type} [DecidableEq V] {π : Equiv.Perm V} {S : Finset V}

namespace Rows
variable (D : Rows π S) (P : Seeds D.q)

def layer (i : Fin D.q) (t : ℕ) := if t ≤ D.k i then t else 2*D.k i+1-t

def slot (i : Fin D.q) (t : ℕ) :=
  if t = 0 then P.a i else if t ≤ D.k i then P.c i else P.b i

def key (i : Fin D.q) (t : ℕ) := (D.layer i t - 1) * (3*D.q) + D.slot P i t

theorem slot_range (i : Fin D.q) (t : ℕ) : 1 ≤ D.slot P i t ∧ D.slot P i t ≤ 3*D.q := by
  have h₁ := P.a_pos i
  have h₂ := P.b_eq i
  have h₃ := P.flank i
  have h₄ := P.c_hi i
  unfold slot
  split_ifs <;> omega

theorem key_pos (i : Fin D.q) (t : ℕ) : 1 ≤ D.key P i t :=
  (D.slot_range P i t).1.trans (Nat.le_add_left _ _)

theorem key_a (i : Fin D.q) : D.key P i 0 = P.a i := by
  simp [key,layer,slot]

theorem key_b (i : Fin D.q) : D.key P i (2*D.k i) = P.b i := by
  have := D.pos i
  rw [key,layer,slot,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    show 2*D.k i+1-2*D.k i-1 = 0 by omega,zero_mul,zero_add]

theorem key_c (i : Fin D.q) : D.key P i 1 = P.c i := by
  simp [key,layer,slot,D.pos i]

theorem key_unique {i j : Fin D.q} {t u : ℕ} (ht : t ≤ 2*D.k i) (hu : u ≤ 2*D.k j)
    (h : D.key P i t = D.key P j u) : i = j ∧ t = u := by
  obtain ⟨hd,hs⟩ := slot_eq (D.slot_range P i t) (D.slot_range P j u) h
  unfold layer at hd
  unfold slot at hs
  split_ifs at hs
  · exact ⟨P.a_mono.injective hs,by omega⟩
  · exact ((P.ac i j).ne hs).elim
  · exact (P.ab i j hs).elim
  · exact ((P.ac j i).ne hs.symm).elim
  · have he := P.c_mono.injective hs
    subst j
    split_ifs at hd <;> omega
  · exact (P.bc j i hs.symm).elim
  · exact (P.ab j i hs.symm).elim
  · exact (P.bc i j hs).elim
  · have he := P.b_mono.injective hs
    subst j
    split_ifs at hd <;> omega

theorem key_before {i j : Fin D.q} {t u : ℕ}
    (h : D.layer i t - 1 < D.layer j u - 1) : D.key P i t < D.key P j u :=
  slot_lt (D.slot_range P i t).2 (D.slot_range P j u).1 h

theorem key_within {i j : Fin D.q} {t u : ℕ} (h : D.layer i t = D.layer j u) :
    D.key P i t < D.key P j u ↔ D.slot P i t < D.slot P j u := by
  simp only [key,h,Nat.add_lt_add_iff_left]

end Rows

def compress (S : Finset V) (f : V → ℕ) (x : V) :=
  (S.filter fun v => f v ≤ f x).card

theorem compress_range (f : V → ℕ) {v : V} (hv : v ∈ S) :
    1 ≤ compress S f v ∧ compress S f v ≤ S.card :=
  ⟨card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,le_rfl⟩⟩,card_le_card (filter_subset _ _)⟩

theorem compress_lt (f : V → ℕ) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    compress S f x < compress S f y ↔ f x < f y := by
  constructor
  · intro h
    by_contra! hn
    apply h.not_ge
    exact card_le_card fun z hz => mem_filter.mpr
      ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans hn⟩
  · intro h
    apply card_lt_card
    refine ⟨?_, fun hs => ?_⟩
    · exact fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans h.le⟩
    · exact h.not_ge (mem_filter.mp (hs (mem_filter.mpr ⟨hy,le_rfl⟩))).2

theorem compress_seed {f : V → ℕ} (hi : Set.InjOn f ↑S) (hp : ∀ v ∈ S, 1 ≤ f v)
    (x : V) (h : ∀ j, 1 ≤ j → j ≤ f x → ∃ y ∈ S, f y = j) :
    compress S f x = f x := by
  let T := S.filter (fun y => f y ≤ f x)
  have he : T.image f = Icc 1 (f x) := by
    ext j
    constructor
    · intro hj
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
      exact mem_Icc.mpr ⟨hp _ (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
    · intro hj
      obtain ⟨hl,hu⟩ := mem_Icc.mp hj
      obtain ⟨v,hv,hf⟩ := h j hl hu
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,by rw [hf]; exact hu⟩,hf⟩
  have hj : Set.InjOn f ↑T :=
    fun _ hx _ hy => hi (mem_filter.mp hx).1 (mem_filter.mp hy).1
  change T.card = f x
  rw [← card_image_of_injOn hj,he,Nat.card_Icc]
  omega

end BAM.Pairing

/-! Compress all keys. The first 3q ranks are already consecutive. -/
namespace BAM.Pairing
open Finset BAM.Core
variable {V : Type} [DecidableEq V] {π : Equiv.Perm V} {S : Finset V}

structure Scheme (D : Rows π S) (P : Seeds D.q) where
  r : V → ℕ
  inj : Set.InjOn r ↑S
  bound : ∀ v ∈ S, 1 ≤ r v ∧ r v ≤ S.card
  cmp : ∀ i, ∀ t ≤ 2*D.k i, ∀ j, ∀ u ≤ 2*D.k j,
    r (D.atV i t) < r (D.atV j u) ↔ D.key P i t < D.key P j u
  initial : ∀ i, ∀ t ≤ 2*D.k i, D.key P i t ≤ 3*D.q → r (D.atV i t) = D.key P i t

theorem make_scheme (D : Rows π S) (P : Seeds D.q) : Nonempty (Scheme D P) := by
  obtain ⟨f,hf⟩ := D.lift (D.key P)
  have hi : Set.InjOn f ↑S := by
    intro x hx y hy h
    obtain ⟨i,t,ht,rfl⟩ := D.locate _ hx
    obtain ⟨j,u,hu,rfl⟩ := D.locate _ hy
    rw [hf _ _ ht,hf _ _ hu] at h
    obtain ⟨rfl,rfl⟩ := D.key_unique P ht hu h
    rfl
  have hp : ∀ v ∈ S, 1 ≤ f v := by
    intro v hv
    obtain ⟨i,t,ht,rfl⟩ := D.locate _ hv
    rw [hf _ _ ht]
    exact D.key_pos P _ _
  have hfull : ∀ j, 1 ≤ j → j ≤ 3*D.q → ∃ v ∈ S, f v = j := by
    intro j hj hu
    obtain ⟨i,h|h|h⟩ := P.full j hj hu
    · exact ⟨_,D.mem i (t := 0) (by omega),
        by rw [hf _ _ (by omega),D.key_a P,h]⟩
    · exact ⟨_,D.mem i le_rfl,by rw [hf _ _ le_rfl,D.key_b P,h]⟩
    · have ht : 1 ≤ 2*D.k i := by have := D.pos i; omega
      exact ⟨_,D.mem i ht,by rw [hf _ _ ht,D.key_c P,h]⟩
  refine ⟨⟨compress S f, ?_, fun _ hv => compress_range _ hv,?_,?_⟩⟩
  · intro x hx y hy h
    apply hi hx hy
    rcases lt_trichotomy (f x) (f y) with he|he|he
    · exact (((compress_lt f hx hy).mpr he).ne h).elim
    · exact he
    · exact (((compress_lt f hy hx).mpr he).ne h.symm).elim
  · intro i t ht j u hu
    rw [compress_lt f (D.mem i ht) (D.mem j hu), hf _ _ ht, hf _ _ hu]
  · intro i t ht hk
    have he := hf i t ht
    rw [← he]
    exact compress_seed hi hp _ (fun j hj h => hfull j hj (h.trans (he.le.trans hk)))

namespace Scheme
variable {D : Rows π S} {P : Seeds D.q} (W : Scheme D P)

def rank (i : Fin D.q) (t : ℕ) := W.r (D.atV i t)

theorem pos (i : Fin D.q) {t : ℕ} (ht : t ≤ 2*D.k i) : 1 ≤ W.rank i t :=
  (W.bound _ (D.mem i ht)).1

theorem rank_a (i : Fin D.q) : W.rank i 0 = P.a i := by
  have h : D.key P i 0 ≤ 3*D.q := by
    rw [D.key_a]
    exact (P.ac i i).le.trans (P.c_hi i)
  exact (W.initial i _ (by omega) h).trans (D.key_a P _)

theorem rank_b (i : Fin D.q) : W.rank i (2*D.k i) = P.b i := by
  have h : D.key P i (2*D.k i) ≤ 3*D.q := by
    rw [D.key_b]
    exact (P.flank i).le.trans (P.c_hi i)
  exact (W.initial i _ le_rfl h).trans (D.key_b P _)

theorem rank_c (i : Fin D.q) : W.rank i 1 = P.c i := by
  have h : D.key P i 1 ≤ 3*D.q := by rw [D.key_c]; exact P.c_hi _
  exact (W.initial i _ (by have := D.pos i; omega) h).trans (D.key_c P _)

theorem earlier {i j : Fin D.q} {t u : ℕ} (ht : t ≤ 2*D.k i) (hu : u ≤ 2*D.k j)
    (h : D.layer i t - 1 < D.layer j u - 1) : W.rank i t < W.rank j u :=
  (W.cmp _ _ ht _ _ hu).mpr (D.key_before P h)

theorem within {i j : Fin D.q} {t u : ℕ} (ht : t ≤ 2*D.k i) (hu : u ≤ 2*D.k j)
    (h : D.layer i t = D.layer j u) :
    W.rank i t < W.rank j u ↔ D.slot P i t < D.slot P j u :=
  (W.cmp _ _ ht _ _ hu).trans (D.key_within P h)

theorem large (i : Fin D.q) {t : ℕ} (ht : t ≤ 2*D.k i)
    (h : 2 ≤ D.layer i t) : D.q < W.rank i t := by
  have h₁ := D.pos i
  have h₂ : D.layer i 1 = 1 := by simp [Rows.layer,h₁]
  have hc := W.earlier (i := i) (t := 1) (by omega) ht (by omega)
  rw [W.rank_c] at hc
  exact (P.c_lo i).trans hc

end Scheme
end BAM.Pairing

/-! Internal arcs on the two branches. The lower endpoint in the
layer order is the anchor. At the central arc both endpoints lie
in the same layer and the right-branch endpoint is its anchor. -/
namespace BAM.Pairing
open Finset BAM.Core
variable {V : Type} [DecidableEq V] {π : Equiv.Perm V} {S : Finset V}

structure Arc (D : Rows π S) where
  i : Fin D.q
  t : ℕ
  ht : t < 2*D.k i

namespace Arc
variable {D : Rows π S} (e : Arc D) (P : Seeds D.q)

def level := min e.t (2*D.k e.i - e.t)
def anchor := if e.t < D.k e.i then e.t else e.t+1
def child := if e.t < D.k e.i then e.t+1 else e.t

theorem anchor_ok : e.anchor ≤ 2*D.k e.i := by
  have := e.ht
  unfold anchor
  split <;> omega

theorem child_ok : e.child ≤ 2*D.k e.i := by
  have := e.ht
  unfold child
  split <;> omega

theorem parity : e.level % 2 = e.t % 2 := by
  have := e.ht
  unfold level
  omega

theorem level_bounds : e.level ≤ D.k e.i ∧ (e.level = D.k e.i ↔ e.t = D.k e.i) := by
  have := e.ht
  unfold level
  omega

theorem level_zero : e.level = 0 ↔ e.t = 0 := by
  have := e.ht
  unfold level
  omega

theorem anchor_layer : D.layer e.i e.anchor = e.level := by
  have := e.ht
  unfold Rows.layer anchor level
  split_ifs <;> omega

theorem child_layer : D.layer e.i e.child =
    if e.t = D.k e.i then e.level else e.level+1 := by
  have := e.ht
  unfold Rows.layer child level
  split_ifs <;> omega

theorem child_layers : e.level ≤ D.layer e.i e.child ∧ D.layer e.i e.child ≤ e.level+1 := by
  rw [e.child_layer]
  split <;> omega

theorem anchor_seed (h : e.level = 0) : D.slot P e.i e.anchor = P.a e.i := by
  simp [anchor,e.level_zero.mp h,Rows.slot,show 0 < D.k e.i from D.pos e.i]

theorem anchor_side (h : e.level ≠ 0) :
    D.slot P e.i e.anchor = P.c e.i ∨ D.slot P e.i e.anchor = P.b e.i := by
  have ht := e.level_zero.not.mp h
  by_cases hc : e.t < D.k e.i
  · left; simp [anchor,hc,Rows.slot,ht,hc.le]
  · right; simp [anchor,hc,Rows.slot,show ¬ e.t+1 ≤ D.k e.i by omega]

theorem anchor_last (h : e.t = D.k e.i) : D.slot P e.i e.anchor = P.b e.i := by
  simp [anchor,h,Rows.slot]

theorem child_seed (h : e.level = 0) : D.slot P e.i e.child = P.c e.i := by
  simp [child,e.level_zero.mp h,Rows.slot,D.pos e.i,show 0 < D.k e.i from D.pos e.i]

theorem child_last (h : e.t = D.k e.i) : D.slot P e.i e.child = P.c e.i := by
  simp [child,h,Rows.slot,show D.k e.i ≠ 0 from Nat.ne_zero_of_lt (D.pos e.i)]

theorem repeated (h : e.level ≠ 0) (h' : e.t ≠ D.k e.i) :
    D.slot P e.i e.child = D.slot P e.i e.anchor := by
  have ht := e.level_zero.not.mp h
  by_cases hc : e.t < D.k e.i
  · simp [child,anchor,hc,Rows.slot,hc.le,show e.t+1 ≤ D.k e.i from hc,ht]
  · simp [child,anchor,hc,Rows.slot,ht,show ¬e.t ≤ D.k e.i by omega,
      show ¬e.t+1 ≤ D.k e.i by omega]

theorem unique_anchor {f : Arc D}
    (he : D.atV e.i e.anchor = D.atV f.i f.anchor) : e.i = f.i ∧ e.t = f.t := by
  obtain ⟨hi,ht⟩ := D.unique e.anchor_ok f.anchor_ok he
  have he' := e.ht
  have hf' := f.ht
  unfold anchor at ht
  rw [hi] at ht he'
  exact ⟨hi, by split_ifs at ht <;> omega⟩

end Arc
end BAM.Pairing

/-! Arc magnitudes strictly increase with the anchor within each layer.
The only shortened steps are the central arcs, whose circuits occur first
among those present at this depth. -/
namespace BAM.Pairing.Scheme
open Finset BAM.Core
variable {V : Type} [DecidableEq V] {π : Equiv.Perm V} {S : Finset V}
    {D : Rows π S} {P : Seeds D.q} (W : Scheme D P)

def first (e : Arc D) := W.rank e.i e.anchor

def second (e : Arc D) := W.rank e.i e.child

theorem first_pos (e : Arc D) : 1 ≤ W.first e := W.pos _ e.anchor_ok

theorem second_large (e : Arc D) : D.q < W.second e := by
  have h := D.pos e.i
  have he := e.ht
  unfold second
  by_cases hc : e.t = 0 ∨ (e.t = D.k e.i ∧ D.k e.i = 1)
  · have hu : e.child = 1 := by unfold Arc.child; split <;> omega
    rw [hu,W.rank_c]
    exact P.c_lo _
  · apply W.large _ e.child_ok
    unfold Rows.layer Arc.child
    by_cases ha : e.t < D.k e.i
    · rw [ite_eq_left ha,ite_eq_left (by omega)]
      omega
    · rw [ite_eq_right ha]
      split <;> omega

theorem total (e : Arc D) :
    W.first e + W.second e = W.rank e.i e.t + W.rank e.i (e.t+1) := by
  unfold first second Arc.anchor Arc.child
  split <;> omega

theorem first_lt {e f : Arc D} (h : e.level = f.level) :
    W.first e < W.first f ↔ D.slot P e.i e.anchor < D.slot P f.i f.anchor :=
  W.within e.anchor_ok f.anchor_ok (by rw [e.anchor_layer,f.anchor_layer,h])

theorem last_first {e f : Arc D} (h : e.level = f.level)
    (he : e.t = D.k e.i) (hf : f.t ≠ D.k f.i) : W.first e < W.first f := by
  have h₁ := e.level_bounds.2.mpr he
  have h₂ := f.level_bounds
  have hi : e.i < f.i := by
    by_contra! hn
    have := D.mono hn
    omega
  rw [W.first_lt h,e.anchor_last P he]
  have hn : f.level ≠ 0 := by have := D.pos e.i; omega
  rcases f.anchor_side P hn with hc|hb
  · rw [hc]; exact (P.b_mono hi).trans (P.flank _)
  · rw [hb]; exact P.b_mono hi

theorem same_layer {e f : Arc D} (h : e.level = f.level) (hlt : W.first e < W.first f) :
    W.second e < W.second f := by
  have hs := (W.first_lt h).mp hlt
  have hl : D.layer e.i e.child = D.layer f.i f.child ↔
      ((e.t = D.k e.i) ↔ (f.t = D.k f.i)) := by
    rw [e.child_layer,f.child_layer,h]
    split_ifs <;> omega
  by_cases he : e.t = D.k e.i
  · by_cases hf : f.t = D.k f.i
    · apply (W.within e.child_ok f.child_ok (hl.mpr (iff_of_true he hf))).mpr
      rw [e.anchor_last P he,f.anchor_last P hf] at hs
      rw [e.child_last P he,f.child_last P hf]
      exact P.c_mono (P.b_mono.lt_iff_lt.mp hs)
    · apply W.earlier e.child_ok f.child_ok
      rw [e.child_layer,f.child_layer,ite_eq_left he,ite_eq_right hf]
      have h₁ := e.level_bounds.2.mpr he
      have h₂ := D.pos e.i
      omega
  · by_cases hf : f.t = D.k f.i
    · exact (hlt.asymm (W.last_first h.symm hf he)).elim
    · apply (W.within e.child_ok f.child_ok (hl.mpr (iff_of_false he hf))).mpr
      by_cases hj : e.level = 0
      · have hk := h.symm.trans hj
        rw [e.anchor_seed P hj,f.anchor_seed P hk] at hs
        rw [e.child_seed P hj,f.child_seed P hk]
        exact P.c_mono (P.a_mono.lt_iff_lt.mp hs)
      · have hk : f.level ≠ 0 := fun h' => hj (h.trans h')
        rw [e.repeated P hj he, f.repeated P hk hf]
        exact hs

theorem later_layer {e f : Arc D} (h : e.level+2 ≤ f.level) :
    W.first e + W.second e < W.first f + W.second f := by
  have h₁ : W.first e < W.first f := by
    apply W.earlier e.anchor_ok f.anchor_ok
    rw [e.anchor_layer,f.anchor_layer]
    omega
  have h₂ : W.second e < W.second f := by
    apply W.earlier e.child_ok f.child_ok
    have := e.child_layers
    have := f.child_layers
    omega
  omega

theorem arc_unique (e f : Arc D) (hp : e.t % 2 = f.t % 2)
    (hh : W.first e + W.second e = W.first f + W.second f) :
    e.i = f.i ∧ e.t = f.t := by
  have hl : e.level = f.level := by
    rw [← e.parity, ← f.parity] at hp
    by_contra he
    rcases lt_or_gt_of_ne he with h|h
    · exact (W.later_layer (e := e) (f := f) (by omega)).ne hh
    · exact (W.later_layer (e := f) (f := e) (by omega)).ne hh.symm
  rcases lt_trichotomy (W.first e) (W.first f) with h|h|h
  · have := W.same_layer hl h
    omega
  · exact e.unique_anchor (W.inj (D.mem _ e.anchor_ok) (D.mem _ f.anchor_ok) h)
  · have := W.same_layer hl.symm h
    omega

theorem pair_large (i : Fin D.q) (t : ℕ) (ht : t < 2*D.k i) :
    D.q < W.rank i t + W.rank i (t+1) - 1 := by
  let e : Arc D := ⟨i,t,ht⟩
  change D.q < W.rank e.i e.t + W.rank e.i (e.t+1) - 1
  rw [← W.total]
  have := W.first_pos e
  have := W.second_large e
  omega

theorem pair_unique (i : Fin D.q) (t : ℕ) (ht : t < 2*D.k i)
    (j : Fin D.q) (u : ℕ) (hu : u < 2*D.k j) (hp : t % 2 = u % 2)
    (hh : W.rank i t + W.rank i (t+1) = W.rank j u + W.rank j (u+1)) :
    i = j ∧ t = u := by
  apply W.arc_unique ⟨i,t,ht⟩ ⟨j,u,hu⟩ hp
  rw [W.total,W.total]
  exact hh

end BAM.Pairing.Scheme

namespace BAM.Pairing
open Finset BAM.Core

lemma swing_unique {q t u r s : ℕ} (hr : q < r-1) (hs : q < s-1)
    (he : swing t (r-1) = swing u (s-1)) : t % 2 = u % 2 ∧ r = s := by
  unfold swing at he
  split_ifs at he <;> omega

lemma swing_ne_small {q t r : ℕ} (hr : q < r-1) (i : Fin q) :
    swing t (r-1) ≠ (i.val : ℤ) + 1 := by
  unfold swing
  split <;> omega

theorem odd_gauge {V : Type} [DecidableEq V] {π : Equiv.Perm V} {S : Finset V}
    {D : Rows π S} {P : Seeds D.q} (W : Scheme D P)
    (h : ∀ (i : Fin D.q) (t : ℕ), t < 2*D.k i → D.q < W.rank i t + W.rank i (t+1) - 1)
    (hi : ∀ (i : Fin D.q) (t : ℕ), t < 2*D.k i →
      ∀ (j : Fin D.q) (u : ℕ), u < 2*D.k j → t % 2 = u % 2 →
      W.rank i t + W.rank i (t+1) = W.rank j u + W.rank j (u+1) → i = j ∧ t = u) :
    Nonempty (Gauge π S) := by
  obtain ⟨w,hw⟩ := D.lift (fun i t => pole t (W.rank i t))
  have hr (v : V) (hv : v ∈ S) : radius (w v) = W.r v := by
    obtain ⟨i,t,ht,rfl⟩ := D.locate _ hv
    rw [hw _ _ ht,pole_radius _ (W.pos i ht)]
    rfl
  have ha (i : Fin D.q) (t : ℕ) (ht : t < 2*D.k i) :
      w (D.atV i t) - w (π (D.atV i t)) = swing t (W.rank i t + W.rank i (t+1) - 1) := by
    rw [D.step i ht,hw _ _ ht.le,hw _ _ ht]
    exact consecutive (by omega) (W.pos i ht.le) (W.pos i ht)
  have hb (i : Fin D.q) :
      w (D.atV i (2*D.k i)) - w (π (D.atV i (2*D.k i))) = (i.val : ℤ)+1 := by
    rw [D.close i,hw _ _ le_rfl,hw _ _ (by omega), W.rank_b, W.rank_a, P.b_eq]
    unfold pole
    rw [ite_eq_left (by omega),ite_eq_left (by omega)]
    omega
  refine ⟨⟨w, ?_, ?_, ?_⟩⟩
  · intro v hv
    rw [hr _ hv]
    exact Nat.cast_le.mpr (W.bound _ hv).2
  · intro x hx y hy he
    change radius (w x) = radius (w y) at he
    rw [hr _ hx,hr _ hy] at he
    exact W.inj hx hy (Nat.cast_injective he)
  · intro x hx y hy he
    change w x - w (π x) = w y - w (π y) at he
    obtain ⟨i,t,ht,rfl⟩ := D.locate _ hx
    obtain ⟨j,u,hu,rfl⟩ := D.locate _ hy
    rcases lt_or_eq_of_le ht with ht|rfl <;> rcases lt_or_eq_of_le hu with hu|rfl
    · rw [ha i t ht,ha j u hu] at he
      obtain ⟨hp,hs⟩ := swing_unique (h i t ht) (h j u hu) he
      obtain ⟨rfl,rfl⟩ := hi i t ht j u hu hp hs
      rfl
    · rw [ha i t ht,hb j] at he
      exact (swing_ne_small (h i t ht) j he).elim
    · rw [hb i,ha j u hu] at he
      exact (swing_ne_small (h j u hu) i he.symm).elim
    · rw [hb i,hb j] at he
      have hij : i = j := Fin.ext (by omega)
      rw [hij]

end BAM.Pairing

/-! Append even circuits using the order 1,...,L-2,L,L-1. -/
namespace BAM.Pairing
open Finset BAM.Core

def offset (L i : ℕ) : ℕ :=
  if i+2 = L then L else if i+1 = L then L-1 else i+1

def nxt (L i : ℕ) : ℕ := if i+1 < L then i+1 else 0

theorem offset_range {L i : ℕ} (hl : 2 ≤ L) (hi : i < L) :
    1 ≤ offset L i ∧ offset L i ≤ L := by
  unfold offset
  split_ifs <;> omega

theorem offset_inj {L i j : ℕ} (hi : i < L) (hj : j < L)
    (h : offset L i = offset L j) : i = j := by
  unfold offset at h
  split_ifs at h <;> omega

theorem nxt_lt {L i : ℕ} (hi : i < L) : nxt L i < L := by
  unfold nxt
  split <;> omega

theorem offset_pair {L i : ℕ} (hl : 2 < L) (hi : i < L) :
    offset L i + offset L (nxt L i) =
    if i+1 = L then L else if i+2 = L then 2*L-1 else
      if i+3 = L then 2*L-2 else 2*i+3 := by
  by_cases h : i+1 < L
  · rw [nxt, ite_eq_left h]
    unfold offset
    split_ifs <;> omega
  · rw [nxt, ite_eq_right h]
    unfold offset
    split_ifs <;> omega

theorem offset_unique {L i j : ℕ} (hl : 2 ≤ L) (he : L % 2 = 0)
    (hi : i < L) (hj : j < L) (hp : i % 2 = j % 2)
    (h : offset L i + offset L (nxt L i) = offset L j + offset L (nxt L j)) :
    i = j := by
  by_cases h' : 2 < L
  · rw [offset_pair h' hi,offset_pair h' hj] at h
    split_ifs at h <;> omega
  · omega

def evenAt (b L i : ℕ) : ℤ := pole i (b + offset L i)

theorem even_difference {L i : ℕ} (b : ℕ) (hl : 2 ≤ L) (he : L % 2 = 0) (hi : i < L) :
    evenAt b L i - evenAt b L (nxt L i) =
    swing i (2*b + offset L i + offset L (nxt L i) - 1) := by
  have h := offset_range hl hi
  have h' := offset_range hl (nxt_lt hi)
  have hp : i % 2 ≠ nxt L i % 2 := by unfold nxt; split <;> omega
  rw [evenAt,evenAt,consecutive hp (by omega) (by omega)]
  congr 1
  omega

theorem even_far {L i : ℕ} (b : ℕ) (hl : 2 ≤ L) (he : L % 2 = 0) (hi : i < L) :
    2 * (b : ℤ) < |evenAt b L i - evenAt b L (nxt L i)| := by
  have h := offset_range hl hi
  have h' := offset_range hl (nxt_lt hi)
  rw [even_difference b hl he hi]
  unfold swing
  split <;> simp only [abs_neg, Int.abs_natCast] <;> omega

theorem even_unique {L i j b : ℕ} (hl : 2 ≤ L) (he : L % 2 = 0)
    (hi : i < L) (hj : j < L)
    (h : evenAt b L i - evenAt b L (nxt L i) = evenAt b L j - evenAt b L (nxt L j)) :
    i = j := by
  have h₁ := offset_range hl hi
  have h₂ := offset_range hl (nxt_lt hi)
  have h₃ := offset_range hl hj
  have h₄ := offset_range hl (nxt_lt hj)
  rw [even_difference b hl he hi, even_difference b hl he hj] at h
  unfold swing at h
  apply offset_unique hl he hi hj <;> split_ifs at h <;> omega

variable {V : Type} [DecidableEq V] {π : Equiv.Perm V} {S : Finset V}

theorem append_even (G : Gauge π S) (hs : Closed π S) (C : Circuit π)
    (hd : Disjoint S C.verts) (he : C.n % 2 = 0) : Nonempty (Gauge π (S ∪ C.verts)) := by
  let f := fun v => if h : v ∈ C.verts then
    evenAt S.card C.n (((C.mem_iff _).mp h).choose) else (0 : ℤ)
  have hf : ∀ i < C.n, f (C.f i) = evenAt S.card C.n i := by
    intro i hi
    have h := (C.mem_iff _).mp (C.mem hi)
    unfold f
    rw [dite_eq_left (C.mem hi)]
    exact congrArg _ (C.inj _ h.choose_spec.1 _ hi h.choose_spec.2)
  have hr : ∀ i < C.n, radius (f (C.f i)) = ((S.card + offset C.n i : ℕ) : ℤ) := by
    intro i hi
    have := offset_range C.size hi
    rw [hf _ hi,evenAt,pole_radius _ (by omega)]
  have ha : ∀ i < C.n, f (C.f i) - f (π (C.f i)) =
      evenAt S.card C.n i - evenAt S.card C.n (nxt C.n i) := by
    intro i hi
    rw [C.step _ hi,hf _ hi]
    exact congrArg (evenAt S.card C.n i - ·) (hf _ (nxt_lt hi))
  refine G.combine hs C.closed hd f ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (C.mem_iff _).mp hx
    rw [hr _ hi,C.card]
    have := offset_range C.size hi
    omega
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (C.mem_iff _).mp hx
    rw [ha _ hi]
    exact even_far S.card C.size he hi
  · intro x hx y hy h
    obtain ⟨i,hi,rfl⟩ := (C.mem_iff _).mp hx
    obtain ⟨j,hj,rfl⟩ := (C.mem_iff _).mp hy
    dsimp only at h
    rw [hr _ hi,hr _ hj] at h
    exact congrArg C.f (offset_inj hi hj (by omega))
  · intro x hx y hy h
    obtain ⟨i,hi,rfl⟩ := (C.mem_iff _).mp hx
    obtain ⟨j,hj,rfl⟩ := (C.mem_iff _).mp hy
    dsimp only at h
    rw [ha _ hi,ha _ hj] at h
    exact congrArg C.f (even_unique C.size he hi hj h)

end BAM.Pairing

namespace BAM.Pairing
open Finset BAM.Core

variable {V : Type} [DecidableEq V] {π : Equiv.Perm V} {S : Finset V}

lemma shortest_cycle [Fintype V] (hp : ∀ v, π v ≠ v)
    (hs : Closed π S) (hn : S.Nonempty) :
    ∃ C : Circuit π, C.verts ⊆ S ∧ ∀ D : Circuit π, D.verts ⊆ S → C.n ≤ D.n := by
  classical
  have he : ∃ n : ℕ, ∃ C : Circuit π, C.verts ⊆ S ∧ C.n = n := by
    obtain ⟨C,h⟩ := get_cycle π hp S hs hn
    exact ⟨_, C, h, rfl⟩
  obtain ⟨C,h,e⟩ := Nat.find_spec he
  refine ⟨C,h,fun D hd => ?_⟩
  rw [e]
  exact Nat.find_min' he ⟨D,hd,rfl⟩


lemma rows_empty (π : Equiv.Perm V) : Nonempty (Rows π ∅) := by
  refine ⟨⟨0,Fin.elim0,Fin.elim0,(fun i => Fin.elim0 i),?_,(fun i => Fin.elim0 i),?_,(fun i => Fin.elim0 i)⟩⟩
  · exact fun {i} => Fin.elim0 i
  · exact fun _ h => (notMem_empty _ h).elim

lemma prepend_row (C : Circuit π) (hc : C.verts ⊆ S) (ho : C.n % 2 ≠ 0)
    (hm : ∀ D : Circuit π, D.verts ⊆ S → C.n ≤ D.n)
    (R : Rows π (S \ C.verts)) : Nonempty (Rows π S) := by
  have sub (i) : (R.C i).verts ⊆ S := Subset.trans (R.sub i) sdiff_subset
  have dis (i) : Disjoint C.verts (R.C i).verts := by
    exact disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp (R.sub i hy)).2 hx)
  let k := C.n/2
  have hlen : C.n = 2*k+1 := by unfold k; omega
  have hle (i) : k ≤ R.k i := by
    have h := hm (R.C i) (sub i)
    rw [R.len] at h
    omega
  refine ⟨⟨R.q+1,Fin.cons C R.C,Fin.cons k R.k,?_,?_,?_,?_,?_⟩⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using hlen
    | succ i => simpa only [Fin.cons_succ] using R.len i
  · intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact le_rfl
      | succ j => simpa only [Fin.cons_succ,Fin.cons_zero] using hle j
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (not_le.mpr (Fin.succ_pos i) hij).elim
      | succ j =>
        simpa only [Fin.cons_succ] using R.mono (Fin.succ_le_succ_iff.mp hij)
  · intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using hc
    | succ i => simpa only [Fin.cons_succ] using sub i
  · intro v hv
    by_cases h : v ∈ C.verts
    · exact ⟨0,by simpa only [Fin.cons_zero] using h⟩
    · obtain ⟨i,hi⟩ := R.cover v (mem_sdiff.mpr ⟨hv,h⟩)
      exact ⟨i.succ,by simpa only [Fin.cons_succ] using hi⟩
  · intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j => simpa only [Fin.cons_succ,Fin.cons_zero] using dis j
    | succ i =>
      cases j using Fin.cases with
      | zero => simpa only [Fin.cons_succ,Fin.cons_zero] using (dis i).symm
      | succ j =>
        simpa only [Fin.cons_succ] using R.part i j (fun h => hij (congrArg Fin.succ h))

lemma row_remove (C : Circuit π) (hc : C.verts ⊆ S) : S \ C.verts ⊂ S := by
  refine ⟨sdiff_subset, ?_⟩
  obtain ⟨x,hx⟩ := C.nonempty
  exact fun h => (mem_sdiff.mp (h (hc hx))).2 hx

lemma odd_rows [Fintype V] (hp : ∀ v, π v ≠ v) (S : Finset V) (hs : Closed π S)
    (ho : ∀ C : Circuit π, C.verts ⊆ S → C.n % 2 ≠ 0) : Nonempty (Rows π S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · exact rows_empty π
    obtain ⟨C,hc,hm⟩ := shortest_cycle hp hs hn
    obtain ⟨R⟩ := ih _ (row_remove C hc) (hs.sdiff C.closed)
      (fun D hD => ho D (Subset.trans hD sdiff_subset))
    exact prepend_row C hc (ho C hc) hm R

lemma gauge_on [Fintype V] (hp : ∀ v, π v ≠ v)
    (supply : ∀ S : Finset V, Rows π S → Nonempty (Gauge π S))
    (S : Finset V) (hs : Closed π S) : Nonempty (Gauge π S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ C : Circuit π, C.verts ⊆ S ∧ C.n % 2 = 0
    · obtain ⟨C,hc,he⟩ := h
      have hs' := hs.sdiff C.closed
      obtain ⟨G⟩ := ih _ (row_remove C hc) hs'
      have hd : Disjoint (S \ C.verts) C.verts :=
        disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
      have hf := append_even G hs' C hd he
      rwa [sdiff_union_of_subset hc] at hf
    · obtain ⟨R⟩ := odd_rows hp S hs (fun C hc he => h ⟨C,hc,he⟩)
      exact supply S R

theorem reduce_gauge {V : Type} [Fintype V] [DecidableEq V] (π : Equiv.Perm V)
    (hp : ∀ v, π v ≠ v)
    (supply : ∀ S : Finset V, Rows π S → Nonempty (Gauge π S)) :
    Nonempty (Gauge π Finset.univ) :=
  gauge_on hp supply _ (fun _ _ => mem_univ _)

end BAM.Pairing

/-!
Lemma 8 of Yunfei Li, Strongly antimagic biregular bipartite graphs.
The odd circuits use a single ordered family of seeds. Each subsequent
layer repeats the relative order of the surviving branches. This also
covers families with only one odd circuit, as well as parallel 2-cycles.
-/
namespace BAM
open Pairing

theorem even_pairs {V : Type} [Fintype V] [DecidableEq V] (π : Equiv.Perm V)
    (hp : ∀ v, π v ≠ v) (hn : 3 ≤ Fintype.card V) : BAM.Core.Flat π := by
  have supply : ∀ S : Finset V, Rows π S → Nonempty (Gauge π S) := by
    intro S D
    obtain ⟨P⟩ := seed_exists D.q
    obtain ⟨W⟩ := make_scheme D P
    exact odd_gauge W W.pair_large W.pair_unique
  obtain ⟨G⟩ := reduce_gauge π hp supply
  exact G.flat

end BAM
