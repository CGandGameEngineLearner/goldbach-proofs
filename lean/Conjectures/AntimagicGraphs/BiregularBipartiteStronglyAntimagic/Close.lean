import Conjectures.AntimagicGraphs.BiregularBipartiteStronglyAntimagic.Coloring

/-! For every ordinary pair, bound the loss from the possible closing
jumps both on U and on U together with D. -/
namespace BAM.Close

open Finset

def ca (i : ℕ) := 3 + 2*i
def cb (i : ℕ) := 4 + 2*i

lemma ordinary_bounds {s g i : ℕ} (hsg : s = 2*g+2) (hi : i < g) :
    3 ≤ ca i ∧ ca i < cb i ∧ cb i ≤ s := by
  unfold ca cb
  omega

namespace Paint

variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
   [DecidableEq X] [DecidableEq Y] [Nonempty E]
   {s : ℕ} {B : Board X Y E s (s+1)} (P : Paint B)

noncomputable def loss (z : Y → ℕ) (i : ℕ) (x : X) : ℕ :=
  z (P.toY (cb i) x) + 1 - z (P.toY (ca i) x)

noncomputable def penalty (z : ℕ → Y → ℕ) (g : ℕ) (x : X) : ℕ :=
  ∑ i ∈ range g, P.loss (z i) i x

def LowJump (i : ℕ) (z : Y → ℕ) : Prop :=
  ∀ x, P.hole x ≠ ca i → P.hole x ≠ cb i →
    z (P.toY (ca i) x) ≤ z (P.toY (cb i) x) + 1

structure Ordinary (g : ℕ) (z : ℕ → Y → ℕ) : Prop where
  rank : ∀ i < g, Ranked (z i)
  jump : ∀ i < g, P.LowJump i (z i)
  costU : ∑ x ∈ P.U, P.penalty z g x ≤ g * P.U.card
  costUD : ∑ x ∈ P.U ∪ P.D, P.penalty z g x ≤ g * (P.U ∪ P.D).card

omit [Fintype Y] in
lemma pair_perm {i : ℕ} (ha : ca i ≤ s) (hb : cb i ≤ s) :
    ∃ σ : Equiv.Perm Y, ∀ x, P.hole x ≠ ca i → P.hole x ≠ cb i →
      σ (P.toY (cb i) x) = P.toY (ca i) x := by
  let A := {x : X // P.hole x ≠ ca i ∧ P.hole x ≠ cb i}
  have hin {m : ℕ} (hm : m ≤ s) (h : ∀ x : A, P.hole x ≠ m) :
      Function.Injective (fun x : A => P.toY m x) :=
    fun x y he => Subtype.ext (P.toY_inj hm (h x) (h y) he)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _
    (hin hb (fun x => x.property.2)) (hin ha (fun x => x.property.1))
  exact ⟨σ, fun x hx hx' => hσ ⟨x,hx,hx'⟩⟩

omit [Fintype X] in
lemma sum_loss {i : ℕ} (hb : cb i ≤ s) (σ : Equiv.Perm Y)
    (hσ : ∀ x, P.hole x ≠ ca i → P.hole x ≠ cb i →
      σ (P.toY (cb i) x) = P.toY (ca i) x)
    (z p : Y → ℕ) (hj : P.LowJump i z)
    (hm : ∀ k, ∑ y with k ≤ p y, z y ≤ ∑ y with k ≤ p y, z (σ y))
    (S : Finset X) (k : ℕ)
    (hh : ∀ x ∈ S, P.hole x ≠ ca i ∧ P.hole x ≠ cb i)
    (hp : ∀ y, k ≤ p y ↔ P.toX (cb i) y ∈ S) :
    ∑ x ∈ S, P.loss z i x ≤ S.card := by
  have hin : Set.InjOn (P.toY (cb i)) (S : Set X) :=
    fun _ hx _ hy he => P.toY_inj hb (hh _ hx).2 (hh _ hy).2 he
  have he : univ.filter (fun y => k ≤ p y) = S.image (P.toY (cb i)) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, hp]
    constructor
    · exact fun h => mem_image.mpr ⟨_, h, P.toY_toX hb y⟩
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      rwa [P.toX_toY hb (hh x hx).2]
  have hsum := hm k
  rw [he, sum_image hin, sum_image hin] at hsum
  have hh' : ∑ x ∈ S, z (P.toY (cb i) x) ≤ ∑ x ∈ S, z (P.toY (ca i) x) :=
    hsum.trans (le_of_eq (sum_congr rfl (fun x hx => congrArg z (hσ x (hh x hx).1 (hh x hx).2))))
  have hcost : (∑ x ∈ S, P.loss z i x) + (∑ x ∈ S, z (P.toY (ca i) x)) =
      (∑ x ∈ S, z (P.toY (cb i) x)) + S.card := by
    calc
      _ = ∑ x ∈ S, (z (P.toY (cb i) x) + 1) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun x hx => Nat.sub_add_cancel (hj x (hh x hx).1 (hh x hx).2)
      _ = _ := by simp [sum_add_distrib]
  omega

omit [Fintype Y] [Nonempty E] in
lemma low_hole {i : ℕ} {x : X} (hx : x ∈ P.U ∪ P.D) :
    P.hole x ≠ ca i ∧ P.hole x ≠ cb i := by
  simp only [mem_union, U, D, P.missing_mem] at hx
  unfold ca cb
  omega

lemma choose_pair {i : ℕ} (ha : ca i ≤ s) (hb : cb i ≤ s) :
    ∃ z : Y → ℕ, Ranked z ∧ P.LowJump i z ∧
      (∑ x ∈ P.U, P.loss z i x) ≤ P.U.card ∧
      (∑ x ∈ P.U ∪ P.D, P.loss z i x) ≤ (P.U ∪ P.D).card := by
  obtain ⟨σ, hσ⟩ := P.pair_perm ha hb
  let p : Y → ℕ := fun y => if P.toX (cb i) y ∈ P.U then 2
    else if P.toX (cb i) y ∈ P.D then 1 else 0
  obtain ⟨z,hz,hj,hm⟩ := orbit_ranks σ p
  have hh : P.LowJump i z := by
    intro x h₁ h₂
    rw [← hσ x h₁ h₂]
    exact hj _
  refine ⟨z,hz,hh,?_,?_⟩
  · apply P.sum_loss hb σ hσ z p hh hm P.U 2
    · exact fun x hx => P.low_hole (mem_union.mpr (Or.inl hx))
    · intro y
      by_cases hU : P.toX (cb i) y ∈ P.U <;> by_cases hD : P.toX (cb i) y ∈ P.D <;> simp [p,hU,hD]
  · apply P.sum_loss hb σ hσ z p hh hm (P.U ∪ P.D) 1
    · exact fun _ hx => P.low_hole hx
    · intro y
      rw [mem_union]
      by_cases hU : P.toX (cb i) y ∈ P.U <;> by_cases hD : P.toX (cb i) y ∈ P.D <;> simp [p,hU,hD]

lemma ordinary {g : ℕ} (hsg : s = 2*g+2) :
    ∃ z : ℕ → Y → ℕ, P.Ordinary g z := by
  have hex (i : ℕ) : ∃ z : Y → ℕ, i < g → Ranked z ∧ P.LowJump i z ∧
      (∑ x ∈ P.U, P.loss z i x) ≤ P.U.card ∧
      (∑ x ∈ P.U ∪ P.D, P.loss z i x) ≤ (P.U ∪ P.D).card := by
    by_cases hi : i < g
    · obtain ⟨_,h₁,h₂⟩ := ordinary_bounds hsg hi
      obtain ⟨z,hz⟩ := P.choose_pair (h₁.le.trans h₂) h₂
      exact ⟨z,fun _ => hz⟩
    · exact ⟨fun _ => 0,fun h => (hi h).elim⟩
  choose z hz using hex
  refine ⟨z, fun i hi => (hz i hi).1, fun i hi => (hz i hi).2.1, ?_, ?_⟩
  · unfold penalty
    rw [sum_comm]
    exact (sum_le_sum fun i hi => (hz i (mem_range.mp hi)).2.2.1).trans (by simp)
  · unfold penalty
    rw [sum_comm]
    exact (sum_le_sum fun i hi => (hz i (mem_range.mp hi)).2.2.2).trans (by simp)

end Paint
end BAM.Close

/-! The short paths in Section 2.3 need only two layers of arcs. We use
their total penalties, which also bound the two maxima in Li's proof. -/
namespace BAM.Close

open Finset

structure Arcs (X Y : Type) [DecidableEq X] where
  A : Finset X
  W : Finset X
  a : X → Y
  b : X → Y
  sep : Disjoint A W
  injA : Set.InjOn a ↑A
  injB : Set.InjOn b ↑(A ∪ W)
  short : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, b x = a y → b y ≠ a z

namespace Arcs
variable {X Y : Type} [DecidableEq X] [DecidableEq Y] (H : Arcs X Y)

def middle := H.A.filter fun x => H.a x ∈ H.A.image H.b
def source := H.A \ H.middle
def sink := H.A.image H.b \ H.middle.image H.a
def both := H.A.image H.b ∪ H.source.image H.a
def isolated := H.W.filter fun x => H.b x ∉ H.both

variable {H} {x y : X}

lemma mem_middle : x ∈ H.middle ↔ x ∈ H.A ∧ H.a x ∈ H.A.image H.b := mem_filter
lemma mid_sub : H.middle ⊆ H.A := filter_subset _ _
lemma src_sub : H.source ⊆ H.A := sdiff_subset
lemma iso_sub : H.isolated ⊆ H.W := filter_subset _ _

lemma mid_image : H.middle.image H.a ⊆ H.A.image H.b := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact (mem_middle.mp hx).2

lemma sink_join : H.sink ∪ H.middle.image H.a = H.A.image H.b :=
  sdiff_union_of_subset mid_image

lemma sink_card : H.sink.card + H.middle.card = H.A.card := by
  have hb : Set.InjOn H.b ↑H.A :=
    H.injB.mono (fun _ h => mem_union.mpr (Or.inl h))
  have ha : Set.InjOn H.a ↑H.middle := H.injA.mono (show ↑H.middle ⊆ (H.A : Set X) from mid_sub)
  rw [sink, card_sdiff_of_subset mid_image, card_image_of_injOn ha, card_image_of_injOn hb]
  have := card_le_card (mid_sub (H := H))
  omega

lemma src_card : H.source.card + H.middle.card = H.A.card :=
  card_sdiff_add_card_eq_card mid_sub

lemma target_sink (hx : x ∈ H.middle) : H.b x ∈ H.sink := by
  obtain ⟨hx,hy⟩ := mem_middle.mp hx
  obtain ⟨y,hy,he⟩ := mem_image.mp hy
  refine mem_sdiff.mpr ⟨mem_image_of_mem _ hx, ?_⟩
  intro hh
  obtain ⟨z,hz,hz'⟩ := mem_image.mp hh
  exact H.short y hy x hx z (mid_sub hz) he hz'.symm

lemma new_middle (hx : x ∈ H.middle) : H.a x ∉ H.sink :=
  fun h => (mem_sdiff.mp h).2 (mem_image_of_mem _ hx)

lemma new_source (hx : x ∈ H.source) : H.a x ∉ H.A.image H.b :=
  fun h => (mem_sdiff.mp hx).2 (mem_middle.mpr ⟨src_sub hx,h⟩)

lemma src_or_mid (hx : x ∈ H.A) : x ∈ H.middle ∨ x ∈ H.source :=
  or_iff_not_imp_left.mpr fun h => mem_sdiff.mpr ⟨hx,h⟩

lemma src_inj : Set.InjOn H.a ↑H.source :=
  H.injA.mono (show ↑H.source ⊆ (H.A : Set X) from src_sub)

lemma mid_inj : Set.InjOn H.a ↑H.middle :=
  H.injA.mono (show ↑H.middle ⊆ (H.A : Set X) from mid_sub)

lemma iso_inj : Set.InjOn H.b ↑H.isolated :=
  H.injB.mono (fun _ h => mem_union.mpr (Or.inr (iso_sub h)))

lemma mark_or_iso (hx : x ∈ H.W) :
    (∃ y ∈ H.source, H.a y = H.b x) ∨ x ∈ H.isolated := by
  by_cases hh : H.b x ∈ H.both
  · rcases mem_union.mp hh with hb|ha
    · obtain ⟨y,hy,he⟩ := mem_image.mp hb
      have hxy := H.injB (mem_union.mpr (Or.inl hy)) (mem_union.mpr (Or.inr hx)) he
      exact (disjoint_left.mp H.sep (hxy ▸ hy) hx).elim
    · exact Or.inl (mem_image.mp ha)
  · exact Or.inr (mem_filter.mpr ⟨hx,hh⟩)

lemma targets {x : X} (hx : x ∈ H.A) : H.b x ∈ H.both :=
  mem_union.mpr (Or.inl (mem_image_of_mem _ hx))

lemma tails {x : X} (hx : x ∈ H.A) : H.a x ∈ H.both := by
  rcases src_or_mid hx with h|h
  · exact mem_union.mpr (Or.inl (mem_middle.mp h).2)
  · exact mem_union.mpr (Or.inr (mem_image_of_mem _ h))

end Arcs

namespace Paint
variable {X Y E : Type} [Fintype X] [Fintype E] [DecidableEq X] [DecidableEq Y]
    [Nonempty E] {s : ℕ} {B : Board X Y E s (s+1)} (P : Paint B)

noncomputable def arcs (hs : 4 ≤ s) (h : P.Short) : Arcs X Y where
  A := P.U
  W := P.D
  a := P.toY 0
  b := P.toY 2
  sep := P.sep
  injA := by
    intro x hx y hy
    have hh : P.hole x = 1 := P.missing_mem.mp hx
    have hh' : P.hole y = 1 := P.missing_mem.mp hy
    exact P.toY_inj (Nat.zero_le s) (by omega) (by omega)
  injB := by
    have hn : ∀ x ∈ P.U ∪ P.D, P.hole x ≠ 2 := by
      intro x hx
      simp only [mem_union, U, D, P.missing_mem] at hx
      omega
    exact fun x hx y hy => P.toY_inj (show 2 ≤ s by omega) (hn x hx) (hn y hy)
  short := fun x hx y hy z hz =>
    h x y z (P.missing_mem.mp hx) (P.missing_mem.mp hy) (P.missing_mem.mp hz)

end Paint
end BAM.Close

namespace BAM.Close.Arcs

open Finset
variable {X Y : Type} [DecidableEq X] [DecidableEq Y] (H : Arcs X Y)

def inc (d : X → ℕ) (z : Y → ℕ) (x : X) := z (H.a x) - (z (H.b x) + d x)

structure Increments (S : Finset X) (d : X → ℕ) (z : Y → ℕ) : Prop where
  pos : ∀ x ∈ S, z (H.b x) + d x < z (H.a x)
  inj : Set.InjOn (H.inc d z) ↑S

lemma mids (d : X → ℕ) :
    ∃ z, Placed (H.A.image H.b) (H.A.card + ∑ x ∈ H.middle, d x) z ∧
      H.Increments H.middle d z := by
  let M := ∑ x ∈ H.middle, d x
  let p := H.sink.card
  have hcard : p + H.middle.card = H.A.card := sink_card
  obtain ⟨z, hz⟩ := place_first H.sink
  let h := fun x => z (H.b x) + d x
  have hh (x : X) (hx : x ∈ H.middle) : h x ≤ p+M :=
    Nat.add_le_add (hz.bounds _ (target_sink hx)).2
      (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hx)
  obtain ⟨r, hr⟩ := choose_shifted H.middle h (p+M) ∅ hh
  have hrb (x : X) (hx : x ∈ H.middle) : p < r x ∧ r x ≤ H.A.card + M := by
    have ht := hr.bounds x hx
    rw [card_empty] at ht
    omega
  obtain ⟨w, hw, hold, hnew⟩ := hz.attach H.a mid_inj (fun _ hx => new_middle hx)
    r hr.inj (show H.sink.card ≤ H.A.card + M by unfold p at hcard; omega) hrb
  rw [sink_join] at hw
  have he (x : X) (hx : x ∈ H.middle) : H.inc d w x = r x - h x := by
    rw [inc, hnew x hx, hold _ (target_sink hx)]
  refine ⟨w,hw,?_,?_⟩
  · intro x hx
    rw [hnew x hx, hold _ (target_sink hx)]
    exact (hh x hx).trans_lt (hr.bounds x hx).1
  · intro x hx y hy hxy
    exact hr.distinct hx hy ((he x hx).symm.trans (hxy.trans (he y hy)))

lemma sources (d : X → ℕ) (q : ℕ) (hq : ∑ x ∈ H.A, d x ≤ q) :
    ∃ z, Placed H.both (2*H.A.card + q) z ∧ H.Increments H.A d z ∧
      ∀ x ∈ H.source, H.A.card + q < z (H.a x) := by
  obtain ⟨f, hf, hmid⟩ := H.mids d
  let M := ∑ x ∈ H.middle, d x
  let u := H.A.card
  let h := fun x => f (H.b x) + d x
  let bad := H.middle.image (H.inc d f)
  have hsum : (∑ x ∈ H.source, d x) + M ≤ q := by
    unfold source M
    rw [sum_sdiff mid_sub]
    exact hq
  have hh (x : X) (hx : x ∈ H.source) : h x ≤ u + q := by
    have h₁ : f (H.b x) ≤ u + M := (hf.bounds _ (mem_image_of_mem _ (src_sub hx))).2
    have h₂ : d x ≤ ∑ x ∈ H.source, d x :=
      single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hx
    unfold h
    omega
  obtain ⟨r, hr⟩ := choose_shifted H.source h (u+q) bad hh
  have hcard : H.source.card + H.middle.card = u := src_card
  have hbad : bad.card ≤ H.middle.card := card_image_le
  have hrb (x : X) (hx : x ∈ H.source) : u+M < r x ∧ r x ≤ 2*u + q := by
    have := hr.bounds x hx
    omega
  obtain ⟨z, hz, hold, hnew⟩ := hf.attach H.a src_inj (fun _ hx => new_source hx) r hr.inj
    (show u+M ≤ 2*u+q by omega) hrb
  have hta (x : X) (hx : x ∈ H.middle) : H.inc d z x = H.inc d f x := by
    rw [inc, inc, hold _ (mem_middle.mp hx).2, hold _ (mem_image_of_mem _ (mid_sub hx))]
  have htb (x : X) (hx : x ∈ H.source) : H.inc d z x = r x - h x := by
    rw [inc, hnew x hx, hold _ (mem_image_of_mem _ (src_sub hx))]
  have hdis (x : X) (hx : x ∈ H.middle) (y : X) (hy : y ∈ H.source) :
      H.inc d z x ≠ H.inc d z y := by
    rw [hta x hx, htb y hy]
    intro he
    exact hr.avoids y hy (mem_image.mpr ⟨x,hx,he⟩)
  refine ⟨z,hz,⟨?_,?_⟩,?_⟩
  · intro x hx
    rw [hold _ (mem_image_of_mem _ hx)]
    rcases src_or_mid hx with h₁|h₁
    · rw [hold _ (mem_middle.mp h₁).2]
      exact hmid.pos _ h₁
    · rw [hnew x h₁]
      exact (hh _ h₁).trans_lt (hr.bounds _ h₁).1
  · intro x hx y hy he
    rcases src_or_mid hx with h₁|h₁ <;> rcases src_or_mid hy with h₂|h₂
    · rw [hta _ h₁, hta _ h₂] at he
      exact hmid.inj h₁ h₂ he
    · exact (hdis _ h₁ _ h₂ he).elim
    · exact (hdis _ h₂ _ h₁ he.symm).elim
    · rw [htb _ h₁, htb _ h₂] at he
      exact hr.distinct h₁ h₂ he
  · intro x hx
    rw [hnew _ hx]
    exact (hr.bounds _ hx).1

end BAM.Close.Arcs

namespace BAM.Close.Arcs

open Finset
variable {X Y : Type} [DecidableEq X] [DecidableEq Y] [Fintype Y] (H : Arcs X Y)

structure Budget (d : X → ℕ) (g : ℕ) : Prop where
  hu : 1 ≤ H.A.card
  hw : H.W.card = H.A.card
  hg : 1 ≤ g
  size : Fintype.card Y = 2*(g+1)*H.A.card
  cost : ∑ x ∈ H.A, d x ≤ g*H.A.card
  total : ∑ x ∈ H.A ∪ H.W, d x ≤ 2*g*H.A.card

lemma short_ranks (d : X → ℕ) (g : ℕ) (h : H.Budget d g) :
    ∃ z, Ranked z ∧ H.Increments H.A d z ∧
      (∀ x ∈ H.A, g + H.inc d z x + H.A.card ≤ Fintype.card Y) ∧
      ∀ x ∈ H.W, g + H.A.card ≤ z (H.b x) + d x ∧ z (H.b x) + d x ≤ Fintype.card Y + g := by
  let u := H.A.card
  let J := ∑ x ∈ H.A, d x
  let q := max J (g-1)
  let Q := 2*g*u-J
  have hu : 1 ≤ u := h.hu
  have hg := h.hg
  have hw : H.W.card = u := h.hw
  have hn : Fintype.card Y = 2*(g*u) + 2*u := h.size.trans (by unfold u; ring)
  have hJ : J ≤ g*u := h.cost
  have hmul : g + u ≤ g*u + 1 := by nlinarith
  have hq : J ≤ q := le_max_left _ _
  have hq₁ : g-1 ≤ q := le_max_right _ _
  have hq₂ : q ≤ g*u := max_le hJ (by omega)
  have hq₃ : q ≤ J + (g-1) := max_le (by omega) (by omega)
  have hQ : J + Q = 2*(g*u) := by unfold Q; rw [Nat.mul_assoc]; omega
  have hD : ∑ x ∈ H.W, d x ≤ Q := by
    have ht : ∑ x ∈ H.A ∪ H.W, d x ≤ 2*g*u := h.total
    rw [sum_union H.sep, Nat.mul_assoc] at ht
    change J + _ ≤ _ at ht
    omega
  have hsub : H.isolated.card ≤ H.W.card := card_le_card iso_sub
  have hQ' : ∑ x ∈ H.isolated, d x ≤ Q :=
    (sum_le_sum_of_subset (f := d) iso_sub).trans hD
  obtain ⟨f, hf, hinc, hsrc⟩ := H.sources d q hq
  obtain ⟨r, hr, hrb⟩ := choose_low H.isolated d Q (by omega) hQ'
  let l := fun x => 2*u+q + r x
  have hl : Set.InjOn l ↑H.isolated :=
    fun _ hx _ hy he => hr hx hy (Nat.add_left_cancel he)
  have hb (x : X) (hx : x ∈ H.isolated) : 2*u+q < l x ∧ l x ≤ Fintype.card Y := by
    have := hrb _ hx
    unfold l
    omega
  obtain ⟨w, hw', hold, hnew⟩ := hf.attach H.b iso_inj
    (fun _ hx => (mem_filter.mp hx).2) l hl (show 2*u+q ≤ Fintype.card Y by omega) hb
  obtain ⟨z, hz, hwz⟩ := hw'.complete
  have hzold (y : Y) (hy : y ∈ H.both) : z y = f y :=
    (hwz y (mem_union.mpr (Or.inl hy))).trans (hold y hy)
  have hznew (x : X) (hx : x ∈ H.isolated) : z (H.b x) = l x :=
    (hwz _ (mem_union.mpr (Or.inr (mem_image_of_mem _ hx)))).trans (hnew x hx)
  have hzi (x : X) (hx : x ∈ H.A) : H.inc d z x = H.inc d f x := by
    rw [inc, inc, hzold _ (tails hx), hzold _ (targets hx)]
  refine ⟨z,hz,⟨?_,?_⟩,?_,?_⟩
  · intro x hx
    rw [hzold _ (tails hx), hzold _ (targets hx)]
    exact hinc.pos x hx
  · intro x hx y hy he
    rw [hzi _ hx, hzi _ hy] at he
    exact hinc.inj hx hy he
  · intro x hx
    have ha : f (H.a x) ≤ 2*u+q := (hf.bounds _ (tails hx)).2
    have hb' := (hf.bounds _ (targets hx)).1
    rw [hzi _ hx, inc]
    change g + _ + u ≤ _
    omega
  · intro x hx
    change g+u ≤ _ ∧ _ ≤ _
    rcases mark_or_iso hx with ⟨y,hy,he⟩|hi
    · rw [← he, hzold _ (mem_union.mpr (Or.inr (mem_image_of_mem _ hy)))]
      have hlo : u + q < f (H.a y) := hsrc _ hy
      have hup : f (H.a y) ≤ 2*u+q := (hf.bounds _ (tails (src_sub hy))).2
      have hd : d x ≤ Q := (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hx).trans hD
      omega
    · rw [hznew _ hi]
      have hd := hrb _ hi
      unfold l
      omega

def scoreA (d : X → ℕ) (g : ℕ) (z : Y → ℕ) (x : X) : ℤ :=
  (g : ℤ) - d x + z (H.a x) - z (H.b x)
def scoreW (d : X → ℕ) (g : ℕ) (z : Y → ℕ) (r : X → ℕ) (x : X) : ℤ :=
  (Fintype.card Y : ℤ) + r x - z (H.b x) + g - d x

structure Special (d : X → ℕ) (g : ℕ) (z : Y → ℕ) (r : X → ℕ) : Prop where
  rank : Ranked z
  placed : Placed H.W (Fintype.card Y) r
  injA : Set.InjOn (H.scoreA d g z) ↑H.A
  injW : Set.InjOn (H.scoreW d g z r) ↑H.W
  boundA : ∀ x ∈ H.A, (g : ℤ) < H.scoreA d g z x ∧
    H.scoreA d g z x + H.A.card ≤ (Fintype.card Y : ℤ)
  boundW : ∀ x ∈ H.W, (Fintype.card Y : ℤ) < H.scoreW d g z r x + H.A.card ∧
    H.scoreW d g z r x ≤ Fintype.card Y

lemma special (d : X → ℕ) (g : ℕ) (h : H.Budget d g) : ∃ z r, H.Special d g z r := by
  obtain ⟨z,hz,hi,hb,hw⟩ := H.short_ranks d g h
  let n := Fintype.card Y
  let u := H.A.card
  let v := fun x => n+g - (z (H.b x) + d x)
  have hv (x : X) (hx : x ∈ H.W) : v x + u ≤ n := by
    have ht := hw x hx
    unfold v u n
    omega
  obtain ⟨w, hj⟩ := choose_shifted H.W v n ∅ (fun x hx => le_trans (Nat.le_add_right _ _) (hv x hx))
  let r := fun x => w x - v x - u
  have hr (x : X) (hx : x ∈ H.W) : 1 ≤ r x ∧ r x ≤ n := by
    have hh := hj.bounds x hx
    rw [card_empty, h.hw] at hh
    have h₁ := hv x hx
    unfold r u at *
    omega
  have he (x : X) (hx : x ∈ H.W) : H.scoreW d g z r x + u = (w x : ℤ) := by
    have hl := (hj.bounds x hx).1
    have h₁ := hv x hx
    have h₂ := (hw x hx).2
    unfold scoreW r
    unfold v n at *
    omega
  refine ⟨z,r,hz,⟨?_,hr⟩,?_,?_,?_,?_⟩
  · intro x hx y hy hh
    have hx' := hv x hx
    have hy' := hv y hy
    have h₁ := (hj.bounds _ hx).1
    have h₂ := (hj.bounds _ hy).1
    apply hj.distinct hx hy
    unfold r at hh
    dsimp only
    omega
  · intro x hx y hy hh
    have h₁ := hi.pos _ hx
    have h₂ := hi.pos _ hy
    apply hi.inj hx hy
    unfold scoreA at hh
    unfold inc
    omega
  · intro x hx y hy hh
    have h₁ := he _ hx
    have h₂ := he _ hy
    apply hj.inj hx hy
    omega
  · intro x hx
    have h₁ := hi.pos x hx
    have h₂ := hb x hx
    unfold inc at h₂
    unfold scoreA
    omega
  · intro x hx
    have h₁ := he _ hx
    have h₂ := hj.bounds _ hx
    rw [card_empty, h.hw] at h₂
    unfold u at h₁
    unfold n at h₂
    omega

end BAM.Close.Arcs

/-! Transfer ranks within each color to labels on the edges and compute
the two families of vertex sums. -/
namespace BAM.Close

open Finset

variable {X Y E : Type} [Fintype E] [Fintype Y] [DecidableEq X] [DecidableEq Y]
   {s : ℕ} {B : Board X Y E s (s+1)}

def tile (n : ℕ) (z : Y → ℕ) (y : Y) : ℤ :=
  (n : ℤ) * Fintype.card Y + z y

def rev (z : Y → ℕ) (y : Y) := Fintype.card Y + 1 - z y

def base (N a b : ℕ) : ℤ := (a : ℤ)*N + (b : ℤ)*N + N + 1

omit [DecidableEq Y] in
lemma Ranked.rev {z : Y → ℕ} (hz : Ranked z) : Ranked (Close.rev z) := by
  constructor
  · intro y z' he
    have h₁ := hz.2 y
    have h₂ := hz.2 z'
    apply hz.1
    unfold Close.rev at he
    omega
  · intro y
    have := hz.2 y
    unfold Close.rev
    omega

omit [DecidableEq Y] in
lemma complement (a b : ℕ) {z : Y → ℕ} (hz : Ranked z) (y t : Y) :
    tile a z y + tile b (rev z) t = base (Fintype.card Y) a b + z y - z t := by
  unfold tile rev base
  rw [Nat.cast_sub ((hz.2 t).2.trans (Nat.le_succ _)), Nat.cast_succ]
  ring

namespace Paint

variable (P : Paint B)

def number (r : ℕ → Y → ℕ) (e : E) := P.c e * Fintype.card Y + r (P.c e) (B.R e)

lemma number_cast (r : ℕ → Y → ℕ) (e : E) :
    (P.number r e : ℤ) = tile (P.c e) (r (P.c e)) (B.R e) := by
  simp [number,tile]

lemma less_color {r : ℕ → Y → ℕ} (hr : ∀ n ≤ s, Ranked (r n)) {e e' : E}
    (he : P.c e < P.c e') : P.number r e < P.number r e' := by
  have hh := Nat.mul_le_mul_right (Fintype.card Y) (show P.c e + 1 ≤ P.c e' from he)
  rw [Nat.add_mul, one_mul] at hh
  have hl := ((hr _ (P.le e)).2 (B.R e)).2
  have hu := ((hr _ (P.le e')).2 (B.R e')).1
  unfold number
  omega

lemma number_bij [Fintype X] [DecidableEq E] {r : ℕ → Y → ℕ} (hr : ∀ n ≤ s, Ranked (r n)) :
    Set.BijOn (P.number r) Set.univ (Set.Icc 1 (Fintype.card E)) := by
  have hi : Function.Injective (P.number r) := by
    intro e e' he
    have hh : P.c e = P.c e' := by
      rcases lt_trichotomy (P.c e) (P.c e') with h|h|h
      · exact ((P.less_color hr h).ne he).elim
      · exact h
      · exact ((P.less_color hr h).ne he.symm).elim
    unfold number at he
    rw [hh] at he
    exact P.right ((hr _ (P.le e')).1 (Nat.add_left_cancel he)) hh
  have hm (e : E) : 1 ≤ P.number r e ∧ P.number r e ≤ Fintype.card E := by
    have h₁ := (hr _ (P.le e)).2 (B.R e)
    have h₂ := Nat.mul_le_mul_right (Fintype.card Y) (P.le e)
    rw [B.card_right, Nat.mul_comm (Fintype.card Y), Nat.add_mul, one_mul]
    unfold number
    omega
  have he : univ.image (P.number r) = Icc 1 (Fintype.card E) := by
    apply eq_of_subset_of_card_le
    · intro n hn
      obtain ⟨e,_,rfl⟩ := mem_image.mp hn
      exact mem_Icc.mpr (hm e)
    · rw [Nat.card_Icc, card_image_of_injective _ hi, card_univ]
      omega
  refine ⟨fun e _ => hm e, hi.injOn, ?_⟩
  intro n hn
  obtain ⟨e,_,he⟩ := mem_image.mp (he.symm ▸ mem_Icc.mpr hn : n ∈ univ.image (P.number r))
  exact ⟨e,Set.mem_univ _,he⟩

variable [Nonempty E]

noncomputable def leftTile (x : X) (n : ℕ) (z : Y → ℕ) : ℤ :=
  if P.hole x = n then 0 else tile n z (P.toY n x)

lemma sum_left (r : ℕ → Y → ℕ) (x : X) :
    ((∑ e with B.L e = x, P.number r e : ℕ) : ℤ) =
      ∑ n ∈ range (s+1), P.leftTile x n (r n) := by
  have hhole : P.hole x ∈ range (s+1) := mem_range.mpr (Nat.lt_succ_of_le (P.hole_le x))
  rw [Nat.cast_sum, ← (range (s+1)).sum_erase_add _ hhole,
    show P.leftTile x (P.hole x) (r (P.hole x)) = 0 by simp [leftTile], add_zero]
  apply sum_bij (fun e _ => P.c e)
  · intro e he
    have h := P.hole_ne e
    rw [(mem_filter.mp he).2] at h
    exact mem_erase.mpr ⟨h.symm, mem_range.mpr (Nat.lt_succ_of_le (P.le _))⟩
  · intro e he e' he' hc
    exact P.left ((mem_filter.mp he).2.trans (mem_filter.mp he').2.symm) hc
  · intro n hn
    obtain ⟨hne, hle⟩ := mem_erase.mp hn
    obtain ⟨h₁,h₂⟩ := P.edgeL_spec (Nat.le_of_lt_succ (mem_range.mp hle)) hne.symm
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,h₁⟩,h₂⟩
  · intro e he
    have hh := (mem_filter.mp he).2
    have hn := P.hole_ne e
    rw [hh] at hn
    obtain ⟨h₁,h₂⟩ := P.edgeL_spec (P.le _) hn
    have h₃ := P.left (h₁.trans hh.symm) h₂
    rw [P.number_cast, leftTile, ite_eq_right hn, toY, h₃]

omit [Nonempty E] in
lemma sum_right (r : ℕ → Y → ℕ) (y : Y) :
    ((∑ e with B.R e = y, P.number r e : ℕ) : ℤ) =
      ∑ n ∈ range (s+1), tile n (r n) y := by
  rw [Nat.cast_sum]
  apply sum_bij (fun e _ => P.c e)
  · exact fun e _ => mem_range.mpr (Nat.lt_succ_of_le (P.le _))
  · intro e he e' he' hc
    exact P.right ((mem_filter.mp he).2.trans (mem_filter.mp he').2.symm) hc
  · intro n hn
    obtain ⟨e,h₁,h₂⟩ := P.right_exists y (Nat.le_of_lt_succ (mem_range.mp hn))
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,h₁⟩,h₂⟩
  · intro e he
    rw [P.number_cast, (mem_filter.mp he).2]

end Paint
end BAM.Close

/-! Bounds on a left vertex's contribution from an ordinary pair of
colors, and the exact contribution when the missing color is small. -/
namespace BAM.Close

open Finset

def ordinaryBase (n g : ℕ) : ℤ := ∑ i ∈ range g, base n (ca i) (cb i)
def baseline (n g : ℕ) : ℤ := base n 0 2 + ordinaryBase n g

lemma sum_gap {g k : ℕ} (hk : k < g) (f h : ℕ → ℤ) (d : ℤ)
    (h₁ : ∀ i < g, f i ≤ h i) (h₂ : f k + d ≤ h k) :
    (∑ i ∈ range g, f i) + d ≤ ∑ i ∈ range g, h i := by
  have hh : (∑ i ∈ (range g).erase k, f i) ≤ ∑ i ∈ (range g).erase k, h i :=
    sum_le_sum fun i hi => h₁ i (mem_range.mp (mem_of_mem_erase hi))
  rw [← (range g).sum_erase_add f (mem_range.mpr hk),
    ← (range g).sum_erase_add h (mem_range.mpr hk)]
  omega

namespace Paint

variable {X Y E : Type} [Fintype E] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Nonempty E] {s : ℕ} {B : Board X Y E s (s+1)} (P : Paint B)

noncomputable def pair (a b : ℕ) (z : Y → ℕ) (x : X) :=
  P.leftTile x a z + P.leftTile x b (rev z)

noncomputable def pack (z : ℕ → Y → ℕ) (v : Y → ℕ) (g : ℕ) (x : X) :=
  P.pair 0 2 v x + ∑ i ∈ range g, P.pair (ca i) (cb i) (z i) x

lemma pair_both {a b : ℕ} {z : Y → ℕ} (hz : Ranked z) {x : X}
    (ha : P.hole x ≠ a) (hb : P.hole x ≠ b) :
    P.pair a b z x = base (Fintype.card Y) a b +
      z (P.toY a x) - z (P.toY b x) := by
  rw [pair, leftTile, leftTile, ite_eq_right ha, ite_eq_right hb, complement _ _ hz]

lemma pair_miss_a {a b : ℕ} {z : Y → ℕ} (hz : Ranked z) {x : X}
    (ha : P.hole x = a) (hb : P.hole x ≠ b) :
    P.pair a b z x = base (Fintype.card Y) a b -
      (a : ℤ) * Fintype.card Y - z (P.toY b x) := by
  rw [pair, leftTile, leftTile, ite_eq_left ha, ite_eq_right hb]
  unfold tile rev base
  rw [Nat.cast_sub ((hz.2 _).2.trans (Nat.le_succ _)), Nat.cast_succ]
  ring

lemma pair_miss_b {a b : ℕ} {z : Y → ℕ} (hz : Ranked z) {x : X}
    (ha : P.hole x ≠ a) (hb : P.hole x = b) :
    P.pair a b z x ≤ base (Fintype.card Y) a b - (b : ℤ) * Fintype.card Y - 1 := by
  rw [pair, leftTile, leftTile, ite_eq_right ha, ite_eq_left hb]
  have hh := (hz.2 (P.toY a x)).2
  unfold tile base
  omega

lemma ordinary_miss {i : ℕ} {z : Y → ℕ} (hz : Ranked z) {x : X}
    (h : P.hole x = ca i ∨ P.hole x = cb i) :
    P.pair (ca i) (cb i) z x + 3 * (Fintype.card Y : ℤ) + 1 ≤
      base (Fintype.card Y) (ca i) (cb i) := by
  have h₁ : (3 : ℤ) ≤ ca i := by unfold ca; omega
  have h₂ : (ca i : ℤ) < cb i := by unfold ca cb; omega
  have hpos : 0 ≤ (Fintype.card Y : ℤ) := by positivity
  rcases h with he | he
  · rw [P.pair_miss_a hz he (show P.hole x ≠ cb i by omega)]
    have hh := (hz.2 (P.toY (cb i) x)).1
    have hb := mul_le_mul_of_nonneg_right h₁ hpos
    omega
  · have hh := P.pair_miss_b hz (show P.hole x ≠ ca i by omega) he
    have hb := mul_le_mul_of_nonneg_right (h₁.trans h₂.le) hpos
    omega

variable [Fintype X] {P} {g : ℕ} {z : ℕ → Y → ℕ} {v : Y → ℕ}

lemma Ordinary.upper (h : P.Ordinary g z) (x : X) {i : ℕ} (hi : i < g) :
    P.pair (ca i) (cb i) (z i) x ≤ base (Fintype.card Y) (ca i) (cb i) + 1 := by
  by_cases hx : P.hole x = ca i ∨ P.hole x = cb i
  · have := P.ordinary_miss (h.rank i hi) hx
    omega
  · push Not at hx
    rw [P.pair_both (h.rank i hi) hx.1 hx.2]
    have := h.jump i hi x hx.1 hx.2
    omega

lemma Ordinary.sum_upper (h : P.Ordinary g z) (x : X) :
    (∑ i ∈ range g, P.pair (ca i) (cb i) (z i) x) ≤ ordinaryBase (Fintype.card Y) g + g := by
  refine (sum_le_sum fun i hi => h.upper x (mem_range.mp hi)).trans ?_
  simp [ordinaryBase, sum_add_distrib]

lemma Ordinary.sum_gap (h : P.Ordinary g z) (x : X) {k : ℕ} (hk : k < g)
    (hx : P.hole x = ca k ∨ P.hole x = cb k) :
    (∑ i ∈ range g, P.pair (ca i) (cb i) (z i) x) + 3 * (Fintype.card Y : ℤ) + 2 ≤
      ordinaryBase (Fintype.card Y) g + g := by
  have hg := Close.sum_gap hk _ _ (3 * (Fintype.card Y : ℤ) + 2)
    (fun i hi => h.upper x hi) (by have := P.ordinary_miss (h.rank k hk) hx; omega)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at hg
  unfold ordinaryBase
  omega

lemma Ordinary.sum_low (h : P.Ordinary g z) {x : X} (hx : x ∈ P.U ∪ P.D) :
    (∑ i ∈ range g, P.pair (ca i) (cb i) (z i) x) =
      ordinaryBase (Fintype.card Y) g + g - P.penalty z g x := by
  have he (i : ℕ) (hi : i ∈ range g) : P.pair (ca i) (cb i) (z i) x =
      base (Fintype.card Y) (ca i) (cb i) + 1 - (P.loss (z i) i x : ℤ) := by
    obtain ⟨ha,hb⟩ := P.low_hole (i := i) hx
    rw [P.pair_both (h.rank i (mem_range.mp hi)) ha hb, loss]
    have := h.jump i (mem_range.mp hi) x ha hb
    omega
  rw [sum_congr rfl he, sum_sub_distrib, sum_add_distrib, penalty, Nat.cast_sum]
  simp [ordinaryBase]

lemma Ordinary.pack_upper (h : P.Ordinary g z) (hv : Ranked v) (hsg : s = 2*g+2)
    {x : X} (hx : 2 ≤ P.hole x) : P.pack z v g x + 2 * (Fintype.card Y : ℤ) <
      baseline (Fintype.card Y) g + (g : ℤ) := by
  unfold pack baseline
  have ha : P.hole x ≠ 0 := by omega
  by_cases hb : P.hole x = 2
  · have hm := P.pair_miss_b hv ha hb
    norm_num at hm
    have := h.sum_upper x
    omega
  · have hm := P.hole_le x
    let k := (P.hole x - 3)/2
    have hk : k < g := by unfold k; omega
    have he : P.hole x = ca k ∨ P.hole x = cb k := by unfold ca cb k; omega
    have hu := h.sum_gap x hk he
    rw [P.pair_both hv ha hb]
    have h₁ := hv.2 (P.toY 0 x)
    have h₂ := hv.2 (P.toY 2 x)
    omega

end Paint
end BAM.Close

namespace BAM.Close

open Finset

variable {Y : Type} [Fintype Y]

def scheme (z : ℕ → Y → ℕ) (v w : Y → ℕ) : ℕ → Y → ℕ
  | 0 => v
  | 1 => w
  | 2 => rev v
  | n+3 => if n % 2 = 0 then z (n/2) else rev (z (n/2))

lemma scheme_a (z : ℕ → Y → ℕ) (v w : Y → ℕ) (i : ℕ) :
    scheme z v w (ca i) = z i := by
  rw [show ca i = 2*i+3 by unfold ca; omega, scheme,
    show 2*i % 2 = 0 by omega, ite_eq_left rfl, show 2*i/2 = i by omega]

lemma scheme_b (z : ℕ → Y → ℕ) (v w : Y → ℕ) (i : ℕ) :
    scheme z v w (cb i) = rev (z i) := by
  rw [show cb i = (2*i+1)+3 by unfold cb; omega, scheme,
    ite_eq_right (show (2*i+1) % 2 ≠ 0 by omega), show (2*i+1)/2 = i by omega]

lemma split_sum (g : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ range (2*g+2+1), f i =
      f 0 + f 2 + (∑ i ∈ range g, (f (ca i) + f (cb i))) + f 1 := by
  induction g with
  | zero => simp [sum_range_succ]; ring
  | succ g ih =>
    rw [show 2*(g+1)+2+1 = (2*g+2+1)+1+1 by omega,
      sum_range_succ, sum_range_succ, ih, sum_range_succ,
      show 2*g+2+1+1 = cb g by unfold cb; omega,
      show 2*g+2+1 = ca g by unfold ca; omega]
    ring

lemma sum_scheme {g : ℕ} {z : ℕ → Y → ℕ} {v w : Y → ℕ}
    (hz : ∀ i < g, Ranked (z i)) (hv : Ranked v) (y : Y) :
    (∑ i ∈ range (2*g+2+1), tile i (scheme z v w i) y) =
      baseline (Fintype.card Y) g + Fintype.card Y + w y := by
  have hp (i : ℕ) (hi : i ∈ range g) :
      tile (ca i) (scheme z v w (ca i)) y + tile (cb i) (scheme z v w (cb i)) y =
        base (Fintype.card Y) (ca i) (cb i) := by
    rw [scheme_a, scheme_b, complement _ _ (hz i (mem_range.mp hi))]
    ring
  rw [split_sum, sum_congr rfl hp, scheme, scheme, scheme, complement _ _ hv]
  unfold baseline ordinaryBase tile
  push_cast
  ring

namespace Paint

variable {X E : Type} [Fintype E] [DecidableEq X] [DecidableEq Y]
    [Nonempty E] {s : ℕ} {B : Board X Y E s (s+1)} (P : Paint B)

noncomputable def palette (z : ℕ → Y → ℕ) (v : Y → ℕ) (r : X → ℕ) :=
  scheme z v (fun y => r (P.toX 1 y))

noncomputable def totalL (z : ℕ → Y → ℕ) (v : Y → ℕ) (r : X → ℕ) (g : ℕ) (x : X) : ℤ :=
  P.pack z v g x + if P.hole x = 1 then 0 else (Fintype.card Y : ℤ) + r x

lemma left_number {g : ℕ} (hsg : s = 2*g+2)
    (z : ℕ → Y → ℕ) (v : Y → ℕ) (r : X → ℕ) (x : X) :
    ((∑ e with B.L e = x, P.number (P.palette z v r) e : ℕ) : ℤ) = P.totalL z v r g x := by
  let w := fun y => r (P.toX 1 y)
  have hone : P.leftTile x 1 (scheme z v w 1) =
      if P.hole x = 1 then 0 else (Fintype.card Y : ℤ) + r x := by
    rw [scheme, leftTile]
    split
    · rfl
    · rename_i h
      simp [tile, w, P.toX_toY (by omega) h]
  rw [P.sum_left]
  change (∑ i ∈ range (s+1), P.leftTile x i (scheme z v w i)) = _
  conv_lhs => arg 1; rw [hsg]
  rw [split_sum, hone]
  simp only [scheme_a, scheme_b, totalL, pack, pair]
  rfl

variable [Fintype X]

noncomputable def hasOne := univ \ P.U

omit [Fintype Y] [Nonempty E] in
lemma hasOne_mem {x : X} : x ∈ P.hasOne ↔ P.hole x ≠ 1 := by
  simp [hasOne,U,P.missing_mem]

omit [Fintype Y] [Nonempty E] in
lemma D_sub : P.D ⊆ P.hasOne := by
  intro x hx
  exact P.hasOne_mem.mpr (by rw [show P.hole x = 0 from P.missing_mem.mp hx]; decide)

lemma hasOne_card (hs : 1 ≤ s) : P.hasOne.card = Fintype.card Y := by
  rw [hasOne, card_sdiff_of_subset (subset_univ _), card_univ]
  have hh : P.U.card + Fintype.card Y = Fintype.card X := P.missing_card hs
  omega

variable {P}

lemma palette_rank {g : ℕ} {z : ℕ → Y → ℕ} {v : Y → ℕ} {r : X → ℕ}
    (hsg : s = 2*g+2) (ho : P.Ordinary g z) (hv : Ranked v)
    (hr : Placed P.hasOne (Fintype.card Y) r) :
    ∀ n ≤ s, Ranked (P.palette z v r n) := by
  intro n hn
  have hs : 1 ≤ s := by omega
  have hmem : ∀ y, P.toX 1 y ∈ P.hasOne := fun y => P.hasOne_mem.mpr (P.hole_toX hs y)
  by_cases h₀ : n = 0
  · subst n
    exact hv
  by_cases h₁ : n = 1
  · subst n
    change Ranked (fun y => r (P.toX 1 y))
    exact ⟨fun y w he => P.toX_inj hs (hr.inj (hmem y) (hmem w) he),
      fun y => hr.bounds _ (hmem y)⟩
  by_cases h₂ : n = 2
  · subst n
    exact hv.rev
  let i := (n-3)/2
  have hi : i < g := by unfold i; omega
  have he : n = ca i ∨ n = cb i := by unfold ca cb i; omega
  unfold palette
  rcases he with h|h
  · rw [h, scheme_a]; exact ho.rank i hi
  · rw [h, scheme_b]; exact (ho.rank i hi).rev

lemma Ordinary.right_number {g : ℕ} {z : ℕ → Y → ℕ} {v : Y → ℕ} (ho : P.Ordinary g z)
    (hsg : s = 2*g+2) (hv : Ranked v) (r : X → ℕ) (y : Y) :
    ((∑ e with B.R e = y, P.number (P.palette z v r) e : ℕ) : ℤ) =
      baseline (Fintype.card Y) g + Fintype.card Y + r (P.toX 1 y) := by
  rw [P.sum_right]
  conv_lhs => arg 1; rw [hsg]
  exact sum_scheme ho.rank hv y

end Paint
end BAM.Close

namespace BAM.Close

open Finset

variable {X Y E : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

namespace Arcs

omit [Fintype X] [DecidableEq Y] in
lemma Special.replace {H : Arcs X Y} {g : ℕ} {d r t : X → ℕ} {v : Y → ℕ}
    (h : H.Special d g v r) (he : ∀ x ∈ H.W, t x = r x) :
    H.Special d g v t := by
  have hh (x : X) (hx : x ∈ H.W) : H.scoreW d g v t x = H.scoreW d g v r x := by
    rw [scoreW, scoreW, he x hx]
  refine ⟨h.rank, ⟨?_,?_⟩, h.injA, ?_, h.boundA, ?_⟩
  · intro x hx y hy e
    rw [he _ hx, he _ hy] at e
    exact h.placed.inj hx hy e
  · intro x hx
    rw [he _ hx]
    exact h.placed.bounds x hx
  · intro x hx y hy e
    rw [hh _ hx, hh _ hy] at e
    exact h.injW hx hy e
  · intro x hx
    rw [hh _ hx]
    exact h.boundW x hx

end Arcs

namespace Paint

variable [Fintype E] [Nonempty E] {s : ℕ} {B : Board X Y E s (s+1)} (P : Paint B)

structure Plan (g : ℕ) where
  hs : 4 ≤ s
  hsg : s = 2*g+2
  short : P.Short
  z : ℕ → Y → ℕ
  v : Y → ℕ
  r : X → ℕ
  ord : P.Ordinary g z
  spec : (P.arcs hs short).Special (P.penalty z g) g v r
  assigned : Placed P.hasOne (Fintype.card Y) r
  room : (g : ℤ) + P.U.card ≤ (Fintype.card Y : ℤ)
  sorted : Set.InjOn (fun x => P.pack z v g x + (r x : ℤ)) ↑(P.hasOne \ P.D)

lemma plan [Nonempty Y] [DecidableEq E] {g : ℕ} (hs : 4 ≤ s) (hsg : s = 2*g+2)
    (hsh : P.Short) : Nonempty (P.Plan g) := by
  obtain ⟨z, hz⟩ := P.ordinary hsg
  obtain ⟨hu, hw, hn⟩ := P.sizes hs
  have hb : (P.arcs hs hsh).Budget (P.penalty z g) g := by
    refine ⟨hu, hw, by omega, ?_, hz.costU, ?_⟩
    · change Fintype.card Y = 2*(g+1)*P.U.card
      exact hn.trans (congrArg (· * P.U.card) (show s = 2*(g+1) by omega))
    · have ht := hz.costUD
      rw [card_union_of_disjoint P.sep, hw] at ht
      exact ht.trans (by change g * (P.U.card + P.U.card) ≤ 2*g*P.U.card; nlinarith)
  obtain ⟨v, r, hv⟩ := (P.arcs hs hsh).special _ _ hb
  have hr : Placed P.D (Fintype.card Y) r := hv.placed
  obtain ⟨r', hp, he, ho⟩ := hr.extend P.D_sub (P.hasOne_card (by omega)) (P.pack z v g)
  have hh : g + P.U.card ≤ Fintype.card Y := by nlinarith
  exact ⟨⟨hs,hsg,hsh,z,v,r',hz,hv.replace he,hp,by exact_mod_cast hh,ho⟩⟩

namespace Plan

variable {P} {g : ℕ} (Q : P.Plan g)

noncomputable def total (x : X) := P.totalL Q.z Q.v Q.r g x

lemma sum_U {x : X} (hx : x ∈ P.U) :
    Q.total x = baseline (Fintype.card Y) g +
      (P.arcs Q.hs Q.short).scoreA (P.penalty Q.z g) g Q.v x := by
  have hh : P.hole x = 1 := P.missing_mem.mp hx
  have hm := Q.ord.sum_low (mem_union.mpr (Or.inl hx))
  rw [total,totalL,ite_eq_left hh,pack,hm,
    P.pair_both Q.spec.rank (by omega : P.hole x ≠ 0) (by omega : P.hole x ≠ 2)]
  simp only [baseline, Arcs.scoreA, arcs]
  ring

lemma sum_D {x : X} (hx : x ∈ P.D) :
    Q.total x = baseline (Fintype.card Y) g +
      (P.arcs Q.hs Q.short).scoreW (P.penalty Q.z g) g Q.v Q.r x := by
  have hh : P.hole x = 0 := P.missing_mem.mp hx
  have hm := Q.ord.sum_low (mem_union.mpr (Or.inr hx))
  rw [total,totalL,ite_eq_right (show P.hole x ≠ 1 by omega),pack,hm,
    P.pair_miss_a Q.spec.rank hh (by omega : P.hole x ≠ 2)]
  simp only [baseline, Arcs.scoreW, arcs]
  ring

lemma sum_other {x : X} (hx : x ∈ P.hasOne \ P.D) :
    Q.total x = P.pack Q.z Q.v g x + ((Fintype.card Y : ℤ) + Q.r x) := by
  rw [total,totalL,ite_eq_right (P.hasOne_mem.mp (mem_sdiff.mp hx).1)]

lemma bound_U {x : X} (hx : x ∈ P.U) :
    baseline (Fintype.card Y) g + g < Q.total x ∧
      Q.total x + P.U.card ≤ baseline (Fintype.card Y) g + Fintype.card Y := by
  obtain ⟨h₁,h₂⟩ := Q.spec.boundA x hx
  rw [Q.sum_U hx]
  change _ + (P.U.card : ℤ) ≤ _ at h₂
  omega

lemma bound_D {x : X} (hx : x ∈ P.D) :
    baseline (Fintype.card Y) g + Fintype.card Y < Q.total x + P.U.card ∧
      Q.total x ≤ baseline (Fintype.card Y) g + Fintype.card Y := by
  obtain ⟨h₁,h₂⟩ := Q.spec.boundW x hx
  rw [Q.sum_D hx]
  change _ < _ + (P.U.card : ℤ) at h₁
  omega

lemma bound_other {x : X} (hx : x ∈ P.hasOne \ P.D) :
    Q.total x < baseline (Fintype.card Y) g + g := by
  obtain ⟨hx,hd⟩ := mem_sdiff.mp hx
  have h₁ := P.hasOne_mem.mp hx
  have h₂ : P.hole x ≠ 0 := fun h => hd (P.missing_mem.mpr h)
  have hh := Q.ord.pack_upper Q.spec.rank Q.hsg (show 2 ≤ P.hole x by omega)
  have hr := Q.assigned.bounds x hx
  rw [Q.sum_other (mem_sdiff.mpr ⟨hx,hd⟩)]
  omega

end Plan
end Paint
end BAM.Close

/-! Yunfei Li, Strongly antimagic biregular bipartite graphs,
Hexagon 2612.07538v1, Proposition 2. -/
namespace BAM.Close.Paint

open Finset

variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [Nonempty E]
    {s : ℕ} {B : Board X Y E s (s+1)} {P : Paint B}

omit [Fintype Y] [Nonempty E] in
lemma classes (P : Paint B) (x : X) : x ∈ P.U ∨ x ∈ P.D ∨ x ∈ P.hasOne \ P.D := by
  by_cases hu : x ∈ P.U
  · exact Or.inl hu
  by_cases hd : x ∈ P.D
  · exact Or.inr (Or.inl hd)
  · exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hu⟩,hd⟩))

namespace Plan

variable {g : ℕ} (Q : P.Plan g)

lemma total_inj : Function.Injective Q.total := by
  intro x y he
  have hr := Q.room
  rcases P.classes x with hx|hx|hx <;> rcases P.classes y with hy|hy|hy
  · rw [Q.sum_U hx,Q.sum_U hy] at he
    exact Q.spec.injA hx hy (Int.add_left_cancel he)
  · have h₁ := Q.bound_U hx
    have h₂ := Q.bound_D hy
    omega
  · have h₁ := Q.bound_U hx
    have h₂ := Q.bound_other hy
    omega
  · have h₁ := Q.bound_D hx
    have h₂ := Q.bound_U hy
    omega
  · rw [Q.sum_D hx,Q.sum_D hy] at he
    exact Q.spec.injW hx hy (Int.add_left_cancel he)
  · have h₁ := Q.bound_D hx
    have h₂ := Q.bound_other hy
    omega
  · have h₁ := Q.bound_other hx
    have h₂ := Q.bound_U hy
    omega
  · have h₁ := Q.bound_other hx
    have h₂ := Q.bound_D hy
    omega
  · apply Q.sorted hx hy
    rw [Q.sum_other hx,Q.sum_other hy] at he
    dsimp only
    omega

lemma total_le (x : X) : Q.total x ≤ baseline (Fintype.card Y) g + Fintype.card Y := by
  rcases P.classes x with hx|hx|hx
  · have h₁ := Q.bound_U hx
    omega
  · exact (Q.bound_D hx).2
  · have h₁ := Q.bound_other hx
    have h₂ := Q.room
    omega

lemma good [DecidableEq E] : B.Good (P.number (P.palette Q.z Q.v Q.r)) := by
  let f := P.number (P.palette Q.z Q.v Q.r)
  have h₁ : 1 ≤ s := by have := Q.hs; omega
  have hl (x : X) : ((∑ e with B.L e = x, f e : ℕ) : ℤ) = Q.total x :=
    P.left_number Q.hsg Q.z Q.v Q.r x
  have hr (y : Y) : ((∑ e with B.R e = y, f e : ℕ) : ℤ) =
      baseline (Fintype.card Y) g + Fintype.card Y + Q.r (P.toX 1 y) :=
    Q.ord.right_number Q.hsg Q.spec.rank Q.r y
  have hmem (y : Y) : P.toX 1 y ∈ P.hasOne := P.hasOne_mem.mpr (P.hole_toX h₁ y)
  refine ⟨P.number_bij (palette_rank Q.hsg Q.ord Q.spec.rank Q.assigned), ?_, ?_, ?_⟩
  · intro x y he
    exact Q.total_inj ((hl x).symm.trans ((congrArg Nat.cast he).trans (hl y)))
  · intro x y he
    have hh := (hr x).symm.trans ((congrArg Nat.cast he).trans (hr y))
    apply P.toX_inj h₁
    apply Q.assigned.inj (hmem x) (hmem y)
    omega
  · intro x y
    have h₂ := Q.total_le x
    have h₃ := (Q.assigned.bounds _ (hmem y)).1
    have h₄ := hl x
    have h₅ := hr y
    change (∑ e with B.L e = x, f e) < (∑ e with B.R e = y, f e)
    omega

end Plan
end BAM.Close.Paint

namespace BAM.Board

variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E] [Nonempty Y] [Nonempty E]
    {s : ℕ}

theorem close_case (B : Board X Y E s (s+1)) (hs : 4 ≤ s) (he : Even s) : B.Solved := by
  obtain ⟨k,hk⟩ := he
  obtain ⟨P,hP⟩ := Close.Paint.short_paint B hs
  obtain ⟨Q⟩ := P.plan hs (show s = 2*(k-1)+2 by omega) hP
  exact ⟨_,Q.good⟩

end BAM.Board
