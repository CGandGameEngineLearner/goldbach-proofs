import Conjectures.AntimagicGraphs.BiregularBipartiteStronglyAntimagic.Rounding

/-! Internal visits and unmatched ends, with labels complementary at
the low-degree vertices. -/
namespace BAM.OddCase
open Finset
variable {X Y E I : Type} [Fintype X] [Fintype Y] [Fintype E] [Fintype I]
    [DecidableEq X] [DecidableEq Y] [DecidableEq I] {s t q : ℕ}
    {B : Board X Y E s t}

structure Walk (A : Frame B q I) where
  J : Finset I
  K : Finset I
  σ : Equiv.Perm I
  keepU : ∀ y, (keep A.u J y).card = A.internal y
  keepV : ∀ y, (keep A.v K y).card = A.internal y
  count : J.card + ∑ y, A.internal y = Fintype.card I
  cut : ∀ i, σ i ∈ J ↔ i ∈ K
  chain : ∀ i, i ∉ K → A.u (σ i) = A.v i
  l : I → ℕ
  inj : Function.Injective l
  rng : ∀ i, 1 ≤ l i ∧ l i ≤ Fintype.card I
  start : ∀ i ∈ J, Fintype.card I + 1 ≤ l i + max 1 J.card
  step : ∀ i, σ i ∉ J → l i ≤ l (σ i) + max 1 J.card ∧
    (σ i ∈ A.exceptional → l (σ i) ≤ l i + 1)

theorem walk_exists [Nonempty Y] [Nonempty I] (A : Frame B q I)
    (hs : s = 2*q+1) (hq : 1 ≤ q) (ht : s < t) : Nonempty (Walk A) := by
  obtain ⟨J,K,σ,hU,hV,hc,hj,hσ⟩ := cut_perm A.u A.v A.internal
    (fun y => (A.visits y).1) (fun y => (A.visits y).2)
  obtain ⟨l,hi,hr,ho,hl⟩ := OddRank.walk_ranks σ J A.exceptional (max 1 J.card)
    (by omega) (by omega) (A.widths hs hq ht hc).2
  exact ⟨⟨J,K,σ,hU,hV,hc,hj,hσ,l,hi,hr,ho,hl⟩⟩

def total (p : I → Y) (w : I → ℕ) (y : Y) := ∑ i ∈ fiber p y, w i

theorem sum_bound {S : Finset I} {w : I → ℕ} {c r : ℕ}
    (h : ∀ i ∈ S, c ≤ w i + r) :
    S.card * c ≤ (∑ i ∈ S, w i) + S.card * r := by
  have he := sum_le_sum h
  rw [sum_add_distrib, sum_const, sum_const,smul_eq_mul,smul_eq_mul] at he
  exact he

namespace Walk
variable {A : Frame B q I} (W : Walk A)

def R := max 1 W.J.card

def lo (b : ℕ) (i : I) := b + W.l i

def hi (b : ℕ) (i : I) := b + (2 * Fintype.card I + 1 - W.l i)

def residual (b : ℕ) (y : Y) := total A.u (W.lo b) y + total A.v (W.hi b) y

theorem constant (b : ℕ) (i : I) :
    W.lo b i + W.hi b i = 2*b + 2*Fintype.card I + 1 := by
  unfold lo hi
  have := W.rng i
  omega

theorem end_count (y : Y) :
    (ends A.u W.J y).card + (ends A.v W.K y).card = A.oddEnd y := by
  have h := card_keep A.u W.J y
  have h' := card_keep A.v W.K y
  rw [W.keepU, Frame.internal] at h
  rw [W.keepV, Frame.internal] at h'
  have := A.hits y
  unfold Frame.oddEnd
  omega

theorem visit_sum (b : ℕ) (y : Y) :
    (∑ i ∈ keep A.u W.J y, W.lo b i) =
    ∑ i ∈ keep A.v W.K y, W.lo b (W.σ i) := by
  unfold keep fiber
  rw [filter_filter, filter_filter, sum_filter, sum_filter, ← Equiv.sum_comp W.σ]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ W.K
  · simp [W.cut i,h]
  · simp [W.cut i,h,W.chain i h]

theorem residual_eq (b : ℕ) (y : Y) : W.residual b y =
    (∑ i ∈ keep A.v W.K y, (W.lo b (W.σ i) + W.hi b i)) +
    (∑ i ∈ ends A.u W.J y, W.lo b i) + (∑ i ∈ ends A.v W.K y, W.hi b i) := by
  rw [sum_add_distrib, ← W.visit_sum]
  have hr : ∀ (p : I → Y) (J : Finset I) (w : I → ℕ),
      total p w y = (∑ i ∈ ends p J y, w i) + (∑ i ∈ keep p J y, w i) :=
    fun _ _ _ => (sum_filter_add_sum_filter_not _ _ _).symm
  rw [residual, hr A.u W.J, hr A.v W.K]
  omega

theorem lower (b : ℕ) (y : Y) :
    A.internal y * (2*b + 2*Fintype.card I + 1) +
    A.oddEnd y * (b + Fintype.card I + 1) ≤
    W.residual b y + (A.internal y + A.oddEnd y) * W.R := by
  have hv : ∀ i ∈ keep A.v W.K y,
      2*b + 2*Fintype.card I + 1 ≤ (W.lo b (W.σ i) + W.hi b i) + W.R := by
    intro i hi
    have hs := (W.step i (mt (W.cut i).mp (mem_filter.mp hi).2)).1
    have hc := W.constant b i
    unfold lo at hc ⊢
    unfold R
    omega
  have h₁ : ∀ i ∈ ends A.u W.J y, b + Fintype.card I + 1 ≤ W.lo b i + W.R := by
    intro i hi
    have := W.start i (mem_filter.mp hi).2
    unfold lo R
    omega
  have h₂ : ∀ i ∈ ends A.v W.K y, b + Fintype.card I + 1 ≤ W.hi b i + W.R := by
    intro i _
    have := W.rng i
    unfold hi
    omega
  have ha := sum_bound hv
  have hb := sum_bound h₁
  have hc := sum_bound h₂
  rw [W.keepV] at ha
  rw [W.residual_eq, ← W.end_count, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  omega

theorem upper (b : ℕ) (hs : s = 3) (ht : t = 4) {y : Y} (hy : (fiber A.z y).card = 2) :
    W.residual b y ≤ 2*b + 2*Fintype.card I + 1 + 1 := by
  subst t
  have he := W.end_count y
  rw [Frame.oddEnd, hy] at he
  have hu : ends A.u W.J y = ∅ := card_eq_zero.mp (by omega)
  have hv : ends A.v W.K y = ∅ := card_eq_zero.mp (by omega)
  rw [W.residual_eq,hu,hv,sum_empty,sum_empty, Nat.add_zero, Nat.add_zero]
  have hm : ∀ i ∈ keep A.v W.K y, W.lo b (W.σ i) + W.hi b i ≤
      2*b + 2*Fintype.card I + 1 + 1 := by
    intro i hi
    obtain ⟨hy',hk⟩ := mem_filter.mp hi
    have hd : W.σ i ∈ A.exceptional := by
      refine mem_filter.mpr ⟨mem_univ _,hs,rfl,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      rw [W.chain i hk,mem_fiber.mp hy',hy]
    have hs' := (W.step i (mt (W.cut i).mp hk)).2 hd
    have hc := W.constant b i
    unfold lo at hc ⊢
    omega
  have hp := sum_le_sum hm
  rw [sum_const, smul_eq_mul, W.keepV, Frame.internal, hy] at hp
  simpa using hp

end Walk
end BAM.OddCase

/-! Pull the labeling back to the original edge type. -/
namespace BAM.OddCase
open Finset
variable {X Y E I : Type} [Fintype X] [Fintype Y] [Fintype E] [Fintype I]
    [DecidableEq X] [DecidableEq Y] [DecidableEq I] {s t q : ℕ}
    {B : Board X Y E s t}

theorem inj_sum {P Q : Type} {f : P → ℕ} {g : Q → ℕ}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ x y, f x ≠ g y) : Function.Injective (Sum.elim f g) := by
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl (hf he)
  · exact (h x y he).elim
  · exact (h y x he.symm).elim
  · exact congrArg Sum.inr (hg he)

theorem pull_sum {Z : Type} [DecidableEq Z] (e : X ⊕ (I ⊕ I) ≃ E)
    (f : X → ℕ) (g h : I → ℕ) (p : E → Z) (z : Z) :
    total p (fun j => Sum.elim f (Sum.elim g h) (e.symm j)) z =
      total (fun x => p (e (.inl x))) f z +
      (total (fun i => p (e (.inr (.inl i)))) g z +
       total (fun i => p (e (.inr (.inr i)))) h z) := by
  unfold total fiber
  simp only [sum_filter]
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]

namespace Walk
variable {A : Frame B q I} (W : Walk A)

def label (F : X → ℕ) (b : ℕ) (e : E) : ℕ :=
  Sum.elim F (Sum.elim (W.lo b) (W.hi b)) (A.e.symm e)

theorem left_sum (F : X → ℕ) (b : ℕ) (x : X) :
    total B.L (W.label F b) x = q*(2*b + 2*Fintype.card I + 1) + F x := by
  unfold label
  rw [pull_sum]
  simp only [A.left0, A.left1, A.left2]
  have hf : total (fun j : X => j) F x = F x := by simp [total,fiber,sum_filter]
  rw [hf, total, total, ← sum_add_distrib]
  simp only [W.constant,sum_const,A.left,smul_eq_mul,Nat.add_comm]

theorem right_sum (F : X → ℕ) (b : ℕ) (y : Y) :
    total B.R (W.label F b) y = W.residual b y + total A.z F y := by
  unfold label
  rw [pull_sum]
  simp only [A.right0,A.right1,A.right2,residual]
  exact Nat.add_comm _ _

theorem bij (F : X → ℕ) (b d : ℕ) (hf : Function.Injective F)
    (hr : ∀ x, d+1 ≤ F x ∧ F x ≤ d+Fintype.card X)
    (h : (b = 0 ∧ d = 2*Fintype.card I) ∨ (b = Fintype.card X ∧ d = 0)) :
    Set.BijOn (W.label F b) Set.univ (Set.Icc 1 (Fintype.card E)) := by
  have he := Fintype.card_congr A.e
  rw [Fintype.card_sum, Fintype.card_sum] at he
  have hb : ∀ i, b+1 ≤ W.lo b i ∧ W.lo b i ≤ b+Fintype.card I ∧
      b+Fintype.card I+1 ≤ W.hi b i ∧ W.hi b i ≤ b+2*Fintype.card I := by
    intro i
    have := W.rng i
    unfold lo hi
    omega
  have hi : Function.Injective (Sum.elim F (Sum.elim (W.lo b) (W.hi b))) := by
    refine inj_sum hf (inj_sum ?_ ?_ ?_) ?_
    · exact fun _ _ e => W.inj (Nat.add_left_cancel e)
    · intro i j e
      have := W.rng i
      have := W.rng j
      unfold hi at e
      exact W.inj (by omega)
    · intro i j
      have := hb i
      have := hb j
      omega
    · rintro x (i|i) <;> simp only [Sum.elim_inl,Sum.elim_inr] <;>
        have := hb i <;> have := hr x <;> omega
  refine OddRank.bij_of_labels (hi.comp A.e.symm.injective) ?_
  intro e
  change 1 ≤ W.label F b e ∧ W.label F b e ≤ Fintype.card E
  unfold label
  cases A.e.symm e with
  | inl x =>
    have := hr x
    simp only [Sum.elim_inl]
    omega
  | inr e =>
    cases e with
    | inl i =>
      have := hb i
      simp only [Sum.elim_inl,Sum.elim_inr]
      omega
    | inr i =>
      have := hb i
      simp only [Sum.elim_inr]
      omega

theorem assemble (F : X → ℕ) (b d : ℕ) (hf : Function.Injective F)
    (hr : ∀ x, d+1 ≤ F x ∧ F x ≤ d+Fintype.card X)
    (h : (b = 0 ∧ d = 2*Fintype.card I) ∨ (b = Fintype.card X ∧ d = 0))
    (hi : Function.Injective (fun y => W.residual b y + total A.z F y))
    (hs : ∀ y, q*(2*b + 2*Fintype.card I + 1) + (d+Fintype.card X) <
      W.residual b y + total A.z F y) : B.Solved := by
  refine ⟨W.label F b, W.bij F b d hf hr h, ?_, ?_, ?_⟩
  · intro x x' he
    change total _ _ x = total _ _ x' at he
    rw [W.left_sum, W.left_sum] at he
    exact hf (Nat.add_left_cancel he)
  · intro y y' he
    change total _ _ y = total _ _ y' at he
    rw [W.right_sum,W.right_sum] at he
    exact hi he
  · intro x y
    change total B.L (W.label F b) x < total B.R (W.label F b) y
    rw [W.left_sum,W.right_sum]
    exact lt_of_le_of_lt (Nat.add_le_add_left (hr x).2 _) (hs y)

end Walk
end BAM.OddCase

/-! Sorting one reserved edge at every high-degree vertex. -/
namespace BAM.OddCase
open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem selector (z : X → Y) (hz : ∀ y, 1 ≤ (fiber z y).card) :
    ∃ m : Y → X, ∀ y, z (m y) = y := by
  have h : ∀ y, ∃ x, z x = y := by
    intro y
    obtain ⟨x,hx⟩ := card_pos.mp (hz y)
    exact ⟨x,mem_fiber.mp hx⟩
  exact Classical.axiomOfChoice h

def assign (z : X → Y) (m : Y → X) (f : Y → ℕ) (g : X → ℕ) (x : X) : ℕ :=
  if x = m (z x) then f (z x) else g x

theorem assign_inj {z : X → Y} {m : Y → X} {f : Y → ℕ} {g : X → ℕ}
    (hf : Function.Injective f)
    (hg : ∀ x x', x ≠ m (z x) → x' ≠ m (z x') → g x = g x' → x = x')
    (hd : ∀ y x, x ≠ m (z x) → f y ≠ g x) : Function.Injective (assign z m f g) := by
  intro x x' he
  unfold assign at he
  split at he <;> rename_i hx <;> split at he <;> rename_i hx'
  · exact hx.trans ((congrArg m (hf he)).trans hx'.symm)
  · exact (hd _ _ hx' he).elim
  · exact (hd _ _ hx he.symm).elim
  · exact hg x x' hx hx' he

theorem assigned_sum {z : X → Y} {m : Y → X} (hm : ∀ y, z (m y) = y)
    (f : Y → ℕ) (g : X → ℕ) (y : Y) : total z (assign z m f g) y =
    (∑ x ∈ (fiber z y).erase (m y), g x) + f y := by
  have hy : m y ∈ fiber z y := mem_fiber.mpr (hm y)
  rw [total, ← sum_erase_add _ _ hy]
  congr 1
  · apply sum_congr rfl
    intro x hx
    obtain ⟨hn,he⟩ := mem_erase.mp hx
    rw [assign, mem_fiber.mp he, ite_eq_right hn]
  · rw [assign, hm, ite_eq_left rfl]

theorem assigned_const {z : X → Y} {m : Y → X} (hm : ∀ y, z (m y) = y)
    (f g : Y → ℕ) (y : Y) : total z (assign z m f (fun x => g (z x))) y =
    ((fiber z y).card - 1) * g y + f y := by
  rw [assigned_sum hm]
  have he : ∀ x ∈ (fiber z y).erase (m y), g (z x) = g y :=
    fun x hx => congrArg g (mem_fiber.mp (mem_erase.mp hx).2)
  rw [sum_congr rfl he, sum_const,smul_eq_mul,card_erase_of_mem (mem_fiber.mpr (hm y))]

theorem selector_count {z : X → Y} {m : Y → X} (hm : ∀ y, z (m y) = y) :
    Fintype.card Y + (univ.filter (fun x => x ≠ m (z x))).card = Fintype.card X := by
  have h : (univ.filter fun x => x = m (z x)) = univ.image m := by
    ext x
    simp only [mem_filter, mem_univ,true_and,mem_image]
    exact ⟨fun hx => ⟨z x,hx.symm⟩, by rintro ⟨y,rfl⟩; rw [hm]⟩
  have hc := card_filter_add_card_filter_not (s := univ) (fun x => x = m (z x))
  have hi : Function.Injective m := Function.LeftInverse.injective hm
  rw [h, card_image_of_injective _ hi, card_univ, card_univ] at hc
  exact hc

theorem reserve_top [Nonempty X] (z : X → Y) (hz : ∀ y, 1 ≤ (fiber z y).card)
    (a : Y → ℕ) (d : ℕ) :
    ∃ F : X → ℕ, Function.Injective F ∧ (∀ x, d+1 ≤ F x ∧ F x ≤ d+Fintype.card X) ∧
      Function.Injective (fun y => a y + total z F y) := by
  obtain ⟨m,hm⟩ := selector z hz
  let T := univ.filter fun x => x ≠ m (z x)
  let g := fun x => d + 1 + OddRank.num T x
  let p := fun y => a y + ∑ x ∈ (fiber z y).erase (m y), g x
  obtain ⟨l,hi,hr,ho⟩ := OddRank.order_exists p
  let f := fun y => d + T.card + l y
  have hc : Fintype.card Y + T.card = Fintype.card X := selector_count hm
  have hm' : ∀ x, x ≠ m (z x) → x ∈ T := fun _ hx => mem_filter.mpr ⟨mem_univ _,hx⟩
  have hlo : ∀ x, x ≠ m (z x) → d+1 ≤ g x ∧ g x ≤ d+T.card := by
    intro x hx
    have := OddRank.num_lt (hm' x hx)
    unfold g
    omega
  have hhi : ∀ y, d+T.card+1 ≤ f y ∧ f y ≤ d+Fintype.card X := by
    intro y
    have := hr y
    unfold f
    omega
  refine ⟨assign z m f g, assign_inj ?_ ?_ ?_, ?_, ?_⟩
  · exact fun _ _ he => hi (Nat.add_left_cancel he)
  · intro x x' hx hx' he
    exact OddRank.num_inj (hm' _ hx) (hm' _ hx') (Nat.add_left_cancel he)
  · intro y x hx
    have := hhi y
    have := hlo x hx
    omega
  · intro x
    unfold assign
    split
    · have := hhi (z x)
      omega
    · rename_i hx
      have := hlo x hx
      omega
  · intro y y' he
    change a y + total _ _ y = a y' + total _ _ y' at he
    rw [assigned_sum hm, assigned_sum hm, ← Nat.add_assoc (a y), ← Nat.add_assoc (a y')] at he
    change p y + (d+T.card+l y) = p y' + (d+T.card+l y') at he
    rcases lt_trichotomy (l y) (l y') with h|h|h
    · have := ho y y' h
      omega
    · exact hi h
    · have := ho y' y h
      omega

end BAM.OddCase

/-! The exceptional degree pair (3,4). The double rows use two
interlaced blocks and the single rows receive the remaining numbers. -/
namespace BAM.OddCase
open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [Fintype Y] in
theorem order_subset (S : Finset Y) (a : Y → ℕ) :
    ∃ l : Y → ℕ, Set.InjOn l ↑S ∧ (∀ y ∈ S, 1 ≤ l y ∧ l y ≤ S.card) ∧
      ∀ y ∈ S, ∀ y' ∈ S, l y < l y' → a y ≤ a y' := by
  obtain ⟨k,hi,hr,ho⟩ := OddRank.order_exists (fun y : ↥S => a y)
  let l := fun y => if h : y ∈ S then k ⟨y,h⟩ else 0
  have he : ∀ y, ∀ h : y ∈ S, l y = k ⟨y,h⟩ := fun y h => dite_eq_left h
  refine ⟨l, ?_, ?_, ?_⟩
  · intro y hy y' hy' h
    rw [he y hy, he y' hy'] at h
    exact congrArg Subtype.val (hi h)
  · intro y hy
    rw [he y hy]
    simpa using hr ⟨y,hy⟩
  · intro y hy y' hy' h
    rw [he y hy, he y' hy'] at h
    exact ho _ _ h

theorem extra_two {z : X → Y} {m : Y → X} (hm : ∀ y, z (m y) = y)
    (hz : ∀ y, (fiber z y).card ≤ 2) {x : X} (h : x ≠ m (z x)) :
    z x ∈ doubles z := by
  have hp : x ∈ (fiber z (z x)).erase (m (z x)) :=
    mem_erase.mpr ⟨h,mem_fiber.mpr rfl⟩
  have hc := card_pos.mpr (show ((fiber z (z x)).erase (m (z x))).Nonempty from ⟨x,hp⟩)
  rw [card_erase_of_mem (mem_fiber.mpr (hm _))] at hc
  exact mem_filter.mpr ⟨mem_univ _,by have := hz (z x); omega⟩

theorem extra_inj {z : X → Y} {m : Y → X} (hm : ∀ y, z (m y) = y)
    (hz : ∀ y, (fiber z y).card ≤ 2) {x x' : X} (h : x ≠ m (z x)) (h' : x' ≠ m (z x'))
    (e : z x = z x') : x = x' := by
  have hc : ((fiber z (z x)).erase (m (z x))).card ≤ 1 := by
    rw [card_erase_of_mem (mem_fiber.mpr (hm _))]
    have := hz (z x)
    omega
  rw [← e] at h'
  exact card_le_one.mp hc x (mem_erase.mpr ⟨h, mem_fiber.mpr rfl⟩)
    x' (mem_erase.mpr ⟨h',mem_fiber.mpr e.symm⟩)

def single (r i : ℕ) : ℕ := if i ≤ r then i else r + 2*(i-r)

theorem single_strict (r : ℕ) : StrictMono (single r) := by
  intro i j h
  unfold single
  split <;> split <;> omega

theorem single_bound {r j : ℕ} (hl : 1 ≤ j) (hu : j ≤ 2*r) :
    1 ≤ single r j ∧ single r j ≤ 3*r := by
  unfold single
  split <;> omega

theorem single_ne {r i : ℕ} (j : ℕ) (hi : 1 ≤ i) : single r j ≠ r + 2*i - 1 := by
  unfold single
  split <;> omega

theorem lower_labels (D : Finset Y) (a : Y → ℕ) (C r : ℕ)
    (hr : D.card = r) (hy : Fintype.card Y = 3*r)
    (hd : ∀ y ∈ D, C ≤ a y + r ∧ a y ≤ C + 1)
    (hs : ∀ y ∉ D, C + 6*r + 1 ≤ a y) :
    ∃ f g : Y → ℕ, Function.Injective f ∧ Set.InjOn g ↑D ∧
      (∀ y y', y' ∈ D → f y ≠ g y') ∧
      (∀ y, 1 ≤ f y ∧ f y ≤ 4*r) ∧ (∀ y ∈ D, 1 ≤ g y ∧ g y ≤ 4*r) ∧
      Function.Injective (fun y => a y + (if y ∈ D then g y else 0) + f y) ∧
      ∀ y, C+4*r < a y + (if y ∈ D then g y else 0) + f y := by
  let S := Dᶜ
  have hc : S.card = 2*r := by rw [show S = Dᶜ from rfl, card_compl,hy,hr]; omega
  obtain ⟨i,hi,hi',io⟩ := order_subset D a
  obtain ⟨j,hj,hj',jo⟩ := order_subset S a
  rw [hr] at hi'
  rw [hc] at hj'
  let f := fun y => if y ∈ D then 4*r+1-i y else single r (j y)
  let g := fun y => r+2*i y-1
  have hs' : ∀ y ∉ D, 1 ≤ single r (j y) ∧ single r (j y) ≤ 3*r :=
    fun y h => single_bound (hj' y (mem_compl.mpr h)).1 (hj' y (mem_compl.mpr h)).2
  have hf : ∀ y ∈ D, 3*r+1 ≤ f y ∧ f y ≤ 4*r := by
    intro y h
    rw [show f y = 4*r+1-i y from ite_eq_left h]
    have := hi' y h
    omega
  have hg : ∀ y ∈ D, 1 ≤ g y ∧ g y ≤ 3*r := by
    intro y h
    have := hi' y h
    unfold g
    omega
  let score := fun y => a y + (if y ∈ D then g y else 0) + f y
  have dscore : ∀ y ∈ D, score y = a y + 5*r + i y := by
    intro y h
    have := hi' y h
    unfold score f g
    rw [ite_eq_left h, ite_eq_left h]
    omega
  have sscore : ∀ y ∉ D, score y = a y + single r (j y) := by
    intro y h
    simp [score, f, h]
  have dbd : ∀ y ∈ D, C+4*r < score y ∧ score y ≤ C+6*r+1 := by
    intro y h
    rw [dscore y h]
    have := hd y h
    have := hi' y h
    omega
  have sbd : ∀ y ∉ D, C+6*r+1 < score y := by
    intro y h
    rw [sscore y h]
    have := hs y h
    have := hs' y h
    omega
  refine ⟨f,g,?_,?_,?_,?_,?_,?_,?_⟩
  · intro y y' e
    unfold f at e
    split at e <;> rename_i h <;> split at e <;> rename_i h'
    · have := hi' y h
      have := hi' y' h'
      exact hi h h' (by omega)
    · have := hi' y h
      have := hs' y' h'
      omega
    · have := hs' y h
      have := hi' y' h'
      omega
    · exact hj (mem_compl.mpr h) (mem_compl.mpr h') ((single_strict _).injective e)
  · intro y h y' h' e
    have := hi' y h
    have := hi' y' h'
    unfold g at e
    exact hi h h' (by omega)
  · intro y y' h'
    by_cases h : y ∈ D
    · have := hf y h
      have := hg y' h'
      omega
    · unfold f
      rw [ite_eq_right h]
      exact single_ne _ (hi' y' h').1
  · intro y
    by_cases h : y ∈ D
    · have := hf y h
      omega
    · have := hs' y h
      unfold f
      rw [ite_eq_right h]
      omega
  · intro y h
    have := hg y h
    omega
  · change Function.Injective score
    intro y y' e
    by_cases h : y ∈ D <;> by_cases h' : y' ∈ D
    · rw [dscore y h, dscore y' h'] at e
      rcases lt_trichotomy (i y) (i y') with he|he|he
      · have := io y h y' h' he
        omega
      · exact hi h h' he
      · have := io y' h' y h he
        omega
    · exact ((lt_of_le_of_lt (dbd y h).2 (sbd y' h')).ne e).elim
    · exact ((lt_of_le_of_lt (dbd y' h').2 (sbd y h)).ne e.symm).elim
    · rw [sscore y h,sscore y' h'] at e
      have h₁ : y ∈ S := mem_compl.mpr h
      have h₂ : y' ∈ S := mem_compl.mpr h'
      rcases lt_trichotomy (j y) (j y') with he|he|he
      · have := jo y h₁ y' h₂ he
        have := single_strict r he
        omega
      · exact hj h₁ h₂ he
      · have := jo y' h₂ y h₁ he
        have := single_strict r he
        omega
  · intro y
    change C + 4*r < score y
    by_cases h : y ∈ D
    · exact (dbd y h).1
    · have := sbd y h
      omega


theorem reserve_bottom (z : X → Y) (hz : ∀ y, 1 ≤ (fiber z y).card ∧ (fiber z y).card ≤ 2)
    (a : Y → ℕ) (C r : ℕ) (hr : (doubles z).card = r) (hy : Fintype.card Y = 3*r)
    (hd : ∀ y, (fiber z y).card = 2 → C ≤ a y + r ∧ a y ≤ C + 1)
    (hs : ∀ y, (fiber z y).card = 1 → C + 6*r + 1 ≤ a y) :
    ∃ F : X → ℕ, Function.Injective F ∧ (∀ x, 1 ≤ F x ∧ F x ≤ 4*r) ∧
      Function.Injective (fun y => a y + total z F y) ∧
      ∀ y, C+4*r < a y + total z F y := by
  have h₁ : ∀ y ∉ doubles z, (fiber z y).card = 1 := by
    intro y h
    have hn : (fiber z y).card ≠ 2 := fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
    have := hz y
    omega
  obtain ⟨f,g,hf,hg,hd',hrf,hrg,hc,hb⟩ := lower_labels (doubles z) a C r hr hy
    (fun y h => hd y (mem_filter.mp h).2) (fun y h => hs y (h₁ y h))
  obtain ⟨m,hm⟩ := selector z (fun y => (hz y).1)
  have h₂ : ∀ x, x ≠ m (z x) → z x ∈ doubles z :=
    fun _ hx => extra_two hm (fun y => (hz y).2) hx
  let F := assign z m f (fun x => g (z x))
  have he : ∀ y, a y + total z F y = a y + (if y ∈ doubles z then g y else 0) + f y := by
    intro y
    unfold F
    rw [assigned_const hm]
    by_cases h : y ∈ doubles z
    · have h' : (fiber z y).card = 2 := (mem_filter.mp h).2
      rw [ite_eq_left h,h']
      simp [Nat.add_assoc]
    · rw [ite_eq_right h, h₁ y h]
      simp
  refine ⟨F,assign_inj hf ?_ ?_,?_,?_,?_⟩
  · intro x x' hx hx' eq
    exact extra_inj hm (fun y => (hz y).2) hx hx' (hg (h₂ _ hx) (h₂ _ hx') eq)
  · exact fun y x hx => hd' y (z x) (h₂ x hx)
  · intro x
    unfold F assign
    split
    · exact hrf _
    · rename_i h
      exact hrg _ (h₂ x h)
  · simpa only [he] using (show Function.Injective
      (fun y => a y + (if y ∈ doubles z then g y else 0) + f y) from hc)
  · intro y; rw [he]; exact hb y

end BAM.OddCase

/-! Numerical separation of the two sides when the reserved labels are
the largest labels. -/
namespace BAM.OddCase
open Finset

theorem wide_sep {q n N h m e R a f : ℕ} (hq : 1 ≤ q) (hN : N = q*n)
    (hR : 2*R ≤ n) (hh : 1 ≤ h) (hm : q+2 ≤ m+h)
    (ha : m*(2*N+1) + e*(N+1) ≤ a + (m+e)*R)
    (hf : h*(2*N+1) ≤ f) : q*(2*N+1) + (2*N+n) < a + f := by
  have hn : n ≤ N := hN.symm ▸ Nat.le_mul_of_pos_left n hq
  have he := Nat.mul_le_mul_left e (show R ≤ N+1 by omega)
  have hr := Nat.mul_le_mul_left q hR
  have hh' := Nat.mul_le_mul_right R hh
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hm
  have hd' := Nat.mul_le_mul_left d (show R ≤ 2*N+1 by omega)
  have h₁ := congrArg (· * (2*N+1)) hd
  have h₂ := congrArg (· * R) hd
  linarith only [hR, hn, hN, he, hr, hh', hd', h₁, h₂, ha, hf]

theorem close_sep {q n N h m e R a f : ℕ} (hq : 2 ≤ q) (hN : N = q*n)
    (hR : 2*(q+1)*R = N) (hh : h = 1 ∨ h = 2) (hm : m = q) (he : e = 2-h)
    (ha : m*(2*N+1) + e*(N+1) ≤ a + (m+e)*R)
    (hf : h*(2*N+1) ≤ f) : q*(2*N+1) + (2*N+n) < a + f := by
  have hn : 2*n ≤ N := hN.symm ▸ Nat.mul_le_mul_right n hq
  subst m
  rcases hh with rfl|rfl
  · rw [show e = 1 by omega] at ha
    linarith only [ha,hf,hR,hn]
  · rw [show e = 0 by omega] at ha
    linarith only [ha,hf,hR,hn,Nat.zero_le R]

namespace Walk
variable {X Y E I : Type} [Fintype X] [Fintype Y] [Fintype E] [Fintype I]
    [DecidableEq X] [DecidableEq Y] [DecidableEq I] {s t q : ℕ}
    {B : Board X Y E s t} {A : Frame B q I} (W : Walk A) [Nonempty Y]

theorem top_score (hs : s = 2*q+1) (hq : 1 ≤ q) (ht : s < t)
    (hn : t ≠ s+1 ∨ 2 ≤ q) (F : X → ℕ)
    (hr : ∀ x, 2*Fintype.card I+1 ≤ F x) (y : Y) :
    q*(2*Fintype.card I+1) + (2*Fintype.card I+Fintype.card X) <
    W.residual 0 y + total A.z F y := by
  have ha := W.lower 0 y
  simp only [Nat.mul_zero,Nat.zero_add] at ha
  have hf : (fiber A.z y).card * (2*Fintype.card I+1) ≤ total A.z F y := by
    have h := sum_le_sum (s := fiber A.z y) (fun x _ => hr x)
    rw [sum_const, smul_eq_mul] at h
    exact h
  have h := A.high y
  dsimp only at h
  by_cases h' : t = s+1
  · obtain ⟨r,_,hx,_,_,hr⟩ := A.tight hs hq h' W.count
    have hR : 2*(q+1)*W.R = Fintype.card I := by
      rw [R,hr,A.size,hx]
      ring
    have hl := h.2 h'
    apply close_sep (hn.resolve_left (not_not.mpr h')) A.size hR _ _ _ ha hf
    · omega
    · unfold Frame.internal
      omega
    · unfold Frame.oddEnd
      omega
  · refine wide_sep hq A.size (A.widths hs hq ht W.count).1 h.1 ?_ ha hf
    unfold Frame.internal
    omega

include W in
theorem top_case [Nonempty X] (hs : s = 2*q+1) (hq : 1 ≤ q) (ht : s < t)
    (hn : t ≠ s+1 ∨ 2 ≤ q) : B.Solved := by
  obtain ⟨F,hf,hr,hi⟩ := reserve_top A.z (fun y => (A.high y).1)
    (W.residual 0) (2*Fintype.card I)
  refine W.assemble F 0 (2*Fintype.card I) hf hr (.inl ⟨rfl,rfl⟩) hi ?_
  simpa only [Nat.mul_zero,Nat.zero_add] using W.top_score hs hq ht hn F (fun x => (hr x).1)

end Walk
end BAM.OddCase

/-!
Proposition 4 of Yunfei Li, Strongly antimagic biregular bipartite graphs.
We round two incidence assignments and cut a permutation into walks,
using one ranking rule for all three numerical cases.
-/
namespace BAM
open Finset OddCase

variable {X Y E I : Type} [Fintype X] [Fintype Y] [Fintype E] [Fintype I]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E] [DecidableEq I]
    [Nonempty X] [Nonempty Y] {s t q : ℕ}

namespace OddCase.Walk

omit [DecidableEq E] [Nonempty X] in
theorem bottom_case {B : Board X Y E s t} {A : Frame B q I} (W : Walk A)
    (hs : s = 3) (hq : q = 1) (ht : t = 4) : B.Solved := by
  subst s q t
  obtain ⟨r,_,hx,hy,hD,hR⟩ := A.tight rfl (by decide) rfl W.count
  change Fintype.card X = 4*r at hx
  change Fintype.card Y = 3*r at hy
  have hn : Fintype.card I = Fintype.card X := by rw [A.size, one_mul]
  have hr : W.R = r := by rw [R,hR,one_mul]
  let n := Fintype.card X
  let C := 2*n + 2*Fintype.card I + 1
  have hz : ∀ y, 1 ≤ (fiber A.z y).card ∧ (fiber A.z y).card ≤ 2 :=
    fun y => ⟨(A.high y).1,(A.high y).2 rfl⟩
  have hd : ∀ y, (fiber A.z y).card = 2 →
      C ≤ W.residual n y + r ∧ W.residual n y ≤ C + 1 := by
    intro y h
    refine ⟨?_, W.upper n rfl rfl h⟩
    have hp := W.lower n y
    rw [Frame.internal, Frame.oddEnd,h,hr] at hp
    simpa [C] using hp
  have hs' : ∀ y, (fiber A.z y).card = 1 → C + 6*r + 1 ≤ W.residual n y := by
    intro y h
    have hp := W.lower n y
    rw [Frame.internal,Frame.oddEnd,h,hr] at hp
    unfold C n at *
    omega
  obtain ⟨F,hf,hf',hi,hb⟩ := reserve_bottom A.z hz (W.residual n) C r hD hy hd hs'
  refine W.assemble F n 0 hf ?_ (.inr ⟨rfl,rfl⟩) hi ?_
  · intro x
    rw [Nat.zero_add,Nat.zero_add,hx]
    exact hf' x
  · intro y
    rw [one_mul,Nat.zero_add]
    change C + Fintype.card X < _
    rw [hx]
    exact hb y

end OddCase.Walk

namespace Board

theorem odd_case [Nonempty E] (B : Board X Y E s t) (hs : 3 ≤ s) (ho : Odd s)
    (ht : s < t) : B.Solved := by
  obtain ⟨q,hq⟩ := ho
  have he : s = 2*q+1 := by omega
  have hp : 1 ≤ q := by omega
  obtain ⟨I,⟨A⟩⟩ := frame_exists B he ht
  haveI : Nonempty ↥I := Fintype.card_pos_iff.mp (by
    rw [A.size]
    exact Nat.mul_pos hp Fintype.card_pos)
  obtain ⟨W⟩ := walk_exists A he hp ht
  by_cases h : t ≠ s+1 ∨ 2 ≤ q
  · exact W.top_case he hp ht h
  · exact W.bottom_case (by omega) (by omega) (by omega)

end Board
end BAM
