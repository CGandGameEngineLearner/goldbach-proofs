import Mathlib
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.Common
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.BarCocycle

/-!
# Bar complex coinvariant cycles, recursive shuffle, and `exists_euler_cycle`

Implements the cycle side of Wave-1 Module 1 (`BarComplex`), re-exporting all cocycle
definitions from `BarCocycle`:
- `IsBarCoinvCycle` and augmentation ideal `InAugIdeal`
- `barCast` degree transport lemmas (zero raw casts)
- Recursive `cone0` cyclic bar cycles `cycChainOddPair`, `cycChainTwo`, `cycChain`
- Recursive Eilenberg-Zilber shuffle `barShuffle` with boundary Leibniz rule
- 1-step (`p = 2`) and 2-step (odd `p`) shuffle peeling + `barEval_cup_multiCycChain`
- `exists_euler_cycle` via `IsDomain (MvPolynomial (Fin α) (ZMod p))`
-/

noncomputable section
open scoped BigOperators Classical

namespace BlagojevicTverberg

/-! ### Coinvariant cycles and `InAugIdeal` -/

/-- Coinvariant boundary condition: `∂ z` lies in the augmentation ideal `span { (g - 1) · y }`. -/
def IsBarCoinvCycle {p : ℕ} {G : Type*} [AddCommGroup G] {m : ℕ} (z : BarChain p G m) : Prop :=
  match m with
  | 0 => True
  | m' + 1 => ∃ (S : Finset (G × BarChain p G m')),
      barDiff p G m' z = ∑ x ∈ S, (barAction p m' x.1 x.2 - x.2)

/-- Membership in the augmentation submodule `I_G · BarChain p G k`. -/
def InAugIdeal {p : ℕ} {G : Type*} [AddCommGroup G] {k : ℕ} (c : BarChain p G k) : Prop :=
  ∃ S : Finset (G × BarChain p G k), c = ∑ x ∈ S, (barAction p k x.1 x.2 - x.2)

lemma inAugIdeal_zero {p : ℕ} {G : Type*} [AddCommGroup G] {k : ℕ} :
    InAugIdeal (0 : BarChain p G k) :=
  ⟨∅, by simp⟩

lemma inAugIdeal_single_diff {p : ℕ} {G : Type*} [AddCommGroup G] {k : ℕ}
    (g : G) (c : BarChain p G k) :
    InAugIdeal (barAction p k g c - c) :=
  ⟨{(g, c)}, by simp⟩

lemma inAugIdeal_add {p : ℕ} {G : Type*} [AddCommGroup G] {k : ℕ}
    {c1 c2 : BarChain p G k} (h1 : InAugIdeal c1) (h2 : InAugIdeal c2) :
    InAugIdeal (c1 + c2) := by
  obtain ⟨S1, rfl⟩ := h1
  obtain ⟨S2, rfl⟩ := h2
  let f1 : G → BarChain p G k := fun g => ∑ x ∈ S1.filter (fun x => x.1 = g), x.2
  let f2 : G → BarChain p G k := fun g => ∑ x ∈ S2.filter (fun x => x.1 = g), x.2
  let Gs : Finset G := S1.image Prod.fst ∪ S2.image Prod.fst
  refine ⟨Gs.image (fun g => (g, f1 g + f2 g)), ?_⟩
  have hsum : ∀ (S : Finset (G × BarChain p G k)) (T : Finset G),
      S.image Prod.fst ⊆ T →
      ∑ x ∈ S, (barAction p k x.1 x.2 - x.2) =
      ∑ g ∈ T, (barAction p k g (∑ x ∈ S.filter (fun x => x.1 = g), x.2) -
        ∑ x ∈ S.filter (fun x => x.1 = g), x.2) := by
    intro S T hST
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
      (fun x hx => hST (Finset.mem_image_of_mem _ hx))]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  rw [hsum S1 Gs Finset.subset_union_left, hsum S2 Gs Finset.subset_union_right,
    ← Finset.sum_add_distrib, Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [f1, f2, map_add]; abel

lemma inAugIdeal_smul {p : ℕ} {G : Type*} [AddCommGroup G] {k : ℕ}
    (a : ZMod p) {c : BarChain p G k} (h : InAugIdeal c) :
    InAugIdeal (a • c) := by
  obtain ⟨S, rfl⟩ := h
  let Gs : Finset G := S.image Prod.fst
  refine ⟨Gs.image (fun g => (g, a • ∑ x ∈ S.filter (fun x => x.1 = g), x.2)), ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  rw [Finset.smul_sum, Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul, ← smul_sub, map_sum, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.mp hx).2]

/-- Pushforward of a `BarChain` along a map `f : G1 → G2`. -/
def barMap (p : ℕ) {G1 G2 : Type*} {k : ℕ} (f : G1 → G2) :
    BarChain p G1 k →ₗ[ZMod p] BarChain p G2 k :=
  Finsupp.lmapDomain (ZMod p) (ZMod p) fun t i => f (t i)

lemma inAugIdeal_map {p : ℕ} {G1 G2 : Type*} [AddCommGroup G1] [AddCommGroup G2]
    {k : ℕ} (f : G1 →+ G2) {c : BarChain p G1 k} (h : InAugIdeal c) :
    InAugIdeal (barMap p f c) := by
  obtain ⟨S, rfl⟩ := h
  have hcomm : ∀ g x, barMap p f (barAction p k g x) = barAction p k (f g) (barMap p f x) := by
    intro g x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x1 x2 ih1 ih2 => simp [map_add, ih1, ih2]
    | single t a =>
      simp only [barMap, barAction, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      congr 1; funext i; exact f.map_add g (t i)
  rw [map_sum]
  induction S using Finset.induction_on with
  | empty => simpa using inAugIdeal_zero
  | insert x T hx ih =>
    rw [Finset.sum_insert hx]
    refine inAugIdeal_add ?_ ih
    rw [map_sub, hcomm]
    exact inAugIdeal_single_diff (f x.1) (barMap p f x.2)

lemma barMap_isCoinvCycle {p : ℕ} {G1 G2 : Type*} [AddCommGroup G1] [AddCommGroup G2]
    {k : ℕ} (f : G1 →+ G2) {c : BarChain p G1 k} (hc : IsBarCoinvCycle c) :
    IsBarCoinvCycle (barMap p f c) := by
  cases k with
  | zero => trivial
  | succ k' =>
    show InAugIdeal (barDiff p G2 k' (barMap p f c))
    have hcomm : ∀ x : BarChain p G1 (k' + 1),
        barDiff p G2 k' (barMap p f x) = barMap p f (barDiff p G1 k' x) := by
      intro x
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add c1 c2 i1 i2 => simp [map_add, i1, i2]
      | single t a =>
        have hsm : Finsupp.single t a = a • Finsupp.single t (1 : ZMod p) := by simp
        rw [hsm]
        simp only [map_smul, barMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
          barDiff, simpDiff_single, map_sum]
        rfl
    rw [hcomm c]
    exact inAugIdeal_map f hc

/-! ### Degree transport `barCast` and prepending `barCons` -/

/-- Degree cast linear map on `BarChain`. -/
def barCast {p : ℕ} {G : Type*} {m n : ℕ} (h : m = n) :
    BarChain p G m →ₗ[ZMod p] BarChain p G n :=
  h ▸ LinearMap.id

@[simp] lemma barCast_rfl {p : ℕ} {G : Type*} {m : ℕ} (c : BarChain p G m) :
    barCast rfl c = c := rfl

private lemma barCast_single {p : ℕ} {G : Type*} {m n : ℕ} (h : m = n) (t : BarTuple G m) :
    barCast h (Finsupp.single t (1 : ZMod p)) =
      Finsupp.single (fun i : Fin (n + 1) => t ⟨i.val, by omega⟩) 1 := by
  subst h; rfl

lemma barCast_trans {p : ℕ} {G : Type*} {a b c : ℕ} (h1 : a = b) (h2 : b = c)
    (x : BarChain p G a) :
    barCast h2 (barCast h1 x) = barCast (h1.trans h2) x := by
  subst h1 h2; rfl

lemma barCast_eq {p : ℕ} {G : Type*} {a b : ℕ} (h1 h2 : a = b) (x : BarChain p G a) :
    barCast h1 x = barCast h2 x := rfl

lemma barDiff_barCast {p : ℕ} {G : Type*} {m n : ℕ} (h : m = n) (c : BarChain p G (m + 1)) :
    barDiff p G n (barCast (congrArg Nat.succ h) c) = barCast h (barDiff p G m c) := by
  subst h; rfl

lemma barAction_barCast {p : ℕ} {G : Type*} [Add G] {m n : ℕ} (h : m = n) (g : G)
    (c : BarChain p G m) :
    barAction p n g (barCast h c) = barCast h (barAction p m g c) := by
  subst h; rfl

lemma barMap_barCast {p : ℕ} {G1 G2 : Type*} {m n : ℕ} (h : m = n) (f : G1 → G2)
    (c : BarChain p G1 m) :
    barMap p f (barCast h c) = barCast h (barMap p f c) := by
  subst h; rfl

lemma isBarCoinvCycle_barCast {p : ℕ} {G : Type*} [AddCommGroup G] {m n : ℕ} (h : m = n)
    {c : BarChain p G m} (hc : IsBarCoinvCycle c) :
    IsBarCoinvCycle (barCast h c) := by
  subst h; exact hc

/-- Prepend a fixed element `v : G` to a bar chain (`BarTuple G k → BarTuple G (k + 1)`). -/
def barCons (p : ℕ) {G : Type*} (k : ℕ) (v : G) :
    BarChain p G k →ₗ[ZMod p] BarChain p G (k + 1) :=
  Finsupp.lmapDomain (ZMod p) (ZMod p) (fun t : BarTuple G k => Fin.cons (α := fun _ => G) v t)

lemma barCons_single (p : ℕ) {G : Type*} (k : ℕ) (v : G) (t : BarTuple G k) :
    barCons p k v (Finsupp.single t 1) = Finsupp.single (Fin.cons (α := fun _ => G) v t) 1 := by
  simp [barCons]

lemma barCons_barCast {p : ℕ} {G : Type*} {m n : ℕ} (h : m = n) (v : G) (c : BarChain p G m) :
    barCons p n v (barCast h c) = barCast (congrArg Nat.succ h) (barCons p m v c) := by
  subst h; rfl

lemma barCast_barCons_cast {p : ℕ} {G : Type*} {a b s : ℕ}
    (h1 : a + 1 = b) (h2 : b = s + 1) (v : G) (c : BarChain p G a) :
    barCast h2 (barCast h1 (barCons p a v c)) =
      barCons p s v (barCast (by omega : a = s) c) := by
  have ha : a = s := by omega
  subst ha; cases h1; rfl

lemma barCons_head {p : ℕ} {G : Type*} {k : ℕ} (v : G) (c : BarChain p G k)
    {t : BarTuple G (k + 1)} (ht : t ∈ (barCons p k v c).support) : t 0 = v := by
  rw [barCons, Finsupp.lmapDomain_apply] at ht
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
  rfl

lemma barCast_head {p : ℕ} {G : Type*} {k1 k2 : ℕ} (hk : k1 = k2) (v : G)
    (c : BarChain p G k1) (hc : ∀ t ∈ c.support, t 0 = v)
    {t : BarTuple G k2} (ht : t ∈ (barCast hk c).support) : t 0 = v := by
  subst hk; exact hc t ht

lemma barAction_barCons (p : ℕ) {G : Type*} [Add G] (k : ℕ) (g v : G) (c : BarChain p G k) :
    barAction p (k + 1) g (barCons p k v c) = barCons p k (g + v) (barAction p k g c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c1 c2 ih1 ih2 => simp [map_add, ih1, ih2]
  | single t a =>
    simp only [barAction, barCons, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1; funext j; cases j using Fin.cases <;> rfl

lemma barDiff_barCons_zero (p : ℕ) {G : Type*} (v : G) (c : BarChain p G 0) :
    barDiff p G 0 (barCons p 0 v c) = c - (barAug p G c) • Finsupp.single (fun _ => v) 1 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c1 c2 ih1 ih2 => simp only [map_add, add_smul, ih1, ih2]; abel
  | single t a =>
    have hsm : Finsupp.single t a = a • Finsupp.single t (1 : ZMod p) := by simp
    rw [hsm]
    simp only [map_smul, barCons_single, barDiff, simpDiff_single, barAug, simpAug_single]
    rw [Fin.sum_univ_two]
    have h0 : barFace 0 (Fin.cons (α := fun _ => G) v t) = t := by funext i; fin_cases i; rfl
    have h1 : barFace 1 (Fin.cons (α := fun _ => G) v t) = fun _ => v := by funext i; fin_cases i; rfl
    rw [h0, h1]
    simp [sub_eq_add_neg, smul_add]

lemma barDiff_barCons_succ (p : ℕ) {G : Type*} (k : ℕ) (v : G) (c : BarChain p G (k + 1)) :
    barDiff p G (k + 1) (barCons p (k + 1) v c) = c - barCons p k v (barDiff p G k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c1 c2 ih1 ih2 => simp only [map_add, ih1, ih2]; abel
  | single t a =>
    have hsm : Finsupp.single t a = a • Finsupp.single t (1 : ZMod p) := by simp
    rw [hsm]
    simp only [map_smul, barCons_single, barDiff, simpDiff_single, map_sum]
    rw [Fin.sum_univ_succ]
    have h0 : barFace 0 (Fin.cons (α := fun _ => G) v t) = t := by funext i; rfl
    have hs : ∀ i : Fin (k + 2),
        barFace i.succ (Fin.cons (α := fun _ => G) v t) =
          Fin.cons (α := fun _ => G) v (barFace i t) := by
      intro i; funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ x => simp [barFace, faceTuple, Fin.succ_succAbove_succ]
    rw [h0]
    simp only [Fin.val_zero, pow_zero, one_smul]
    have hsum : (∑ i : Fin (k + 2), (-1 : ZMod p) ^ i.succ.val •
        Finsupp.single (barFace i.succ (Fin.cons (α := fun _ => G) v t)) (1 : ZMod p)) =
        -(∑ i : Fin (k + 2), (-1 : ZMod p) ^ i.val •
          barCons p k v (Finsupp.single (barFace i t) 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hs i, ← barCons_single p k v, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    rw [hsum, ← sub_eq_add_neg, smul_sub]
    simp only [barCons_single]

/-! ### 1D cyclic bar cycles (`cycChainOddPair`, `cycChainTwo`, `cycChain`) -/

private lemma barAction_zero (p : ℕ) {G : Type*} [AddMonoid G] (k : ℕ) (c : BarChain p G k) :
    barAction p k 0 c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c1 c2 ih1 ih2 => simp [map_add, ih1, ih2]
  | single t a =>
    simp only [barAction, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1; funext i; simp [barTupleShift]

private lemma barAction_add (p : ℕ) {G : Type*} [AddSemigroup G] (k : ℕ) (g1 g2 : G)
    (c : BarChain p G k) :
    barAction p k g1 (barAction p k g2 c) = barAction p k (g1 + g2) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c1 c2 ih1 ih2 => simp [map_add, ih1, ih2]
  | single t a =>
    simp only [barAction, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1; funext i; simp [barTupleShift, add_assoc]

private lemma barDiff_barAction (p : ℕ) {G : Type*} [Add G] (k : ℕ) (g : G)
    (c : BarChain p G (k + 1)) :
    barDiff p G k (barAction p (k + 1) g c) = barAction p k g (barDiff p G k c) := by
  have h := congrFun (congrArg DFunLike.coe (barAction_comp_barDiff p k g)) c
  simpa [LinearMap.comp_apply] using h.symm

private lemma barAug_barAction (p : ℕ) {G : Type*} [Add G] (g : G) (c : BarChain p G 0) :
    barAug p G (barAction p 0 g c) = barAug p G c := by
  have h := congrFun (congrArg DFunLike.coe (barAug_comp_barAction p g)) c
  simpa [LinearMap.comp_apply] using h

private lemma norm_sub_action_eq_zero (p : ℕ) [NeZero p] (k : ℕ) (c : BarChain p (ZMod p) k) :
    (∑ a : ZMod p, barAction p k a (barAction p k 1 c - c)) = 0 := by
  simp only [map_sub, Finset.sum_sub_distrib, barAction_add]
  have heq : (∑ a : ZMod p, barAction p k (a + 1) c) = ∑ a : ZMod p, barAction p k a c :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun a => barAction p k a c)
  rw [heq, sub_self]

private lemma action_sub_norm_eq_zero (p : ℕ) [NeZero p] (k : ℕ) (c : BarChain p (ZMod p) k) :
    barAction p k 1 (∑ a : ZMod p, barAction p k a c) - (∑ a : ZMod p, barAction p k a c) = 0 := by
  rw [map_sum]
  simp only [barAction_add]
  have heq : (∑ a : ZMod p, barAction p k (1 + a) c) = ∑ a : ZMod p, barAction p k a c :=
    Equiv.sum_comp (Equiv.addLeft (1 : ZMod p)) (fun a => barAction p k a c)
  rw [heq, sub_self]

/-- Recursive pair `(cyc_{2j}, cyc_{2j+1})` for the periodic cyclic bar resolution over `ZMod p`. -/
def cycChainOddPair (p : ℕ) [NeZero p] :
    (j : ℕ) → BarChain p (ZMod p) (2 * j) × BarChain p (ZMod p) (2 * j + 1)
  | 0 =>
      let e0 : BarChain p (ZMod p) 0 := Finsupp.single (fun _ => 0) 1
      (e0, barCons p 0 0 (barAction p 0 1 e0 - e0))
  | j + 1 =>
      let oPrev := (cycChainOddPair p j).2
      let eNext : BarChain p (ZMod p) (2 * (j + 1)) :=
        barCons p (2 * j + 1) 0 (∑ a : ZMod p, barAction p (2 * j + 1) a oPrev)
      (eNext, barCons p (2 * (j + 1)) 0 (barAction p (2 * (j + 1)) 1 eNext - eNext))

def cycChainOdd (p : ℕ) [NeZero p] (j : ℕ) : BarChain p (ZMod p) (2 * j) := (cycChainOddPair p j).1
def cycChainOddHalf (p : ℕ) [NeZero p] (j : ℕ) : BarChain p (ZMod p) (2 * j + 1) := (cycChainOddPair p j).2

lemma cycChainOdd_head (p : ℕ) [NeZero p] (j : ℕ) {t : BarTuple (ZMod p) (2 * j)}
    (ht : t ∈ (cycChainOdd p j).support) : t 0 = 0 := by
  cases j with
  | zero =>
    have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
    rw [heq]
  | succ j => exact barCons_head 0 _ ht

lemma barDiff_cycChainOddPair (p : ℕ) [Fact p.Prime] :
    ∀ j : ℕ,
      barDiff p (ZMod p) (2 * j) (cycChainOddHalf p j) =
        barAction p (2 * j) 1 (cycChainOdd p j) - cycChainOdd p j ∧
      (∀ (j' : ℕ), j = j' + 1 →
        barDiff p (ZMod p) (2 * j' + 1) (cycChainOdd p (j' + 1)) =
          ∑ a : ZMod p, barAction p (2 * j' + 1) a (cycChainOddHalf p j')) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro j
  induction j with
  | zero =>
    refine ⟨?_, fun _ h => by omega⟩
    simp only [cycChainOddHalf, cycChainOdd, cycChainOddPair, Nat.mul_zero]
    rw [barDiff_barCons_zero, map_sub, barAug_barAction, sub_self, zero_smul, sub_zero]
  | succ j ih =>
    have heven : barDiff p (ZMod p) (2 * j + 1) (cycChainOdd p (j + 1)) =
        ∑ a : ZMod p, barAction p (2 * j + 1) a (cycChainOddHalf p j) := by
      change barDiff p (ZMod p) (2 * j + 1)
        (barCons p (2 * j + 1) 0 (∑ a : ZMod p, barAction p (2 * j + 1) a (cycChainOddHalf p j))) = _
      rw [barDiff_barCons_succ, map_sum]
      simp_rw [barDiff_barAction, ih.1]
      rw [norm_sub_action_eq_zero, map_zero, sub_zero]
    refine ⟨?_, fun j' hj => ?_⟩
    · have hdef : cycChainOddHalf p (j + 1) =
          barCons p ((2 * j + 1) + 1) 0
            (barAction p ((2 * j + 1) + 1) 1 (cycChainOdd p (j + 1)) - cycChainOdd p (j + 1)) := rfl
      change barDiff p (ZMod p) ((2 * j + 1) + 1) (cycChainOddHalf p (j + 1)) = _
      rw [hdef, barDiff_barCons_succ, map_sub, barDiff_barAction, heven,
        action_sub_norm_eq_zero, map_zero, sub_zero]
      rfl
    · obtain rfl : j' = j := by omega
      exact heven

lemma cycChainOdd_isCoinvCycle (p : ℕ) [Fact p.Prime] (j : ℕ) :
    IsBarCoinvCycle (cycChainOdd p j) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  cases j with
  | zero => trivial
  | succ j =>
    show InAugIdeal (barDiff p (ZMod p) (2 * j + 1) (cycChainOdd p (j + 1)))
    rw [(barDiff_cycChainOddPair p (j + 1)).2 j rfl]
    have hp0 : p • cycChainOddHalf p j = 0 := by
      ext t
      simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_zero, Pi.zero_apply, nsmul_eq_mul,
        CharP.cast_eq_zero, zero_mul]
    have hsub : (∑ a : ZMod p, barAction p (2 * j + 1) a (cycChainOddHalf p j)) =
        ∑ a : ZMod p, (barAction p (2 * j + 1) a (cycChainOddHalf p j) - cycChainOddHalf p j) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, hp0, sub_zero]
    rw [hsub]
    refine ⟨Finset.univ.image (fun a : ZMod p => (a, cycChainOddHalf p j)), ?_⟩
    rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]

/-- Recursive 1D cyclic bar cycle over `ZMod 2` for every degree `k`. -/
def cycChainTwo : (k : ℕ) → BarChain 2 (ZMod 2) k
  | 0 => Finsupp.single (fun _ => 0) 1
  | k + 1 => barCons 2 k 0 (barAction 2 k 1 (cycChainTwo k) - cycChainTwo k)

lemma cycChainTwo_head (k : ℕ) {t : BarTuple (ZMod 2) k} (ht : t ∈ (cycChainTwo k).support) :
    t 0 = 0 := by
  cases k with
  | zero =>
    have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
    rw [heq]
  | succ k => exact barCons_head 0 _ ht

lemma barDiff_cycChainTwo (k : ℕ) :
    barDiff 2 (ZMod 2) k (cycChainTwo (k + 1)) =
      barAction 2 k 1 (cycChainTwo k) - cycChainTwo k := by
  induction k with
  | zero =>
    simp only [cycChainTwo]
    rw [barDiff_barCons_zero, map_sub, barAug_barAction, sub_self, zero_smul, sub_zero]
  | succ k ih =>
    have hdef : cycChainTwo (k + 1 + 1) =
        barCons 2 (k + 1) 0 (barAction 2 (k + 1) 1 (cycChainTwo (k + 1)) - cycChainTwo (k + 1)) := rfl
    rw [hdef, barDiff_barCons_succ, map_sub, barDiff_barAction, ih]
    simp only [map_sub, barAction_add]
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h2, barAction_zero]
    have hcancel : (barCons 2 k 0 (cycChainTwo k) - barCons 2 k 0 (barAction 2 k 1 (cycChainTwo k))) -
        (barCons 2 k 0 (barAction 2 k 1 (cycChainTwo k)) - barCons 2 k 0 (cycChainTwo k)) = 0 := by
      rw [← map_sub, ← map_sub, ← map_sub]
      have hsub : (cycChainTwo k - barAction 2 k 1 (cycChainTwo k)) -
          (barAction 2 k 1 (cycChainTwo k) - cycChainTwo k) =
          (cycChainTwo k + cycChainTwo k) -
            (barAction 2 k 1 (cycChainTwo k) + barAction 2 k 1 (cycChainTwo k)) := by abel
      have htwo' : ∀ x : BarChain 2 (ZMod 2) k, x + x = 0 := fun x => by
        ext t; change (x t + x t : ZMod 2) = 0
        have h0 : (2 : ZMod 2) = 0 := by decide
        linear_combination (x t) * h0
      rw [hsub, htwo', htwo', sub_self, map_zero]
    rw [hcancel, sub_zero]

lemma cycChainTwo_isCoinvCycle (k : ℕ) : IsBarCoinvCycle (cycChainTwo k) := by
  cases k with
  | zero => trivial
  | succ k =>
    show InAugIdeal (barDiff 2 (ZMod 2) k (cycChainTwo (k + 1)))
    rw [barDiff_cycChainTwo]
    exact inAugIdeal_single_diff 1 (cycChainTwo k)

private def cycChainTwoCast {p : ℕ} (hp : p = 2) (m : ℕ) :
    BarChain p (ZMod p) (m * charBarDeg p) :=
  hp ▸ barCast (by simp [charBarDeg] : m = m * charBarDeg 2) (cycChainTwo m)

/-- Unified 1D cyclic cycle of degree `m * charBarDeg p`. -/
def cycChain (p : ℕ) [Fact p.Prime] (m : ℕ) : BarChain p (ZMod p) (m * charBarDeg p) :=
  if h : p = 2 then
    cycChainTwoCast h m
  else
    barCast (by simp [charBarDeg, h, mul_comm] : 2 * m = m * charBarDeg p) (cycChainOdd p m)

lemma cycChain_isCoinvCycle (p : ℕ) [Fact p.Prime] (m : ℕ) :
    IsBarCoinvCycle (cycChain p m) := by
  unfold cycChain
  by_cases h : p = 2
  · rw [dif_pos h]; subst h
    exact isBarCoinvCycle_barCast _ (cycChainTwo_isCoinvCycle m)
  · rw [dif_neg h]
    exact isBarCoinvCycle_barCast _ (cycChainOdd_isCoinvCycle p m)

/-! ### Recursive Eilenberg-Zilber shuffle `barShuffle` and its Leibniz rule -/

/-- Recursive Eilenberg-Zilber shuffle `BarTuple G1 m × BarTuple G2 n → BarChain p (G1 × G2) (m + n)`. -/
def barShuffleTuple (p : ℕ) {G1 G2 : Type*} :
    ∀ (m n : ℕ), BarTuple G1 m → BarTuple G2 n → BarChain p (G1 × G2) (m + n)
  | 0, n, t1, t2 =>
      Finsupp.single (fun i : Fin (0 + n + 1) => (t1 0, t2 ⟨i.val, by omega⟩)) 1
  | m + 1, 0, t1, t2 =>
      Finsupp.single (fun i : Fin (m + 1 + 0 + 1) => (t1 i, t2 0)) 1
  | m + 1, n + 1, t1, t2 =>
      let v : G1 × G2 := (t1 0, t2 0)
      barCast (by omega : m + (n + 1) + 1 = (m + 1) + (n + 1))
        (barCons p (m + (n + 1)) v (barShuffleTuple p m (n + 1) (barFace 0 t1) t2)) +
      ((-1 : ZMod p) ^ (m + 1)) •
        barCast (by omega : (m + 1) + n + 1 = (m + 1) + (n + 1))
          (barCons p ((m + 1) + n) v (barShuffleTuple p (m + 1) n t1 (barFace 0 t2)))

def barShuffle (p : ℕ) {G1 G2 : Type*} (m n : ℕ) :
    BarChain p G1 m →ₗ[ZMod p] BarChain p G2 n →ₗ[ZMod p] BarChain p (G1 × G2) (m + n) :=
  Finsupp.linearCombination (ZMod p) fun t1 =>
    Finsupp.linearCombination (ZMod p) fun t2 => barShuffleTuple p m n t1 t2

lemma barShuffle_single (p : ℕ) {G1 G2 : Type*} (m n : ℕ)
    (t1 : BarTuple G1 m) (t2 : BarTuple G2 n) :
    barShuffle p m n (Finsupp.single t1 1) (Finsupp.single t2 1) = barShuffleTuple p m n t1 t2 := by
  simp [barShuffle]

lemma barShuffleTuple_head (p : ℕ) {G1 G2 : Type*} (m n : ℕ)
    (t1 : BarTuple G1 m) (t2 : BarTuple G2 n)
    {t : BarTuple (G1 × G2) (m + n)} (ht : t ∈ (barShuffleTuple p m n t1 t2).support) :
    t 0 = (t1 0, t2 0) := by
  cases m with
  | zero =>
    simp only [barShuffleTuple] at ht
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset ht)]
    rfl
  | succ m' =>
    cases n with
    | zero =>
      simp only [barShuffleTuple] at ht
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset ht)]
    | succ n' =>
      simp only [barShuffleTuple] at ht
      rcases Finset.mem_union.mp (Finsupp.support_add ht) with h1 | h2
      · exact barCast_head _ _ _ (fun _ hs => barCons_head _ _ hs) h1
      · exact barCast_head _ _ _ (fun _ hs => barCons_head _ _ hs) (Finsupp.support_smul h2)

lemma barShuffleTuple_action (p : ℕ) {G1 G2 : Type*} [Add G1] [Add G2]
    (g1 : G1) (g2 : G2) :
    ∀ (s m n : ℕ) (t1 : BarTuple G1 m) (t2 : BarTuple G2 n), m + n = s →
      barShuffleTuple p m n (barTupleShift g1 t1) (barTupleShift g2 t2) =
        barAction p (m + n) (g1, g2) (barShuffleTuple p m n t1 t2) := by
  intro s
  induction s with
  | zero =>
    intro m n t1 t2 hs
    have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    subst hm hn
    simp only [barShuffleTuple, barAction, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  | succ s ih =>
    intro m n t1 t2 hs
    cases m with
    | zero =>
      simp only [barShuffleTuple, barAction, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rfl
    | succ m =>
      cases n with
      | zero =>
        simp only [barShuffleTuple, barAction, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        rfl
      | succ n =>
        simp only [barShuffleTuple, map_add, map_smul, barAction_barCast, barAction_barCons]
        have hf1 : barFace 0 (barTupleShift g1 t1) = barTupleShift g1 (barFace 0 t1) := rfl
        have hf2 : barFace 0 (barTupleShift g2 t2) = barTupleShift g2 (barFace 0 t2) := rfl
        rw [hf1, hf2, ih m (n + 1) _ _ (by omega), ih (m + 1) n _ _ (by omega)]
        rfl

lemma barShuffle_action (p : ℕ) {G1 G2 : Type*} [Add G1] [Add G2] (m n : ℕ)
    (g1 : G1) (g2 : G2) (c1 : BarChain p G1 m) (c2 : BarChain p G2 n) :
    barShuffle p m n (barAction p m g1 c1) (barAction p n g2 c2) =
      barAction p (m + n) (g1, g2) (barShuffle p m n c1 c2) := by
  induction c1 using Finsupp.induction_linear with
  | zero => simp
  | add x1 x2 ih1 ih2 => simp [map_add, ih1, ih2]
  | single t1 a1 =>
    induction c2 using Finsupp.induction_linear with
    | zero => simp
    | add y1 y2 ih1 ih2 => simp [map_add, ih1, ih2]
    | single t2 a2 =>
      rw [← mul_one a1, ← smul_eq_mul, ← Finsupp.smul_single,
        ← mul_one a2, ← smul_eq_mul, ← Finsupp.smul_single]
      simp only [map_smul, LinearMap.smul_apply]
      congr 2
      have h1 : barAction p m g1 (Finsupp.single t1 1) = Finsupp.single (barTupleShift g1 t1) 1 := by
        simp [barAction]
      have h2 : barAction p n g2 (Finsupp.single t2 1) = Finsupp.single (barTupleShift g2 t2) 1 := by
        simp [barAction]
      rw [h1, h2, barShuffle_single, barShuffle_single]
      exact barShuffleTuple_action p g1 g2 (m + n) m n t1 t2 rfl

lemma barShuffle_cons_left (p : ℕ) {G1 G2 : Type*} (m n : ℕ)
    (x : G1) (c1 : BarChain p G1 m) (t2 : BarTuple G2 (n + 1)) :
    barShuffle p (m + 1) (n + 1) (barCons p m x c1) (Finsupp.single t2 1) =
      barCast (by omega : m + (n + 1) + 1 = (m + 1) + (n + 1))
        (barCons p (m + (n + 1)) (x, t2 0) (barShuffle p m (n + 1) c1 (Finsupp.single t2 1))) +
      ((-1 : ZMod p) ^ (m + 1)) •
        barCast (by omega : (m + 1) + n + 1 = (m + 1) + (n + 1))
          (barCons p ((m + 1) + n) (x, t2 0)
            (barShuffle p (m + 1) n (barCons p m x c1) (Finsupp.single (barFace 0 t2) 1))) := by
  induction c1 using Finsupp.induction_linear with
  | zero => simp
  | add u1 u2 ih1 ih2 =>
    simp only [map_add, LinearMap.add_apply, ih1, ih2, smul_add]; abel
  | single t1 a =>
    have hsm : Finsupp.single t1 a = a • Finsupp.single t1 (1 : ZMod p) := by simp
    rw [hsm]
    simp only [map_smul, LinearMap.smul_apply, barCons_single, barShuffle_single, smul_add]
    have hf : barFace 0 (Fin.cons (α := fun _ => G1) x t1) = t1 := by funext i; rfl
    simp only [barShuffleTuple, Fin.cons_zero, hf, smul_add, smul_comm a]

lemma barShuffle_cons_right (p : ℕ) {G1 G2 : Type*} (m n : ℕ)
    (t1 : BarTuple G1 (m + 1)) (y : G2) (c2 : BarChain p G2 n) :
    barShuffle p (m + 1) (n + 1) (Finsupp.single t1 1) (barCons p n y c2) =
      barCast (by omega : m + (n + 1) + 1 = (m + 1) + (n + 1))
        (barCons p (m + (n + 1)) (t1 0, y)
          (barShuffle p m (n + 1) (Finsupp.single (barFace 0 t1) 1) (barCons p n y c2))) +
      ((-1 : ZMod p) ^ (m + 1)) •
        barCast (by omega : (m + 1) + n + 1 = (m + 1) + (n + 1))
          (barCons p ((m + 1) + n) (t1 0, y) (barShuffle p (m + 1) n (Finsupp.single t1 1) c2)) := by
  induction c2 using Finsupp.induction_linear with
  | zero => simp
  | add u1 u2 ih1 ih2 =>
    simp only [map_add, ih1, ih2, smul_add]; abel
  | single t2 a =>
    have hsm : Finsupp.single t2 a = a • Finsupp.single t2 (1 : ZMod p) := by simp
    rw [hsm]
    simp only [map_smul, barCons_single, barShuffle_single, smul_add]
    have hf : barFace 0 (Fin.cons (α := fun _ => G2) y t2) = t2 := by funext i; rfl
    simp only [barShuffleTuple, Fin.cons_zero, hf, smul_add, smul_comm a]

private lemma barShuffle_sum_left (p : ℕ) {G1 G2 : Type*} (m n : ℕ) {ι : Type*}
    (S : Finset ι) (f : ι → BarChain p G1 m) (c2 : BarChain p G2 n) :
    barShuffle p m n (∑ i ∈ S, f i) c2 = ∑ i ∈ S, barShuffle p m n (f i) c2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x T hx ih => simp [Finset.sum_insert hx, map_add, LinearMap.add_apply, ih]

/-- Boundary Leibniz rule on basis tuples `(t1, t2)`. -/
private theorem barDiff_barShuffleTuple (p : ℕ) {G1 G2 : Type*} :
    ∀ (s m n : ℕ) (h : m + n = s + 1) (t1 : BarTuple G1 m) (t2 : BarTuple G2 n),
      barDiff p (G1 × G2) s (barCast h (barShuffleTuple p m n t1 t2)) =
        (match m, h, t1 with
         | 0, _, _ => 0
         | m' + 1, _, t1' => barCast (by omega : m' + n = s)
             (barShuffle p m' n (barDiff p G1 m' (Finsupp.single t1' 1)) (Finsupp.single t2 1))) +
        (match n, h, t2 with
         | 0, _, _ => 0
         | n' + 1, _, t2' => ((-1 : ZMod p) ^ m) • barCast (by omega : m + n' = s)
             (barShuffle p m n' (Finsupp.single t1 1) (barDiff p G2 n' (Finsupp.single t2' 1)))) := by
  intro s
  induction s with
  | zero =>
    intro m n h t1 t2
    cases m with
    | zero =>
      have hn : n = 1 := by omega
      subst hn
      simp only [barCast_rfl, barShuffleTuple, barDiff, simpDiff_single, zero_add, pow_zero,
        one_smul, map_sum, map_smul, barShuffle_single, Fin.sum_univ_two, Fin.val_zero,
        Fin.val_one, pow_one, neg_smul, barFace, faceTuple]
      rfl
    | succ m =>
      have hm : m = 0 := by omega
      have hn : n = 0 := by omega
      subst hm hn
      simp only [barCast_rfl, barShuffleTuple, barDiff, simpDiff_single, add_zero,
        barShuffle_sum_left, map_smul, LinearMap.smul_apply, barShuffle_single]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2; funext j; fin_cases j; rfl
  | succ s ih =>
    intro m n h t1 t2
    cases m with
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        have hns : n = s + 1 := by omega
        subst hns
        have hbc : ∀ (k : ℕ) (hk : 0 + k = k) (s2 : BarTuple G2 k),
            barCast hk (barShuffleTuple p 0 k t1 s2) =
              Finsupp.single (fun j : Fin (k + 1) => (t1 0, s2 j)) 1 := by
          intro k hk s2
          simp only [barShuffleTuple]
          rw [barCast_single hk]
        have hrz : ∀ x : BarChain p (G1 × G2) (s + 1),
            (0 : BarChain p (G1 × G2) (s + 1)) + (-1 : ZMod p) ^ 0 • x = x := by
          intro x; rw [pow_zero, one_smul, zero_add]
        rw [hbc (s + 2) h t2]
        dsimp only
        rw [hrz]
        simp only [barDiff, simpDiff_single]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, map_smul, barShuffle_single, hbc (s + 1) _ (barFace i t2)]
        rfl
    | succ m =>
      cases n with
      | zero =>
        have hms : m = s + 1 := by omega
        subst hms
        simp only [barCast_rfl, barShuffleTuple, add_zero, barDiff, simpDiff_single,
          barShuffle_sum_left, map_smul, LinearMap.smul_apply, barShuffle_single]
        refine Finset.sum_congr rfl fun i _ => ?_
        rfl
      | succ n =>
        have hdt1 : barDiff p G1 m (Finsupp.single t1 1) =
            Finsupp.single (barFace 0 t1) 1 -
              (match m, t1 with
               | 0, t1' => Finsupp.single (fun _ => t1' 0) 1
               | m' + 1, t1' => barCons p m' (t1' 0)
                   (barDiff p G1 m' (Finsupp.single (barFace 0 t1') 1))) := by
          cases m with
          | zero =>
            simp only [barDiff, simpDiff_single]
            rw [Fin.sum_univ_two]
            have h1 : barFace 1 t1 = fun _ => t1 0 := by funext i; fin_cases i; rfl
            rw [h1]; simp [sub_eq_add_neg]
          | succ m' =>
            have ht1 : Finsupp.single t1 (1 : ZMod p) =
                barCons p (m' + 1) (t1 0) (Finsupp.single (barFace 0 t1) 1) := by
              rw [barCons_single]; congr 1; funext j; cases j using Fin.cases <;> rfl
            conv_lhs => rw [ht1]
            exact barDiff_barCons_succ p m' (t1 0) (Finsupp.single (barFace 0 t1) 1)
        have hdt2 : barDiff p G2 n (Finsupp.single t2 1) =
            Finsupp.single (barFace 0 t2) 1 -
              (match n, t2 with
               | 0, t2' => Finsupp.single (fun _ => t2' 0) 1
               | n' + 1, t2' => barCons p n' (t2' 0)
                   (barDiff p G2 n' (Finsupp.single (barFace 0 t2') 1))) := by
          cases n with
          | zero =>
            simp only [barDiff, simpDiff_single]
            rw [Fin.sum_univ_two]
            have h1 : barFace 1 t2 = fun _ => t2 0 := by funext i; fin_cases i; rfl
            rw [h1]; simp [sub_eq_add_neg]
          | succ n' =>
            have ht2 : Finsupp.single t2 (1 : ZMod p) =
                barCons p (n' + 1) (t2 0) (Finsupp.single (barFace 0 t2) 1) := by
              rw [barCons_single]; congr 1; funext j; cases j using Fin.cases <;> rfl
            conv_lhs => rw [ht2]
            exact barDiff_barCons_succ p n' (t2 0) (Finsupp.single (barFace 0 t2) 1)
        -- Expand LHS using `barCast_barCons_cast`, `barDiff_barCons_succ`, and `ih`
        have hlhs :
            barDiff p (G1 × G2) (s + 1) (barCast h (barShuffleTuple p (m + 1) (n + 1) t1 t2)) =
            barCast (by omega : m + (n + 1) = s + 1)
              (barShuffleTuple p m (n + 1) (barFace 0 t1) t2) -
            barCons p s (t1 0, t2 0) (barDiff p (G1 × G2) s (barCast (by omega : m + (n + 1) = s + 1)
              (barShuffleTuple p m (n + 1) (barFace 0 t1) t2))) +
            ((-1 : ZMod p) ^ (m + 1)) • (
              barCast (by omega : (m + 1) + n = s + 1)
                (barShuffleTuple p (m + 1) n t1 (barFace 0 t2)) -
              barCons p s (t1 0, t2 0) (barDiff p (G1 × G2) s (barCast (by omega : (m + 1) + n = s + 1)
                (barShuffleTuple p (m + 1) n t1 (barFace 0 t2))))) := by
          simp only [barShuffleTuple, map_add, map_smul, barCast_barCons_cast, barDiff_barCons_succ]
        rw [hlhs, ih m (n + 1) (by omega), ih (m + 1) n (by omega)]
        cases m with
        | zero =>
          cases n with
          | zero =>
            have hs0 : s = 0 := by omega
            subst hs0
            dsimp only
            rw [hdt1, hdt2]
            simp only [map_sub, LinearMap.sub_apply, barCast_rfl, zero_add, add_zero,
              pow_zero, pow_one, one_smul, neg_smul, map_add, map_smul, barShuffle_single,
              barShuffleTuple, barCons_single, smul_sub, sub_zero]
            have ha : (Finsupp.single (fun i : Fin 2 => (t1 0, t2 ⟨i.val, by omega⟩)) (1 : ZMod p)) =
                Finsupp.single (Fin.cons (α := fun _ => G1 × G2) (t1 0, t2 0)
                  (fun i : Fin 1 => (t1 0, barFace 0 t2 0))) 1 := by
              congr 1; funext i; fin_cases i <;> rfl
            have hb : (Finsupp.single (fun i : Fin 2 => (t1 i, t2 0)) (1 : ZMod p)) =
                Finsupp.single (Fin.cons (α := fun _ => G1 × G2) (t1 0, t2 0)
                  (fun i : Fin 1 => (barFace 0 t1 0, t2 0))) 1 := by
              congr 1; funext i; fin_cases i <;> rfl
            have hc : (Finsupp.single (Fin.cons (α := fun _ => G1 × G2) (t1 0, t2 0)
                (fun i : Fin 1 => (barFace 0 t1 0, barFace 0 t2 ⟨i.val, by omega⟩))) (1 : ZMod p)) =
                Finsupp.single (Fin.cons (α := fun _ => G1 × G2) (t1 0, t2 0)
                  (fun i : Fin 1 => (barFace 0 t1 0, barFace 0 t2 0))) 1 := by
              congr 1; funext i; fin_cases i <;> rfl
            have hd : (Finsupp.single (Fin.cons (α := fun _ => G1 × G2) (t1 0, t2 0)
                (fun i : Fin 1 => (t1 0, barFace 0 t2 ⟨i.val, by omega⟩))) (1 : ZMod p)) =
                Finsupp.single (Fin.cons (α := fun _ => G1 × G2) (t1 0, t2 0)
                  (fun i : Fin 1 => (t1 0, barFace 0 t2 0))) 1 := by
              congr 1; funext i; fin_cases i <;> rfl
            rw [ha, hb, hc, hd]; abel
          | succ n' =>
            have hs : s = n' + 1 := by omega
            subst hs
            dsimp only
            rw [hdt1, hdt2]
            simp only [map_sub, LinearMap.sub_apply, map_add, map_smul, smul_sub,
              zero_add, pow_zero, pow_one, one_smul, neg_smul, sub_zero, barShuffle_single]
            rw [barShuffle_cons_right p 0 n' t1 (t2 0)]
            have ha : barCast (by omega : 0 + (n' + 2) = n' + 2)
                (barShuffleTuple p 0 (n' + 2) (fun _ => t1 0) t2) =
                barCons p (n' + 1) (t1 0, t2 0) (barCast (by omega : 0 + (n' + 1) = n' + 1)
                  (barShuffleTuple p 0 (n' + 1) (fun _ => t1 0) (barFace 0 t2))) := by
              have h02 : 0 + (n' + 1) = n' + 1 := zero_add (n' + 1)
              rw [barCast_eq _ (congrArg Nat.succ h02), barCons_barCast h02]
              congr 1
              simp only [barShuffleTuple, barCons_single]
              congr 1; funext i; cases i using Fin.cases <;> rfl
            have hcc1 : barCast (by omega : 1 + n' + 1 = n' + 2)
                (barCons p (1 + n') (t1 0, t2 0)
                  (barShuffle p 1 n' (Finsupp.single t1 1) (barDiff p G2 n' (Finsupp.single (barFace 0 t2) 1)))) =
                barCons p (n' + 1) (t1 0, t2 0) (barCast (by omega : 1 + n' = n' + 1)
                  (barShuffle p 1 n' (Finsupp.single t1 1) (barDiff p G2 n' (Finsupp.single (barFace 0 t2) 1)))) :=
              (barCons_barCast (by omega : 1 + n' = n' + 1) _ _).symm
            rw [ha]
            have hpow01 : (-1 : ZMod p) ^ (0 + 1) = -1 := by simp
            simp only [map_sub, map_add, map_neg, map_smul, barCast_barCons_cast, barCast_rfl,
              barShuffle_single, hcc1, hpow01, zero_add, pow_one, neg_smul, one_smul,
              smul_add, smul_sub, smul_neg, neg_neg]
            abel
        | succ m' =>
          cases n with
          | zero =>
            have hs : s = m' + 1 := by omega
            subst hs
            dsimp only
            rw [hdt1, hdt2]
            simp only [map_sub, LinearMap.sub_apply, map_add, map_smul, smul_sub, add_zero,
              sub_zero, barShuffle_single]
            rw [barShuffle_cons_left p m' 0 (t1 0)]
            have hb : barCast (by omega : (m' + 2) + 0 = m' + 2)
                (barShuffleTuple p (m' + 2) 0 t1 (fun _ => t2 0)) =
                barCons p (m' + 1) (t1 0, t2 0) (barCast (by omega : (m' + 1) + 0 = m' + 1)
                  (barShuffleTuple p (m' + 1) 0 (barFace 0 t1) (fun _ => t2 0))) := by
              simp only [barCast_rfl, barShuffleTuple, barCons_single]
              congr 1; funext i; cases i using Fin.cases <;> rfl
            rw [hb]
            have hpow : (-1 : ZMod p) ^ (m' + 2) = -((-1 : ZMod p) ^ (m' + 1)) := by
              rw [pow_succ]; ring
            simp only [map_sub, LinearMap.sub_apply, map_add, map_smul, barCast_barCons_cast,
              barCast_rfl, barShuffle_single, smul_add, smul_sub, hpow, neg_smul, smul_neg, neg_neg]
            abel
          | succ n' =>
            dsimp only
            rw [hdt1, hdt2]
            simp only [map_sub, LinearMap.sub_apply, map_add, map_smul, smul_sub, barShuffle_single]
            rw [barShuffle_cons_left p m' (n' + 1) (t1 0), barShuffle_cons_right p (m' + 1) n' t1 (t2 0)]
            have hpow : (-1 : ZMod p) ^ (m' + 2) = -((-1 : ZMod p) ^ (m' + 1)) := by
              rw [pow_succ]; ring
            have hpow2 : (-1 : ZMod p) ^ (m' + 2) * (-1 : ZMod p) ^ (m' + 2) = 1 := by
              rw [← pow_add, ← two_mul, pow_mul]; norm_num
            simp only [map_sub, LinearMap.sub_apply, map_add, map_smul, smul_add, smul_sub]
            simp only [barCast_barCons_cast, barShuffle_single, smul_smul, hpow, hpow2, one_smul,
              neg_smul, smul_neg, neg_neg]
            set X1 := barCast (by omega : (m' + 1) + (n' + 2) = s + 1)
              (barShuffleTuple p (m' + 1) (n' + 2) (barFace 0 t1) t2)
            set X2 := barCast (by omega : (m' + 2) + (n' + 1) = s + 1)
              (barShuffleTuple p (m' + 2) (n' + 1) t1 (barFace 0 t2))
            set Y1 := barCons p s (t1 0, t2 0) (barCast (by omega : m' + (n' + 2) = s)
              (barShuffle p m' (n' + 2) (barDiff p G1 m' (Finsupp.single (barFace 0 t1) 1)) (Finsupp.single t2 1)))
            set Y2 := barCons p s (t1 0, t2 0) (barCast (by omega : (m' + 2) + n' = s)
              (barShuffle p (m' + 2) n' (Finsupp.single t1 1) (barDiff p G2 n' (Finsupp.single (barFace 0 t2) 1))))
            set Z0 := barCons p s (t1 0, t2 0) (barCast (by omega : (m' + 1) + (n' + 1) = s)
              (barShuffleTuple p (m' + 1) (n' + 1) (barFace 0 t1) (barFace 0 t2)))
            set Z1 := barCons p s (t1 0, t2 0) (barCast (by omega : (m' + 1) + (n' + 1) = s)
              (barShuffle p (m' + 1) (n' + 1) (barCons p m' (t1 0) (barDiff p G1 m' (Finsupp.single (barFace 0 t1) 1)))
                (Finsupp.single (barFace 0 t2) 1)))
            set Z2 := barCons p s (t1 0, t2 0) (barCast (by omega : (m' + 1) + (n' + 1) = s)
              (barShuffle p (m' + 1) (n' + 1) (Finsupp.single (barFace 0 t1) 1)
                (barCons p n' (t2 0) (barDiff p G2 n' (Finsupp.single (barFace 0 t2) 1)))))
            abel

/-- Eilenberg-Zilber boundary Leibniz rule for recursive `barShuffle`. -/
theorem barDiff_barShuffle (p : ℕ) {G1 G2 : Type*}
    (s m n : ℕ) (h : m + n = s + 1) (c1 : BarChain p G1 m) (c2 : BarChain p G2 n) :
    barDiff p (G1 × G2) s (barCast h (barShuffle p m n c1 c2)) =
      (match m, h, c1 with
       | 0, _, _ => 0
       | m' + 1, _, c1' => barCast (by omega : m' + n = s)
           (barShuffle p m' n (barDiff p G1 m' c1') c2)) +
      (match n, h, c2 with
       | 0, _, _ => 0
       | n' + 1, _, c2' => ((-1 : ZMod p) ^ m) • barCast (by omega : m + n' = s)
           (barShuffle p m n' c1 (barDiff p G2 n' c2'))) := by
  induction c1 using Finsupp.induction_linear with
  | zero => cases m <;> cases n <;> simp
  | add x1 x2 i1 i2 =>
    cases m <;> cases n <;> simp only [map_add, LinearMap.add_apply, smul_add, i1, i2] <;> abel
  | single t1 a1 =>
    induction c2 using Finsupp.induction_linear with
    | zero => cases m <;> cases n <;> simp
    | add y1 y2 i1 i2 =>
      cases m <;> cases n <;> simp only [map_add, smul_add, i1, i2] <;> abel
    | single t2 a2 =>
      have hs1 : Finsupp.single t1 a1 = a1 • Finsupp.single t1 (1 : ZMod p) := by simp
      have hs2 : Finsupp.single t2 a2 = a2 • Finsupp.single t2 (1 : ZMod p) := by simp
      rw [hs1, hs2]
      have h1 := barDiff_barShuffleTuple p s m n h t1 t2
      cases m <;> cases n
      · omega
      · simp only [map_smul, LinearMap.smul_apply, barShuffle_single, zero_add] at h1 ⊢
        rw [h1]; simp only [smul_smul]; congr 1; ring
      · simp only [map_smul, LinearMap.smul_apply, barShuffle_single, add_zero] at h1 ⊢
        rw [h1]
      · simp only [map_smul, LinearMap.smul_apply, barShuffle_single] at h1 ⊢
        rw [h1, smul_add, smul_add]
        congr 1
        simp only [smul_smul]; congr 1; ring

lemma barShuffle_isCoinvCycle {p : ℕ} {G1 G2 : Type*} [AddCommGroup G1] [AddCommGroup G2]
    {m n : ℕ} {c1 : BarChain p G1 m} {c2 : BarChain p G2 n}
    (h1 : IsBarCoinvCycle c1) (h2 : IsBarCoinvCycle c2) :
    IsBarCoinvCycle (barShuffle p m n c1 c2) := by
  have hleft : ∀ {a b s : ℕ} (hs : a + b = s) (x2 : BarChain p G2 b) {u : BarChain p G1 a},
      InAugIdeal u → InAugIdeal (barCast hs (barShuffle p a b u x2)) := by
    intro a b s hs x2 u hu
    obtain ⟨S, rfl⟩ := hu
    rw [barShuffle_sum_left, map_sum]
    induction S using Finset.induction_on with
    | empty => simpa using inAugIdeal_zero
    | insert x T hx ih =>
      rw [Finset.sum_insert hx]
      refine inAugIdeal_add ?_ ih
      rw [map_sub, LinearMap.sub_apply, map_sub]
      have hact : barCast hs (barShuffle p a b (barAction p a x.1 x.2) x2) =
          barAction p s (x.1, 0) (barCast hs (barShuffle p a b x.2 x2)) := by
        rw [barAction_barCast, ← barShuffle_action, barAction_zero]
      rw [hact]
      exact inAugIdeal_single_diff (x.1, 0) _
  have hright : ∀ {a b s : ℕ} (hs : a + b = s) (x1 : BarChain p G1 a) {v : BarChain p G2 b},
      InAugIdeal v → InAugIdeal (barCast hs (barShuffle p a b x1 v)) := by
    intro a b s hs x1 v hv
    obtain ⟨S, rfl⟩ := hv
    rw [map_sum, map_sum]
    induction S using Finset.induction_on with
    | empty => simpa using inAugIdeal_zero
    | insert x T hx ih =>
      rw [Finset.sum_insert hx]
      refine inAugIdeal_add ?_ ih
      rw [map_sub, map_sub]
      have hact : barCast hs (barShuffle p a b x1 (barAction p b x.1 x.2)) =
          barAction p s (0, x.1) (barCast hs (barShuffle p a b x1 x.2)) := by
        rw [barAction_barCast, ← barShuffle_action, barAction_zero]
      rw [hact]
      exact inAugIdeal_single_diff (0, x.1) _
  cases m with
  | zero =>
    cases n with
    | zero => trivial
    | succ n' =>
      show InAugIdeal (barDiff p (G1 × G2) (0 + n') (barShuffle p 0 (n' + 1) c1 c2))
      have hd := barDiff_barShuffle p (0 + n') 0 (n' + 1) rfl c1 c2
      simp only [barCast_rfl, zero_add, pow_zero, one_smul] at hd
      rw [hd]
      simpa using hright rfl c1 h2
  | succ m' =>
    cases n with
    | zero =>
      show InAugIdeal (barDiff p (G1 × G2) (m' + 0) (barShuffle p (m' + 1) 0 c1 c2))
      have hd := barDiff_barShuffle p (m' + 0) (m' + 1) 0 rfl c1 c2
      simp only [barCast_rfl, add_zero] at hd
      rw [hd]
      simpa using hleft rfl c2 h1
    | succ n' =>
      show InAugIdeal (barDiff p (G1 × G2) ((m' + 1) + n') (barShuffle p (m' + 1) (n' + 1) c1 c2))
      have hd := barDiff_barShuffle p ((m' + 1) + n') (m' + 1) (n' + 1) rfl c1 c2
      rw [barCast_rfl] at hd
      rw [hd]
      exact inAugIdeal_add (hleft (by omega) c2 h1) (inAugIdeal_smul _ (hright rfl c1 h2))

/-! ### Bar evaluation, 1D peeling, and 1/2-step shuffle peeling -/

/-- Bar evaluation linear map. -/
def barEval {p : ℕ} {G : Type*} {k : ℕ} (φ : BarTuple G k → ZMod p) :
    BarChain p G k →ₗ[ZMod p] ZMod p :=
  Finsupp.linearCombination (ZMod p) φ

lemma barEval_single {p : ℕ} {G : Type*} {k : ℕ} (φ : BarTuple G k → ZMod p) (t : BarTuple G k) :
    barEval φ (Finsupp.single t 1) = φ t := by
  simp [barEval]

lemma barEval_barMap {p : ℕ} {G1 G2 : Type*} {k : ℕ} (f : G1 → G2)
    (φ : BarTuple G2 k → ZMod p) (c : BarChain p G1 k) :
    barEval φ (barMap p f c) = barEval (fun t => φ (fun i => f (t i))) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c1 c2 i1 i2 => simp [map_add, i1, i2]
  | single t a => simp [barMap, barEval, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

lemma barEval_shift_inv {p : ℕ} {G : Type*} [Add G] {k : ℕ}
    {φ : BarTuple G k → ZMod p} (hφ : ∀ g t, φ (barTupleShift g t) = φ t)
    (g : G) (c : BarChain p G k) :
    barEval φ (barAction p k g c) = barEval φ c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c1 c2 ih1 ih2 => simp [map_add, ih1, ih2]
  | single t a =>
    simp only [barAction, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, barEval,
      Finsupp.linearCombination_single, hφ g t]

lemma barEval_barCup_cast {p : ℕ} {G : Type*} {d r n1 n2 : ℕ}
    (h1 : d + r = n1) (h2 : d + r = n2) (heq : n1 = n2)
    (u : BarTuple G d → ZMod p) (R : BarTuple G r → ZMod p) (c : BarChain p G n1) :
    barEval (barCup h2 u R) (barCast heq c) = barEval (barCup h1 u R) c := by
  subst heq; rfl

/-- 1D scaling sum: `∑ a : ZMod p, carry2 0 (c * a) (c * (a + 1)) = c`. -/
lemma sum_carry2_mul_step {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    (∑ a : ZMod p, carry2 (0 : ZMod p) (c * a) (c * (a + 1))) = c := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  by_cases hc : c = 0
  · subst hc; simp [carry2_degen_left]
  · have hstep : ∀ a : ZMod p,
        carry2 (0 : ZMod p) (c * a) (c * (a + 1)) = if p ≤ (c * a).val + c.val then 1 else 0 := by
      intro a
      rw [carry2_eq_ite]
      have h1 : c * a - 0 = c * a := sub_zero _
      have h2 : c * (a + 1) - c * a = c := by ring
      rw [h1, h2]
    simp_rw [hstep]
    have hreidx : (∑ a : ZMod p, if p ≤ (c * a).val + c.val then (1 : ZMod p) else 0) =
        ∑ u : ZMod p, if p ≤ u.val + c.val then (1 : ZMod p) else 0 :=
      Equiv.sum_comp (Equiv.mulLeft₀ c hc) (fun u : ZMod p => if p ≤ u.val + c.val then (1 : ZMod p) else 0)
    rw [hreidx, Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun u : ZMod p => p ≤ u.val + c.val)).card = c.val := by
      have hlt : c.val < p := ZMod.val_lt c
      let f : Fin c.val → ZMod p := fun i => ((p - c.val + i.val : ℕ) : ZMod p)
      have hbij : (Finset.univ.filter (fun u : ZMod p => p ≤ u.val + c.val)) =
          Finset.univ.image f := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hu
          have hult : u.val < p := ZMod.val_lt u
          refine ⟨⟨u.val + c.val - p, by omega⟩, ?_⟩
          simp only [f]
          have heq : p - c.val + (u.val + c.val - p) = u.val := by omega
          rw [heq, ZMod.natCast_zmod_val]
        · rintro ⟨i, rfl⟩
          simp only [f]
          have hval : ((p - c.val + i.val : ℕ) : ZMod p).val = p - c.val + i.val :=
            ZMod.val_natCast_of_lt (by omega)
          rw [hval]; omega
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro i1 i2 h12
        have hv1 : ((p - c.val + i1.val : ℕ) : ZMod p).val = p - c.val + i1.val :=
          ZMod.val_natCast_of_lt (by omega)
        have hv2 : ((p - c.val + i2.val : ℕ) : ZMod p).val = p - c.val + i2.val :=
          ZMod.val_natCast_of_lt (by omega)
        have h := congrArg ZMod.val h12
        rw [hv1, hv2] at h; exact Fin.ext (by omega)
    rw [hcard, ZMod.natCast_zmod_val]

/-- 1D odd-prime peeling identity: `⟨carry2(c·) ⌣ R, cycChainOdd (j+1)⟩ = c * ⟨R, cycChainOdd j⟩`. -/
lemma barEval_cup_cycChainOdd {p : ℕ} [Fact p.Prime] (c : ZMod p) (j : ℕ)
    (R : BarTuple (ZMod p) (2 * j) → ZMod p)
    (hR : ∀ g t, R (barTupleShift g t) = R t) :
    barEval (barCup (by omega : 2 + 2 * j = 2 * (j + 1))
      (fun t => carry2 (c * t 0) (c * t 1) (c * t 2)) R) (cycChainOdd p (j + 1)) =
      c * barEval R (cycChainOdd p j) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hterm : ∀ (a : ZMod p) (x : BarChain p (ZMod p) (2 * j)),
      barEval (barCup (by omega : 2 + 2 * j = 2 * (j + 1))
        (fun t => carry2 (c * t 0) (c * t 1) (c * t 2)) R)
        (barCons p (2 * j + 1) 0 (barAction p (2 * j + 1) a (barCons p (2 * j) 0 x))) =
      barEval (fun t => carry2 (0 : ZMod p) (c * a) (c * (a + t 0)) * R (barTupleShift a t)) x := by
    intro a x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x1 x2 i1 i2 => simp [map_add, i1, i2]
    | single t v =>
      have hsm : Finsupp.single t v = v • Finsupp.single t (1 : ZMod p) := by simp
      rw [hsm]
      simp only [map_smul, barCons_single, barAction, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, barEval_single, barCup]
      congr 1
      have h0 : (barFront 2 (by omega)
          (Fin.cons (α := fun _ => ZMod p) 0 (barTupleShift a (Fin.cons 0 t)))) 0 = 0 := rfl
      have h1 : (barFront 2 (by omega)
          (Fin.cons (α := fun _ => ZMod p) 0 (barTupleShift a (Fin.cons 0 t)))) 1 = a := by
        simp [barFront, barTupleShift]
      have h2 : (barFront 2 (by omega)
          (Fin.cons (α := fun _ => ZMod p) 0 (barTupleShift a (Fin.cons 0 t)))) 2 = a + t 0 := by
        change (Fin.cons (α := fun _ => ZMod p) 0 (barTupleShift a (Fin.cons 0 t)))
          (Fin.succ (Fin.succ 0)) = a + t 0
        rfl
      have hbk : barBack 2 (2 * j) (by omega)
          (Fin.cons (α := fun _ => ZMod p) 0 (barTupleShift a (Fin.cons 0 t))) =
          barTupleShift a t := by
        funext i
        have hi : (⟨2 + i.val, by omega⟩ : Fin (2 * (j + 1) + 1)) = i.succ.succ :=
          Fin.ext (by simp; omega)
        simp only [barBack, hi, Fin.cons_succ, barTupleShift]
      rw [h0, h1, h2, hbk, mul_zero]
  have hunf : cycChainOdd p (j + 1) =
      barCons p (2 * j + 1) 0 (∑ a : ZMod p, barAction p (2 * j + 1) a
        (barCons p (2 * j) 0 (barAction p (2 * j) 1 (cycChainOdd p j) - cycChainOdd p j))) := by
    change barCons p (2 * j + 1) 0 (∑ a : ZMod p, barAction p (2 * j + 1) a (cycChainOddHalf p j)) = _
    have hhalf : cycChainOddHalf p j =
        barCons p (2 * j) 0 (barAction p (2 * j) 1 (cycChainOdd p j) - cycChainOdd p j) := by
      cases j <;> rfl
    rw [hhalf]
  rw [hunf, map_sum, map_sum]
  simp_rw [hterm, map_sub]
  have heval1 : ∀ a : ZMod p,
      barEval (fun t => carry2 (0 : ZMod p) (c * a) (c * (a + t 0)) * R (barTupleShift a t))
        (barAction p (2 * j) 1 (cycChainOdd p j)) =
      carry2 (0 : ZMod p) (c * a) (c * (a + 1)) * barEval R (cycChainOdd p j) := by
    intro a
    rw [← Finsupp.sum_single (cycChainOdd p j), Finsupp.sum, map_sum, map_sum, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hz : t 0 = 0 := cycChainOdd_head p j ht
    have hsm : Finsupp.single t (cycChainOdd p j t) =
        (cycChainOdd p j t) • Finsupp.single t (1 : ZMod p) := by simp
    rw [hsm]
    simp only [map_smul, barAction, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      barEval_single, barTupleShift, hz, add_zero, hR a, hR 1, smul_eq_mul]
    ring
  have heval2 : ∀ a : ZMod p,
      barEval (fun t => carry2 (0 : ZMod p) (c * a) (c * (a + t 0)) * R (barTupleShift a t))
        (cycChainOdd p j) = 0 := by
    intro a
    rw [← Finsupp.sum_single (cycChainOdd p j), Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun t ht => ?_
    have hz : t 0 = 0 := cycChainOdd_head p j ht
    have hsm : Finsupp.single t (cycChainOdd p j t) =
        (cycChainOdd p j t) • Finsupp.single t (1 : ZMod p) := by simp
    rw [hsm]
    simp only [map_smul, barEval_single, hz, add_zero, carry2_degen_right, zero_mul, smul_zero]
  simp_rw [heval1, heval2, sub_zero]
  rw [← Finset.sum_mul, sum_carry2_mul_step]

/-- 1D `p = 2` peeling identity: `⟨(c·) ⌣ R, cycChainTwo (k+1)⟩ = c * ⟨R, cycChainTwo k⟩`. -/
lemma barEval_cup_cycChainTwo (c : ZMod 2) (k : ℕ)
    (R : BarTuple (ZMod 2) k → ZMod 2)
    (hR : ∀ g t, R (barTupleShift g t) = R t) :
    barEval (barCup (by omega : 1 + k = k + 1)
      (fun t => c * (t 1 - t 0)) R) (cycChainTwo (k + 1)) =
      c * barEval R (cycChainTwo k) := by
  simp only [cycChainTwo]
  have hcons_eval : ∀ x : BarChain 2 (ZMod 2) k,
      barEval (barCup (by omega : 1 + k = k + 1) (fun t => c * (t 1 - t 0)) R)
        (barCons 2 k 0 x) = barEval (fun t => c * t 0 * R t) x := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x1 x2 i1 i2 => simp [map_add, i1, i2]
    | single t v =>
      rw [← mul_one v, ← smul_eq_mul, ← Finsupp.smul_single]
      simp only [map_smul, barCons_single, barEval_single, barCup]
      congr 1
      have h0 : (barFront 1 (by omega) (Fin.cons (α := fun _ => ZMod 2) 0 t)) 0 = 0 := rfl
      have h1 : (barFront 1 (by omega) (Fin.cons (α := fun _ => ZMod 2) 0 t)) 1 = t 0 := rfl
      have hbk : barBack 1 k (by omega) (Fin.cons (α := fun _ => ZMod 2) 0 t) = t := by
        funext i
        have hi : (⟨1 + i.val, by omega⟩ : Fin (k + 1 + 1)) = i.succ := Fin.ext (by simp; omega)
        simp only [barBack, hi, Fin.cons_succ]
      rw [h0, h1, hbk, sub_zero]
  rw [hcons_eval, map_sub]
  have h1 : barEval (fun t => c * t 0 * R t) (barAction 2 k 1 (cycChainTwo k)) =
      c * barEval R (cycChainTwo k) := by
    rw [← Finsupp.sum_single (cycChainTwo k), Finsupp.sum, map_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hz : t 0 = 0 := cycChainTwo_head k ht
    rw [← mul_one (cycChainTwo k t), ← smul_eq_mul, ← Finsupp.smul_single]
    simp only [map_smul, barAction, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      barEval_single, barTupleShift, hz, add_zero, mul_one, hR 1, smul_eq_mul]
    ring
  have h2 : barEval (fun t => c * t 0 * R t) (cycChainTwo k) = 0 := by
    rw [← Finsupp.sum_single (cycChainTwo k), Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun t ht => ?_
    have hz : t 0 = 0 := cycChainTwo_head k ht
    rw [← mul_one (cycChainTwo k t), ← smul_eq_mul, ← Finsupp.smul_single]
    simp only [map_smul, barEval_single, hz, mul_zero, zero_mul, smul_zero]
  rw [h1, h2, sub_zero]

private lemma barEval_barCup_barCons1 {p : ℕ} {G : Type*} {r k : ℕ}
    (hk : 1 + r = k + 1) (u : BarTuple G 1 → ZMod p) (R : BarTuple G r → ZMod p)
    (v0 w0 : G) (c : BarChain p G k)
    (hc : ∀ t ∈ c.support, t 0 = w0) :
    barEval (barCup hk u R) (barCons p k v0 c) =
      u (Fin.cons v0 (fun _ => w0)) * barEval R (barCast (by omega : k = r) c) := by
  have hkr : k = r := by omega
  subst hkr
  rw [barCast_rfl, ← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht0 : t 0 = w0 := hc t ht
  rw [← mul_one (c t), ← smul_eq_mul, ← Finsupp.smul_single]
  simp only [map_smul, barCons_single, barEval_single, barCup, smul_eq_mul]
  have hf : barFront 1 (by omega : 1 ≤ k + 1) (Fin.cons (α := fun _ => G) v0 t) =
      Fin.cons v0 (fun _ => w0) := by
    funext i; fin_cases i
    · rfl
    · simpa [barFront] using ht0
  have hb : barBack 1 k hk (Fin.cons (α := fun _ => G) v0 t) = t := by
    funext i
    have hi : (⟨1 + i.val, by omega⟩ : Fin (k + 1 + 1)) = i.succ := Fin.ext (by simp; omega)
    simp only [barBack, hi, Fin.cons_succ]
  rw [hf, hb]; ring

private lemma barEval_barCup_barCons2 {p : ℕ} {G : Type*} {r k : ℕ}
    (hk : 2 + r = k + 2) (u : BarTuple G 2 → ZMod p) (R : BarTuple G r → ZMod p)
    (v0 v1 w0 : G) (c : BarChain p G k)
    (hc : ∀ t ∈ c.support, t 0 = w0) :
    barEval (barCup hk u R) (barCons p (k + 1) v0 (barCons p k v1 c)) =
      u (Fin.cons v0 (Fin.cons v1 (fun _ => w0))) * barEval R (barCast (by omega : k = r) c) := by
  have hkr : k = r := by omega
  subst hkr
  rw [barCast_rfl, ← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, map_sum, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht0 : t 0 = w0 := hc t ht
  have hsm : Finsupp.single t (c t) = (c t) • Finsupp.single t (1 : ZMod p) := by simp
  rw [hsm]
  simp only [map_smul, barCons_single, barEval_single, barCup, smul_eq_mul]
  have hf : barFront 2 (by omega : 2 ≤ k + 2)
      (Fin.cons (α := fun _ => G) v0 (Fin.cons (α := fun _ => G) v1 t)) =
      Fin.cons v0 (Fin.cons v1 (fun _ => w0)) := by
    funext i; fin_cases i
    · rfl
    · rfl
    · change t 0 = w0; exact ht0
  have hb : barBack 2 k hk
      (Fin.cons (α := fun _ => G) v0 (Fin.cons (α := fun _ => G) v1 t)) = t := by
    funext i
    have hi : (⟨2 + i.val, by omega⟩ : Fin (k + 2 + 1)) = i.succ.succ := Fin.ext (by simp; omega)
    simp only [barBack, hi, Fin.cons_succ]
  rw [hf, hb]; ring

private lemma barEval_barCup_barCons1_cast {p : ℕ} {G : Type*} {r k1 k2 : ℕ}
    (hk : 2 + r = k2 + 1) (heq : k1 + 1 = k2) (u : BarTuple G 2 → ZMod p)
    (R : BarTuple G r → ZMod p) (v0 v1 w0 : G) (c : BarChain p G k1)
    (hc : ∀ t ∈ c.support, t 0 = w0) :
    barEval (barCup hk u R) (barCons p k2 v0 (barCast heq (barCons p k1 v1 c))) =
      u (Fin.cons v0 (Fin.cons v1 (fun _ => w0))) * barEval R (barCast (by omega : k1 = r) c) := by
  subst heq
  exact barEval_barCup_barCons2 hk u R v0 v1 w0 c hc

/-- Degree-1 (`p = 2`) shuffle-peeling lemma over `ZMod 2 × G2`. -/
private lemma barEval_cup_barShuffle_two {G2 : Type*} [AddCommGroup G2]
    (c1 : ZMod 2) (f2 : G2 →+ ZMod 2)
    {m n r : ℕ} (hr : 1 + r = m + n)
    (R : BarTuple (ZMod 2 × G2) r → ZMod 2)
    (t1 : BarTuple (ZMod 2) m) (t2 : BarTuple G2 n) :
    barEval (barCup hr
      (fun t => c1 * ((t 1).1 - (t 0).1) + f2 ((t 1).2 - (t 0).2)) R)
      (barShuffleTuple 2 m n t1 t2) =
    (match m, hr, t1 with
     | 0, _, _ => 0
     | m' + 1, _, t1' =>
         c1 * (t1' 1 - t1' 0) *
           barEval R (barCast (by omega : m' + n = r) (barShuffleTuple 2 m' n (barFace 0 t1') t2))) +
    (match n, hr, t2 with
     | 0, _, _ => 0
     | n' + 1, _, t2' =>
         f2 (t2' 1 - t2' 0) *
           barEval R (barCast (by omega : m + n' = r) (barShuffleTuple 2 m n' t1 (barFace 0 t2')))) := by
  cases m with
  | zero =>
    cases n with
    | zero => omega
    | succ n' =>
      have hnr : n' = r := by omega
      subst hnr
      simp only [zero_add, barShuffleTuple, barEval_single, barCup, barCast_rfl]
      have hf : c1 * ((barFront 1 (by omega : 1 ≤ 0 + (n' + 1))
          (fun i : Fin (0 + (n' + 1) + 1) => (t1 0, t2 ⟨i.val, by omega⟩)) 1).1 -
          (barFront 1 (by omega : 1 ≤ 0 + (n' + 1))
          (fun i : Fin (0 + (n' + 1) + 1) => (t1 0, t2 ⟨i.val, by omega⟩)) 0).1) +
          f2 ((barFront 1 (by omega : 1 ≤ 0 + (n' + 1))
          (fun i : Fin (0 + (n' + 1) + 1) => (t1 0, t2 ⟨i.val, by omega⟩)) 1).2 -
          (barFront 1 (by omega : 1 ≤ 0 + (n' + 1))
          (fun i : Fin (0 + (n' + 1) + 1) => (t1 0, t2 ⟨i.val, by omega⟩)) 0).2) =
          f2 (t2 1 - t2 0) := by
        simp [barFront]
      have hb : barBack 1 n' hr (fun i : Fin (0 + (n' + 1) + 1) => (t1 0, t2 ⟨i.val, by omega⟩)) =
          ((zero_add n').symm ▸ (fun i : Fin (0 + n' + 1) => (t1 0, barFace 0 t2 ⟨i.val, by omega⟩))) := by
        have h0 : 0 + n' = n' := zero_add n'
        have hst : ∀ {k : ℕ} (hk : k = n') (hr' : 1 + n' = k + 1)
            (s : BarTuple (ZMod 2 × G2) (k + 1)) (w : BarTuple (ZMod 2 × G2) k),
            (∀ i : Fin (k + 1), s ⟨1 + i.val, by omega⟩ = w i) →
            barBack 1 n' hr' s = hk ▸ w := by
          intro k hk hr' s w hsw; subst hk; funext i; exact hsw i
        exact hst h0 hr _ _ (fun i => Prod.ext rfl
          (congrArg t2 (Fin.ext (by simp [barFace, faceTuple]; omega))))
      rw [hf, hb]
      have hcast_ev : ∀ {a b} (h : a = b) (φ : BarTuple (ZMod 2 × G2) b → ZMod 2)
          (s : BarTuple (ZMod 2 × G2) a),
          barEval φ (barCast h (Finsupp.single s 1)) = φ (h ▸ s) := by
        intro a b h φ s; subst h; exact barEval_single _ _
      rw [hcast_ev]
  | succ m' =>
    cases n with
    | zero =>
      have hmr : m' = r := by omega
      subst hmr
      simp only [add_zero, barShuffleTuple, barEval_single, barCup, barCast_rfl]
      have hf : c1 * ((barFront 1 (by omega : 1 ≤ (m' + 1) + 0)
          (fun i : Fin ((m' + 1) + 0 + 1) => (t1 i, t2 0)) 1).1 -
          (barFront 1 (by omega : 1 ≤ (m' + 1) + 0)
          (fun i : Fin ((m' + 1) + 0 + 1) => (t1 i, t2 0)) 0).1) +
          f2 ((barFront 1 (by omega : 1 ≤ (m' + 1) + 0)
          (fun i : Fin ((m' + 1) + 0 + 1) => (t1 i, t2 0)) 1).2 -
          (barFront 1 (by omega : 1 ≤ (m' + 1) + 0)
          (fun i : Fin ((m' + 1) + 0 + 1) => (t1 i, t2 0)) 0).2) =
          c1 * (t1 1 - t1 0) := by
        simp [barFront]
      have hb : barBack 1 m' hr (fun i : Fin ((m' + 1) + 0 + 1) => (t1 i, t2 0)) =
          fun i : Fin (m' + 0 + 1) => (barFace 0 t1 i, t2 0) := by
        funext i; exact Prod.ext (congrArg t1 (Fin.ext (by simp [barBack, barFace, faceTuple]; omega))) rfl
      rw [hf, hb]
      cases m' with
      | zero =>
        simp only [barShuffleTuple, barEval_single]
        congr 2; funext i; fin_cases i; rfl
      | succ m'' =>
        simp only [barShuffleTuple, barEval_single]
    | succ n' =>
      simp only [barShuffleTuple, map_add, map_smul]
      rw [barEval_barCup_cast (by omega : 1 + r = m' + (n' + 1) + 1) hr,
        barEval_barCup_cast (by omega : 1 + r = (m' + 1) + n' + 1) hr]
      rw [barEval_barCup_barCons1 _ _ R (t1 0, t2 0) ((barFace 0 t1) 0, t2 0) _
          (fun _ ht => barShuffleTuple_head 2 m' (n' + 1) (barFace 0 t1) t2 ht),
        barEval_barCup_barCons1 _ _ R (t1 0, t2 0) (t1 0, (barFace 0 t2) 0) _
          (fun _ ht => barShuffleTuple_head 2 (m' + 1) n' t1 (barFace 0 t2) ht)]
      have hneg1 : (-1 : ZMod 2) = 1 := by decide
      simp only [hneg1, one_pow, one_smul, Fin.cons_zero, Fin.cons_one, sub_self, map_zero, add_zero,
        mul_zero, zero_add]
      rfl

private lemma barShuffleTuple_succ_succ (p : ℕ) {G1 G2 : Type*} (m n : ℕ)
    (t1 : BarTuple G1 (m + 1)) (t2 : BarTuple G2 (n + 1)) :
    barShuffleTuple p (m + 1) (n + 1) t1 t2 =
      barCast (by omega : m + (n + 1) + 1 = (m + 1) + (n + 1))
        (barCons p (m + (n + 1)) (t1 0, t2 0) (barShuffleTuple p m (n + 1) (barFace 0 t1) t2)) +
      ((-1 : ZMod p) ^ (m + 1)) •
        barCast (by omega : (m + 1) + n + 1 = (m + 1) + (n + 1))
          (barCons p ((m + 1) + n) (t1 0, t2 0) (barShuffleTuple p (m + 1) n t1 (barFace 0 t2))) := by
  rw [barShuffleTuple]

private lemma fin_cons2 {α : Type*} (a b c : α) :
    Fin.cons (α := fun _ => α) a (Fin.cons (α := fun _ => α) b (fun _ : Fin 1 => c)) (2 : Fin 3) = c := rfl

private lemma barFace_zero_zero {k : ℕ} {G : Type*} (t : BarTuple G (k + 1)) :
    barFace 0 t 0 = t 1 := by
  simp only [barFace, faceTuple, Function.comp_apply]
  rfl

private lemma barFace_zero_barFace_zero_zero {k : ℕ} {G : Type*} (t : BarTuple G (k + 2)) :
    barFace 0 (barFace 0 t) 0 = t 2 := by
  simp only [barFace, faceTuple, Function.comp_apply]
  rfl

/-- Degree-2 (`carry2`) 2-step shuffle-peeling lemma: mixed `(1, 1)` shuffles cancel identically! -/
private lemma barEval_carry2_cup_barShuffle {p : ℕ} [Fact p.Prime] {G2 : Type*} [AddCommGroup G2]
    (c1 : ZMod p) (f2 : G2 →+ ZMod p)
    {m n r : ℕ} (hr : 2 + r = m + n)
    (R : BarTuple (ZMod p × G2) r → ZMod p)
    (t1 : BarTuple (ZMod p) m) (t2 : BarTuple G2 n) :
    barEval (barCup hr
      (fun t => carry2 (c1 * (t 0).1 + f2 (t 0).2) (c1 * (t 1).1 + f2 (t 1).2) (c1 * (t 2).1 + f2 (t 2).2)) R)
      (barShuffleTuple p m n t1 t2) =
    (match m, hr, t1 with
     | 0, _, _ => 0
     | 1, _, _ => 0
     | m' + 2, _, t1' =>
         carry2 (c1 * t1' 0) (c1 * t1' 1) (c1 * t1' 2) *
           barEval R (barCast (by omega : m' + n = r) (barShuffleTuple p m' n (barFace 0 (barFace 0 t1')) t2))) +
    (match n, hr, t2 with
     | 0, _, _ => 0
     | 1, _, _ => 0
     | n' + 2, _, t2' =>
         carry2 (f2 (t2' 0)) (f2 (t2' 1)) (f2 (t2' 2)) *
           barEval R (barCast (by omega : m + n' = r) (barShuffleTuple p m n' t1 (barFace 0 (barFace 0 t2'))))) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let u : BarTuple (ZMod p × G2) 2 → ZMod p :=
    fun t => carry2 (c1 * (t 0).1 + f2 (t 0).2) (c1 * (t 1).1 + f2 (t 1).2) (c1 * (t 2).1 + f2 (t 2).2)
  have hu_hor : ∀ (a b c : ZMod p) (y : G2),
      u (Fin.cons (a, y) (Fin.cons (b, y) (fun _ => (c, y)))) =
        carry2 (c1 * a) (c1 * b) (c1 * c) := by
    intro a b c y
    simp only [u, Fin.cons_zero, Fin.cons_one, fin_cons2]
    simpa [add_comm] using carry2_translate (c1 * a) (c1 * b) (c1 * c) (f2 y)
  have hu_ver : ∀ (x : ZMod p) (a b c : G2),
      u (Fin.cons (x, a) (Fin.cons (x, b) (fun _ => (x, c)))) =
        carry2 (f2 a) (f2 b) (f2 c) := by
    intro x a b c
    simp only [u, Fin.cons_zero, Fin.cons_one, fin_cons2]
    exact carry2_translate (f2 a) (f2 b) (f2 c) (c1 * x)
  have hu_hv : ∀ (x0 x1 : ZMod p) (y0 y1 : G2),
      u (Fin.cons (x0, y0) (Fin.cons (x1, y0) (fun _ => (x1, y1)))) =
        u (Fin.cons (x0, y0) (Fin.cons (x0, y1) (fun _ => (x1, y1)))) := by
    intro x0 x1 y0 y1
    let a := c1 * x0 + f2 y0
    let du := c1 * (x1 - x0)
    let dv := f2 y1 - f2 y0
    have hL : u (Fin.cons (x0, y0) (Fin.cons (x1, y0) (fun _ => (x1, y1)))) =
        carry2 a (a + du) (a + du + dv) := by
      simp only [u, Fin.cons_zero, Fin.cons_one, fin_cons2, a, du, dv]
      congr 1 <;> ring
    have hR : u (Fin.cons (x0, y0) (Fin.cons (x0, y1) (fun _ => (x1, y1)))) =
        carry2 a (a + dv) (a + dv + du) := by
      simp only [u, Fin.cons_zero, Fin.cons_one, fin_cons2, a, du, dv]
      congr 1 <;> ring
    rw [hL, hR]
    exact carry2_comm_step a du dv
  have h0_cons : ∀ {k} (x : BarTuple (ZMod p) 0) (s : BarTuple G2 (k + 1)),
      barShuffleTuple p 0 (k + 1) x s =
        barCons p (0 + k) (x 0, s 0) (barShuffleTuple p 0 k x (barFace 0 s)) := by
    intro k x s
    simp only [barShuffleTuple, barCons_single]
    congr 1; funext i; cases i using Fin.cases <;> rfl
  have hm_cons : ∀ {k} (s : BarTuple (ZMod p) (k + 1)) (y : BarTuple G2 0),
      barShuffleTuple p (k + 1) 0 s y =
        barCons p (k + 0) (s 0, y 0) (barShuffleTuple p k 0 (barFace 0 s) y) := by
    intro k s y
    cases k with
    | zero =>
      simp only [barShuffleTuple, barCons_single]
      congr 1; funext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => fin_cases j; rfl
    | succ k' =>
      simp only [barShuffleTuple, barCons_single]
      congr 1; funext i; cases i using Fin.cases <;> rfl
  change barEval (barCup hr u R) (barShuffleTuple p m n t1 t2) = _
  match m, n with
  | 0, 0 => omega
  | 0, 1 => omega
  | 1, 0 => omega
  | 0, n' + 2 =>
    have hnr : n' = r := by omega
    subst hnr
    simp only [zero_add, barShuffleTuple, barEval_single, barCup]
    have hf : barFront 2 (by omega : 2 ≤ 0 + (n' + 2))
        (fun i : Fin (0 + (n' + 2) + 1) => (t1 0, t2 ⟨i.val, by omega⟩)) =
        Fin.cons (t1 0, t2 0) (Fin.cons (t1 0, t2 1) (fun _ => (t1 0, t2 2))) := by
      funext i; fin_cases i <;> rfl
    have hb : barBack 2 n' hr (fun i : Fin (0 + (n' + 2) + 1) => (t1 0, t2 ⟨i.val, by omega⟩)) =
        ((zero_add n') ▸ (fun i : Fin (0 + n' + 1) =>
          (t1 0, (barFace 0 (barFace 0 t2)) ⟨i.val, by omega⟩))) := by
      have h0 : 0 + n' = n' := zero_add n'
      have hst : ∀ {k : ℕ} (hk : k = n') (hr' : 2 + n' = k + 2)
          (s : BarTuple (ZMod p × G2) (k + 2)) (w : BarTuple (ZMod p × G2) k),
          (∀ i : Fin (k + 1), s ⟨2 + i.val, by omega⟩ = w i) →
          barBack 2 n' hr' s = hk ▸ w := by
        intro k hk hr' s w hsw; subst hk; funext i; exact hsw i
      exact hst h0 hr _ _ (fun i => Prod.ext rfl
        (congrArg t2 (Fin.ext (by simp [barFace, faceTuple]; omega))))
    have hcast_ev : ∀ {a b} (h : a = b) (φ : BarTuple (ZMod p × G2) b → ZMod p)
        (s : BarTuple (ZMod p × G2) a),
        barEval φ (barCast h (Finsupp.single s 1)) = φ (h ▸ s) := by
      intro a b h φ s; subst h; exact barEval_single _ _
    rw [hf, hb, hu_ver, hcast_ev]
  | m' + 2, 0 =>
    have hmr : m' = r := by omega
    subst hmr
    simp only [add_zero, barShuffleTuple, barEval_single, barCup, barCast_rfl]
    have hf : barFront 2 (by omega : 2 ≤ (m' + 2) + 0)
        (fun i : Fin ((m' + 2) + 0 + 1) => (t1 i, t2 0)) =
        Fin.cons (t1 0, t2 0) (Fin.cons (t1 1, t2 0) (fun _ => (t1 2, t2 0))) := by
      funext i; fin_cases i <;> rfl
    have hb : barBack 2 m' hr (fun i : Fin ((m' + 2) + 0 + 1) => (t1 i, t2 0)) =
        fun i : Fin (m' + 0 + 1) => ((barFace 0 (barFace 0 t1)) i, t2 0) := by
      funext i; exact Prod.ext (congrArg t1 (Fin.ext (by simp [barBack, barFace, faceTuple]; omega))) rfl
    rw [hf, hb, hu_hor]
    cases m' with
    | zero =>
      simp only [barShuffleTuple, barEval_single]
      congr 2; funext i; fin_cases i; rfl
    | succ m'' =>
      simp only [barShuffleTuple, barEval_single]
  | 1, 1 =>
    have hr0 : r = 0 := by omega
    subst hr0
    rw [barShuffleTuple_succ_succ p 0 0 t1 t2]
    simp only [map_add, map_smul, pow_one, neg_smul, one_smul]
    rw [barEval_barCup_cast (by omega : 2 + 0 = 0 + 1 + 1) hr,
      barEval_barCup_cast (by omega : 2 + 0 = 1 + 0 + 1) hr]
    rw [h0_cons, hm_cons, barFace_zero_zero t1, barFace_zero_zero t2]
    rw [barEval_barCup_barCons2 _ u R (t1 0, t2 0) (t1 1, t2 0) (t1 1, t2 1) _
        (fun _ ht => by simpa [barFace_zero_zero] using barShuffleTuple_head p 0 0 (barFace 0 t1) (barFace 0 t2) ht),
      barEval_barCup_barCons2 _ u R (t1 0, t2 0) (t1 0, t2 1) (t1 1, t2 1) _
        (fun _ ht => by simpa [barFace_zero_zero] using barShuffleTuple_head p 0 0 (barFace 0 t1) (barFace 0 t2) ht)]
    rw [hu_hv]
    simp only [zero_add, pow_one, neg_smul, one_smul, add_neg_cancel, add_zero]
  | 1, n' + 2 =>
    rw [barShuffleTuple_succ_succ p 0 (n' + 1) t1 t2]
    simp only [map_add, map_smul, pow_one, neg_smul, one_smul]
    rw [barEval_barCup_cast (by omega : 2 + r = 0 + (n' + 2) + 1) hr,
      barEval_barCup_cast (by omega : 2 + r = 1 + (n' + 1) + 1) hr]
    rw [h0_cons (barFace 0 t1) t2, barShuffleTuple_succ_succ p 0 n' t1 (barFace 0 t2)]
    simp only [map_add, map_smul, pow_one, neg_smul, one_smul, barFace_zero_zero]
    have hcons2 :
        barEval (barCup (by omega : 2 + r = 0 + (n' + 1 + 1) + 1) u R)
          (barCons p (0 + (n' + 1 + 1)) (t1 0, t2 0)
            (barCons p (0 + (n' + 1)) (t1 1, t2 0) (barShuffleTuple p 0 (n' + 1) (barFace 0 t1) (barFace 0 t2)))) =
        u (Fin.cons (t1 0, t2 0) (Fin.cons (t1 1, t2 0) (fun _ => (t1 1, t2 1)))) *
          barEval R (barCast (by omega : 0 + (n' + 1) = r) (barShuffleTuple p 0 (n' + 1) (barFace 0 t1) (barFace 0 t2))) :=
      barEval_barCup_barCons2 _ u R (t1 0, t2 0) (t1 1, t2 0) (t1 1, t2 1) _
        (fun _ ht => by simpa [barFace_zero_zero] using barShuffleTuple_head p 0 (n' + 1) (barFace 0 t1) (barFace 0 t2) ht)
    have hcons_vh :
        barEval (barCup hr u R)
          (barCons p (0 + 1 + (n' + 1)) (t1 0, t2 0)
            (barCast (by omega : 0 + (n' + 1) + 1 = 0 + 1 + (n' + 1))
              (barCons p (0 + (n' + 1)) (t1 0, t2 1)
                (barShuffleTuple p 0 (n' + 1) (barFace 0 t1) (barFace 0 t2))))) =
        u (Fin.cons (t1 0, t2 0) (Fin.cons (t1 0, t2 1) (fun _ => (t1 1, t2 1)))) *
          barEval R (barCast (by omega : 0 + (n' + 1) = r)
            (barShuffleTuple p 0 (n' + 1) (barFace 0 t1) (barFace 0 t2))) :=
      barEval_barCup_barCons1_cast hr _ u R (t1 0, t2 0) (t1 0, t2 1) (t1 1, t2 1) _
        (fun _ ht => by simpa [barFace_zero_zero] using barShuffleTuple_head p 0 (n' + 1) (barFace 0 t1) (barFace 0 t2) ht)
    have hcons_vv :
        barEval (barCup hr u R)
          (barCons p (0 + 1 + (n' + 1)) (t1 0, t2 0)
            (barCast (by omega : 0 + 1 + n' + 1 = 0 + 1 + (n' + 1))
              (barCons p (0 + 1 + n') (t1 0, t2 1)
                (barShuffleTuple p (0 + 1) n' t1 (barFace 0 (barFace 0 t2)))))) =
        u (Fin.cons (t1 0, t2 0) (Fin.cons (t1 0, t2 1) (fun _ => (t1 0, t2 2)))) *
          barEval R (barCast (by omega : 1 + n' = r)
            (barShuffleTuple p 1 n' t1 (barFace 0 (barFace 0 t2)))) :=
      barEval_barCup_barCons1_cast hr _ u R (t1 0, t2 0) (t1 0, t2 1) (t1 0, t2 2) _
        (fun _ ht => by simpa [barFace_zero_barFace_zero_zero] using barShuffleTuple_head p 1 n' t1 (barFace 0 (barFace 0 t2)) ht)
    rw [hcons2, hcons_vh, hcons_vv]
    rw [hu_hv, hu_ver]
    simp only [zero_add]
    ring
  | m' + 2, 1 =>
    rw [barShuffleTuple_succ_succ p (m' + 1) 0 t1 t2]
    simp only [map_add, map_smul]
    rw [barEval_barCup_cast (by omega : 2 + r = (m' + 1) + 1 + 1) hr,
      barEval_barCup_cast (by omega : 2 + r = (m' + 2) + 0 + 1) hr]
    rw [hm_cons t1 (barFace 0 t2), barShuffleTuple_succ_succ p m' 0 (barFace 0 t1) t2]
    simp only [map_add, map_smul, barFace_zero_zero]
    rw [barEval_barCup_barCons1_cast _ _ u R (t1 0, t2 0) (t1 1, t2 0) (t1 2, t2 0) _
        (fun _ ht => by simpa [barFace_zero_barFace_zero_zero] using barShuffleTuple_head p m' 1 (barFace 0 (barFace 0 t1)) t2 ht),
      barEval_barCup_barCons1_cast _ _ u R (t1 0, t2 0) (t1 1, t2 0) (t1 1, t2 1) _
        (fun _ ht => by simpa [barFace_zero_zero] using barShuffleTuple_head p (m' + 1) 0 (barFace 0 t1) (barFace 0 t2) ht),
      barEval_barCup_barCons2 _ u R (t1 0, t2 0) (t1 0, t2 1) (t1 1, t2 1) _
        (fun _ ht => by simpa [barFace_zero_zero] using barShuffleTuple_head p (m' + 1) 0 (barFace 0 t1) (barFace 0 t2) ht)]
    rw [hu_hor, hu_hv]
    have hpow : (-1 : ZMod p) ^ (m' + 2) = -((-1 : ZMod p) ^ (m' + 1)) := by rw [pow_succ]; ring
    rw [hpow]; simp only [add_zero, smul_eq_mul]; ring
  | m' + 2, n' + 2 =>
    rw [barShuffleTuple_succ_succ p (m' + 1) (n' + 1) t1 t2]
    simp only [map_add, map_smul]
    rw [barEval_barCup_cast (by omega : 2 + r = (m' + 1) + (n' + 2) + 1) hr,
      barEval_barCup_cast (by omega : 2 + r = (m' + 2) + (n' + 1) + 1) hr]
    rw [barShuffleTuple_succ_succ p m' (n' + 1) (barFace 0 t1) t2,
      barShuffleTuple_succ_succ p (m' + 1) n' t1 (barFace 0 t2)]
    simp only [map_add, map_smul, barFace_zero_zero]
    have hterm3 :
        barEval (barCup hr u R)
          (barCons p (m' + 1 + 1 + (n' + 1)) (t1 0, t2 0)
            (barCast (by omega : (m' + 1) + (n' + 1) + 1 = m' + 1 + 1 + (n' + 1))
              (barCons p ((m' + 1) + (n' + 1)) (t1 0, t2 1)
                (barShuffleTuple p (m' + 1) (n' + 1) (barFace 0 t1) (barFace 0 t2))))) =
        u (Fin.cons (t1 0, t2 0) (Fin.cons (t1 0, t2 1) (fun _ => (t1 1, t2 1)))) *
          barEval R (barCast (by omega : (m' + 1) + (n' + 1) = r)
            (barShuffleTuple p (m' + 1) (n' + 1) (barFace 0 t1) (barFace 0 t2))) :=
      barEval_barCup_barCons1_cast hr _ u R (t1 0, t2 0) (t1 0, t2 1) (t1 1, t2 1) _
        (fun _ ht => by simpa [barFace_zero_zero] using barShuffleTuple_head p (m' + 1) (n' + 1) (barFace 0 t1) (barFace 0 t2) ht)
    have hterm4 :
        barEval (barCup hr u R)
          (barCons p (m' + 1 + 1 + (n' + 1)) (t1 0, t2 0)
            (barCast (by omega : (m' + 1 + 1) + n' + 1 = m' + 1 + 1 + (n' + 1))
              (barCons p ((m' + 1 + 1) + n') (t1 0, t2 1)
                (barShuffleTuple p (m' + 1 + 1) n' t1 (barFace 0 (barFace 0 t2)))))) =
        u (Fin.cons (t1 0, t2 0) (Fin.cons (t1 0, t2 1) (fun _ => (t1 0, t2 2)))) *
          barEval R (barCast (by omega : (m' + 2) + n' = r)
            (barShuffleTuple p (m' + 2) n' t1 (barFace 0 (barFace 0 t2)))) :=
      barEval_barCup_barCons1_cast hr _ u R (t1 0, t2 0) (t1 0, t2 1) (t1 0, t2 2) _
        (fun _ ht => by simpa [barFace_zero_barFace_zero_zero] using barShuffleTuple_head p (m' + 2) n' t1 (barFace 0 (barFace 0 t2)) ht)
    rw [barEval_barCup_barCons1_cast _ _ u R (t1 0, t2 0) (t1 1, t2 0) (t1 2, t2 0) _
        (fun _ ht => by simpa [barFace_zero_barFace_zero_zero] using barShuffleTuple_head p m' (n' + 2) (barFace 0 (barFace 0 t1)) t2 ht),
      barEval_barCup_barCons1_cast _ _ u R (t1 0, t2 0) (t1 1, t2 0) (t1 1, t2 1) _
        (fun _ ht => by simpa [barFace_zero_zero] using barShuffleTuple_head p (m' + 1) (n' + 1) (barFace 0 t1) (barFace 0 t2) ht),
      hterm3, hterm4]
    rw [hu_hor, hu_ver, hu_hv]
    have hpow : (-1 : ZMod p) ^ (m' + 2) = -((-1 : ZMod p) ^ (m' + 1)) := by rw [pow_succ]; ring
    have hpow2 : (-1 : ZMod p) ^ (m' + 2) * (-1 : ZMod p) ^ (m' + 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    simp only [smul_eq_mul]
    set A := carry2 (c1 * t1 0) (c1 * t1 1) (c1 * t1 2) *
      barEval R (barCast (by omega : m' + (n' + 2) = r)
        (barShuffleTuple p m' (n' + 2) (barFace 0 (barFace 0 t1)) t2))
    set B := u (Fin.cons (t1 0, t2 0) (Fin.cons (t1 0, t2 1) (fun _ => (t1 1, t2 1)))) *
      barEval R (barCast (by omega : (m' + 1) + (n' + 1) = r)
        (barShuffleTuple p (m' + 1) (n' + 1) (barFace 0 t1) (barFace 0 t2)))
    set C := carry2 (f2 (t2 0)) (f2 (t2 1)) (f2 (t2 2)) *
      barEval R (barCast (by omega : (m' + 2) + n' = r)
        (barShuffleTuple p (m' + 2) n' t1 (barFace 0 (barFace 0 t2))))
    calc
      A + (-1 : ZMod p) ^ (m' + 1) * B +
          (-1 : ZMod p) ^ (m' + 2) * (B + (-1 : ZMod p) ^ (m' + 2) * C)
        = A + ((-1 : ZMod p) ^ (m' + 1) + (-1 : ZMod p) ^ (m' + 2)) * B +
            ((-1 : ZMod p) ^ (m' + 2) * (-1 : ZMod p) ^ (m' + 2)) * C := by ring
      _ = A + C := by rw [hpow2, one_mul, hpow, add_neg_cancel, zero_mul, add_zero]

/-! ### Multi-dimensional cyclic shuffle `multiCycChain` and polynomial evaluation -/

/-- Splitting equivalence `(ZMod p × ElemAb p α) ≃+ ElemAb p (α + 1)`. -/
def elemAbSplit (p α : ℕ) : (ZMod p × ElemAb p α) ≃+ ElemAb p (α + 1) where
  toFun x := Fin.cons x.1 x.2
  invFun v := (v 0, fun i => v i.succ)
  left_inv x := by ext <;> simp
  right_inv v := by funext i; cases i using Fin.cases <;> simp
  map_add' x y := by funext i; cases i using Fin.cases <;> simp

/-- Multi-dimensional cyclic shuffle cycle `multiCycChain p α d` of degree `(∑ i, d i) * charBarDeg p`. -/
def multiCycChain (p : ℕ) [Fact p.Prime] :
    (α : ℕ) → (d : Fin α → ℕ) → BarChain p (ElemAb p α) ((∑ i, d i) * charBarDeg p)
  | 0, _ => Finsupp.single (fun _ => Fin.elim0) 1
  | α + 1, d =>
      let m1 := d 0 * charBarDeg p
      let m2 := (∑ i : Fin α, d i.succ) * charBarDeg p
      have hdeg : m1 + m2 = (∑ i : Fin (α + 1), d i) * charBarDeg p := by
        simp only [m1, m2, Fin.sum_univ_succ, add_mul]
      barMap p (elemAbSplit p α)
        (barCast hdeg (barShuffle p m1 m2 (cycChain p (d 0)) (multiCycChain p α (fun i => d i.succ))))

lemma multiCycChain_isCoinvCycle (p : ℕ) [Fact p.Prime] :
    ∀ (α : ℕ) (d : Fin α → ℕ), IsBarCoinvCycle (multiCycChain p α d)
  | 0, d => by
    have h0 : (∑ i : Fin 0, d i) * charBarDeg p = 0 := by simp
    have htriv : ∀ k (hk : k = 0) (c : BarChain p (ElemAb p 0) k), IsBarCoinvCycle c := by
      rintro _ rfl _; trivial
    exact htriv _ h0 _
  | α + 1, d => by
    unfold multiCycChain
    exact barMap_isCoinvCycle (elemAbSplit p α).toAddMonoidHom
      (isBarCoinvCycle_barCast _ (barShuffle_isCoinvCycle (cycChain_isCoinvCycle p (d 0))
        (multiCycChain_isCoinvCycle p α (fun i => d i.succ))))

/-- Unified 1D character bar evaluation on `ZMod p`. -/
private def charBarEval1 {p : ℕ} [Fact p.Prime] (c0 : ZMod p) :
    BarTuple (ZMod p) (charBarDeg p) → ZMod p :=
  if h : p = 2 then
    fun t => c0 * (t ⟨1, by simp [charBarDeg, h]⟩ - t ⟨0, by simp [charBarDeg, h]⟩)
  else
    fun t =>
      haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
      carry2 (c0 * t ⟨0, by simp [charBarDeg, h]⟩)
        (c0 * t ⟨1, by simp [charBarDeg, h]⟩)
        (c0 * t ⟨2, by simp [charBarDeg, h]⟩)

private lemma barEval_barCast_eqFn {p : ℕ} {G : Type*} {a b : ℕ} (h : a = b)
    (φ : BarTuple G b → ZMod p) (c : BarChain p G a) :
    barEval φ (barCast h c) = barEval (fun t => φ (h ▸ t)) c := by
  subst h; rfl

private lemma barTupleShift_eqCast {G : Type*} [Add G] {a b : ℕ} (h : a = b) (g : G)
    (t : BarTuple G a) :
    h ▸ barTupleShift g t = barTupleShift g (h ▸ t) := by
  subst h; rfl

/-- Unified 1D peeling lemma for `cycChain p (m + 1)`. -/
private lemma barEval_cup_cycChain {p : ℕ} [Fact p.Prime] (c0 : ZMod p) (m : ℕ)
    (R : BarTuple (ZMod p) (m * charBarDeg p) → ZMod p)
    (hR : ∀ g t, R (barTupleShift g t) = R t) :
    barEval (barCup (by ring : charBarDeg p + m * charBarDeg p = (m + 1) * charBarDeg p)
      (charBarEval1 c0) R) (cycChain p (m + 1)) = c0 * barEval R (cycChain p m) := by
  unfold cycChain
  by_cases hp : p = 2
  · rw [dif_pos hp, dif_pos hp]
    subst hp
    have hdeg2 : charBarDeg 2 = 1 := by simp [charBarDeg]
    have hstep : ∀ (d : ℕ) (hd : d = 1) (R' : BarTuple (ZMod 2) (m * d) → ZMod 2)
        (hR' : ∀ g t, R' (barTupleShift g t) = R' t),
        barEval (barCup (by ring : d + m * d = (m + 1) * d)
          (fun t => c0 * (t ⟨1, by omega⟩ - t ⟨0, by omega⟩)) R')
          (barCast (by simp [hd] : m + 1 = (m + 1) * d) (cycChainTwo (m + 1))) =
        c0 * barEval R' (barCast (by simp [hd] : m = m * d) (cycChainTwo m)) := by
      intro d hd R' hR'
      subst hd
      have hm0 : m = m * 1 := (Nat.mul_one m).symm
      let R0 : BarTuple (ZMod 2) m → ZMod 2 := fun t => R' (hm0 ▸ t)
      have hR0 : ∀ g t, R0 (barTupleShift g t) = R0 t := by
        intro g t; simp only [R0, barTupleShift_eqCast, hR']
      rw [barEval_barCast_eqFn, barEval_barCast_eqFn]
      have heq : (fun t : BarTuple (ZMod 2) (m + 1) =>
          barCup (by ring : 1 + m * 1 = (m + 1) * 1)
            (fun t => c0 * (t ⟨1, by omega⟩ - t ⟨0, by omega⟩)) R'
            ((by simp : m + 1 = (m + 1) * 1) ▸ t)) =
          barCup (by omega : 1 + m = m + 1) (fun t => c0 * (t 1 - t 0)) R0 := by
        funext t
        have hcup_cast : ∀ {s1 s2 n1 n2 : ℕ} (hs : s1 = s2) (hn : n1 = n2) (h1 : 1 + s1 = n1)
            (h2 : 1 + s2 = n2) (u : BarTuple (ZMod 2) 1 → ZMod 2) (φ : BarTuple (ZMod 2) s2 → ZMod 2)
            (s : BarTuple (ZMod 2) n1),
            barCup h2 u φ (hn ▸ s) = barCup h1 u (fun w => φ (hs ▸ w)) s := by
          intro _ _ _ _ hs hn _ _ _ _ _; subst hs hn; rfl
        exact hcup_cast hm0 (by simp) (by omega) (by ring) _ R' t
      rw [heq]
      exact barEval_cup_cycChainTwo c0 m R0 hR0
    have hch : charBarEval1 c0 = fun t => c0 * (t ⟨1, by simp [hdeg2]⟩ - t ⟨0, by simp [hdeg2]⟩) := by
      funext t; simp [charBarEval1]
    rw [hch]
    exact hstep (charBarDeg 2) hdeg2 R hR
  · rw [dif_neg hp, dif_neg hp]
    haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    have hdegp : charBarDeg p = 2 := by simp [charBarDeg, hp]
    have hstep : ∀ (d : ℕ) (hd : d = 2) (R' : BarTuple (ZMod p) (m * d) → ZMod p)
        (hR' : ∀ g t, R' (barTupleShift g t) = R' t),
        barEval (barCup (by ring : d + m * d = (m + 1) * d)
          (fun t => carry2 (c0 * t ⟨0, by omega⟩) (c0 * t ⟨1, by omega⟩) (c0 * t ⟨2, by omega⟩)) R')
          (barCast (by simp [hd]; ring : 2 * (m + 1) = (m + 1) * d) (cycChainOdd p (m + 1))) =
        c0 * barEval R' (barCast (by simp [hd]; ring : 2 * m = m * d) (cycChainOdd p m)) := by
      intro d hd R' hR'
      subst hd
      have hm0 : 2 * m = m * 2 := Nat.mul_comm 2 m
      let R0 : BarTuple (ZMod p) (2 * m) → ZMod p := fun t => R' (hm0 ▸ t)
      have hR0 : ∀ g t, R0 (barTupleShift g t) = R0 t := by
        intro g t; simp only [R0, barTupleShift_eqCast, hR']
      rw [barEval_barCast_eqFn, barEval_barCast_eqFn]
      have heq : (fun t : BarTuple (ZMod p) (2 * (m + 1)) =>
          barCup (by ring : 2 + m * 2 = (m + 1) * 2)
            (fun t => carry2 (c0 * t ⟨0, by omega⟩) (c0 * t ⟨1, by omega⟩) (c0 * t ⟨2, by omega⟩)) R'
            ((by ring : 2 * (m + 1) = (m + 1) * 2) ▸ t)) =
          barCup (by omega : 2 + 2 * m = 2 * (m + 1))
            (fun t => carry2 (c0 * t 0) (c0 * t 1) (c0 * t 2)) R0 := by
        funext t
        have hcup_cast : ∀ {s1 s2 n1 n2 : ℕ} (hs : s1 = s2) (hn : n1 = n2) (h1 : 2 + s1 = n1)
            (h2 : 2 + s2 = n2) (u : BarTuple (ZMod p) 2 → ZMod p) (φ : BarTuple (ZMod p) s2 → ZMod p)
            (s : BarTuple (ZMod p) n1),
            barCup h2 u φ (hn ▸ s) = barCup h1 u (fun w => φ (hs ▸ w)) s := by
          intro _ _ _ _ hs hn _ _ _ _ _; subst hs hn; rfl
        exact hcup_cast hm0 (by ring) (by omega) (by ring) _ R' t
      rw [heq]
      exact barEval_cup_cycChainOdd c0 m R0 hR0
    have hch : charBarEval1 c0 = fun t =>
        carry2 (c0 * t ⟨0, by simp [hdegp]⟩) (c0 * t ⟨1, by simp [hdegp]⟩)
          (c0 * t ⟨2, by simp [hdegp]⟩) := by
      funext t; simp [charBarEval1, hp]
    rw [hch]
    exact hstep (charBarDeg p) hdegp R hR

private lemma deg_pred_add {a d : ℕ} (ha : 0 < a) : d + (a - 1) * d = a * d := by
  have h1 : a = (a - 1) + 1 := by omega
  conv_rhs => rw [h1]
  ring

private lemma deg_pred_left {a b d r : ℕ} (ha : 0 < a) (hr : d + r = a * d + b * d) :
    (a - 1) * d + b * d = r := by
  have := deg_pred_add (d := d) ha; omega

private lemma deg_pred_right {a b d r : ℕ} (hb : 0 < b) (hr : d + r = a * d + b * d) :
    a * d + (b - 1) * d = r := by
  have := deg_pred_add (d := d) hb; omega

private lemma barEval_cup_barShuffle_two_if {G2 : Type*} [AddCommGroup G2]
    (c1 : ZMod 2) (f2 : G2 →+ ZMod 2)
    {m n r : ℕ} (hr : 1 + r = m + n)
    (R : BarTuple (ZMod 2 × G2) r → ZMod 2)
    (t1 : BarTuple (ZMod 2) m) (t2 : BarTuple G2 n) :
    barEval (barCup hr
      (fun t => c1 * ((t 1).1 - (t 0).1) + f2 ((t 1).2 - (t 0).2)) R)
      (barShuffleTuple 2 m n t1 t2) =
    (if hm : 1 ≤ m then
      c1 * (t1 ⟨1, by omega⟩ - t1 ⟨0, by omega⟩) *
        barEval R (barCast (by omega : (m - 1) + n = r)
          (barShuffleTuple 2 (m - 1) n (fun i => t1 ⟨i.val + 1, by omega⟩) t2))
     else 0) +
    (if hn : 1 ≤ n then
      f2 (t2 ⟨1, by omega⟩ - t2 ⟨0, by omega⟩) *
        barEval R (barCast (by omega : m + (n - 1) = r)
          (barShuffleTuple 2 m (n - 1) t1 (fun i => t2 ⟨i.val + 1, by omega⟩)))
     else 0) := by
  rw [barEval_cup_barShuffle_two c1 f2 hr R t1 t2]
  have hbf1L : ∀ {k : ℕ} (s : BarTuple (ZMod 2) (k + 1)),
      (fun i : Fin (k + 1) => s ⟨i.val + 1, by omega⟩) = barFace 0 s := by
    intro k s; funext i; congr 1
  have hbf1R : ∀ {k : ℕ} (s : BarTuple G2 (k + 1)),
      (fun i : Fin (k + 1) => s ⟨i.val + 1, by omega⟩) = barFace 0 s := by
    intro k s; funext i; congr 1
  cases m with
  | zero =>
    cases n with
    | zero => omega
    | succ n' =>
      rw [dif_neg (by omega), dif_pos (by omega)]
      simp only [hbf1R]; rfl
  | succ m' =>
    cases n with
    | zero =>
      rw [dif_pos (by omega), dif_neg (by omega)]
      simp only [hbf1L]; rfl
    | succ n' =>
      rw [dif_pos (by omega), dif_pos (by omega)]
      simp only [hbf1L, hbf1R]; rfl

private lemma barEval_carry2_cup_barShuffle_if {p : ℕ} [Fact p.Prime] {G2 : Type*} [AddCommGroup G2]
    (c1 : ZMod p) (f2 : G2 →+ ZMod p)
    {m n r : ℕ} (hr : 2 + r = m + n)
    (R : BarTuple (ZMod p × G2) r → ZMod p)
    (t1 : BarTuple (ZMod p) m) (t2 : BarTuple G2 n) :
    barEval (barCup hr
      (fun t => carry2 (c1 * (t 0).1 + f2 (t 0).2) (c1 * (t 1).1 + f2 (t 1).2) (c1 * (t 2).1 + f2 (t 2).2)) R)
      (barShuffleTuple p m n t1 t2) =
    (if hm : 2 ≤ m then
      carry2 (c1 * t1 ⟨0, by omega⟩) (c1 * t1 ⟨1, by omega⟩) (c1 * t1 ⟨2, by omega⟩) *
        barEval R (barCast (by omega : (m - 2) + n = r)
          (barShuffleTuple p (m - 2) n (fun i => t1 ⟨i.val + 2, by omega⟩) t2))
     else 0) +
    (if hn : 2 ≤ n then
      carry2 (f2 (t2 ⟨0, by omega⟩)) (f2 (t2 ⟨1, by omega⟩)) (f2 (t2 ⟨2, by omega⟩)) *
        barEval R (barCast (by omega : m + (n - 2) = r)
          (barShuffleTuple p m (n - 2) t1 (fun i => t2 ⟨i.val + 2, by omega⟩)))
     else 0) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [barEval_carry2_cup_barShuffle c1 f2 hr R t1 t2]
  have hbf2L : ∀ {k : ℕ} (s : BarTuple (ZMod p) (k + 2)),
      (fun i : Fin (k + 1) => s ⟨i.val + 2, by omega⟩) = barFace 0 (barFace 0 s) := by
    intro k s; funext i; congr 1
  have hbf2R : ∀ {k : ℕ} (s : BarTuple G2 (k + 2)),
      (fun i : Fin (k + 1) => s ⟨i.val + 2, by omega⟩) = barFace 0 (barFace 0 s) := by
    intro k s; funext i; congr 1
  cases m with
  | zero =>
    cases n with
    | zero => omega
    | succ n1 =>
      cases n1 with
      | zero => omega
      | succ n' =>
        rw [dif_neg (by omega), dif_pos (by omega)]
        simp only [hbf2R]; rfl
  | succ m1 =>
    cases m1 with
    | zero =>
      cases n with
      | zero => omega
      | succ n1 =>
        cases n1 with
        | zero => rw [dif_neg (by omega), dif_neg (by omega)]
        | succ n' =>
          rw [dif_neg (by omega), dif_pos (by omega)]
          simp only [hbf2R]; rfl
    | succ m' =>
      cases n with
      | zero =>
        rw [dif_pos (by omega), dif_neg (by omega)]
        simp only [hbf2L]; rfl
      | succ n1 =>
        cases n1 with
        | zero =>
          rw [dif_pos (by omega), dif_neg (by omega)]
          simp only [hbf2L]; rfl
        | succ n' =>
          rw [dif_pos (by omega), dif_pos (by omega)]
          simp only [hbf2L, hbf2R]; rfl

private lemma barShuffleTuple_eval_cast_left {p : ℕ} {G1 G2 : Type*} {m1 m2 n r : ℕ}
    (hm : m1 = m2) (h1 : m1 + n = r) (h2 : m2 + n = r)
    (R : BarTuple (G1 × G2) r → ZMod p) (s1 : BarTuple G1 m1) (s2 : BarTuple G1 m2)
    (hs : ∀ i : Fin (m1 + 1), s1 i = s2 ⟨i.val, by omega⟩) (t2 : BarTuple G2 n) :
    barEval R (barCast h1 (barShuffleTuple p m1 n s1 t2)) =
      barEval R (barCast h2 (barShuffleTuple p m2 n s2 t2)) := by
  subst hm
  have heq : s1 = s2 := funext hs
  rw [heq]

private lemma barShuffleTuple_eval_cast_right {p : ℕ} {G1 G2 : Type*} {m n1 n2 r : ℕ}
    (hn : n1 = n2) (h1 : m + n1 = r) (h2 : m + n2 = r)
    (R : BarTuple (G1 × G2) r → ZMod p) (t1 : BarTuple G1 m)
    (s1 : BarTuple G2 n1) (s2 : BarTuple G2 n2)
    (hs : ∀ i : Fin (n1 + 1), s1 i = s2 ⟨i.val, by omega⟩) :
    barEval R (barCast h1 (barShuffleTuple p m n1 t1 s1)) =
      barEval R (barCast h2 (barShuffleTuple p m n2 t1 s2)) := by
  subst hn
  have heq : s1 = s2 := funext hs
  rw [heq]

/-- Basis-tuple shuffle-splitting identity for a single `charBarEval c` factor. -/
private lemma barEval_cup_barShuffleTuple_split {p α : ℕ} [Fact p.Prime]
    (c : ElemAb p (α + 1)) (a b : ℕ) {r : ℕ}
    (hr : charBarDeg p + r = a * charBarDeg p + b * charBarDeg p)
    (R : BarTuple (ZMod p × ElemAb p α) r → ZMod p)
    (t1 : BarTuple (ZMod p) (a * charBarDeg p))
    (t2 : BarTuple (ElemAb p α) (b * charBarDeg p)) :
    barEval (barCup hr (fun t => charBarEval c (fun i => elemAbSplit p α (t i))) R)
      (barShuffleTuple p (a * charBarDeg p) (b * charBarDeg p) t1 t2) =
    (if ha : 0 < a then
      barCup (deg_pred_add ha) (charBarEval1 (c 0))
        (fun s1 => barEval R (barCast (deg_pred_left ha hr)
          (barShuffleTuple p ((a - 1) * charBarDeg p) (b * charBarDeg p) s1 t2))) t1
     else 0) +
    (if hb : 0 < b then
      barCup (deg_pred_add hb) (charBarEval (fun i => c i.succ))
        (fun s2 => barEval R (barCast (deg_pred_right hb hr)
          (barShuffleTuple p (a * charBarDeg p) ((b - 1) * charBarDeg p) t1 s2))) t2
     else 0) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let c0 : ZMod p := c 0
  let cRest : ElemAb p α := fun i => c i.succ
  let f2 : ElemAb p α →+ ZMod p :=
    { toFun := linChar cRest, map_zero' := linChar_zero_right cRest, map_add' := linChar_add cRest }
  have hlin : ∀ x : ZMod p × ElemAb p α, linChar c (elemAbSplit p α x) = c0 * x.1 + f2 x.2 := by
    intro x
    simp only [linChar, f2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.sum_univ_succ,
      elemAbSplit, AddEquiv.coe_mk, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, c0, cRest]
  by_cases hp : p = 2
  · subst hp
    have hdeg2 : charBarDeg 2 = 1 := by simp [charBarDeg]
    have heq_u : barCup hr (fun t => charBarEval c (fun i => elemAbSplit 2 α (t i))) R =
        barCup (by simp [hdeg2] at hr ⊢; omega : 1 + r = a * charBarDeg 2 + b * charBarDeg 2)
          (fun t => c0 * ((t 1).1 - (t 0).1) + f2 ((t 1).2 - (t 0).2)) R := by
      funext t; simp only [barCup, charBarEval, ↓reduceDIte]
      have h1' : (barFront (charBarDeg 2) _ t) ⟨1, by simp [hdeg2]⟩ =
          (barFront 1 (by simp [hdeg2] at hr ⊢; omega) t) 1 := rfl
      have h0' : (barFront (charBarDeg 2) _ t) ⟨0, by simp [hdeg2]⟩ =
          (barFront 1 (by simp [hdeg2] at hr ⊢; omega) t) 0 := rfl
      have hbk : barBack (charBarDeg 2) r hr t =
          barBack 1 r (by simp [hdeg2] at hr ⊢; omega) t := rfl
      rw [h1', h0', hbk, linChar_sub, hlin, hlin, map_sub]; ring
    rw [heq_u, barEval_cup_barShuffle_two_if c0 f2 _ R t1 t2]
    refine congr (congrArg HAdd.hAdd ?_) ?_
    · by_cases ha : 0 < a
      · have hm1 : 1 ≤ a * charBarDeg 2 := by simp [hdeg2]; omega
        rw [dif_pos hm1, dif_pos ha, barCup]
        have hch : charBarEval1 (c 0) (barFront (charBarDeg 2) (by simp [hdeg2]; omega) t1) =
            c0 * (t1 ⟨1, by omega⟩ - t1 ⟨0, by omega⟩) := by
          simp only [charBarEval1, ↓reduceDIte, barFront, c0]
        rw [hch]; refine congrArg (HMul.hMul _) ?_
        exact barShuffleTuple_eval_cast_left
          (m1 := a * charBarDeg 2 - 1) (m2 := (a - 1) * charBarDeg 2) (n := b * charBarDeg 2) (r := r)
          (by simp [hdeg2]) (by simp [hdeg2] at hr ⊢; omega) (deg_pred_left ha hr) R
          (fun i => t1 ⟨i.val + 1, by omega⟩)
          (barBack (charBarDeg 2) ((a - 1) * charBarDeg 2) (deg_pred_add ha) t1)
          (fun i => congrArg t1 (Fin.ext (by change i.val + 1 = charBarDeg 2 + i.val; omega))) t2
      · rw [dif_neg (by simp [hdeg2]; omega), dif_neg ha]
    · by_cases hb : 0 < b
      · have hn1 : 1 ≤ b * charBarDeg 2 := by simp [hdeg2]; omega
        rw [dif_pos hn1, dif_pos hb, barCup]
        have hch : charBarEval (fun i => c i.succ) (barFront (charBarDeg 2) (by simp [hdeg2]; omega) t2) =
            f2 (t2 ⟨1, by omega⟩ - t2 ⟨0, by omega⟩) := by
          simp only [charBarEval, ↓reduceDIte, barFront, f2, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
            cRest]
        rw [hch]; refine congrArg (HMul.hMul _) ?_
        exact barShuffleTuple_eval_cast_right
          (m := a * charBarDeg 2) (n1 := b * charBarDeg 2 - 1) (n2 := (b - 1) * charBarDeg 2) (r := r)
          (by simp [hdeg2]) (by simp [hdeg2] at hr ⊢; omega) (deg_pred_right hb hr) R t1
          (fun i => t2 ⟨i.val + 1, by omega⟩)
          (barBack (charBarDeg 2) ((b - 1) * charBarDeg 2) (deg_pred_add hb) t2)
          (fun i => congrArg t2 (Fin.ext (by change i.val + 1 = charBarDeg 2 + i.val; omega)))
      · rw [dif_neg (by simp [hdeg2]; omega), dif_neg hb]
  · have hdegp : charBarDeg p = 2 := by simp [charBarDeg, hp]
    have heq_u : barCup hr (fun t => charBarEval c (fun i => elemAbSplit p α (t i))) R =
        barCup (by simp [hdegp] at hr ⊢; omega : 2 + r = a * charBarDeg p + b * charBarDeg p)
          (fun t => carry2 (c0 * (t 0).1 + f2 (t 0).2) (c0 * (t 1).1 + f2 (t 1).2)
            (c0 * (t 2).1 + f2 (t 2).2)) R := by
      funext t; simp only [barCup, charBarEval, dif_neg hp]
      have hbk : barBack (charBarDeg p) r hr t =
          barBack 2 r (by simp [hdegp] at hr ⊢; omega) t := by
        funext i; simp only [barBack]; congr 1; ext; simp [hdegp]
      rw [hbk, hlin, hlin, hlin]; rfl
    rw [heq_u, barEval_carry2_cup_barShuffle_if c0 f2 _ R t1 t2]
    refine congr (congrArg HAdd.hAdd ?_) ?_
    · by_cases ha : 0 < a
      · have hm2 : 2 ≤ a * charBarDeg p := by simp [hdegp]; omega
        rw [dif_pos hm2, dif_pos ha, barCup]
        have hch : charBarEval1 (c 0) (barFront (charBarDeg p) (by simp [hdegp]; omega) t1) =
            carry2 (c0 * t1 ⟨0, by omega⟩) (c0 * t1 ⟨1, by omega⟩) (c0 * t1 ⟨2, by omega⟩) := by
          simp only [charBarEval1, dif_neg hp, barFront, c0]
        rw [hch]; refine congrArg (HMul.hMul _) ?_
        exact barShuffleTuple_eval_cast_left
          (m1 := a * charBarDeg p - 2) (m2 := (a - 1) * charBarDeg p) (n := b * charBarDeg p) (r := r)
          (by simp [hdegp]; omega) (by simp [hdegp] at hr ⊢; omega) (deg_pred_left ha hr) R
          (fun i => t1 ⟨i.val + 2, by omega⟩)
          (barBack (charBarDeg p) ((a - 1) * charBarDeg p) (deg_pred_add ha) t1)
          (fun i => congrArg t1 (Fin.ext (by change i.val + 2 = charBarDeg p + i.val; omega))) t2
      · rw [dif_neg (by simp [hdegp]; omega), dif_neg ha]
    · by_cases hb : 0 < b
      · have hn2 : 2 ≤ b * charBarDeg p := by simp [hdegp]; omega
        rw [dif_pos hn2, dif_pos hb, barCup]
        have hch : charBarEval (fun i => c i.succ) (barFront (charBarDeg p) (by simp [hdegp]; omega) t2) =
            carry2 (f2 (t2 ⟨0, by omega⟩)) (f2 (t2 ⟨1, by omega⟩)) (f2 (t2 ⟨2, by omega⟩)) := by
          simp only [charBarEval, dif_neg hp, barFront, f2, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
            cRest]
        rw [hch]; refine congrArg (HMul.hMul _) ?_
        exact barShuffleTuple_eval_cast_right
          (m := a * charBarDeg p) (n1 := b * charBarDeg p - 2) (n2 := (b - 1) * charBarDeg p) (r := r)
          (by simp [hdegp]; omega) (by simp [hdegp] at hr ⊢; omega) (deg_pred_right hb hr) R t1
          (fun i => t2 ⟨i.val + 2, by omega⟩)
          (barBack (charBarDeg p) ((b - 1) * charBarDeg p) (deg_pred_add hb) t2)
          (fun i => congrArg t2 (Fin.ext (by change i.val + 2 = charBarDeg p + i.val; omega)))
      · rw [dif_neg (by simp [hdegp]; omega), dif_neg hb]

/-- Unified shuffle-splitting identity for a single `charBarEval c` factor over `ZMod p × ElemAb p α`. -/
private lemma barEval_cup_barShuffle_split {p α : ℕ} [Fact p.Prime]
    (c : ElemAb p (α + 1)) (a b : ℕ) {r : ℕ}
    (hr : charBarDeg p + r = a * charBarDeg p + b * charBarDeg p)
    (R : BarTuple (ZMod p × ElemAb p α) r → ZMod p)
    (x1 : BarChain p (ZMod p) (a * charBarDeg p))
    (x2 : BarChain p (ElemAb p α) (b * charBarDeg p)) :
    barEval (barCup hr (fun t => charBarEval c (fun i => elemAbSplit p α (t i))) R)
      (barShuffle p (a * charBarDeg p) (b * charBarDeg p) x1 x2) =
    (if ha : 0 < a then
      barEval (barCup (deg_pred_add ha) (charBarEval1 (c 0))
        (fun s1 => barEval R (barCast (deg_pred_left ha hr)
          (barShuffle p ((a - 1) * charBarDeg p) (b * charBarDeg p) (Finsupp.single s1 1) x2)))) x1
     else 0) +
    (if hb : 0 < b then
      barEval (barCup (deg_pred_add hb) (charBarEval (fun i => c i.succ))
        (fun s2 => barEval R (barCast (deg_pred_right hb hr)
          (barShuffle p (a * charBarDeg p) ((b - 1) * charBarDeg p) x1 (Finsupp.single s2 1))))) x2
     else 0) := by
  have hlhs : barEval (barCup hr (fun t => charBarEval c (fun i => elemAbSplit p α (t i))) R)
      (barShuffle p (a * charBarDeg p) (b * charBarDeg p) x1 x2) =
      ∑ t1 ∈ x1.support, ∑ t2 ∈ x2.support, x1 t1 * x2 t2 *
        barEval (barCup hr (fun t => charBarEval c (fun i => elemAbSplit p α (t i))) R)
          (barShuffleTuple p (a * charBarDeg p) (b * charBarDeg p) t1 t2) := by
    conv_lhs => rw [← Finsupp.sum_single x1, ← Finsupp.sum_single x2]
    rw [Finsupp.sum, Finsupp.sum, barShuffle_sum_left, map_sum]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun t2 _ => ?_
    have hs1 : Finsupp.single t1 (x1 t1) = x1 t1 • Finsupp.single t1 (1 : ZMod p) := by simp
    have hs2 : Finsupp.single t2 (x2 t2) = x2 t2 • Finsupp.single t2 (1 : ZMod p) := by simp
    rw [hs1, hs2]
    simp only [map_smul, LinearMap.smul_apply, barShuffle_single, smul_eq_mul]
    ring
  rw [hlhs]
  simp_rw [barEval_cup_barShuffleTuple_split c a b hr R, mul_add, Finset.sum_add_distrib]
  congr 1
  · by_cases ha : 0 < a
    · rw [dif_pos ha]
      simp_rw [dif_pos ha]
      conv_rhs => rw [← Finsupp.sum_single x1, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun t1 _ => ?_
      have hs1 : Finsupp.single t1 (x1 t1) = x1 t1 • Finsupp.single t1 (1 : ZMod p) := by simp
      rw [hs1, map_smul, barEval_single, smul_eq_mul, barCup]
      conv_rhs => rw [← Finsupp.sum_single x2, Finsupp.sum, map_sum, map_sum, map_sum]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t2 _ => ?_
      have hs2 : Finsupp.single t2 (x2 t2) = x2 t2 • Finsupp.single t2 (1 : ZMod p) := by simp
      rw [hs2]
      simp only [map_smul, barShuffle_single, smul_eq_mul, barCup]
      ring
    · rw [dif_neg ha]
      simp [dif_neg ha]
  · by_cases hb : 0 < b
    · rw [dif_pos hb]
      simp_rw [dif_pos hb]
      rw [Finset.sum_comm]
      conv_rhs => rw [← Finsupp.sum_single x2, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun t2 _ => ?_
      have hs2 : Finsupp.single t2 (x2 t2) = x2 t2 • Finsupp.single t2 (1 : ZMod p) := by simp
      rw [hs2, map_smul, barEval_single, smul_eq_mul, barCup]
      conv_rhs => rw [← Finsupp.sum_single x1, Finsupp.sum, barShuffle_sum_left, map_sum, map_sum]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t1 _ => ?_
      have hs1 : Finsupp.single t1 (x1 t1) = x1 t1 • Finsupp.single t1 (1 : ZMod p) := by simp
      rw [hs1]
      simp only [map_smul, LinearMap.smul_apply, barShuffle_single, smul_eq_mul, barCup]
      ring
    · rw [dif_neg hb]
      simp [dif_neg hb]

/-- Universal 1-factor peeling theorem for `multiCycChain`. -/
theorem barEval_cup_multiCycChain {p : ℕ} [Fact p.Prime] :
    ∀ (α : ℕ) (c : ElemAb p α) (d : Fin α → ℕ)
      {r : ℕ} (hr : charBarDeg p + r = (∑ i, d i) * charBarDeg p)
      (R : BarTuple (ElemAb p α) r → ZMod p)
      (hR : ∀ g t, R (barTupleShift g t) = R t),
      barEval (barCup hr (charBarEval c) R) (multiCycChain p α d) =
        ∑ i : Fin α,
          if hi : 0 < d i then
            c i * barEval R (barCast
              (by
                have hsum : ∑ j : Fin α, Function.update d i (d i - 1) j + 1 = ∑ j : Fin α, d j := by
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
                    ← Finset.add_sum_erase _ d (Finset.mem_univ i)]
                  have heq : ∑ j ∈ Finset.univ.erase i, Function.update d i (d i - 1) j =
                      ∑ j ∈ Finset.univ.erase i, d j :=
                    Finset.sum_congr rfl fun j hj =>
                      Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
                  rw [heq, Function.update_self]; omega
                have hmul : (∑ j : Fin α, Function.update d i (d i - 1) j) * charBarDeg p + charBarDeg p =
                    (∑ j : Fin α, d j) * charBarDeg p := by
                  rw [← add_one_mul, hsum]
                omega : (∑ j : Fin α, Function.update d i (d i - 1) j) * charBarDeg p = r)
              (multiCycChain p α (Function.update d i (d i - 1))))
          else 0 := by
  intro α
  induction α with
  | zero =>
    intro c d r hr _ _
    have hpos : 0 < charBarDeg p := by unfold charBarDeg; split_ifs <;> omega
    simp at hr; omega
  | succ α ih =>
    intro c d r hr R hR
    let dRest : Fin α → ℕ := fun i => d i.succ
    let sRest : ℕ := ∑ i : Fin α, dRest i
    let m1 : ℕ := d 0 * charBarDeg p
    let m2 : ℕ := sRest * charBarDeg p
    let Rsplit : BarTuple (ZMod p × ElemAb p α) r → ZMod p :=
      fun t => R (fun i => elemAbSplit p α (t i))
    have hRsplit : ∀ (g : ZMod p × ElemAb p α) (t : BarTuple (ZMod p × ElemAb p α) r),
        Rsplit (barTupleShift g t) = Rsplit t := by
      intro g t
      have heq : (fun i => elemAbSplit p α (barTupleShift g t i)) =
          barTupleShift (elemAbSplit p α g) (fun i => elemAbSplit p α (t i)) := by
        funext i; exact (elemAbSplit p α).map_add g (t i)
      simp only [Rsplit, heq, hR]
    unfold multiCycChain
    rw [barEval_barMap]
    have hcup_pull : (fun t : BarTuple (ZMod p × ElemAb p α) ((∑ i, d i) * charBarDeg p) =>
        barCup hr (charBarEval c) R (fun i => elemAbSplit p α (t i))) =
        barCup hr (fun t => charBarEval c (fun i => elemAbSplit p α (t i))) Rsplit := rfl
    rw [hcup_pull, barEval_barCup_cast (by
      have hsum : (∑ i : Fin (α + 1), d i) * charBarDeg p = m1 + m2 := by
        simp only [m1, m2, sRest, dRest, Fin.sum_univ_succ, add_mul]
      omega : charBarDeg p + r = m1 + m2) hr]
    rw [barEval_cup_barShuffle_split c (d 0) sRest _ Rsplit (cycChain p (d 0)) (multiCycChain p α dRest)]
    conv_rhs => rw [Fin.sum_univ_succ]
    have hcollapseL : ∀ {a' : ℕ} (ha' : a' * charBarDeg p + m2 = r)
        (x1 : BarChain p (ZMod p) (a' * charBarDeg p)),
        barEval (fun s1 => barEval Rsplit (barCast ha'
          (barShuffle p (a' * charBarDeg p) m2 (Finsupp.single s1 1) (multiCycChain p α dRest)))) x1 =
        barEval Rsplit (barCast ha' (barShuffle p (a' * charBarDeg p) m2 x1 (multiCycChain p α dRest))) := by
      intro a' ha' x1
      induction x1 using Finsupp.induction_linear with
      | zero => simp
      | add u1 u2 i1 i2 => simp [map_add, i1, i2]
      | single s1 v1 =>
        have hsm : Finsupp.single s1 v1 = v1 • Finsupp.single s1 (1 : ZMod p) := by simp
        conv_lhs => rw [hsm]
        conv_rhs => rw [hsm]
        simp only [map_smul, LinearMap.smul_apply, barEval_single]
    have hcollapseR : ∀ {b' : ℕ} (hb' : m1 + b' = r) (x2 : BarChain p (ElemAb p α) b'),
        barEval (fun s2 => barEval Rsplit (barCast hb'
          (barShuffle p m1 b' (cycChain p (d 0)) (Finsupp.single s2 1)))) x2 =
        barEval Rsplit (barCast hb' (barShuffle p m1 b' (cycChain p (d 0)) x2)) := by
      intro b' hb' x2
      induction x2 using Finsupp.induction_linear with
      | zero => simp
      | add w1 w2 i1 i2 => simp [map_add, i1, i2]
      | single s2 v2 =>
        have hsm : Finsupp.single s2 v2 = v2 • Finsupp.single s2 (1 : ZMod p) := by simp
        conv_lhs => rw [hsm]
        conv_rhs => rw [hsm]
        simp only [map_smul, barEval_single]
    congr 1
    · -- Coordinate `0`
      by_cases hd0 : 0 < d 0
      · rw [dif_pos hd0, dif_pos hd0]
        set k1 := d 0 - 1
        have hdk : d 0 = k1 + 1 := by omega
        let Rleft : BarTuple (ZMod p) (k1 * charBarDeg p) → ZMod p := fun s1 =>
          barEval Rsplit (barCast (by
            have hsum : (∑ i : Fin (α + 1), d i) * charBarDeg p =
                charBarDeg p + k1 * charBarDeg p + m2 := by
              simp only [m2, sRest, dRest, Fin.sum_univ_succ, hdk]; ring
            omega : k1 * charBarDeg p + m2 = r)
            (barShuffle p (k1 * charBarDeg p) m2 (Finsupp.single s1 1) (multiCycChain p α dRest)))
        have hRleft : ∀ g s1, Rleft (barTupleShift g s1) = Rleft s1 := by
          intro g s1
          simp only [Rleft]
          have hact : Finsupp.single (barTupleShift g s1) (1 : ZMod p) =
              barAction p (k1 * charBarDeg p) g (Finsupp.single s1 1) := by simp [barAction]
          rw [hact]
          have hsh : barShuffle p (k1 * charBarDeg p) m2
              (barAction p (k1 * charBarDeg p) g (Finsupp.single s1 1)) (multiCycChain p α dRest) =
              barAction p (k1 * charBarDeg p + m2) (g, 0)
                (barShuffle p (k1 * charBarDeg p) m2 (Finsupp.single s1 1) (multiCycChain p α dRest)) := by
            rw [← barShuffle_action, barAction_zero]
          rw [hsh, ← barAction_barCast]
          exact barEval_shift_inv hRsplit (g, 0) _
        have hpeel : barEval (barCup (deg_pred_add hd0) (charBarEval1 (c 0)) Rleft) (cycChain p (d 0)) =
            c 0 * barEval Rleft (cycChain p k1) := by
          have hstep : ∀ (a : ℕ) (ha : a = k1 + 1),
              barEval (barCup (by subst ha; ring : charBarDeg p + k1 * charBarDeg p = a * charBarDeg p)
                (charBarEval1 (c 0)) Rleft) (cycChain p a) = c 0 * barEval Rleft (cycChain p k1) := by
            intro a ha; subst ha; exact barEval_cup_cycChain (c 0) k1 Rleft hRleft
          exact hstep (d 0) hdk
        rw [hpeel, hcollapseL]
        congr 1
        have h0 : k1 = Function.update d 0 (d 0 - 1) 0 := by simp [k1]
        have hrest : dRest = fun i : Fin α => Function.update d 0 (d 0 - 1) i.succ := by
          funext i; exact (Function.update_of_ne (Fin.succ_ne_zero i) _ _).symm
        conv_rhs => unfold multiCycChain
        simp only [← barMap_barCast, barEval_barMap, barCast_trans]
        have hcong : ∀ (a1 a2 : ℕ) (f1 f2 : Fin α → ℕ) (ha : a1 = a2) (hf : f1 = f2)
            (h1 : a1 * charBarDeg p + (∑ j, f1 j) * charBarDeg p = r)
            (h2 : a2 * charBarDeg p + (∑ j, f2 j) * charBarDeg p = r),
            barEval Rsplit (barCast h1 (barShuffle p (a1 * charBarDeg p) ((∑ j, f1 j) * charBarDeg p)
              (cycChain p a1) (multiCycChain p α f1))) =
            barEval Rsplit (barCast h2 (barShuffle p (a2 * charBarDeg p) ((∑ j, f2 j) * charBarDeg p)
              (cycChain p a2) (multiCycChain p α f2))) := by
          rintro a _ f _ rfl rfl _ _; rfl
        exact hcong _ _ _ _ h0 hrest _ _
      · rw [dif_neg hd0, dif_neg hd0]
    · -- Coordinates `Fin α`
      by_cases hs : 0 < sRest
      · rw [dif_pos hs]
        let Rright : BarTuple (ElemAb p α) ((sRest - 1) * charBarDeg p) → ZMod p := fun s2 =>
          barEval Rsplit (barCast (by
            have hsum : (∑ i : Fin (α + 1), d i) * charBarDeg p =
                m1 + charBarDeg p + (sRest - 1) * charBarDeg p := by
              have hs1 : sRest = (sRest - 1) + 1 := by omega
              have hfin : ∑ i : Fin (α + 1), d i = d 0 + sRest := Fin.sum_univ_succ d
              conv_lhs => rw [hfin, hs1]
              simp only [m1]; ring
            omega : m1 + (sRest - 1) * charBarDeg p = r)
            (barShuffle p m1 ((sRest - 1) * charBarDeg p) (cycChain p (d 0)) (Finsupp.single s2 1)))
        have hRright : ∀ g s2, Rright (barTupleShift g s2) = Rright s2 := by
          intro g s2
          simp only [Rright]
          have hact : Finsupp.single (barTupleShift g s2) (1 : ZMod p) =
              barAction p ((sRest - 1) * charBarDeg p) g (Finsupp.single s2 1) := by simp [barAction]
          rw [hact]
          have hsh : barShuffle p m1 ((sRest - 1) * charBarDeg p) (cycChain p (d 0))
              (barAction p ((sRest - 1) * charBarDeg p) g (Finsupp.single s2 1)) =
              barAction p (m1 + (sRest - 1) * charBarDeg p) (0, g)
                (barShuffle p m1 ((sRest - 1) * charBarDeg p) (cycChain p (d 0)) (Finsupp.single s2 1)) := by
            rw [← barShuffle_action, barAction_zero]
          rw [hsh, ← barAction_barCast]
          exact barEval_shift_inv hRsplit (0, g) _
        rw [ih (fun i => c i.succ) dRest _ Rright hRright]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hdi : 0 < d i.succ
        · rw [dif_pos hdi, dif_pos hdi]
          congr 1
          rw [hcollapseR]
          have h0 : Function.update d i.succ (d i.succ - 1) 0 = d 0 :=
            Function.update_of_ne (Fin.succ_ne_zero i).symm _ _
          have hrest : (fun j : Fin α => Function.update d i.succ (d i.succ - 1) j.succ) =
              Function.update dRest i (dRest i - 1) := by
            funext j
            by_cases hj : j = i
            · subst hj; simp [dRest]
            · have hne : j.succ ≠ i.succ := fun h => hj (Fin.succ_injective _ h)
              simp [dRest, Function.update_of_ne hj, Function.update_of_ne hne]
          have hsh_cast : ∀ {a1 a2 : ℕ} (ha : a1 = a2) (hb : m1 + a2 = r)
              (x2 : BarChain p (ElemAb p α) a1),
              barCast hb (barShuffle p m1 a2 (cycChain p (d 0)) (barCast ha x2)) =
                barCast (by omega : m1 + a1 = r) (barShuffle p m1 a1 (cycChain p (d 0)) x2) := by
            intro a1 a2 ha hb x2; subst ha; rfl
          rw [hsh_cast]
          conv_rhs => unfold multiCycChain
          simp only [← barMap_barCast, barEval_barMap, barCast_trans]
          have hcong : ∀ (a1 a2 : ℕ) (f1 f2 : Fin α → ℕ) (ha : a1 = a2) (hf : f1 = f2)
              (h1 : a1 * charBarDeg p + (∑ j, f1 j) * charBarDeg p = r)
              (h2 : a2 * charBarDeg p + (∑ j, f2 j) * charBarDeg p = r),
              barEval Rsplit (barCast h1 (barShuffle p (a1 * charBarDeg p) ((∑ j, f1 j) * charBarDeg p)
                (cycChain p a1) (multiCycChain p α f1))) =
              barEval Rsplit (barCast h2 (barShuffle p (a2 * charBarDeg p) ((∑ j, f2 j) * charBarDeg p)
                (cycChain p a2) (multiCycChain p α f2))) := by
            rintro a _ f _ rfl rfl _ _; rfl
          exact hcong _ _ _ _ h0.symm hrest.symm _ _
        · rw [dif_neg hdi, dif_neg hdi]
      · rw [dif_neg hs]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        have hnot : ¬ 0 < d i.succ := by
          intro hi
          have hle : d i.succ ≤ sRest :=
            Finset.single_le_sum (f := fun j : Fin α => d j.succ) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ i)
          omega
        rw [dif_neg hnot]

/-- Linear form polynomial `∑ i, c_i * X_i` in `MvPolynomial (Fin α) (ZMod p)`. -/
def linPoly {p α : ℕ} (c : ElemAb p α) : MvPolynomial (Fin α) (ZMod p) :=
  ∑ i : Fin α, MvPolynomial.C (c i) * MvPolynomial.X i

private lemma barEval_const_one_multiCycChain {p : ℕ} [Fact p.Prime] :
    ∀ (α : ℕ) (d : Fin α → ℕ) (hd : ∑ i, d i = 0),
      barEval (fun _ : BarTuple (ElemAb p α) 0 => (1 : ZMod p))
        (barCast (by rw [hd, zero_mul] : (∑ i, d i) * charBarDeg p = 0) (multiCycChain p α d)) = 1 := by
  intro α
  induction α with
  | zero =>
    intro d hd
    have hstep : ∀ (k : ℕ) (hk : k = 0) (t : BarTuple (ElemAb p 0) k),
        barEval (fun _ => (1 : ZMod p)) (barCast hk (Finsupp.single t 1)) = 1 := by
      rintro _ rfl _; exact barEval_single _ _
    exact hstep _ _ _
  | succ α ih =>
    intro d hd
    have hd0 : d 0 = 0 := by
      have h0 : d 0 + ∑ i : Fin α, d i.succ = 0 := by simpa [Fin.sum_univ_succ] using hd
      omega
    have hdr : ∑ i : Fin α, d i.succ = 0 := by
      have h0 : d 0 + ∑ i : Fin α, d i.succ = 0 := by simpa [Fin.sum_univ_succ] using hd
      omega
    unfold multiCycChain
    rw [← barMap_barCast, barEval_barMap, barCast_trans]
    have hm1 : d 0 * charBarDeg p = 0 := by rw [hd0, zero_mul]
    have hm2 : (∑ i : Fin α, d i.succ) * charBarDeg p = 0 := by rw [hdr, zero_mul]
    have hsh0 : ∀ (a b : ℕ) (ha : a = 0) (hb : b = 0) (hab : a + b = 0)
        (x1 : BarChain p (ZMod p) a) (x2 : BarChain p (ElemAb p α) b),
        barEval (fun _ => (1 : ZMod p)) (barCast hab (barShuffle p a b x1 x2)) =
          barEval (fun _ => (1 : ZMod p)) (barCast ha x1) *
            barEval (fun _ => (1 : ZMod p)) (barCast hb x2) := by
      intro a b ha hb hab x1 x2
      subst ha hb
      rw [barCast_rfl, barCast_rfl, barCast_rfl]
      induction x1 using Finsupp.induction_linear with
      | zero => simp
      | add u1 u2 i1 i2 => simp [map_add, i1, i2, add_mul]
      | single t1 v1 =>
        induction x2 using Finsupp.induction_linear with
        | zero => simp
        | add w1 w2 j1 j2 => simp [map_add, j1, j2, mul_add]
        | single t2 v2 =>
          have hs1 : Finsupp.single t1 v1 = v1 • Finsupp.single t1 (1 : ZMod p) := by simp
          have hs2 : Finsupp.single t2 v2 = v2 • Finsupp.single t2 (1 : ZMod p) := by simp
          rw [hs1, hs2]
          simp only [map_smul, LinearMap.smul_apply, barShuffle_single, barShuffleTuple, barEval_single,
            smul_eq_mul]
          ring
    rw [hsh0 _ _ hm1 hm2 _ (cycChain p (d 0)) (multiCycChain p α (fun i => d i.succ)),
      ih (fun i => d i.succ) hdr, mul_one]
    have hc0 : ∀ (k : ℕ) (hk : k = 0),
        barEval (fun _ => (1 : ZMod p))
          (barCast (by rw [hk, zero_mul] : k * charBarDeg p = 0) (cycChain p k)) = 1 := by
      intro k hk; subst hk
      unfold cycChain
      by_cases hp : p = 2
      · rw [dif_pos hp]; subst hp
        simp [cycChainTwoCast, barCast_trans, cycChainTwo, barEval_single]
      · rw [dif_neg hp]
        simp [barCast_trans, cycChainOdd, cycChainOddPair, barEval_single]
    exact hc0 (d 0) hd0

/-- Exact polynomial evaluation identity: pairing `eulerBarList L` with `multiCycChain p α d`
    extracts the exact `d`-monomial coefficient of `∏ c ∈ L, (∑ i, c_i X_i)`. -/
theorem barEval_eulerBarList_multiCycChain {p α : ℕ} [Fact p.Prime] :
    ∀ (L : List (ElemAb p α)) (d : Fin α → ℕ) (hd : ∑ i, d i = L.length),
      barEval (eulerBarList L)
        (barCast (by rw [hd] : (∑ i, d i) * charBarDeg p = L.length * charBarDeg p)
          (multiCycChain p α d)) =
        ((L.map linPoly).prod).coeff (Finsupp.equivFunOnFinite.symm d) := by
  intro L
  induction L with
  | nil =>
    intro d hd
    simp only [List.map_nil, List.prod_nil, List.length_nil] at hd ⊢
    have hd0 : ∀ i, d i = 0 := by
      intro i
      have hle : d i ≤ ∑ j, d j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hzero : (Finsupp.equivFunOnFinite.symm d : Fin α →₀ ℕ) = 0 := by
      ext i; exact hd0 i
    rw [hzero, MvPolynomial.coeff_one, if_pos rfl]
    have h0 : ([] : List (ElemAb p α)).length * charBarDeg p = 0 := by simp
    have hfn : ∀ (k : ℕ) (hk : k = 0) (hc : (∑ i, d i) * charBarDeg p = k),
        barEval (fun _ : BarTuple (ElemAb p α) k => (1 : ZMod p))
          (barCast hc (multiCycChain p α d)) = 1 := by
      rintro _ rfl _; exact barEval_const_one_multiCycChain (p := p) α d hd
    exact hfn _ h0 _
  | cons c L' ih =>
    intro d hd
    have hlen : (c :: L').length * charBarDeg p = charBarDeg p + L'.length * charBarDeg p := by
      simp only [List.length_cons]; ring
    have hr : charBarDeg p + L'.length * charBarDeg p = (∑ i, d i) * charBarDeg p := by
      rw [hd]; exact hlen.symm
    have hcast_eval :
        barEval (eulerBarList (c :: L'))
          (barCast (by rw [hd] : (∑ i, d i) * charBarDeg p = (c :: L').length * charBarDeg p)
            (multiCycChain p α d)) =
        barEval (barCup hr (charBarEval c) (eulerBarList L')) (multiCycChain p α d) := by
      simp only [eulerBarList]
      exact barEval_barCup_cast hr _ _ (charBarEval c) (eulerBarList L') (multiCycChain p α d)
    rw [hcast_eval, barEval_cup_multiCycChain α c d hr (eulerBarList L') (eulerBarList_shift L')]
    simp only [List.map_cons, List.prod_cons, linPoly, Finset.sum_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, MvPolynomial.coeff_C_mul]
    set m : Fin α →₀ ℕ := Finsupp.equivFunOnFinite.symm d
    set P' : MvPolynomial (Fin α) (ZMod p) := (L'.map linPoly).prod
    have hX : (MvPolynomial.X i * P').coeff m =
        if hi : 0 < d i then P'.coeff (m - Finsupp.single i 1) else 0 := by
      rw [mul_comm, MvPolynomial.coeff_mul_X']
      have hmem : i ∈ m.support ↔ 0 < d i := by
        simp [m, Finsupp.mem_support_iff, Nat.pos_iff_ne_zero]
      by_cases hi : 0 < d i
      · rw [if_pos (hmem.mpr hi), dif_pos hi]
      · rw [if_neg (fun hm => hi (hmem.mp hm)), dif_neg hi]
    rw [hX]
    by_cases hi : 0 < d i
    · rw [dif_pos hi, dif_pos hi]
      congr 1
      have hsum_upd : ∑ j : Fin α, Function.update d i (d i - 1) j = L'.length := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have heq : ∑ j ∈ Finset.univ.erase i, Function.update d i (d i - 1) j =
            ∑ j ∈ Finset.univ.erase i, d j :=
          Finset.sum_congr rfl fun j hj =>
            Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
        rw [heq, Function.update_self]
        have htot : d i + ∑ j ∈ Finset.univ.erase i, d j = L'.length + 1 := by
          rw [Finset.add_sum_erase _ d (Finset.mem_univ i), hd]; simp
        omega
      rw [ih (Function.update d i (d i - 1)) hsum_upd]
      congr 1
      ext j
      by_cases hj : j = i
      · subst hj; simp [m]
      · change Function.update d i (d i - 1) j = d j - (Finsupp.single i 1) j
        rw [Function.update_of_ne hj, Finsupp.single_eq_of_ne hj, Nat.sub_zero]
    · rw [dif_neg hi, dif_neg hi, mul_zero]

private lemma isHomogeneous_prod_linPoly {p α : ℕ} (L : List (ElemAb p α)) :
    ((L.map linPoly).prod : MvPolynomial (Fin α) (ZMod p)).IsHomogeneous L.length := by
  induction L with
  | nil => simpa using MvPolynomial.isHomogeneous_one (Fin α) (ZMod p)
  | cons c L' ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have h1 : (linPoly c : MvPolynomial (Fin α) (ZMod p)).IsHomogeneous 1 := by
      unfold linPoly
      apply MvPolynomial.IsHomogeneous.sum
      intro i _
      have hC : (MvPolynomial.C (c i) : MvPolynomial (Fin α) (ZMod p)).IsHomogeneous 0 :=
        MvPolynomial.isHomogeneous_C (Fin α) (c i)
      have hX : (MvPolynomial.X i : MvPolynomial (Fin α) (ZMod p)).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_X (ZMod p) i
      simpa using hC.mul hX
    simpa [Nat.add_comm] using h1.mul ih

/-- Main theorem of `BarComplex`: explicit coinvariant cycle `z_G` pairing nontrivially with `eulerBarEval`. -/
theorem exists_euler_cycle {p α k d : ℕ} [Fact p.Prime] (hα : 1 ≤ α) (hk : 1 ≤ k) :
    ∃ z : BarChain p (ElemAb p α) (movingDim p α k d),
      IsBarCoinvCycle z ∧
      Finsupp.linearCombination (ZMod p) (eulerBarEval (p := p) (α := α) (k := k) (d := d)) z ≠ 0 := by
  let L := movingFactorList p α k d
  let P : MvPolynomial (Fin α) (ZMod p) := (L.map linPoly).prod
  have hP_ne : P ≠ 0 := by
    apply List.prod_ne_zero
    intro hmem
    obtain ⟨c, hcL, hlin0⟩ := List.mem_map.mp hmem
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hcL
    have hne : halfCharVec x.2.2 ≠ 0 := halfCharVec_ne_zero x.2.2
    have hex : ∃ i : Fin α, halfCharVec x.2.2 i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hne (funext h)
    obtain ⟨i, hi⟩ := hex
    have hcoeff : (linPoly (halfCharVec x.2.2)).coeff (Finsupp.single i 1) = halfCharVec x.2.2 i := by
      simp only [linPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
      rw [Finset.sum_eq_single i]
      · simp [MvPolynomial.coeff_X]
      · intro j _ hji
        have hne_s : Finsupp.single j (1 : ℕ) ≠ Finsupp.single i 1 := by
          intro h
          have hv := congrArg (fun f : Fin α →₀ ℕ => f j) h
          simp [Finsupp.single_eq_of_ne hji] at hv
        simp [MvPolynomial.coeff_X, hne_s]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    rw [hlin0, MvPolynomial.coeff_zero] at hcoeff
    exact hi hcoeff.symm
  have hsupp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP_ne
  obtain ⟨m, hm⟩ := hsupp
  have hm_coeff : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hhom : P.IsHomogeneous L.length := isHomogeneous_prod_linPoly L
  have hm_deg : ∑ i : Fin α, m i = L.length := by
    have hdeg := hhom hm_coeff
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
  let expFun : Fin α → ℕ := fun i => m i
  have hexp_sum : ∑ i : Fin α, expFun i = L.length := hm_deg
  have htot : (∑ i : Fin α, expFun i) * charBarDeg p = movingDim p α k d := by
    rw [hexp_sum]
    exact movingFactorList_length_mul
  refine ⟨barCast htot (multiCycChain p α expFun), isBarCoinvCycle_barCast htot
    (multiCycChain_isCoinvCycle p α expFun), ?_⟩
  change barEval (eulerBarEval (p := p) (α := α) (k := k) (d := d))
    (barCast htot (multiCycChain p α expFun)) ≠ 0
  have heq_eval :
      barEval (eulerBarEval (p := p) (α := α) (k := k) (d := d))
        (barCast htot (multiCycChain p α expFun)) =
      barEval (eulerBarList L)
        (barCast (by rw [hexp_sum] : (∑ i, expFun i) * charBarDeg p = L.length * charBarDeg p)
          (multiCycChain p α expFun)) := by
    have hmul : L.length * charBarDeg p = movingDim p α k d := movingFactorList_length_mul
    have hcast_fn : ∀ {a b} (h : a = b) (φ : BarTuple (ElemAb p α) a → ZMod p)
        (c : BarChain p (ElemAb p α) a),
        barEval (fun t : BarTuple (ElemAb p α) b => φ (h.symm ▸ t)) (barCast h c) = barEval φ c := by
      intro a b h φ c; subst h; rfl
    have hsplit : barCast htot (multiCycChain p α expFun) =
        barCast hmul (barCast (by rw [hexp_sum]) (multiCycChain p α expFun)) :=
      (barCast_trans _ hmul _).symm
    rw [hsplit]
    exact hcast_fn hmul (eulerBarList L) _
  rw [heq_eval, barEval_eulerBarList_multiCycChain L expFun hexp_sum]
  have hsymm : Finsupp.equivFunOnFinite.symm expFun = m := by ext i; rfl
  rw [hsymm]
  exact hm_coeff

end BlagojevicTverberg
end
