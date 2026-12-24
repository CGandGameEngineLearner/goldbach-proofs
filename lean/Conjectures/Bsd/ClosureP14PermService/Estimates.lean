import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC05Ext2

noncomputable section

/- Build a family of permutations and compare the discrete widths of the sampled sign vectors. -/

section P14Signs

open scoped BigOperators

namespace Conjectures.Bsd.SeedC05.PermCharge

variable {ι : Type*}
@[simp] theorem abs_signVec (q : ι → ZMod 2) (i : ι) : |signVec q i| = 1 :=
  abs_signVal _

variable [Fintype ι] [DecidableEq ι]

private theorem cancel (e : ι → ZMod 2) {f : (ι → ZMod 2) → ℝ}
    (h : ∀ q, f (q + e) = -f q) : 𝔼 q, f q = 0 := by
  have : 𝔼 q, -f q = 𝔼 q, f q :=
    Fintype.expect_equiv (Equiv.addRight e) _ _ (fun q ↦ (h q).symm)
  rw [Finset.expect_neg_distrib] at this
  linarith

theorem expect_signVec (i : ι) : 𝔼 q, signVec q i = 0 := by
  apply cancel (fun _ ↦ 1)
  simp [signVec_apply, signVal_add]

theorem expect_signVec_mul (i j : ι) :
    𝔼 q, signVec q i * signVec q j = if i = j then 1 else 0 := by
  split
  · subst j; simp
  · rename_i hij
    apply cancel (fun k ↦ if k = j then 1 else 0)
    simp [signVec_apply, signVal_add, hij]

end Conjectures.Bsd.SeedC05.PermCharge

end P14Signs

section P14ChargeMoment

namespace Conjectures.Bsd.SeedC05.PermCharge
open scoped BigOperators

variable {I : Type*} {n : ℕ} (π : Equiv.Perm I)

variable [Fintype I]

def partialPooled (s : Finset I) (z : Fin n → Signs I) : ℝ :=
  (∑ x ∈ Finset.univ ×ˢ s, atom π x z) / Real.sqrt (Fintype.card I)

theorem partialPooled_univ (z : Fin n → Signs I) :
    partialPooled π Finset.univ z = pooled π z := by
  rw [partialPooled, Finset.sum_product, div_eq_mul_inv, Finset.sum_mul]
  rfl

variable [DecidableEq I]

theorem expect_atom_mul (x y : Fin n × I) :
    𝔼 z, atom π x z * atom π y z = if x = y then 1 else 0 := by
  by_cases h : x = y
  · rw [ite_eq_left h, h]
    simp_rw [← sq, atom_sq]
    rw [Finset.expect_const Finset.univ_nonempty]
  rw [ite_eq_right h]
  let e : Fin n → Signs I := fun t => (fun i => if (t, i) = y then 1 else 0, 0)
  have hx : atom π x e = 1 := by simp [atom, e, h]
  have hy : atom π y e = -1 := by simp [atom, e]
  apply neg_eq_self.mp
  rw [← Finset.expect_neg_distrib]
  refine Fintype.expect_equiv (Equiv.addRight e) _ _ fun z => ?_
  change _ = atom π x (z + e) * atom π y (z + e)
  rw [atom_add, atom_add, hx, hy]; ring

theorem expect_atom_sum_sq (s : Finset (Fin n × I)) :
    𝔼 z, (∑ x ∈ s, atom π x z) ^ 2 = (s.card : ℝ) := by
  simp_rw [sq, Finset.sum_mul_sum, Finset.expect_sum_comm, expect_atom_mul]
  simp

theorem expect_partialPooled_sq (s : Finset I) :
    𝔼 z : Fin n → Signs I, partialPooled π s z ^ 2 =
      (n : ℝ) * s.card / Fintype.card I := by
  simp_rw [partialPooled, div_pow]
  rw [← Finset.expect_div, expect_atom_sum_sq, Real.sq_sqrt (by positivity)]
  simp

theorem expect_pooled_sq [Nonempty I] :
    𝔼 z : Fin n → Signs I, pooled π z ^ 2 = (n : ℝ) := by
  have h : 0 < Fintype.card I := Fintype.card_pos
  simp_rw [← partialPooled_univ]
  rw [expect_partialPooled_sq, Finset.card_univ,
    mul_div_cancel_right₀ _ (by positivity)]

theorem expect_single_sq [Nonempty I] :
    𝔼 z, single π z ^ 2 = (1 : ℝ) := by
  calc
    _ = 𝔼 z : Fin 1 → Signs I, pooled π z ^ 2 := by
      symm
      refine Fintype.expect_equiv (Equiv.funUnique (Fin 1) _) _ _ fun z => ?_
      simp [pooled]
    _ = 1 := by rw [expect_pooled_sq, Nat.cast_one]

theorem expect_pooled_sq_le :
    𝔼 z : Fin n → Signs I, pooled π z ^ 2 ≤ (n : ℝ) := by
  cases isEmpty_or_nonempty I
  · simp_rw [← partialPooled_univ]
    rw [expect_partialPooled_sq]
    simp
  · exact (expect_pooled_sq π).le

end Conjectures.Bsd.SeedC05.PermCharge

end P14ChargeMoment

section P14Discrete

namespace Conjectures.Bsd.SeedC05.Permutations.Discrete
open scoped BigOperators
open Real PermCharge

variable {S : Type} {W : (S → ℝ) → ℝ}

structure Width (W : (S → ℝ) → ℝ) : Prop where
  add (x y) : W (x + y) ≤ W x + W y
  smul (t : ℝ) (x) : W (t • x) = |t| * W x
  const (t : ℝ) : W (fun _ => t) = 0
  submod (x y) : W (x ⊓ y) + W (x ⊔ y) ≤ W x + W y

variable (h : Width W)
include h

theorem Width.zero : W 0 = 0 := h.const _

theorem Width.neg (x) : W (-x) = W x := by simpa using h.smul (-1) x

theorem Width.nonneg (x) : 0 ≤ W x := by
  have := h.add x (-x)
  rw [add_neg_cancel, h.zero, h.neg] at this
  linarith

omit h

def Lip (W G : (S → ℝ) → ℝ) : Prop :=
  ∀ x y, G (x + y) ≤ G x + W y

theorem Lip.rev (h : Width W) {G} (hG : Lip W G) (x y) :
    G x ≤ G (x + y) + W y := by simpa [h.neg] using hG (x + y) (-y)

theorem Lip.shift (h : Width W) {G} (hG : Lip W G) (x) (t : ℝ) :
    G (x + fun _ => t) = G x := by
  apply le_antisymm
  · simpa [h.const] using hG x (fun _ => t)
  · simpa [h.const] using hG.rev h x (fun _ => t)

variable [DecidableEq S]

def unit (i : S) : S → ℝ := fun j => if i = j then 2 else 0

def edge (G : (S → ℝ) → ℝ) (x : S → ℝ) (i j : S) : ℝ :=
  G (x + unit i) + G (x + unit j) - G (x + unit i + unit j) - G x

theorem edge_comm (G : (S → ℝ) → ℝ) (x) (i j) : edge G x i j = edge G x j i := by
  unfold edge
  rw [add_comm (G _), add_right_comm x]

theorem Width.edge_nonneg (h : Width W) (x) {i j} (ne : i ≠ j) : 0 ≤ edge W x i j := by
  have e : (x + unit i) ⊓ (x + unit j) = x := by
    ext k
    by_cases hi : i = k
    · subst k; simp [unit, ne.symm]
    · by_cases hj : j = k <;> simp [unit, hi, hj]
  have f : (x + unit i) ⊔ (x + unit j) = x + unit i + unit j := by
    ext k
    by_cases hi : i = k
    · subst k; simp [unit, ne.symm]
    · by_cases hj : j = k <;> simp [unit, hi, hj]
  have := h.submod (x + unit i) (x + unit j)
  rw [e,f] at this
  unfold edge
  linarith

structure Regular (W : (S → ℝ) → ℝ) (U : Set (S → ℝ)) (G : (S → ℝ) → ℝ) : Prop where
  lip : Lip W G
  nonneg (x) {i j} (ne : i ≠ j) : 0 ≤ edge G x i j
  dbl (x) {i j} (ne : i ≠ j) (u) : u ∈ U → edge G (x + u) i j ≤ 2 * edge G x i j

open Filter Topology
variable {U : Set (S → ℝ)} {G H : (S → ℝ) → ℝ}

theorem Regular.affine (h : Regular W U G) (c : ℝ) :
    Regular W U (fun x => G x + c) := by
  have e (x i j) : edge (fun x => G x + c) x i j = edge G x i j := by unfold edge; ring
  exact {
    lip := fun x y => by dsimp; linarith [h.lip x y]
    nonneg := fun x i j ne => (e x i j).symm ▸ h.nonneg x ne
    dbl := fun x i j ne u hu => by rw [e,e]; exact h.dbl x ne u hu
  }

private theorem edge_mid (G H : (S → ℝ) → ℝ) (v x i j) :
    edge (fun x => (G x + H (x + v)) / 2) x i j =
      (edge G x i j + edge H (x + v) i j) / 2 := by
  simp only [edge]
  rw [add_right_comm (x + unit i) _ v, add_right_comm x (unit i) v, add_right_comm x (unit j) v]
  ring

theorem Regular.mid (g : Regular W U G) (h : Regular W U H) (v) :
    Regular W U (fun x => (G x + H (x + v)) / 2) where
  lip x y := by dsimp; rw [add_right_comm x y v]; linarith [g.lip x y, h.lip (x + v) y]
  nonneg x _ _ ne := by rw [edge_mid]; linarith [g.nonneg x ne, h.nonneg (x + v) ne]
  dbl x _ _ ne u hu := by
    rw [edge_mid, edge_mid, add_right_comm x u v]
    linarith [g.dbl x ne u hu, h.dbl (x + v) ne u hu]

theorem regular_limit (g : ℕ → (S → ℝ) → ℝ) (h : ∀ n, Regular W U (g n))
    (t : ∀ x, Tendsto (g · x) atTop (𝓝 (G x))) : Regular W U G := by
  have e (x i j) : Tendsto (fun n => edge (g n) x i j) atTop (𝓝 (edge G x i j)) :=
    (((t _).add (t _)).sub (t _)).sub (t _)
  exact {
    lip := fun x y => le_of_tendsto_of_tendsto' (t _) ((t _).add_const _) fun n => (h n).lip x y
    nonneg := fun x i j ne => ge_of_tendsto' (e x i j) fun n => (h n).nonneg x ne
    dbl := fun x i j ne u hu =>
      le_of_tendsto_of_tendsto' (e _ i j) ((e x i j).const_mul _) fun n => (h n).dbl x ne u hu
  }

theorem Regular.step (h : Width W) (g : Regular W U G) (v) :
    ∃ H, Regular W (insert v U) H ∧ ∀ x, |H x - G x| ≤ W v := by
  let f : ℕ → (S → ℝ) → ℝ := Nat.rec (fun x => G x + -W v)
    (fun _ F x => (G x + F (x + v)) / 2)
  have z (x) : f 0 x = G x + -W v := rfl
  have s (n x) : f (n+1) x = (G x + f n (x + v)) / 2 := rfl
  have hf (n) : Regular W U (f n) := by
    induction n with
    | zero => exact g.affine _
    | succ n ih => exact g.mid ih _

  have mo (x) : Monotone (f · x) := by
    apply monotone_nat_of_le_succ
    intro n
    induction n generalizing x with
    | zero => rw [z,s,z]; linarith [g.lip.rev h x v]
    | succ n ih => rw [s (n+1) x, s n x]; gcongr; exact ih _
  have bd (n x) : f n x ≤ G x + W v := by
    induction n generalizing x with
    | zero => rw [z]; linarith [h.nonneg v]
    | succ n ih => rw [s]; linarith [g.lip x v, ih (x + v)]
  let H x := ⨆ n, f n x
  have t (x) : Tendsto (f · x) atTop (𝓝 (H x)) :=
    tendsto_atTop_ciSup (mo x) ⟨_, Set.forall_mem_range.mpr (bd · x)⟩
  have fp : (fun x => (G x + H (x + v)) / 2) = H := funext fun x =>
    tendsto_nhds_unique (((t _).const_add _).div_const _) ((t x).comp (tendsto_add_atTop_nat 1))
  have r := regular_limit f hf t
  refine ⟨H, ⟨r.lip, r.nonneg, ?_⟩, ?_⟩
  · rintro x i j ne u (rfl|hu)
    · have := edge_mid G H u x i j
      rw [fp] at this
      linarith [g.nonneg x ne]
    · exact r.dbl x ne u hu
  · intro x
    apply le_of_tendsto' (((t x).sub_const (G x)).abs)
    intro n
    rw [abs_le]
    constructor <;> linarith [mo x (Nat.zero_le n), bd n x, z x]

theorem Width.exists_regular (h : Width W) (hU : U.Finite) :
    ∃ G B, Regular W U G ∧ ∀ x, |G x - W x| ≤ B := by
  induction U, hU using Set.Finite.induction_on with
  | empty => exact ⟨W, 0, ⟨h.add, h.edge_nonneg, by simp⟩, by simp⟩
  | @insert v U _ _ ih =>
    obtain ⟨G,B,r,hg⟩ := ih
    obtain ⟨H,r',hh⟩ := r.step h v
    exact ⟨H, W v + B, r', fun x =>
      (abs_sub_le _ (G x) _).trans (add_le_add (hh x) (hg x))⟩

def mask (A : Finset S) : S → ℝ := ∑ i ∈ A, unit i

open Finset

private theorem telesc (A : Finset S) :
    ∃ p : S → Finset S, ∀ f : (S → ℝ) → ℝ,
      f (mask A) - f 0 = ∑ i ∈ A, (f (mask (p i) + unit i) - f (mask (p i))) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp [mask]⟩
  | @insert i A hi ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨Function.update p i A, fun f => ?_⟩
    rw [sum_insert hi, Function.update_self,
      show mask (insert i A) = mask A + unit i by rw [mask, sum_insert hi, add_comm]; rfl]
    rw [← sub_add_sub_cancel (f _) (f (mask A)), hp]
    refine congrArg _ (sum_congr rfl fun j hj => ?_)
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]

private theorem mixed (G : (S → ℝ) → ℝ) (x) (A B : Finset S) :
    ∃ p q : S → Finset S,
      G (x + mask A) + G (x + mask B) - G (x + mask A + mask B) - G x =
      ∑ i ∈ A, ∑ j ∈ B, edge G (x + (mask (p i) + mask (q j))) i j := by
  obtain ⟨p,hp⟩ := telesc A
  obtain ⟨q,hq⟩ := telesc B
  refine ⟨p,q,?_⟩
  have e := hp (fun y => G (x + y) - G (x + y + mask B))
  simp only [add_zero] at e
  refine Eq.trans (Eq.trans ?_ e) (sum_congr rfl fun i _ => ?_)
  · ring
  have e' := hq (fun y =>
    G (x + mask (p i) + y) - G (x + (mask (p i) + unit i) + y))
  simp only [add_zero] at e'
  refine Eq.trans (Eq.trans ?_ e') (sum_congr rfl fun j _ => ?_)
  · ring
  simp only [edge, ← add_assoc]
  rw [add_right_comm (x + mask (p i)) (unit i) (mask (q j))]
  ring

def shifts (S : Type) [DecidableEq S] : Set (S → ℝ) :=
  Set.range (fun p : Finset S × Finset S => mask p.1 + mask p.2) ∪
  Set.range (fun p : Finset S × Finset S => -(mask p.1 + mask p.2))

def dd {X : Type*} [AddCommGroup X] (G : X → ℝ) (x v : X) : ℝ :=
  G (x + v) + G (x - v) - 2 * G x

variable [Fintype S]

theorem finite_shifts : (shifts S).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

def crossing (e : S → S → ℝ) (a : S → ZMod 2) : ℝ :=
  ∑ i, ∑ j, if a i = a j then 0 else e i j

omit [DecidableEq S] in
private theorem crossing_eq {e : S → S → ℝ} (he : ∀ i j, e i j = e j i)
    (a : S → ZMod 2) :
    crossing e a = 2 * ∑ i with a i = 0, ∑ j with a j = 1, e i j := by
  have symm : (∑ i with a i = 0, ∑ j with a j = 1, e i j) =
      ∑ i with a i = 1, ∑ j with a j = 0, e i j := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => he ..
  rw [crossing, two_mul, symm]
  conv_rhs => lhs; rw [← symm]
  rw [sum_filter, sum_filter (p := fun i => a i = 1) (f := fun i => ∑ j with a j = 0, e i j),
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases eq_zero_or_one (a i) with hi|hi <;> simp [hi, sum_filter] <;>
    refine sum_congr rfl fun j _ => ?_ <;> rcases eq_zero_or_one (a j) with hj|hj <;> simp [hj]

theorem Regular.cross (h : Width W) (g : Regular W (shifts S) G) (x) (a) :
    crossing (edge G x) a ≤ 4 * dd G x (signVec a) ∧
    dd G x (signVec a) ≤ crossing (edge G x) a := by
  rw [crossing_eq (edge_comm G x)]
  let A := univ.filter (fun i => a i = 0)
  let B := univ.filter (fun i => a i = 1)
  have m₁ : x + mask A = x + signVec a + fun _ => 1 := by
    ext i; rcases eq_zero_or_one (a i) with e|e <;> simp [mask, A, unit, e, signVec]
    ring
  have m₂ : x + mask B = x - signVec a + fun _ => 1 := by
    ext i; rcases eq_zero_or_one (a i) with e|e <;> simp [mask, B, unit, e, signVec]
    ring
  have m₃ : x + mask A + mask B = x + fun _ => 2 := by
    ext i; rcases eq_zero_or_one (a i) with e|e <;> simp [mask, A, B, unit, e]
  obtain ⟨p,q,eq⟩ := mixed G x A B
  rw [m₃,m₂,m₁,g.lip.shift h,g.lip.shift h,g.lip.shift h,sub_sub,← two_mul] at eq

  have ne {i j} (hi : i ∈ A) (hj : j ∈ B) : i ≠ j := fun hij =>
    zero_ne_one ((mem_filter.mp hi).2.symm.trans
      ((congrArg a hij).trans (mem_filter.mp hj).2))
  rw [dd, eq]
  constructor
  · rw [show (4 : ℝ) = 2*2 by norm_num, mul_assoc]
    gcongr
    simp_rw [mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    simpa only [add_neg_cancel_right] using g.dbl (x + (mask (p i) + mask (q j))) (ne hi hj)
      (-(mask (p i) + mask (q j))) (Or.inr ⟨(p i,q j),rfl⟩)
  · simp_rw [mul_sum]
    exact sum_le_sum fun i hi => sum_le_sum fun j hj =>
      g.dbl x (ne hi hj) _ (Or.inl ⟨(p i,q j),rfl⟩)

variable {I : Type} {b : I → S → ZMod 2} {m : ℝ}

def Separates (b : I → S → ZMod 2) (s : Finset I) (m : ℝ) : Prop :=
  ∀ i j, i ≠ j → m ≤ (s.filter fun k => b k i ≠ b k j).card

omit [DecidableEq S] [Fintype S] in
theorem Separates.reduce [Fintype I] [DecidableEq I] (h : Separates b univ m)
    (s : Finset I) {m' : ℝ} (le : m' + (univ.filter fun k => k ∉ s).card ≤ m) : Separates b s m' := by
  intro i j ne
  have sub : (univ.filter fun k => b k i ≠ b k j) ⊆
      (s.filter fun k => b k i ≠ b k j) ∪ (univ.filter fun k => k ∉ s) := by
    intro k hk
    by_cases t : k ∈ s <;> simp [t, (mem_filter.mp hk).2]
  have c := (card_le_card sub).trans (card_union_le ..)
  have r := (Nat.cast_le (α := ℝ)).mpr c
  rw [Nat.cast_add] at r
  linarith [h i j ne]

theorem Regular.trace (h : Width W) (g : Regular W (shifts S) G) (x) (a)
    {s : Finset I} (hm : 0 ≤ m) (sep : Separates b s m) :
    m * dd G x (signVec a) ≤ 4 * ∑ k ∈ s, dd G x (signVec (b k)) := by
  apply (mul_le_mul_of_nonneg_left (g.cross h x a).2 hm).trans
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum fun k _ => (g.cross h x (b k)).1)

  unfold crossing
  conv_rhs => rw [sum_comm]
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  conv_rhs => rw [sum_comm]
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases ne : i = j
  · simp [ne]
  simp_rw [← ite_not (p := b _ i = b _ j), ← sum_filter]
  rw [sum_const, nsmul_eq_mul]
  split
  · rw [mul_zero]
    exact mul_nonneg (by positivity) (g.nonneg x ne)
  · exact mul_le_mul_of_nonneg_right (sep i j ne) (g.nonneg x ne)

def pot (G : (S → ℝ) → ℝ) (v : S → ℝ) (T : ℕ) (x : S → ℝ) : ℝ :=
  ∑ i ∈ range T, ∑ j ∈ range T, G (x + i • v - j • v)

omit [DecidableEq S] [Fintype S] in
theorem pot_le (g : Lip W G) (v T x) :
    pot G v T x ≤ pot G v T 0 + T^2 * W x := by
  have step (i j : ℕ) := g (0 + i • v - j • v) x
  have k (i j : ℕ) : G (x + i • v - j • v) ≤ G (0 + i • v - j • v) + W x :=
    (show x + i • v - j • v = 0 + i • v - j • v + x by abel) ▸ step i j
  apply (sum_le_sum fun i _ => sum_le_sum fun j _ => k i j).trans
  simp [pot, sum_add_distrib, sq, mul_assoc]

omit [DecidableEq S] [Fintype S] in
theorem dd_pot (v T x u) :
    dd (pot G v T) x u =
      ∑ i ∈ range T, ∑ j ∈ range T, dd G (x + i • v - j • v) u := by
  simp only [dd, pot, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show x + u + i • v - j • v = x + i • v - j • v + u by abel,
    show x - u + i • v - j • v = x + i • v - j • v - u by abel]

omit [DecidableEq S] [Fintype S] in
theorem dd_pot_self (v T x) :
    dd (pot G v T) x v = dd G x ((T : ℝ) • v) := by
  let f (i j : ℕ) := G (x + i • v - j • v)
  have step (i j : ℕ) :
      dd G (x + i • v - j • v) v =
        (f i (j+1) - f (i+1) (j+1)) - (f i j - f (i+1) j) := by
    simp only [dd, f, add_smul, one_smul]
    rw [sub_add_eq_add_sub, ← add_assoc x, sub_sub, add_sub_add_right_eq_sub]
    ring
  simp_rw [dd_pot, step]
  have col (i) := sum_range_sub (fun j => f i j - f (i+1) j) T
  simp_rw [col]
  rw [sum_sub_distrib, sum_range_sub' (fun i => f i T), sum_range_sub' (fun i => f i 0)]
  rw [Nat.cast_smul_eq_nsmul]
  simp [f, dd]
  ring

theorem Regular.trace_pot (h : Width W) (g : Regular W (shifts S) G)
    {B : ℝ} (err : ∀ x, |G x - W x| ≤ B) (a) (T : ℕ) (x)
    {s : Finset I} (hm : 0 ≤ m) (sep : Separates b s m) :
    m * (2 * T * W (signVec a) - 4 * (B + W x)) ≤
      4 * ∑ k ∈ s, dd (pot G (signVec a) T) x (signVec (b k)) := by
  have low : 2 * T * W (signVec a) - 4 * (B + W x) ≤
      dd G x ((T : ℝ) • signVec a) := by
    let u := (T : ℝ) • signVec a
    have k (y) : W y ≤ G (x + y) + B + W x := by
      rw [add_comm x y]
      linarith [g.lip.rev h y x, (abs_le.mp (err y)).1]
    have r : W u = T * W (signVec a) := by rw [h.smul, abs_of_nonneg (by positivity)]
    change _ ≤ dd G x u
    unfold dd
    rw [sub_eq_add_neg x]
    linarith [k u, k (-u), h.neg u, (abs_le.mp (err x)).2]
  rw [← dd_pot_self] at low
  apply (mul_le_mul_of_nonneg_left low hm).trans
  simp_rw [dd_pot]
  conv_rhs => rhs; rw [sum_comm]
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  conv_rhs => rhs; rw [sum_comm]
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun j _ => g.trace h _ a hm sep

end Conjectures.Bsd.SeedC05.Permutations.Discrete

end P14Discrete

section P14DiscreteCompare

namespace Conjectures.Bsd.SeedC05.Permutations.Discrete
open scoped BigOperators
open Real PermCharge

open Finset
variable {S I : Type} [Fintype I] [DecidableEq I]

def rademacher (W : (S → ℝ) → ℝ) (b : I → S → ZMod 2) : ℝ :=
  𝔼 z : I → ZMod 2, W (∑ i, signVal (z i) • signVec (b i))

def combine (b : I → S → ZMod 2) (z : I → ZMod 2) : (I → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun x := ∑ i, (x i * signVal (z i)) • signVec (b i)
  map_add' := by simp [add_mul, add_smul, sum_add_distrib]
  map_smul' := by simp [mul_assoc, mul_smul, smul_sum]

def sym (b : I → S → ZMod 2) (G : (S → ℝ) → ℝ) (x : I → ℝ) : ℝ :=
  𝔼 z : I → ZMod 2, G (combine b z x)

variable {W G : (S → ℝ) → ℝ}

theorem Width.sym_le (h : Width W) (b : I → S → ZMod 2)
    {M : ℝ} (hM : 0 ≤ M) {x} (hx : ∀ i, |x i| ≤ M) :
    sym b W x ≤ M * rademacher W b := by
  let u := M * rademacher W b
  have c : Convex ℝ {x | sym b W x ≤ u} := by
    rintro y (hy : sym b W y ≤ u) y' (hy' : sym b W y' ≤ u) r s hr hs hrs
    calc
      sym b W (r • y + s • y') ≤ r * sym b W y + s * sym b W y' := by
        unfold sym
        rw [mul_expect, mul_expect, ← expect_add_distrib]
        apply expect_le_expect
        intro z _
        rw [map_add, map_smul, map_smul]
        apply (h.add ..).trans
        rw [h.smul, h.smul, abs_of_nonneg hr, abs_of_nonneg hs]
      _ ≤ r * u + s * u := by gcongr
      _ = u := by rw [← add_mul, hrs, one_mul]
  have mem : x ∈ convexHull ℝ (Set.univ.pi (fun _ : I => {-M, M})) := by
    refine mem_convexHull_pi fun i _ => ?_
    rw [convexHull_pair, segment_eq_Icc (by linarith)]
    exact abs_le.mp (hx i)
  refine convexHull_min ?_ c mem
  rintro y hy
  change sym b W y ≤ M * rademacher W b
  have this (i) : ∃ e, y i = M * signVal e := by
    rcases hy i (Set.mem_univ _) with a|a
    · exact ⟨1, by simp [a]⟩
    · exact ⟨0, by simpa using a⟩
  choose e he using this
  rw [sym, rademacher, mul_expect]
  apply le_of_eq
  refine Fintype.expect_equiv (Equiv.addLeft e) _ _ fun z => ?_
  have k : combine b z y = M • ∑ i, signVal ((e + z) i) • signVec (b i) := by
    simp [combine, he, signVal_add, smul_sum, smul_smul, mul_assoc]
  rw [k, h.smul, abs_of_nonneg hM]
  rfl

def delta (i : I) : I → ℝ := fun j => if i = j then 1 else 0

theorem dd_sym (b : I → S → ZMod 2) (x) (i) :
    dd (sym b G) x (delta i) =
      𝔼 z, dd G (combine b z x) (signVec (b i)) := by
  rw [dd]
  unfold sym
  rw [mul_expect, ← expect_add_distrib, ← expect_sub_distrib]
  refine expect_congr rfl fun z _ => ?_
  have k : combine b z (delta i) = signVal (z i) • signVec (b i) := by
    simp [combine, delta, ite_mul, ite_smul]
  rw [map_add, map_sub, k, dd]
  rcases eq_zero_or_one (z i) with h|h
  · simp [h]
  · simp [h, sub_eq_add_neg, add_comm]

def live (M : ℝ) (x : I → ℝ) := univ.filter fun i => |x i| ≤ M - 1

def ss (x : I → ℝ) : ℝ := ∑ i, x i ^ 2

theorem dd_ss (x : I → ℝ) (i) : dd ss x (delta i) = 2 := by
  simp only [dd, ss, Pi.add_apply, Pi.sub_apply, mul_sum, ← sum_add_distrib,
    ← sum_sub_distrib]
  have k : 2 = ∑ j, 2 * (delta i j)^2 := by simp [delta]
  exact (sum_congr rfl (fun _ _ => by ring)).trans k.symm

theorem cube [Nonempty I] (V : (I → ℝ) → ℝ)
    {M R c B : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (upper : ∀ x, (∀ i, |x i| ≤ M) → V x ≤ V 0 + B)
    (tr : ∀ x, (∀ i, |x i| ≤ M) → ss x ≤ R →
      Fintype.card I * (4*c) ≤ ∑ i ∈ live M x, dd V x (delta i)) :
    c * R ≤ B := by
  by_contra! lt

  suffices ∀ n : ℕ, ∃ x, (∀ i, |x i| ≤ M) ∧ V 0 + c * (ss x + n) ≤ V x by
    obtain ⟨n,hn⟩ := exists_nat_gt R
    obtain ⟨x,hx,k⟩ := this n
    have hss : 0 ≤ ss x := sum_nonneg fun _ _ => sq_nonneg _
    linarith [upper x hx, mul_nonneg hc.le hss, mul_lt_mul_of_pos_left hn hc]
  intro n
  induction n with
  | zero => exact ⟨0, by simp [hM, ss]⟩
  | succ n ih =>
    obtain ⟨x,hx,k⟩ := ih
    have hss : ss x ≤ R := by
      apply le_of_mul_le_mul_left _ hc
      linarith [upper x hx, show 0 ≤ c * n by positivity]
    obtain ⟨i, hi, d⟩ : ∃ i ∈ live M x, 4*c ≤ dd V x (delta i) := by
      have t := tr x hx hss
      suffices (live M x).Nonempty by
        by_contra! h
        apply not_lt_of_ge t
        apply (sum_lt_sum_of_nonempty this h).trans_le
        rw [sum_const, nsmul_eq_mul]
        gcongr
        apply card_le_univ
      by_contra! h
      rw [h, sum_empty] at t
      have : 0 < Fintype.card I := Fintype.card_pos
      exact not_lt_of_ge t (by positivity)
    have m := abs_le.mp (mem_filter.mp hi).2
    have mx₁ (j) : |(x + delta i) j| ≤ M := by
      by_cases e : i = j
      · subst j; simp [delta, abs_le]; constructor <;> linarith
      · simpa [delta,e] using hx j
    have mx₂ (j) : |(x - delta i) j| ≤ M := by
      by_cases e : i = j
      · subst j; simp [delta, abs_le]; constructor <;> linarith
      · simpa [delta,e] using hx j
    push_cast
    by_contra! h
    unfold dd at d
    have s := dd_ss x i
    unfold dd at s
    linarith [h _ mx₁, h _ mx₂, congrArg (c * ·) s]

variable {b : I → S → ZMod 2}

theorem Separates.live_half {M m : ℝ} (h : Separates b univ m) (hM : 2 ≤ M)
    {x} (hx : ss x ≤ M^2 * m / 8) :
    Separates b (live M x) (m/2) := by
  apply h.reduce
  suffices ((univ.filter fun i => i ∉ live M x).card : ℝ) * (M/2)^2 ≤ ss x by
    apply le_of_mul_le_mul_right _ (show 0 < (M/2)^2 by positivity)
    linarith
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  apply sum_le_sum
  intro i _
  split
  · rename_i e
    have k : M - 1 < |x i| := by simpa [live] using e
    rw [← sq_abs (x i)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · exact sq_nonneg _

variable [Fintype S] [Nonempty I] {d : ℝ}

private theorem estimate [DecidableEq S] (h : Width W) (hd : 0 < d)
    (sep : Separates b univ (d * ((Fintype.card I : ℝ))))
    (a : S → ZMod 2) (T : ℕ) (M : ℝ) (g : Regular W (shifts S) G)
    {w : ℝ} (hw : 0 < w) (wle : w ≤ W (signVec a)) (ht : 0 < T)
    (err : ∀ x, |G x - W x| ≤ T * w / 8) (hM : 2 ≤ M)
    (small : M * rademacher W b ≤ T * w / 8) :
    (d*T*w/32) * (M^2 * (d*((Fintype.card I : ℝ)))/8) ≤ T^2 * (M * rademacher W b) := by
  apply cube (sym b (pot G (signVec a) T)) (by linarith : 0 ≤ M) (by positivity)
  · intro x hx
    calc
      _ ≤ sym b (pot G (signVec a) T) 0 + T^2 * sym b W x := by
        unfold sym
        rw [mul_expect, ← expect_add_distrib]
        apply expect_le_expect
        intro z _
        rw [map_zero]
        exact pot_le g.lip ..
      _ ≤ _ := by gcongr; exact h.sym_le b (by linarith) hx
  · intro x hx hr
    have k := sep.live_half hM hr
    have p : 0 ≤ d*((Fintype.card I : ℝ))/2 := by positivity
    have tr := expect_le_expect (s := (univ : Finset (I → ZMod 2))) fun z _ =>
      g.trace_pot h err a T (combine b z x) p k
    rw [← mul_expect, expect_sub_distrib, expect_const univ_nonempty, ← mul_expect,
        expect_add_distrib, expect_const univ_nonempty, ← mul_expect, expect_sum_comm] at tr
    simp_rw [dd_sym]
    have e : sym b W x ≤ T * w / 8 := (h.sym_le b (by linarith) hx).trans small
    have e₂ : T*w ≤ 2*T*W (signVec a) - 4*(T*w/8 + sym b W x) := by
      linarith [mul_le_mul_of_nonneg_left wle (Nat.cast_nonneg T)]
    have q := (mul_le_mul_of_nonneg_left e₂ p).trans tr
    linarith only [q]

theorem Width.compare (h : Width W) (hd : 0 < d) (hd' : d ≤ 1)
    (sep : Separates b univ (d * ((Fintype.card I : ℝ)))) (a : S → ZMod 2) :
    d^2 / 256 * W (signVec a) * √((Fintype.card I : ℝ)) ≤ rademacher W b := by
  classical
  let w := W (signVec a)
  rcases (h.nonneg (signVec a)).eq_or_lt with e|hw
  · rw [← e, mul_zero, zero_mul]
    exact expect_nonneg fun _ _ => h.nonneg _
  change 0 < w at hw
  obtain ⟨G,B,g,err⟩ := h.exists_regular finite_shifts
  have np : 0 < ((Fintype.card I : ℝ)) := by exact_mod_cast Fintype.card_pos
  obtain ⟨T,t⟩ := exists_nat_gt (max (8*B/w) (2*√((Fintype.card I : ℝ))))
  obtain ⟨e,s⟩ := max_le_iff.mp t.le
  have tp : 0 < (T : ℝ) := lt_of_lt_of_le (by positivity) s
  let M := T / √((Fintype.card I : ℝ))
  have mh : 2 ≤ M := (le_div_iff₀ (by positivity)).mpr s
  have mp : 0 < M := lt_of_lt_of_le (by norm_num) mh
  have mt : M * √((Fintype.card I : ℝ)) = T := div_mul_cancel₀ _ (by positivity)
  rw [div_le_iff₀ hw] at e
  by_contra! k
  have k' : M * rademacher W b < d^2/256 * w * T := by
    rw [← mt, mul_left_comm _ M]
    exact mul_lt_mul_of_pos_left k mp
  have small : M * rademacher W b ≤ T*w/8 := by
    apply k'.le.trans
    rw [show T*w/8 = (32:ℝ)/256 * w * T by ring]
    gcongr
    exact (pow_le_one₀ hd.le hd').trans (by norm_num)
  have q := estimate h hd sep a T M g hw le_rfl (by exact_mod_cast tp)
    (fun x => (err x).trans (by linarith)) mh small
  have mt' : M^2 * ((Fintype.card I : ℝ)) = T^2 := by rw [← mt, mul_pow, sq_sqrt np.le]
  rw [mul_left_comm (M^2), mt'] at q
  linarith only [q, mul_lt_mul_of_pos_left k' (show 0 < (T:ℝ)^2 by positivity)]

end Conjectures.Bsd.SeedC05.Permutations.Discrete

end P14DiscreteCompare

section P14Layout

namespace Conjectures.Bsd.SeedC05.Permutations
open scoped BigOperators
open Real PermCharge

def bits (n : ℕ) := n / 64

def nbits (n : ℕ) := 8 * bits n

abbrev Slots (g h : ℕ) := Fin g × Fin h
abbrev Select (g h : ℕ) := Fin g → Fin h

def count (g h : ℕ) := 2 * Fintype.card (Slots g h)

instance countNe (g h : ℕ) [NeZero g] [NeZero h] : NeZero (count g h) :=
  ⟨mul_ne_zero (by decide) Fintype.card_ne_zero⟩

structure Layout (n g h D : ℕ) where
  large : 10^16 ≤ h
  plenty : 64*h ≤ n
  rows : D = 2^(bits n * Fintype.card (Slots g h))
  slotPerm : Fin D → Equiv.Perm (Slots g h)
  label : Fin D → Slots g h → Fin (nbits n) → ZMod 2
  read : Slots g h → (Fin (nbits n) → ZMod 2) → Slots g h
  spec (i x) : read x (label i x) = slotPerm i x
  far {i j} (e : i ≠ j) :
    Fintype.card (Slots g h) ≤ 4 * (Finset.univ.filter fun x => slotPerm i x ≠ slotPerm j x).card

open Fintype Finset

section Packing

private theorem factorial_sq (n : ℕ) : n^n ≤ n.factorial ^ 2 := by
  calc
    _ = ∏ _i ∈ range n, n := by simp
    _ ≤ ∏ i ∈ range n, (i+1)*(n-1-i+1) := by
        refine prod_le_prod fun i hi => ?_
        have e := mem_range.mp hi
        have : n-1-i+1+i=n := by omega
        nlinarith
    _ = _ := by
        rw [Nat.factorial_eq_prod_range_add_one, prod_mul_distrib, sq,
          prod_range_reflect (·+1)]

variable {P Q J : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype J]

private def potential (u v : P → Q) : ℕ :=
  Fintype.card Q ^ (univ.filter fun i => u i = v i).card

private theorem potential_sum (v : P → Q) (label : J → P → Q)
    (inj : Function.Injective label) :
    ∑ j, potential (label j) v ≤ (2 * Fintype.card Q) ^ Fintype.card P := by
  calc
    _ = ∑ u ∈ univ.image label, potential u v := (sum_image inj.injOn).symm
    _ ≤ ∑ u, potential u v := sum_le_sum_of_subset (subset_univ _)
    _ = ∏ i, ∑ t, if t = v i then Fintype.card Q else 1 := by
        rw [Fintype.prod_sum]
        refine sum_congr rfl fun u _ => ?_
        rw [← prod_filter, prod_const, potential]
    _ ≤ ∏ _i : P, 2 * Fintype.card Q := by
        refine prod_le_prod fun i _ => ?_
        calc
          _ ≤ ∑ t, (if t = v i then Fintype.card Q else 0) + ∑ _t : Q, 1 := by
              rw [← sum_add_distrib]
              exact sum_le_sum fun t _ => by split <;> omega
          _ = _ := by simp [two_mul]
    _ = _ := by simp

private theorem packing (b : ℕ) (hb : 1 ≤ b) (q : Fintype.card Q = 2^(8*b))
    (size : 2^(4*b*(Fintype.card P)) ≤ Fintype.card J)
    (label : J → P → Q) (inj : Function.Injective label)
    (d : ℕ) (hd : d ≤ 2^(b*(Fintype.card P))) :
    ∃ f : Fin d → J, ∀ i j, i ≠ j →
      (Fintype.card P) ≤ 4 * (univ.filter fun x => label (f i) x ≠ label (f j) x).card := by
  induction d with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ d ih =>
    have db : d ≤ 2^(b*(Fintype.card P)) := (Nat.le_succ _).trans hd
    obtain ⟨f,hf⟩ := ih db
    have : Nonempty J := card_pos_iff.mp (lt_of_lt_of_le (by positivity) size)
    have k :
        (∑ j, ∑ i, potential (label j) (label (f i))) ≤
        ∑ _j : J, 2 ^ (6*b*(Fintype.card P)) := by
      calc
        _ ≤ d * (2 * Fintype.card Q)^(Fintype.card P) := by
            rw [sum_comm]
            apply (sum_le_sum fun i _ => potential_sum (label (f i)) label inj).trans
            simp
        _ ≤ 2^(b*(Fintype.card P)) * (2 * 2^(8*b))^(Fintype.card P) := by rw [q]; gcongr
        _ ≤ 2^(4*b*(Fintype.card P)) * 2^(6*b*(Fintype.card P)) := by
            rw [← pow_succ', ← pow_mul, ← pow_add, ← pow_add]
            apply Nat.pow_le_pow_right (by decide)
            nlinarith
        _ ≤ _ := by rw [sum_const, card_univ, smul_eq_mul]; gcongr
    obtain ⟨j,-,hj⟩ := exists_le_of_sum_le univ_nonempty k
    have t (i : Fin d) :
        (Fintype.card P) ≤ 4 * (univ.filter fun x => label j x ≠ label (f i) x).card := by
      have p : potential (label j) (label (f i)) ≤ 2 ^ (6*b*(Fintype.card P)) :=
        (single_le_sum (fun i _ => Nat.zero_le (potential (label j) (label (f i)))) (mem_univ i)).trans hj
      rw [potential, q, ← pow_mul, pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))] at p
      have c := card_filter_add_card_filter_not (s := univ) (fun x => label j x = label (f i) x)
      rw [card_univ] at c
      simp only [Ne]
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*b by positivity)
      linarith [congrArg (b * ·) c]
    refine ⟨Fin.cons j f, ?_⟩
    intro u v
    cases u using Fin.cases <;> cases v using Fin.cases
    · simp
    · intro _; simpa using t _
    · rename_i i; intro _; simpa [eq_comm] using t i
    · simpa using hf _ _

omit [DecidableEq P] in
private theorem permCount (b : ℕ) (q : Fintype.card Q = 2^(8*b))
    (j : (Fintype.card P) = Fintype.card J * Fintype.card Q) [DecidableEq J] :
    2^(4*b*(Fintype.card P)) ≤ Fintype.card (J → Equiv.Perm Q) := by
  rw [card_fun, card_perm, j, mul_comm (Fintype.card J), ← mul_assoc, pow_mul]
  apply Nat.pow_le_pow_left
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul, show 4*b*Fintype.card Q*2 = (8*b)*Fintype.card Q by ring,
    pow_mul, ← q]
  exact factorial_sq _

private def decode (e : P ≃ J × Q) (f : J → Equiv.Perm Q) : Equiv.Perm P where
  toFun x := e.symm ((e x).1, f (e x).1 (e x).2)
  invFun x := e.symm ((e x).1, (f (e x).1).symm (e x).2)
  left_inv x := by simp
  right_inv x := by simp

end Packing

abbrev Label (n : ℕ) := Fin (nbits n) → ZMod 2

theorem card_label (n) : Fintype.card (Label n) = 2^(8*bits n) := by
  unfold Label
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, nbits]

private theorem layoutOfBlocks (n g h J : ℕ) (hh : 10^16 ≤ h) (hn : 64*h ≤ n)
    (e : Slots g h ≃ Fin J × Label n) :
    Nonempty (Layout n g h (2^(bits n * Fintype.card (Slots g h)))) := by
  let lab (f : Fin J → Equiv.Perm (Label n)) (x : Slots g h) :=
    f (e x).1 (e x).2
  have inj : Function.Injective lab := by
    intro f g eq
    refine funext fun i => Equiv.ext fun y => ?_
    simpa [lab] using congrFun eq (e.symm (i,y))
  have j := (card_congr e).trans (card_prod _ _)
  obtain ⟨f, hf⟩ := packing (bits n) (by unfold bits; omega) (card_label n)
    (permCount (bits n) (card_label n) j) lab inj _ le_rfl
  refine ⟨⟨hh, hn, rfl, (decode e <| f ·), (lab <| f ·),
    (fun x z => e.symm ((e x).1,z)), fun _ _ => rfl, ?_⟩⟩
  intro a b ne
  simpa [decode,lab] using hf a b ne

theorem exists_layout (n h : ℕ) (hh : 10^16 ≤ h) (hn : 64*h ≤ n) (D₀ : ℕ) :
    ∃ g D : ℕ, 0 < g ∧ max D₀ 2 ≤ D ∧ Nonempty (Layout n g h D) := by
  let t := max D₀ 2
  let g := t * Fintype.card (Label n)
  have gt : t ≤ g := Nat.le_mul_of_pos_right _ card_pos
  have e : Fintype.card (Slots g h) = Fintype.card (Fin (t*h) × Label n) := by
    simp [Slots, g, mul_right_comm]
  refine ⟨g, _, lt_of_lt_of_le (by dsimp [t]; omega) gt, ?_,
    layoutOfBlocks n g h (t*h) hh hn (equivOfCardEq e)⟩
  apply le_trans gt
  apply le_trans _ Nat.lt_two_pow_self.le
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by unfold bits; omega))
  rw [card_prod, Fintype.card_fin, Fintype.card_fin]
  exact Nat.le_mul_of_pos_right _ (by omega)

variable {n g h D : ℕ}

def selected (s : Select g h) : Finset (Slots g h) :=
  univ.filter fun i => s i.1 = i.2

theorem mem_selected (s : Select g h) (x) : x ∈ selected s ↔ s x.1 = x.2 := by
  simp [selected]

theorem sum_selected {M : Type*} [AddCommMonoid M] (s : Select g h)
    (f : Slots g h → M) :
    ∑ x ∈ selected s, f x = ∑ i, f (i, s i) := by
  simp [selected, sum_filter, sum_prod_type]

abbrev Positions (g h : ℕ) := Fin (count g h)

def sides : Slots g h ⊕ Slots g h ≃ Positions g h :=
  equivOfCardEq (by simp [Positions, count, two_mul])

def flipSelected (s : Select g h) (p : Equiv.Perm (Slots g h)) :
    Slots g h ⊕ Slots g h → Slots g h ⊕ Slots g h
  | .inl x => if x ∈ selected s then .inr (p x) else .inl x
  | .inr y => if p.symm y ∈ selected s then .inl (p.symm y) else .inr y

theorem flipSelected_involutive (s : Select g h) (p) :
    Function.Involutive (flipSelected s p) := by
  rintro (x|y)
  · by_cases x ∈ selected s <;> simp [flipSelected, *]
  · by_cases p.symm y ∈ selected s <;> simp [flipSelected, *]

namespace Layout

variable (L : Layout n g h D)

def finalPerm (s : Select g h) (i : Fin D) : Equiv.Perm (Positions g h) :=
  sides.symm.trans
    (((flipSelected_involutive s (L.slotPerm i)).toPerm _).trans sides)

theorem finalPerm_sides (s i z) :
    L.finalPerm s i (sides z) = sides (flipSelected s (L.slotPerm i) z) := by
  simp [finalPerm, Function.Involutive.toPerm]

theorem offdiag (s) {u v} (ne : u ≠ v) :
    {i | L.finalPerm s i u = v} = ∅ ∨
      ∃ x ∈ selected s, ∃ y, {i | L.finalPerm s i u = v} = {i | L.slotPerm i x = y} := by
  obtain ⟨a,rfl⟩ := sides.surjective u
  obtain ⟨b,rfl⟩ := sides.surjective v
  simp only [finalPerm_sides, Equiv.apply_eq_iff_eq]
  have t (x y i) :
      flipSelected s (L.slotPerm i) (.inl x) = .inr y ↔
        x ∈ selected s ∧ L.slotPerm i x = y := by by_cases x ∈ selected s <;> simp [flipSelected, *]
  rcases a with x|y <;> rcases b with x'|y'
  · left
    have : x ≠ x' := fun e => ne (by rw [e])
    ext i
    by_cases x ∈ selected s <;> simp [flipSelected, *]
  · simp_rw [t]
    by_cases hx : x ∈ selected s
    · exact Or.inr ⟨x,hx,y', by simp [hx]⟩
    · left; simp [hx]
  · have k (i) : flipSelected s (L.slotPerm i) (.inr y) = .inl x' ↔
        x' ∈ selected s ∧ L.slotPerm i x' = y := by
      rw [← t, ← (flipSelected_involutive s (L.slotPerm i)).injective.eq_iff, flipSelected_involutive]
      exact eq_comm
    simp_rw [k]
    by_cases hx : x' ∈ selected s
    · exact Or.inr ⟨x',hx,y, by simp [hx]⟩
    · left; simp [hx]
  · left
    have : y ≠ y' := fun e => ne (by rw [e])
    ext i
    by_cases (L.slotPerm i).symm y ∈ selected s <;> simp [flipSelected, *]

end Layout

theorem count_pos (g h : ℕ) [NeZero g] [NeZero h] : 2 ≤ count g h := by
  unfold count
  exact Nat.le_mul_of_pos_right _ card_pos

theorem Layout.bits_ge (L : Layout n g h D) : h ≤ bits n := by
  have := L.plenty
  unfold bits
  omega

theorem bits_le (n : ℕ) : 64 * bits n ≤ n := by unfold bits; omega

theorem Layout.bits_lower (L : Layout n g h D) : n ≤ 128 * bits n := by
  have := L.plenty
  have := L.large
  unfold bits
  omega

end Conjectures.Bsd.SeedC05.Permutations

end P14Layout

section P14SlotWidth

namespace Conjectures.Bsd.SeedC05.Permutations
open scoped BigOperators
open Real PermCharge

open Finset
variable {n g h D : ℕ}

abbrev Board (n g h : ℕ) := Slots g h × Fin n → ZMod 2

variable (L : Layout n g h D) (x y : Board n g h)

def rawSlot (p : (Slots g h)) (i : Fin D) : ℝ :=
  ∑ t, signVal (x (p,t)) * signVal (y (L.slotPerm i p,t))

def slot (p : (Slots g h)) (i : Fin D) : ℝ :=
  rawSlot L x y p i / (√((count g h : ℝ)) * √n)

def diffCount (p q : (Slots g h)) :=
  (univ.filter fun t => y (p,t) ≠ y (q,t)).card

theorem expect_pair {J : Type} [Fintype J] (e : J ≃ J) (f : J → ℝ) :
    (𝔼 z, f z) = 𝔼 z, (f z + f (e z))/2 := by
  rw [← expect_div, expect_add_distrib,
    Fintype.expect_equiv e (fun z => f (e z)) f (fun _ => rfl)]
  ring

theorem expect_power_diff {p q : (Slots g h)} (ne : p ≠ q) :
    (𝔼 y : Board n g h, (1/2 : ℝ) ^ diffCount y p q) = (3/4)^n := by
  let f (z : Board n g h) t : ℝ := if z (p,t) ≠ z (q,t) then 1/2 else 1
  have step (s : Finset (Fin n)) :
      (𝔼 z, ∏ t ∈ s, f z t) = (3/4)^s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert t s ht ih =>
      let flip : Board n g h := fun k => if k = (p,t) then 1 else 0
      rw [expect_pair (Equiv.addRight flip), card_insert_of_notMem ht,
        pow_succ', ← ih, mul_expect]
      refine expect_congr rfl fun z _ => ?_
      have st : ∏ i ∈ s, f (z+flip) i = ∏ i ∈ s, f z i :=
        prod_congr rfl fun i hi => by
          simp [f, flip, ne_of_mem_of_not_mem hi ht]
      have sf : f z t + f (z+flip) t = 3/2 := by
        rcases eq_zero_or_one (z (p,t)) with a|a <;>
          rcases eq_zero_or_one (z (q,t)) with b|b <;>
          norm_num [f, flip, a, b, ne.symm, show (1:ZMod 2)+1 = 0 by decide]
      rw [prod_insert ht, prod_insert ht, Equiv.coe_addRight, st, ← add_mul, sf]
      ring
  simpa only [f, ← prod_filter, prod_const, diffCount, card_univ, Fintype.card_fin] using step univ

def loss (p q : (Slots g h)) : ℝ :=
  if p = q then 0 else 2 ^ bits n * (1/2)^diffCount y p q

theorem loss_nonneg (p q) : 0 ≤ loss y p q := by
  unfold loss
  split <;> positivity

def debt (p : (Slots g h)) : ℝ :=
  ∑ a, ∑ b, loss y (L.read p a) (L.read p b)

theorem debt_nonneg (p : (Slots g h)) : 0 ≤ debt L y p :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => loss_nonneg ..

theorem debt_ge (p : (Slots g h)) (i j) :
    loss y (L.slotPerm i p) (L.slotPerm j p) ≤ debt L y p := by
  rw [← L.spec, ← L.spec]
  unfold debt
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => loss_nonneg ..)
    (mem_univ (L.label i p)))
  exact single_le_sum (fun _ _ => loss_nonneg _ _ _) (mem_univ (L.label j p))

set_option maxRecDepth 8192 in
theorem debt_expect (p : (Slots g h)) : (𝔼 y, debt L y p) ≤ 1/16 := by
  have k (s t : (Slots g h)) : (𝔼 y : Board n g h, loss y s t) ≤ 2 ^ bits n * (3/4)^n := by
    by_cases e : s = t
    · simp [loss,e]; positivity
    · simp only [loss, ite_eq_right e, ← mul_expect, expect_power_diff e]
      exact le_rfl
  have c : Fintype.card (Fin (nbits n) → ZMod 2) = 2^(8 * bits n) := card_label n
  simp only [debt, expect_sum_comm]
  apply (sum_le_sum fun a _ => sum_le_sum fun b _ => k _ _).trans
  simp only [sum_const, card_univ, c, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ 2^(8*bits n) * (2^(8*bits n) * (2^bits n * (3/4)^(64*bits n))) := by
        have pwr : (3/4:ℝ)^n ≤ (3/4)^(64*bits n) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (bits_le n)
        gcongr
    _ = (2^17*(3/4)^64 : ℝ) ^ bits n := by
        rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]
        congr 1; ring
    _ ≤ (1/16 : ℝ) ^ bits n := by gcongr; norm_num
    _ ≤ 1/16 := by
        have b : 1 ≤ bits n := le_trans (by have := L.large; omega) L.bits_ge
        simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num) b

theorem debt_local (p : (Slots g h)) (i j) :
    (if L.slotPerm i p = L.slotPerm j p then 0 else (bits n:ℝ)) ≤
      diffCount y (L.slotPerm i p) (L.slotPerm j p) + bits n * debt L y p := by
  have dp := debt_nonneg L y p
  split
  · positivity
  · rename_i ne
    rcases le_total (bits n) (diffCount y (L.slotPerm i p) (L.slotPerm j p)) with ge|lt
    · exact le_add_of_le_of_nonneg (by exact_mod_cast ge) (by positivity)
    · apply le_add_of_nonneg_of_le (by positivity)
      apply le_mul_of_one_le_right (by positivity)
      refine le_trans ?_ (debt_ge L y p i j)
      rw [loss, ite_eq_right ne, one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
        one_mul]
      gcongr; norm_num

def probes (z : (Slots g h) × Fin n) (i : Fin D) : ZMod 2 := y (L.slotPerm i z.1,z.2)

theorem separates (good : ∑ p, debt L y p ≤ ((Fintype.card (Slots g h) : ℝ))/8) :
    Discrete.Separates (probes L y) univ
      (1/1024 * Fintype.card ((Slots g h) × Fin n)) := by
  intro i j ne
  have ct :
      (univ.filter fun z => probes L y z i ≠ probes L y z j).card =
        ∑ p, diffCount y (L.slotPerm i p) (L.slotPerm j p) := by
    simp_rw [diffCount, card_filter, Fintype.sum_prod_type, probes]
    rfl
  rw [ct, Fintype.card_prod, Fintype.card_fin]
  push_cast
  have loc (p) :
      (if L.slotPerm i p ≠ L.slotPerm j p then (bits n:ℝ) else 0) ≤
        diffCount y (L.slotPerm i p) (L.slotPerm j p) + bits n * debt L y p := by
    simpa using debt_local L y p i j
  have hs := sum_le_sum (s := univ) fun p _ => loc p
  rw [← sum_filter, sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at hs
  have f := (Nat.cast_le (α := ℝ)).mpr (L.far ne)
  have b := (Nat.cast_le (α := ℝ)).mpr L.bits_lower
  push_cast at f b
  have nz : (0:ℝ) ≤ bits n := by positivity
  linarith [mul_le_mul_of_nonneg_left b (show 0 ≤ ((Fintype.card (Slots g h) : ℝ)) by positivity),
    mul_le_mul_of_nonneg_left good nz, mul_le_mul_of_nonneg_right f nz]

variable [NeZero n] [NeZero g] [NeZero h]
variable {W : (Fin D → ℝ) → ℝ}

theorem slot_scale :
    (√((count g h : ℝ)) * √n) • ∑ p, slot L x y p =
      ∑ z, signVal (x z) • signVec (probes L y z) := by
  have fp : 0 < count g h := NeZero.pos _
  have np : 0 < n := NeZero.pos _
  rw [smul_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro p _
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, slot]
  rw [mul_div_cancel₀ _ (by positivity)]
  rfl

theorem width_slot_single (hw : Discrete.Width W) (a : Fin D → ZMod 2)
    (good : ∑ p, debt L y p ≤ ((Fintype.card (Slots g h) : ℝ))/8) :
    2 * (W (signVec a) / 10^10) ≤
      𝔼 x, W (∑ p, slot L x y p) := by
  have fp : 0 < count g h := NeZero.pos _
  have np : 0 < n := NeZero.pos _
  have q := hw.compare (by norm_num) (by norm_num) (separates L y good) a
  apply le_of_mul_le_mul_left _ (show 0 < √((count g h : ℝ)) * √n by positivity)
  rw [mul_expect]
  have scale (x) :
      √((count g h : ℝ)) * √n * W (∑ p, slot L x y p) =
        W (∑ z, signVal (x z) • signVec (probes L y z)) := by
    rw [← slot_scale, hw.smul, abs_of_pos (by positivity)]
  simp_rw [scale]
  refine le_trans ?_ q
  have e : √((count g h : ℝ)) * √n ≤ 2 * √(Fintype.card ((Slots g h) × Fin n)) := by
    rw [Fintype.card_prod, Fintype.card_fin, count, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    rw [← sqrt_mul (by positivity), mul_assoc, sqrt_mul (by positivity : (0:ℝ) ≤ 2)]
    gcongr
    exact sqrt_le_iff.mpr (by norm_num)
  have wa := hw.nonneg (signVec a)
  linarith [mul_le_mul_of_nonneg_right e wa,
    mul_nonneg wa (sqrt_nonneg (Fintype.card ((Slots g h) × Fin n) : ℝ))]

theorem width_slot (hw : Discrete.Width W) (a : Fin D → ZMod 2) :
    W (signVec a) / 10^10 ≤ 𝔼 y, 𝔼 x, W (∑ p, slot L x y p) := by
  let c := W (signVec a) / 10^10
  have cp : 0 ≤ c := div_nonneg (hw.nonneg _) (by positivity)
  have rp : 0 < ((Fintype.card (Slots g h) : ℝ)) := by exact_mod_cast Fintype.card_pos
  have hbound (y) : ((Fintype.card (Slots g h) : ℝ)) * (2*c) ≤
      ((Fintype.card (Slots g h) : ℝ)) * (𝔼 x, W (∑ p, slot L x y p)) + (∑ p, debt L y p) * (16*c) := by
    by_cases good : ∑ p, debt L y p ≤ ((Fintype.card (Slots g h) : ℝ))/8
    · exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_left (width_slot_single L y hw a good) rp.le)
        (mul_nonneg (sum_nonneg fun _ _ => debt_nonneg ..) (by positivity))
    · apply le_add_of_nonneg_of_le (mul_nonneg rp.le (expect_nonneg fun _ _ => hw.nonneg _))
      linarith [mul_le_mul_of_nonneg_right (not_le.mp good).le cp]
  have q := expect_le_expect (s := univ) fun y _ => hbound y
  rw [expect_const univ_nonempty, expect_add_distrib, ← mul_expect,
      ← expect_mul, expect_sum_comm] at q
  have d := sum_le_sum (s := univ) fun p _ => debt_expect L p
  rw [sum_const, card_univ, nsmul_eq_mul] at d
  apply le_of_mul_le_mul_left _ rp
  change ((Fintype.card (Slots g h) : ℝ)) * c ≤ _
  linarith [mul_le_mul_of_nonneg_right d cp]

omit [NeZero n] [NeZero g] [NeZero h]

def fullCharge (s : Select g h) (z : Fin n → Signs (Positions g h)) (i : Fin D) : ℝ :=
  pooled (L.finalPerm s i) z / √n

def restrict (z : Fin n → Signs (Positions g h)) : Board n g h × Board n g h :=
  (fun p => (z p.2).1 (sides (.inl p.1)), fun p => (z p.2).2 (sides (.inr p.1)))

theorem expect_uniform {J K : Type} [Fintype J] [Fintype K] [Nonempty J] [AddGroup K]
    (f : J → K) (h : ∀ d : K, ∃ e : J ≃ J, ∀ x, f (e x) = f x + d) (r : K → ℝ) :
    (𝔼 x, r (f x)) = 𝔼 k, r k := by
  calc
    _ = 𝔼 d, 𝔼 x, r (f x + d) := by
      have step (d) : (𝔼 x, r (f x + d)) = 𝔼 x, r (f x) := by
        obtain ⟨e,he⟩ := h d
        exact Fintype.expect_equiv e _ _ fun x => congrArg r (he x).symm
      simp_rw [step]
      rw [expect_const univ_nonempty]
    _ = _ := by
      rw [expect_comm]
      have step (x) : (𝔼 d, r (f x + d)) = 𝔼 k, r k :=
        Fintype.expect_equiv (Equiv.addLeft (f x)) _ _ fun _ => rfl
      simp_rw [step]
      rw [expect_const univ_nonempty]

theorem expect_restrict (r : Board n g h → Board n g h → ℝ) :
    (𝔼 z, r (restrict z).1 (restrict z).2) = 𝔼 y, 𝔼 x, r x y := by
  conv_rhs => rw [expect_comm, ← expect_product', univ_product_univ]
  refine expect_uniform restrict ?_ (fun d => r d.1 d.2)
  intro d
  let v : Fin n → Signs (Positions g h) := fun t =>
    (fun i => Sum.elim (fun p => d.1 (p,t)) 0 (sides.symm i),
     fun i => Sum.elim 0 (fun p => d.2 (p,t)) (sides.symm i))
  exact ⟨Equiv.addRight v, fun z => by ext <;> simp [restrict,v]⟩

def term (s : Select g h) (z : Fin n → Signs (Positions g h)) (i : Fin D) (k : (Positions g h)) : ℝ :=
  (∑ t, signVal ((z t).1 k) * signVal ((z t).2 (L.finalPerm s i k))) / (√((count g h : ℝ)) * √n)

theorem fullCharge_eq (s z i) :
    fullCharge L s z i = ∑ k, term L s z i k := by
  unfold fullCharge pooled single PermCharge.slope term
  simp only [Positions, Fintype.card_fin, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm, mul_assoc, mul_inv]

def toggle (s : Select g h) : Fin n → Signs (Positions g h) :=
  fun _ => (fun k => Sum.elim (fun p => if p ∈ selected s then 0 else 1)
    (fun _ => 1) (sides.symm k), 0)

theorem term_toggle (s z i k) :
    term L s (z + toggle s) i (sides k) =
      signVal (Sum.elim (fun p => if p ∈ selected s then 0 else 1) (fun _ => 1) k)
        * term L s z i (sides k) := by
  unfold term
  rw [← mul_div_assoc, mul_sum]
  refine congrArg (· / _) (sum_congr rfl fun t _ => ?_)
  simp [toggle, signVal_add]
  ring

theorem charge_toggle (s) (z : Fin n → Signs (Positions g h)) :
    fullCharge L s z + fullCharge L s (z + toggle s) =
      (2:ℝ) • ∑ p ∈ selected s, slot L (restrict z).1 (restrict z).2 p := by
  ext i
  rw [Pi.add_apply, fullCharge_eq, fullCharge_eq, ← sum_add_distrib,
      ← Equiv.sum_comp sides, Fintype.sum_sum_type]
  simp_rw [term_toggle]
  simp only [Sum.elim_inl, Sum.elim_inr, signVal_one, neg_one_mul, add_neg_cancel, sum_const_zero, add_zero, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [mul_sum]
  conv_rhs =>
    rw [show selected s = univ.filter (· ∈ selected s) by ext; simp, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p ∈ selected s
  · rw [ite_eq_left hp, ite_eq_left hp, signVal_zero, one_mul, ← two_mul]
    simp [term,slot,rawSlot,restrict,L.finalPerm_sides,flipSelected,hp]
  · simp [hp]

theorem width_full (hw : Discrete.Width W) (s) :
    (𝔼 y, 𝔼 x, W (∑ p ∈ selected s, slot L x y p)) ≤
      𝔼 z, W (fullCharge L s z) := by
  rw [← expect_restrict (fun x y => W (∑ p ∈ selected s, slot L x y p))]
  conv_rhs => rw [expect_pair (Equiv.addRight (toggle s))]
  apply expect_le_expect
  intro z _
  have h := hw.add (fullCharge L s z) (fullCharge L s (z + toggle s))
  rw [charge_toggle, hw.smul, abs_of_pos (by norm_num)] at h
  exact (le_div_iff₀' (by norm_num)).mpr h

end Conjectures.Bsd.SeedC05.Permutations

end P14SlotWidth

end

/-
Adapted from OpenAI, openai/math, Apache-2.0.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory
BSD/RADCOM/C05/Perm/Signs.lean
BSD/RADCOM/C05/Perm/ChargeMoment.lean
BSD/RADCOM/C05/Perm/Discrete.lean
BSD/RADCOM/C05/Perm/DiscreteCompare.lean
BSD/RADCOM/C05/Perm/Layout.lean
BSD/RADCOM/C05/Perm/SlotWidth.lean
This version uses the verified BSD definitions and replaces project operators and tactics
with explicit terms and proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
