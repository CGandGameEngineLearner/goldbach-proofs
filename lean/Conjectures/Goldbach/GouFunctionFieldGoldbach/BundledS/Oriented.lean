import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPAffine
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPCoordinates
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPTheta

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPTraces
section
-- Adapted from DswStepPerturbedSawinSum/Traces by @xiao-qiu-qiu 10423e4295.

/- DirectSum -/
section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Grid
open Descent Table Fibre

variable {p b a r d : ℕ} [Fact p.Prime] [NeZero b]
variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J] [DecidableEq A] [DecidableEq J]
variable (σ : Perm A) (τ : Perm J)

def ratio (p b : ℕ) [Fact p.Prime] :=
  (1 - ((p^b:ℕ) : ℂ_[p]) • Equiv.Perm.permMatrix ℂ_[p] (Equiv.prodCongr σ τ)).det /
    (1 - ((p^b:ℕ) : ℂ_[p]) • τ.permMatrix ℂ_[p]).det

def diagTerm (c : A → B → Option J → Bar p) (β : J → Bar p) (k : Terms b A B J) :=
  coeff c k * columnTrace σ τ (p^b) (fun j => teichLift p (β j)) (colW p k) *
    (∏ l, rowTrace σ p b (fun i => affW p k i l))

def independent (b : ℕ) [NeZero b] (c : A → B → Option J → Bar p) (β : J → Bar p) :=
  (∑' k : Terms b A B J, diagTerm σ τ c β k) / (scale A B (p^b):ℂ_[p])

def circle (b : ℕ) [NeZero b] (c : A → B → Option J → Bar p) (β : J → Bar p) :=
  ratio σ τ p b * independent σ τ b c β

def ySign (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] (σ : Perm A)
    (R : Type) [CommRing R] :=
  ((-1:R) ^ Fintype.card A * ((Perm.sign σ:ℤ):R)) ^ Fintype.card B

variable [Nonempty A] {β : J → Bar p}

theorem diag_eq (ht : invariant τ (p^b) β) (hβ : ∀ j, β j ≠ 0)
    (c : A → B → Option J → Bar p) (k : Terms b A B J) :
    (Fintype.card (Pts σ τ b β) : ℂ_[p]) * diagTerm σ τ c β k =
      ySign A B σ ℂ_[p] *
        (coeff c k * torusSum σ τ b β (colW p k) * affineSum (p:=p) σ b (affW p k)) := by
  have he : (Fintype.card (Pts σ τ b β) : ℂ_[p]) *
      columnTrace σ τ (p^b) (fun j => teichLift p (β j)) (colW p k) =
        torusSum σ τ b β (colW p k) := column_sum σ τ ht hβ _
  rw [diagTerm,all_rows σ (affW p k),← he,ySign,affineSum]
  ring

lemma pts_ne (ht : invariant τ (p^b) β) (hβ : ∀ j, β j ≠ 0) :
    (Fintype.card (Pts σ τ b β) : ℂ_[p]) ≠ 0 := by
  have _ := points_ex σ τ (Classical.arbitrary A) (NeZero.pos b) ht hβ
  exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

lemma scale_ne (p b : ℕ) [Fact p.Prime] (A B : Type) [Fintype A] [Fintype B] :
    (scale A B (p^b):ℂ_[p]) ≠ 0 := by
  have hp := (Fact.out : p.Prime).pos
  exact Nat.cast_ne_zero.mpr (by unfold scale; positivity)

variable {τ : Perm (Fin (a+1))} {α β : Fin (a+1) → Bar p}

set_option maxHeartbeats 1200000 in
theorem diagonal_hasSum (hp : 2 ≤ p) (hi : Function.Injective α)
    (hα : invariant τ (p^b) α) (ht : invariant τ (p^b) β) (hβ : ∀ j, β j ≠ 0) :
    HasSum (diagTerm (b:=b) σ τ (fun _ => Marked.matrix α) β)
     ((Fintype.card (Pts σ τ b β):ℂ_[p])⁻¹ *
        (ySign A (Fin a) σ ℂ_[p] *
          ((words σ b α β).card * (scale A (Fin a) (p^b):ℂ_[p])))) := by
  refine (((expansion σ hp hi hα β).mul_left _).mul_left _).congr_fun fun k => ?_
  rw [← diag_eq σ τ ht hβ,inv_mul_cancel_left₀ (pts_ne σ τ ht hβ)]

set_option maxHeartbeats 1400000 in
theorem circle_words (hp : 2 ≤ p) (hi : Function.Injective α)
    (hα : invariant τ (p^b) α) (ht : invariant τ (p^b) β) (hβ : ∀ j, β j ≠ 0) :
    circle σ τ b (fun _ => Marked.matrix α) β =
      Silent.orientation σ τ ℂ_[p] * ySign A (Fin a) σ ℂ_[p] * (words σ b α β).card := by
  have hq := scale_ne p b A (Fin a)
  have hc := pts_ne σ τ ht hβ
  have hd : ratio σ τ p b =
      Silent.orientation σ τ ℂ_[p] * Fintype.card (Pts σ τ b β) :=
    Silent.det_ratio σ τ ht hβ
  rw [circle,independent,hd,(diagonal_hasSum σ hp hi hα ht hβ).tsum_eq]
  field_simp

end GpFruit.Grid

namespace GpFruit.Marked
open Descent Table Fibre Grid

variable {p b a r d k j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (a+1))} {α β : Fin (a+1) → Bar p}

def parity (a r d : ℕ) := (r-1)*(a+1) + r*a + (r-d)

def twist (τ : Perm (Fin (a+1))) (r : ℕ) (R : Type) [CommRing R] :=
  ((Perm.sign τ : ℤ) : R) ^ (r-1)

lemma sign_square {R : Type} [CommRing R] (u : ℤˣ) : ((u:ℤ):R) * (u:ℤ) = 1 := by
  rcases Int.units_eq_one_or u with h|h <;> simp [h]

lemma self_pow {R : Type} [CommRing R] {z : R} (hz : z*z = 1) (k : ℕ) :
    z^k * z^k = 1 := by rw [← mul_pow,hz,one_pow]

lemma orient_simplify {R : Type} [CommRing R] {A : Type} [Fintype A] [DecidableEq A]
    (σ : Perm A) (τ : Perm (Fin (a+1))) :
    Silent.orientation σ τ R * ySign A (Fin a) σ R =
    (-1:R)^((Fintype.card A-1)*(a+1)+Fintype.card A*a) *
      ((Perm.sign σ:ℤ):R) * twist τ (Fintype.card A) R := by
  simp only [Silent.orientation,ySign,twist,Fintype.card_fin,mul_pow,
    pow_add (-1:R) ((Fintype.card A-1)*(a+1)) (Fintype.card A*a),
    pow_mul (-1:R),pow_succ ((Perm.sign σ:ℤ):R)]
  have he := self_pow (sign_square (R:=R) (Perm.sign σ)) a
  linear_combination ((-1:R)^(Fintype.card A-1))^(a+1) *
    ((-1:R)^Fintype.card A)^a * ((Perm.sign σ:ℤ):R) * ((Perm.sign τ:ℤ):R)^(Fintype.card A-1) * he

lemma orient_rows {R : Type} [CommRing R] (hd : d ≤ r) (σ : Perm (Fin d))
    (ρ : Perm (Fin (r-d))) (τ : Perm (Fin (a+1))) :
    ((-1:R)^parity a r d * twist τ r R) *
        (((Perm.sign σ:ℤ):R) *
          (Silent.orientation (Equiv.sumCongr σ ρ) τ R *
            ySign _ (Fin a) (Equiv.sumCongr σ ρ) R)) =
      (-1:R)^(r-d) * ((Perm.sign ρ:ℤ):R) := by
  rw [orient_simplify,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
    Nat.add_sub_of_le hd,Perm.sign_sumCongr,Units.val_mul,Int.cast_mul,parity,pow_add]
  have he : twist τ r R * twist τ r R = 1 := self_pow (sign_square _) _
  have hf := self_pow (show (-1:R) * (-1) = 1 by simp) ((r-1)*(a+1)+r*a)
  calc
    _ = ((-1:R)^((r-1)*(a+1)+r*a) * (-1:R)^((r-1)*(a+1)+r*a)) *
        (twist τ r R * twist τ r R) * (((Perm.sign σ:ℤ):R) * (Perm.sign σ:ℤ)) *
        ((-1:R)^(r-d) * ((Perm.sign ρ:ℤ):R)) := by ring
    _ = _ := by rw [hf,he,sign_square,one_mul,one_mul,one_mul]

def projected (b r d : ℕ) [NeZero b] (τ : Perm (Fin (a+1))) (α β : Fin (a+1) → Bar p) :=
  (∑ σ : Perm (Fin d), ∑ ρ : Perm (Fin (r-d)), ((Perm.sign σ:ℤ):ℂ_[p]) *
    circle (Equiv.sumCongr σ ρ) τ b (fun _ => matrix α) β) / (multiple r d : ℂ_[p])

theorem multiple_ne (p r d : ℕ) [Fact p.Prime] : (multiple r d : ℂ_[p]) ≠ 0 := by
  have h₁ := Nat.factorial_pos d
  have h₂ := Nat.factorial_pos (r-d)
  rw [multiple,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr h₁.ne') (Nat.cast_ne_zero.mpr h₂.ne')

set_option maxHeartbeats 1500000 in
theorem projected_words (hp : 2 ≤ p) (hd : d ≤ r) (hd₀ : d < r)
    (hb : Based τ α β b) :
    ((-1:ℂ_[p])^parity a r d * twist τ r ℂ_[p]) *
      projected b r d τ α β = (wordSum r d b α β:ℂ_[p]) / (multiple r d:ℂ_[p]) := by
  let _ : NeZero (r-d) := ⟨by omega⟩
  obtain ⟨hi,ha,ht,hβ⟩ := hb
  rw [projected,← mul_div_assoc]
  congr 1
  simp only [wordSum,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_natCast,mul_sum]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun ρ _ => ?_
  rw [circle_words _ hp hi ha ht hβ,← mul_assoc ((Perm.sign σ:ℤ):ℂ_[p]),← mul_assoc,
    orient_rows hd]

theorem twist_pow {R : Type} [CommRing R] (τ : Perm (Fin (a+1))) (r j : ℕ) :
    twist (τ^j) r R = (twist τ r R)^j := by
  rw [twist,twist,map_pow,Units.val_pow_eq_pow_val,Int.cast_pow,← pow_mul,← pow_mul,
    Nat.mul_comm j]

end GpFruit.Marked
end
end

/- WordGrid -/
section
open Finset Equiv
open scoped Classical
noncomputable section
namespace GpFruit.Word

abbrev State (A B J : Type) := A → Raw.Index B J
abbrev Ink (A B J : Type) := A → Raw.Digit B J

variable {A B J : Type} {p b : ℕ}

def turn (σ : Perm A) (τ : Perm J) : Perm (State A B J) where
  toFun x i := ((x (σ i)).1, fun j => (x (σ i)).2 (τ j))
  invFun x i := ((x (σ.symm i)).1, fun j => (x (σ.symm i)).2 (τ.symm j))
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

def gridEquiv (b : ℕ) : (Fin b → Ink A B J) ≃ Grid.Terms b A B J where
  toFun k q := k q.1 q.2.2.1 (q.2.1, q.2.2.2)
  invFun k t i q := k (t, q.1, i, q.2)
  left_inv _ := rfl
  right_inv _ := rfl

def digit (p : ℕ) (a : J → Fin (p ^ b)) (t : ℕ) (j : J) :=
  (a j).val / p ^ t % p

lemma digit_sum (a : J → Fin (p ^ b)) : carrySum p b (digit p a) = Grid.digits a := by
  funext j
  have he (m : ℕ) : carrySum p m (digit p a) j = (a j).val % p ^ m := by
    induction m with
    | zero => simp [carrySum, Nat.mod_one]
    | succ m ih =>
      rw [carrySum_succ, pow_succ, Nat.mod_mul]
      exact congrArg (· + p ^ m * digit p a m j) ih
  exact (he b).trans (Nat.mod_eq_of_lt (a j).isLt)

lemma RawSteps.read_digit {wT T : ℕ → A → J → ℕ} {wY U : ℕ → A → B → ℕ}
    {d : ℕ → J → ℕ} (hp : 0 < p) (S : RawSteps p b wT wY T U d)
    {a : J → Fin (p ^ b)} (he : carrySum p b d = Grid.digits a) (t : ℕ) (ht : t < b) :
    d t = digit p a t := by
  funext j
  have h (n : ℕ) (hn : n ≤ b) (hl : t + 1 ≤ n) :
      carrySum p n d j % p ^ (t+1) = carrySum p (t+1) d j := by
    induction n, hl using Nat.le_induction with
    | base =>
      have P : RawSteps p (t+1) wT wY T U d := fun k hk => S k (hk.trans_le hn)
      exact Nat.mod_eq_of_lt (P.compose.digit j)
    | succ n hl ih =>
      have hd : p ^ (t+1) ∣ p ^ n * d n j := dvd_mul_of_dvd_left (pow_dvd_pow p hl) _
      rw [carrySum_succ, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]
      exact ih (Nat.le_of_succ_le hn)
  have P : RawSteps p t wT wY T U d := fun k hk => S k (hk.trans ht)
  have hh := h b le_rfl ht
  rw [he, Grid.digits, pow_succ, carrySum_succ] at hh
  rw [digit, ← Nat.mod_mul_right_div_self, hh]
  rw [Nat.add_mul_div_left _ _ (pow_pos hp t), Nat.div_eq_of_lt (P.compose.digit j), zero_add]

def part (k : Fin b → Ink A B J) (t : ℕ) : Ink A B J :=
  if h : t < b then k ⟨t, h⟩ else 0

lemma part_get (k : Fin b → Ink A B J) (t : Fin b) : part k t.val = k t := by
  simp [part, t.isLt]

variable [Fintype J] [Fintype B]

def cols (k : Fin b → Ink A B J) (t : ℕ) (i : A) (j : J) :=
  ∑ l, part k t i (l, some j)

def affs (k : Fin b → Ink A B J) (t : ℕ) (i : A) (l : B) :=
  ∑ j, part k t i (l, j)

lemma part_bound (k : Fin b → Ink A B J) (t : ℕ) : RowBound (cols k t) (affs k t) := by
  intro i
  unfold cols affs
  rw [sum_comm]
  refine sum_le_sum fun l _ => ?_
  rw [Fintype.sum_option]
  exact Nat.le_add_left _ _

omit [Fintype J] in
lemma cols_eq (k : Fin b → Ink A B J) :
    expansion p b (cols k) = Grid.colW p (gridEquiv b k) := by
  funext i j
  rw [expansion, ← Fin.sum_univ_eq_sum_range, Grid.colW]
  refine sum_congr rfl fun t _ => ?_
  rw [cols, part_get, mul_sum]
  rfl

omit [Fintype B] in
lemma affs_eq (k : Fin b → Ink A B J) :
    expansion p b (affs k) = Grid.affW p (gridEquiv b k) := by
  funext i l
  rw [expansion, ← Fin.sum_univ_eq_sum_range, Grid.affW]
  refine sum_congr rfl fun t _ => ?_
  rw [affs, part_get, mul_sum]
  rfl

def move (p : ℕ) (I : Finset J) (M : A → Finset B) (a : J → Fin (p ^ b))
    (t : ℕ) (k : Ink A B J) (y x : State A B J) : Prop :=
  ∀ i, Raw.valid I.card (M i) (y i) ∧ Raw.valid I.card (M i) (x i) ∧
    Raw.advances p (digit p a t) (x i) (y i) (k i)

variable {σ : Perm A} {τ : Perm J} {I : Finset J} {M : A → Finset B}
variable {a : J → Fin (p ^ b)} {x y : State A B J} {k : Fin b → Ink A B J}

lemma move_forward (hp : 0 < p) : Forward (move p I M a) := by
  intro t d y z x hy hz
  funext i
  refine Prod.ext (funext fun l => ?_) (funext fun j => ?_)
  · exact Nat.mul_left_cancel hp (((hy i).2.2.1 l).symm.trans ((hz i).2.2.1 l))
  · exact Nat.mul_left_cancel hp (Nat.add_right_cancel
      (((hy i).2.2.2 j).symm.trans ((hz i).2.2.2 j)))

def solution (σ : Perm A) (τ : Perm J) (p : ℕ) (M : A → Finset B)
    (a : J → Fin (p ^ b)) (k : Grid.Terms b A B J) (x : State A B J) : Prop :=
  (∀ i j, Grid.colW p k i j + (x i).2 j = p ^ b * (x (σ i)).2 (τ j) + (a j).val) ∧
  (∀ i l, Grid.affW p k i l + (x i).1 l = p ^ b * (x (σ i)).1 l) ∧
  ∀ i l, l ∉ M i → 0 < (x i).1 l

lemma Walk.solution (hp : 0 < p) (hb : 0 < b)
    (H : Walk (move p I M a) k (turn σ τ x) x) :
    solution σ τ p M a (gridEquiv b k) x := by
  obtain ⟨L, h0, hb', hL⟩ := H
  have G : RawLoop p b σ τ (cols k) (affs k) (fun t i => (L t i).2) (fun t i => (L t i).1)
      (digit p a) := by
    refine ⟨?_, by rw [hb', h0]; rfl, by rw [hb', h0]; rfl⟩
    intro t ht
    have ha (i : A) := (hL ⟨t, ht⟩ i).2.2
    refine ⟨fun j => Nat.mod_lt _ hp, ?_, ?_⟩
    · intro i j
      rw [cols, part, dite_eq_left ht]
      exact (ha i).2 j
    · intro i l
      rw [affs, part, dite_eq_left ht]
      exact (ha i).1 l
  have H := G.branch
  simp only [cols_eq, affs_eq, digit_sum, h0] at H
  refine ⟨H.torus, H.affine, fun i => ?_⟩
  rw [← h0]
  exact (hL ⟨0, hb⟩ i).2.1.1

variable [Fintype A]

lemma solution.unique {u : Grid.Terms b A B J} (hQ : 1 < p ^ b)
    (H : solution σ τ p M a u x) (G : solution σ τ p M a u y) : x = y := by
  let add (v : State A B J) (z : A × J) := (v z.1).2 z.2 + 1
  let w (z : A × J) := Grid.colW p u z.1 z.2 + p ^ b - ((a z.2).val + 1)
  have he (v : State A B J) (hv : solution σ τ p M a u v) (z : A × J) :
      w z + add v z = p ^ b * add v (Equiv.prodCongr σ τ z) := by
    change w z + add v z = p ^ b * ((v (σ z.1)).2 (τ z.2) + 1)
    rw [Nat.mul_succ]
    unfold w add
    have ha := (a z.2).isLt
    have e := hv.1 z.1 z.2
    omega
  have ht := Fiber.affine_solution_unique (Equiv.prodCongr σ τ) hQ (he x H) (he y G)
  funext i
  refine Prod.ext (funext fun l => ?_) (funext fun j => ?_)
  · exact congrFun (Fiber.affine_solution_unique σ hQ
      (w := fun i => Grid.affW p u i l) (e := fun i => (x i).1 l) (a := fun i => (y i).1 l)
      (fun i => H.2.1 i l) (fun i => G.2.1 i l)) i
  · exact Nat.add_right_cancel (congrFun ht (i, j))

lemma solution.walk [Nonempty A] (hp : 0 < p) (hQ : 1 < p ^ b)
    (hi : Layer (p ^ b) I (Grid.digits a))
    (H : solution σ τ p M a (gridEquiv b k) x) : Walk (move p I M a) k (turn σ τ x) x := by
  have S : Branch (p ^ b) σ τ (expansion p b (cols k)) (expansion p b (affs k))
      (fun i => (x i).2) (fun i => (x i).1) (Grid.digits a) := by
    rw [cols_eq, affs_eq]
    exact ⟨fun j => (a j).isLt, H.1, H.2.1⟩
  obtain ⟨T, U, d, L, hT, hU, hd⟩ := (branch_iff_raw hp).mp S
  have pos (t : ℕ) (ht : t ≤ b) (i : A) (l : B) (hl : l ∉ M i) : 0 < U t i l := by
    induction t with
    | zero =>
      rw [hU]
      exact H.2.2 i l hl
    | succ t ih =>
      have hm : 0 < p * U (t+1) i l := by
        rw [← (L.steps t ht).affine]
        exact Nat.add_pos_right _ (ih (Nat.le_of_succ_le ht))
      exact Nat.pos_of_mul_pos_left hm
  have ok (t : ℕ) (ht : t ≤ b) (i : A) : Raw.valid I.card (M i) (U t i, T t i) := by
    refine ⟨pos t ht i, ?_⟩
    exact L.fits hp hQ (fun s _ => part_bound k s) (I := I) (by rw [hd]; exact hi) t ht i
  refine ⟨fun t i => (U t i, T t i), ?_, ?_, ?_⟩
  · exact funext fun i => Prod.ext (congrFun hU i) (congrFun hT i)
  · funext i
    change (U b i, T b i) = _
    rw [L.endY, L.endT, hT, hU]
    rfl
  · intro t i
    have hs := L.steps t.val t.isLt
    rw [L.steps.read_digit hp hd _ t.isLt] at hs
    refine ⟨ok _ t.isLt i, ok _ t.isLt.le i, ?_, ?_⟩
    · intro l
      simpa only [affs, part_get] using hs.affine i l
    · intro j
      simpa only [cols, part_get] using hs.torus i j

theorem walk_iff_solution [Nonempty A] (hp : 0 < p) (hb : 0 < b) (hQ : 1 < p ^ b)
    (hi : Layer (p ^ b) I (Grid.digits a)) :
    Walk (move p I M a) k (turn σ τ x) x ↔ solution σ τ p M a (gridEquiv b k) x :=
  ⟨Walk.solution hp hb, solution.walk hp hQ hi⟩

end GpFruit.Word
end
end

/- WordOperator -/
section
open Finset Filter Equiv GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical Topology
noncomputable section
namespace GpFruit.Word

variable {p b : ℕ} [Fact p.Prime] {A B J : Type}
variable [Fintype A] [Fintype B] [Fintype J]

section Entries

variable (c : A → B → Option J → Bar p) (I : Finset J) (M : A → Finset B)
  (a : J → Fin (p ^ b))

def raised (t : ℕ) (i : A) (l : B) (j : Option J) := c i l j ^ (p ^ t)

def rows (t : ℕ) (y x : State A B J) :=
  ∏ i, Raw.Canonical.entry (raised c t i) I.card (M i) (digit p a t) (y i) (x i)

def factor (p : ℕ) [Fact p.Prime] (M : A → Finset B) :=
  ∏ i, (p : ℂ_[p]) ^ (M i).card / (p : ℂ_[p]) ^ Fintype.card B

def gauge (p : ℕ) [Fact p.Prime] (x : State A B J) :=
  ∏ i, dworkGamma p ^ Raw.mass (x i)

def inkWeight (t : ℕ) (k : Ink A B J) := ∏ i, Raw.Canonical.term (raised c t i) (k i)

omit [Fintype J] in
lemma gauge_ne (p : ℕ) [Fact p.Prime] (x : State A B J) : gauge p x ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (Raw.gamma_ne p)

omit [Fintype J] in
lemma gauge_turn (p : ℕ) [Fact p.Prime] (σ : Perm A) (τ : Perm J) (x : State A B J) :
    gauge p (turn σ τ x) = gauge p x :=
  Equiv.prod_comp σ (fun i => dworkGamma p ^ Raw.mass (x i))

omit [Fintype J] in
lemma scale_eq (p : ℕ) [Fact p.Prime] (y x : State A B J) :
    scale (factor p M) (gauge p) 1 y x = ∏ i, Raw.normFac p (M i) (y i) (x i) := by
  simp only [scale, pow_one, factor, gauge, Raw.normFac, prod_mul_distrib, prod_div_distrib]

lemma coeff_summable (hp : 2 ≤ p) (m : ℕ) :
    Summable (fun k : Grid.Terms m A B J => Grid.coeff c k) := by
  let z (q : Grid.Index m A B J) := teichLift p (c q.2.2.1 q.2.1 q.2.2.2) ^ (p ^ q.1.val)
  have hz (q) : ‖z q‖ ≤ 1 := by
    unfold z
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_teichLift_le_one _)
  let f (q : Grid.Index m A B J) (n : ℕ) :=
    PowerSeries.coeff n (LinearTheta.initial p) * z q ^ n
  have h := Grid.finite_expansion f (fun q => (LinearTheta.initial_bound p).summable (hz q))
  refine h.summable.congr fun k => ?_
  simp only [Grid.coeff, f, z, LinearTheta.initial, PowerSeries.coeff_mk, ← pow_mul]

lemma pathWeight_eq (k : Fin b → Ink A B J) :
    pathWeight (inkWeight c) k = Grid.coeff c (gridEquiv b k) := by
  simp only [pathWeight, inkWeight, Raw.Canonical.term, raised, teichLift_pow, ← pow_mul,
    Grid.coeff, Fintype.prod_prod_type]
  refine prod_congr rfl fun t _ => ?_
  exact Finset.prod_comm

lemma path_summable (hp : 2 ≤ p) (m : ℕ) :
    Summable (fun k : Fin m → Ink A B J => pathWeight (inkWeight c) k) :=
  ((gridEquiv m).summable_iff.mpr (coeff_summable c hp m)).congr fun k =>
    (pathWeight_eq c k).symm

private lemma prod_slices {D : Type} (f : A → D → ℂ_[p])
    (hf : ∀ i, (Function.support (f i)).Finite) :
    HasSum (fun k : A → D => ∏ i, f i (k i)) (∏ i, ∑' d, f i d) := by
  let s (i) := (hf i).toFinset
  have hz (i : A) (d : D) (hd : d ∉ s i) : f i d = 0 := by
    by_contra hn
    exact hd ((hf i).mem_toFinset.mpr hn)
  have he (i : A) : ∑' d, f i d = ∑ d ∈ s i, f i d := tsum_eq_sum (hz i)
  simp_rw [he, Finset.prod_univ_sum]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  rw [Fintype.mem_piFinset] at hk
  obtain ⟨i, hi⟩ := not_forall.mp hk
  exact prod_eq_zero (mem_univ i) (hz i _ hi)

lemma rows_hasSum (t : ℕ) (y x : State A B J) :
    HasSum (fun k => if move p I M a t k y x then
      scale (factor p M) (gauge p) 1 y x * inkWeight c t k else 0) (rows c I M a t y x) := by
  let f (i : A) := Raw.Canonical.slice (raised c t i) (digit p a t) (y i) (x i)
  let s (i : A) := Raw.normFac p (M i) (y i) (x i)
  by_cases hv : ∀ i, Raw.valid I.card (M i) (y i) ∧ Raw.valid I.card (M i) (x i)
  · have he : rows c I M a t y x = (∏ i, s i) * ∏ i, ∑' d, f i d := by
      rw [rows, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [Raw.Canonical.entry, ite_eq_left (hv i)]
      rfl
    rw [he]
    refine ((prod_slices f (fun i => Raw.Canonical.support_slice _ _ _ _)).mul_left
      (∏ i, s i)).congr_fun fun k => ?_
    by_cases hk : move p I M a t k y x
    · rw [ite_eq_left hk, scale_eq, inkWeight]
      refine congrArg ((∏ i, s i) * ·) (prod_congr rfl fun i _ => ?_)
      exact (ite_eq_left (hk i).2.2).symm
    · have hn : ¬ ∀ i, Raw.advances p (digit p a t) (x i) (y i) (k i) :=
        fun h => hk (fun i => ⟨(hv i).1, (hv i).2, h i⟩)
      obtain ⟨i, hi⟩ := not_forall.mp hn
      have hz : f i (k i) = 0 := ite_eq_right hi
      have hz' : (∏ i, f i (k i)) = 0 := prod_eq_zero (mem_univ i) hz
      rw [ite_eq_right hk, hz', mul_zero]
  · have hn (k) : ¬ move p I M a t k y x := fun h =>
      hv (fun i => ⟨(h i).1, (h i).2.1⟩)
    obtain ⟨i, hi⟩ := not_forall.mp hv
    have hz : Raw.Canonical.entry (raised c t i) I.card (M i) (digit p a t) (y i) (x i) = 0 :=
      ite_eq_right hi
    rw [rows, prod_eq_zero (mem_univ i) hz]
    simp only [ite_eq_right (hn _)]
    exact hasSum_zero

end Entries

section Realization

variable (c : A → B → Option J → Bar p) (I : Finset J) (M : A → Finset B)
  (a : J → Fin (p ^ b))

def rowsBound (p : ℕ) (I : Finset J) (M : A → Finset B) (y : State A B J) :=
  ∏ i, Raw.Canonical.bound p I.card (M i) (y i)

lemma rowsBound_nonneg (y : State A B J) : 0 ≤ rowsBound p I M y :=
  prod_nonneg fun _ _ => Raw.Canonical.bound_nonneg _ _ _ _

lemma rowsBound_zero (p : ℕ) [Fact p.Prime] :
    Tendsto (rowsBound p I M) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hs (i : A) : {x : Raw.Index B J | ¬ Raw.Canonical.bound p I.card (M i) x < ε}.Finite :=
    eventually_cofinite.mp ((Raw.Canonical.bound_zero p I.card (M i)).eventually (gt_mem_nhds hε))
  let s := Fintype.piFinset fun i => (hs i).toFinset
  filter_upwards [s.eventually_cofinite_notMem] with y hy
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (rowsBound_nonneg (p := p) I M y)]
  by_contra hn
  apply hy
  refine Fintype.mem_piFinset.mpr fun i => (hs i).mem_toFinset.mpr ?_
  change ¬ Raw.Canonical.bound p I.card (M i) (y i) < ε
  intro h
  apply hn
  have he : rowsBound p I M y ≤ ∏ j ∈ ({i} : Finset A), Raw.Canonical.bound p I.card (M j) (y j) := by
    refine prod_le_prod_of_subset_of_le_one₀ (subset_univ _) (fun _ _ =>
      Raw.Canonical.bound_nonneg _ _ _ _) ?_
    intro j _ _
    rw [Raw.Canonical.bound]
    split
    · exact pow_le_one₀ (Raw.Canonical.rate_pos p).le (Raw.Canonical.rate_lt_one p).le
    · exact zero_le_one
  rw [prod_singleton] at he
  exact he.trans_lt h

theorem rows_realize (hp : 2 ≤ p) (t : ℕ) :
    ∃ U : Op p (State A B J), IsNuclear U ∧ ‖U‖ ≤ 1 ∧
      ∀ y x, matrixEntry U y x = rows c I M a t y x := by
  refine Raw.realize _ (rowsBound p I M) (rowsBound_nonneg I M) (rowsBound_zero I M p) ?_ ?_
  · intro y x
    rw [rows, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun _ _ => Raw.Canonical.bound_entry _ _ _ _ _ _)
  · intro y x
    rw [rows, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun _ _ => Raw.Canonical.entry_le_one _ _ _ _ _ _)

def operator (hp : 2 ≤ p) (t : ℕ) : Op p (State A B J) :=
  (rows_realize c I M a hp t).choose

lemma operator_spec (hp : 2 ≤ p) (t : ℕ) :
    IsNuclear (operator c I M a hp t) ∧ ‖operator c I M a hp t‖ ≤ 1 ∧
      ∀ y x, matrixEntry (operator c I M a hp t) y x = rows c I M a t y x :=
  (rows_realize c I M a hp t).choose_spec

lemma eq_operator (hp : 2 ≤ p) (t : ℕ) (U : Op p (State A B J))
    (hu : ∀ y x, matrixEntry U y x = rows c I M a t y x) : U = operator c I M a hp t := by
  apply ContinuousLinearMap.ext
  intro x
  apply WeightedC0.ext
  intro i
  rw [apply_eq_tsum_matrixEntry U, apply_eq_tsum_matrixEntry (operator c I M a hp t)]
  simp only [hu, (operator_spec c I M a hp t).2.2]

end Realization

section Trace

variable (σ : Perm A) (τ : Perm J) (c : A → B → Option J → Bar p)
  (I : Finset J) (M : A → Finset B) (a : J → Fin (p ^ b))

def twisted (σ : Perm A) (τ : Perm J) (b : ℕ) (U : ℕ → Op p (State A B J)) :=
  (relabel p (turn σ τ)).comp (compose U b)

omit [Fintype A] [Fintype B] [Fintype J] in
lemma twisted_nuclear (hb : 0 < b) (U : ℕ → Op p (State A B J))
    (hn : ∀ t, t < b → IsNuclear (U t)) : IsNuclear (twisted σ τ b U) := by
  cases b with
  | zero => exact (Nat.lt_irrefl _ hb).elim
  | succ b =>
    exact ((hn b (Nat.lt_succ_self _)).comp_right (compose U b)).comp_left (relabel p (turn σ τ))

def rowScale (p b : ℕ) [Fact p.Prime] (M : A → Finset B) : ℂ_[p] :=
  ∏ i, ((p ^ b : ℕ) : ℂ_[p]) ^ (M i).card / ((p ^ b : ℕ) : ℂ_[p]) ^ Fintype.card B

lemma factor_pow (b : ℕ) : factor p M ^ b = rowScale p b M := by
  rw [factor, ← prod_pow, rowScale]
  refine prod_congr rfl fun i _ => ?_
  rw [div_pow, Nat.cast_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    Nat.mul_comm (M i).card, Nat.mul_comm (Fintype.card B)]

def term (k : Grid.Terms b A B J) :=
  if ∃ x, solution σ τ p M a k x then rowScale p b M * Grid.coeff c k else 0

variable [NeZero b]

theorem trace_nuclear (hp : 2 ≤ p) (U : ℕ → Op p (State A B J))
    (hu : ∀ t, t < b → ∀ y x, matrixEntry (U t) y x = rows c I M a t y x) :
    IsNuclear (twisted σ τ b U) := by
  refine twisted_nuclear σ τ (NeZero.pos b) U fun t ht => ?_
  rw [eq_operator c I M a hp t _ (hu t ht)]
  exact (operator_spec c I M a hp t).1

variable [Nonempty A]

theorem trace_hasSum (hp : 2 ≤ p) (hi : Layer (p ^ b) I (Grid.digits a))
    (U : ℕ → Op p (State A B J))
    (hu : ∀ t, t < b → ∀ y x, matrixEntry (U t) y x = rows c I M a t y x) :
    HasSum (term σ τ c M a) (nuclearTrace (twisted σ τ b U)) := by
  have hp' := (Fact.out : p.Prime).pos
  have hQ := one_lt_pow₀ (Fact.out : p.Prime).one_lt (NeZero.ne b)
  have hex : Expanded U (move p I M a) (inkWeight c) (factor p M) (gauge p) b := by
    intro t ht y x
    rw [hu t ht]
    exact rows_hasSum c I M a t y x
  have h := trace_walk (turn σ τ) (move_forward hp') (gauge_ne p) (gauge_turn p σ τ)
    (fun m _ => path_summable c hp m) hex
    (fun _ _ _ hx hy => (hx.solution hp' (NeZero.pos b)).unique hQ
      (hy.solution hp' (NeZero.pos b)))
  apply (gridEquiv b).hasSum_iff.mp
  refine h.congr_fun fun k => ?_
  simp only [Function.comp_apply, term, walk_iff_solution hp' (NeZero.pos b) hQ hi,
    pathWeight_eq, factor_pow]

def cycleOp (hp : 2 ≤ p) := twisted σ τ b (operator c I M a hp)

omit [Nonempty A] in
lemma cycle_nuclear (hp : 2 ≤ p) : IsNuclear (cycleOp σ τ c I M a hp) :=
  twisted_nuclear σ τ (NeZero.pos b) _ (fun t _ => (operator_spec c I M a hp t).1)

theorem cycle_hasSum (hp : 2 ≤ p) (hi : Layer (p ^ b) I (Grid.digits a)) :
    HasSum (term σ τ c M a) (nuclearTrace (cycleOp σ τ c I M a hp)) :=
  trace_hasSum σ τ c I M a hp hi _ (fun t _ => (operator_spec c I M a hp t).2.2)

end Trace
end GpFruit.Word
end
end

/- WordTensor -/
section
open Finset Equiv Filter GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical Topology
noncomputable section
namespace GpFruit.Word

variable {p b : ℕ} [Fact p.Prime] {A S B J : Type} [Fintype A]

section Tensor

private lemma boxes (A S : Type) [Fintype A] :
    Tendsto (fun s : Finset S => Fintype.piFinset (fun _ : A => s)) atTop atTop := by
  apply tendsto_atTop.2
  intro u
  have h : ∀ᶠ s : Finset S in atTop, ∀ x : u, ∀ i, x.val i ∈ s := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun i => ?_
    filter_upwards [eventually_ge_atTop ({x.val i} : Finset S)] with s hs
    exact hs (mem_singleton_self _)
  filter_upwards [h] with s hs
  exact fun x hx => Fintype.mem_piFinset.mpr (hs ⟨x,hx⟩)

theorem tsum_tensor (f : A → S → ℂ_[p]) (hf : ∀ i, Summable (f i))
    (h : Summable (fun x : A → S => ∏ i, f i (x i))) :
    (∑' x : A → S, ∏ i, f i (x i)) = ∏ i, ∑' j, f i j := by
  have ht : Tendsto (fun s : Finset (A → S) => ∑ x ∈ s, ∏ i, f i (x i)) atTop
      (𝓝 (∑' x : A → S, ∏ i, f i (x i))) := h.hasSum
  have hu : Tendsto (fun s : Finset S => ∏ i, ∑ j ∈ s, f i j) atTop
      (𝓝 (∏ i, ∑' j, f i j)) := tendsto_finsetProd _ fun i _ => (hf i).hasSum
  have hv := ht.comp (boxes A S)
  simp only [Function.comp_def, Finset.sum_prod_piFinset] at hv
  exact tendsto_nhds_unique hv hu

private lemma entry_summable (U V : Op p S) (y x : S) :
    Summable (fun z => matrixEntry U y z * matrixEntry V z x) :=
  summable_matrixEntry_mul U (V (WeightedC0.single x 1)) y

lemma tensor_comp (U V : Op p (A → S)) (u v : A → Op p S)
    (hu : ∀ y x, matrixEntry U y x = ∏ i, matrixEntry (u i) (y i) (x i))
    (hv : ∀ y x, matrixEntry V y x = ∏ i, matrixEntry (v i) (y i) (x i)) (y x : A → S) :
    matrixEntry (U.comp V) y x = ∏ i, matrixEntry ((u i).comp (v i)) (y i) (x i) := by
  have hs := entry_summable U V y x
  simp only [hu, hv, ← prod_mul_distrib] at hs
  simp only [matrixEntry_comp, hu, hv, ← prod_mul_distrib]
  exact tsum_tensor (fun i z => matrixEntry (u i) (y i) z * matrixEntry (v i) z (x i))
    (fun i => entry_summable _ _ _ _) hs

private lemma entry_id (p : ℕ) [Fact p.Prime] (y x : S) :
    matrixEntry (ContinuousLinearMap.id ℂ_[p] (Raw.Space p S)) y x =
      if y = x then 1 else 0 :=
  WeightedC0.single_apply (p := p) (w := fun _ => PosReal.one) x y 1

theorem tensor_compose (U : ℕ → Op p (A → S)) (u : A → ℕ → Op p S) (b : ℕ)
    (hu : ∀ t, t < b → ∀ y x, matrixEntry (U t) y x = ∏ i, matrixEntry (u i t) (y i) (x i))
    (y x : A → S) :
    matrixEntry (compose U b) y x = ∏ i, matrixEntry (compose (u i) b) (y i) (x i) := by
  induction b generalizing y x with
  | zero =>
    simp only [compose, entry_id, Fintype.prod_ite_zero, prod_const_one]
    by_cases he : y = x
    · rw [ite_eq_left he, ite_eq_left (congrFun he)]
    · rw [ite_eq_right he, ite_eq_right (mt funext he)]
  | succ b ih =>
    exact tensor_comp (U b) (compose U b) (fun i => u i b) (fun i => compose (u i) b)
      (hu b (Nat.lt_succ_self b)) (ih (fun t ht => hu t (Nat.lt_succ_of_lt ht))) y x

lemma norm_relabel_le (p : ℕ) [Fact p.Prime] (π : Perm S) : ‖relabel p π‖ ≤ 1 :=
  WeightedC0.norm_mkCLM_le _ _ _ _

lemma norm_compose_le (U : ℕ → Op p S) (hu : ∀ t, ‖U t‖ ≤ 1) (n : ℕ) :
    ‖compose U n‖ ≤ 1 := by
  induction n with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    exact ((U n).opNorm_comp_le (compose U n)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ih).trans (hu n))

end Tensor

section Rows

variable [Fintype B] [Fintype J] (τ : Perm J) (c : B → Option J → Bar p)
  (I : Finset J) (m : Finset B) (a : J → Fin (p ^ b))

def rowTurn (τ : Perm J) : Perm (Raw.Index B J) where
  toFun y := (y.1, fun j => y.2 (τ j))
  invFun y := (y.1, fun j => y.2 (τ.symm j))
  left_inv y := by simp
  right_inv y := by simp

def rowStep (hp : 2 ≤ p) (t : ℕ) : Op p (Raw.Index B J) :=
  (Raw.Canonical.transfer (fun l j => c l j ^ (p ^ t)) I.card m (digit p a t)).choose

lemma rowStep_spec (hp : 2 ≤ p) (t : ℕ) :
    IsNuclear (rowStep c I m a hp t) ∧ ‖rowStep c I m a hp t‖ ≤ 1 ∧
      ∀ y x, matrixEntry (rowStep c I m a hp t) y x =
        Raw.Canonical.entry (fun l j => c l j ^ (p ^ t)) I.card m (digit p a t) y x :=
  (Raw.Canonical.transfer (fun l j => c l j ^ (p ^ t)) I.card m (digit p a t)).choose_spec

def rowOp (hp : 2 ≤ p) : Op p (Raw.Index B J) :=
  (relabel p (rowTurn τ)).comp (compose (rowStep c I m a hp) b)

lemma rowOp_nuclear [NeZero b] (hp : 2 ≤ p) : IsNuclear (rowOp τ c I m a hp) := by
  cases b with
  | zero => exact (NeZero.ne (0 : ℕ) rfl).elim
  | succ b =>
    exact ((rowStep_spec c I m a hp b).1.comp_right
      (compose (rowStep c I m a hp) b)).comp_left (relabel p (rowTurn τ))

lemma rowOp_norm_le (hp : 2 ≤ p) : ‖rowOp τ c I m a hp‖ ≤ 1 := by
  have h := norm_compose_le (rowStep c I m a hp) (fun t => (rowStep_spec c I m a hp t).2.1) b
  exact ((relabel p (rowTurn τ)).opNorm_comp_le (compose (rowStep c I m a hp) b)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) h).trans (norm_relabel_le _ _))

end Rows

section Cycle

variable [Fintype B] [Fintype J] (σ : Perm A) (τ : Perm J)
  (c : A → B → Option J → Bar p) (I : Finset J) (M : A → Finset B) (a : J → Fin (p ^ b))

theorem cycle_entry (hp : 2 ≤ p) (y x : State A B J) :
    matrixEntry (cycleOp σ τ c I M a hp) y x =
      ∏ i, matrixEntry (rowOp τ (c i) I (M i) a hp) (y (σ i)) (x i) := by
  simp only [cycleOp, twisted, rowOp, relabel_entry]
  refine tensor_compose (operator c I M a hp)
    (fun i => rowStep (c i) I (M i) a hp) b ?_ (turn σ τ y) x
  intro t _ z w
  rw [(operator_spec c I M a hp t).2.2, rows]
  exact prod_congr rfl fun i _ => ((rowStep_spec (c i) I (M i) a hp t).2.2 _ _).symm

theorem cycle_tensor [NeZero b] (hp : 2 ≤ p) :
    HasSum (fun x : State A B J => ∏ i, matrixEntry (rowOp τ (c i) I (M i) a hp) (x (σ i)) (x i))
      (nuclearTrace (cycleOp σ τ c I M a hp)) := by
  rw [nuclearTrace_def]
  exact (cycle_nuclear σ τ c I M a hp).summable_diag.hasSum.congr_fun fun x =>
    (cycle_entry σ τ c I M a hp x x).symm

end Cycle
end GpFruit.Word
end
end

/- WordIndependent -/
section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Word

variable {p b : ℕ} [Fact p.Prime] {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (σ : Perm A) (τ : Perm J)

abbrev Mask := {S : Finset A // ∀ i, σ i ∈ S ↔ i ∈ S}

def missing (N : B → Mask σ) (i : A) := univ.filter fun l => i ∈ (N l).val

omit [Fintype A] in
lemma mem_missing (N : B → Mask σ) (i : A) (l : B) :
    l ∈ missing σ N i ↔ i ∈ (N l).val := by
  simp [missing]

omit [Fintype A] in
lemma missing_stable (N : B → Mask σ) (i : A) :
    missing σ N (σ i) = missing σ N i := by
  ext l
  rw [mem_missing, mem_missing, (N l).property]

def missingEquiv (B : Type) [Fintype B] :
    (B → Mask σ) ≃ {M : A → Finset B // ∀ i, M (σ i) = M i} where
  toFun N := ⟨missing σ N, missing_stable σ N⟩
  invFun M l := ⟨univ.filter (fun i => l ∈ M.val i), by
    intro i
    simp only [mem_filter, mem_univ, true_and, M.property]⟩
  left_inv N := by
    funext l
    apply Subtype.ext
    ext i
    simp [mem_missing]
  right_inv M := by
    apply Subtype.ext
    funext i
    ext l
    simp [mem_missing]

lemma missing_card (N : B → Mask σ) :
    (∑ i, (missing σ N i).card) = ∑ l, (N l).val.card := by
  simp_rw [← Raw.count_missing, mem_missing]
  rw [sum_comm]

lemma rowScale_eq (p b : ℕ) [Fact p.Prime] (N : B → Mask σ) :
    rowScale p b (missing σ N) =
      (∏ l, ((p ^ b : ℕ) : ℂ_[p]) ^ (N l).val.card) / (Table.scale A B (p ^ b) : ℂ_[p]) := by
  rw [rowScale, prod_div_distrib]
  simp only [prod_pow_eq_pow_sum, missing_card, sum_const, card_univ, smul_eq_mul,
    Table.scale, Nat.cast_pow]

def allowed (Q : ℕ) (w : A → ℕ) (S : Mask σ) :=
  ∃ e : A → ℕ, (∀ i, w i + e i = Q * e (σ i)) ∧ ∀ i, e i = 0 → i ∈ S.val

omit [Fintype A] in
lemma exists_solution (p : ℕ) (N : B → Mask σ) (a : J → Fin (p ^ b))
    (k : Grid.Terms b A B J) :
    (∃ x, solution σ τ p (missing σ N) a k x) ↔
      Grid.diagonal σ τ (Grid.colW p k) a ∧
      ∀ l, allowed σ (p ^ b) (fun i => Grid.affW p k i l) (N l) := by
  constructor
  · rintro ⟨x, ht, hu, hx⟩
    refine ⟨⟨fun i => (x i).2, ht⟩, fun l => ⟨fun i => (x i).1 l, fun i => hu i l, ?_⟩⟩
    intro i hi
    by_contra hn
    exact (hx i l (mt (mem_missing σ N i l).mp hn)).ne' hi
  · rintro ⟨⟨x, hx⟩, h⟩
    unfold allowed at h
    choose e he hm using h
    refine ⟨fun i => (fun l => e l i, x i), hx, fun i l => he l i, ?_⟩
    intro i l hl
    exact Nat.pos_of_ne_zero fun hz => hl ((mem_missing σ N i l).mpr (hm l i hz))

variable [DecidableEq A]

def maskSign (p : ℕ) [Fact p.Prime] (S : Mask σ) : ℂ_[p] :=
  (-1 : ℂ_[p]) ^ S.val.card *
    ((Perm.sign (σ.subtypePerm (p := fun i => i ∈ S.val) S.property) : ℤ) : ℂ_[p])

def rowPart (p b : ℕ) [Fact p.Prime] (w : A → ℕ) (S : Mask σ) : ℂ_[p] :=
  if allowed σ (p ^ b) w S then
    maskSign σ p S * ((p ^ b : ℕ) : ℂ_[p]) ^ S.val.card else 0

variable [NeZero b]

theorem rowPart_sum (w : A → ℕ) : ∑ S, rowPart σ p b w S = Grid.rowTrace σ p b w := by
  rw [Grid.rowTrace]
  split
  · rename_i h
    let P (S : Mask σ) := ∀ i, h.choose i = 0 → i ∈ S.val
    let E : {S : Mask σ // P S} ≃ Fiber.Missing σ h.choose :=
      { toFun := fun S => ⟨S.val.val, S.val.property, S.property⟩
        invFun := fun S => ⟨⟨S.val, S.property.1⟩, S.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have he (S : Mask σ) : allowed σ (p ^ b) w S ↔ P S := by
      refine ⟨?_, fun hs => ⟨h.choose, h.choose_spec, hs⟩⟩
      rintro ⟨e, he, hs⟩
      have hu := Fiber.affine_solution_unique σ
        (one_lt_pow₀ (Fact.out : p.Prime).one_lt (NeZero.ne b)) he h.choose_spec
      subst e
      exact hs
    let f (S : Mask σ) := maskSign σ p S * ((p ^ b : ℕ) : ℂ_[p]) ^ S.val.card
    calc
      _ = ∑ S ∈ univ.filter P, f S := by
        rw [sum_filter]
        refine sum_congr rfl fun S _ => ?_
        unfold rowPart
        exact if_congr (he S) rfl rfl
      _ = ∑ S : {S : Mask σ // P S}, f S.val :=
        Finset.sum_subtype (univ.filter P) (p := P) (by simp) f
      _ = _ := by
        refine Fintype.sum_equiv E _ _ fun S => ?_
        change f S.val = (-((p ^ b : ℕ) : ℂ_[p])) ^ S.val.val.card *
          ((Perm.sign (σ.subtypePerm (p := fun i => i ∈ S.val.val) S.val.property) : ℤ) : ℂ_[p])
        unfold f
        rw [maskSign, neg_eq_neg_one_mul ((p ^ b : ℕ) : ℂ_[p]), mul_pow, mul_right_comm]
  · rename_i h
    refine sum_eq_zero fun S _ => ?_
    have hn : ¬ allowed σ (p ^ b) w S := fun ⟨e, he, _⟩ => h ⟨e, he⟩
    exact ite_eq_right hn

variable (c : A → B → Option J → Bar p) (β : J → Bar p)

def affineSign (p : ℕ) [Fact p.Prime] (N : B → Mask σ) := ∏ l, maskSign σ p (N l)

omit [NeZero b] in
lemma mask_term (N : B → Mask σ) (a : J → Fin (p ^ b)) (k : Grid.Terms b A B J) :
    affineSign σ p N * term σ τ c (missing σ N) a k =
      if Grid.diagonal σ τ (Grid.colW p k) a then
        Grid.coeff c k * (∏ l, rowPart σ p b (fun i => Grid.affW p k i l) (N l)) /
          (Table.scale A B (p ^ b) : ℂ_[p])
      else 0 := by
  rw [term, exists_solution]
  simp only [rowPart, Fintype.prod_ite_zero]
  by_cases hd : Grid.diagonal σ τ (Grid.colW p k) a
  · rw [ite_eq_left hd, and_iff_right hd]
    split
    · rw [affineSign, rowScale_eq, prod_mul_distrib]
      ring
    · rw [mul_zero, mul_zero, zero_div]
  · simp only [hd, false_and, ite_false, mul_zero]

theorem mask_sum (a : J → Fin (p ^ b)) (k : Grid.Terms b A B J) :
    (∑ N : B → Mask σ, affineSign σ p N * term σ τ c (missing σ N) a k) =
      if Grid.diagonal σ τ (Grid.colW p k) a then
        Grid.coeff c k * (∏ l, Grid.rowTrace σ p b (fun i => Grid.affW p k i l)) /
          (Table.scale A B (p ^ b) : ℂ_[p])
      else 0 := by
  simp_rw [mask_term]
  split
  · simp only [← Finset.sum_div, ← mul_sum, ← rowPart_sum, Fintype.prod_sum]
  · simp

variable [DecidableEq J]

def layers (a : J → Fin (p ^ b)) (k : Grid.Terms b A B J) :=
  ∑ I : Fiber.ColumnLayer τ (p ^ b) (Grid.digits a),
    Fiber.columnWeight τ (fun j => teichLift p (β j)) I *
    ∑ N : B → Mask σ, affineSign σ p N * term σ τ c (missing σ N) a k

theorem layers_sum (k : Grid.Terms b A B J) :
    ∑ a, layers σ τ c β a k = Grid.diagTerm σ τ c β k / (Table.scale A B (p ^ b) : ℂ_[p]) := by
  rw [Grid.diagTerm, Grid.columnTrace, mul_sum, Finset.sum_mul, Finset.sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [layers, ← Finset.sum_mul, mask_sum]
  split
  · ring
  · simp

variable [Nonempty A]

omit [DecidableEq A] in
theorem column_cancel (hp : 2 ≤ p) (ht : Descent.invariant τ (p ^ b) β)
    (hβ : ∀ j, β j ≠ 0) (a : J → Fin (p ^ b)) (M : A → Finset B) :
    (∑ I : Fiber.ColumnLayer τ (p ^ b) (Grid.digits a),
      Fiber.columnWeight τ (fun j => teichLift p (β j)) I *
        nuclearTrace (cycleOp σ τ c I.val M a hp)) =
      if NoFull (p ^ b) τ (Grid.digits a) then
        betaWeight (fun j => teichLift p (β j)) (Grid.digits a) *
          nuclearTrace (cycleOp σ τ c ∅ M a hp) else 0 := by
  have hv (j) : teichLift p (β (τ j)) = teichLift p (β j) ^ (p ^ b) := by
    rw [ht j, teichLift_pow]
  have hn (j) : teichLift p (β j) ≠ 0 := mt teichLift_eq_zero_iff.mp (hβ j)
  have h0 : Layer (p ^ b) ∅ (Grid.digits a) := fun _ hj => (notMem_empty _ hj).elim
  have he (I : Fiber.ColumnLayer τ (p ^ b) (Grid.digits a)) :
      nuclearTrace (cycleOp σ τ c I.val M a hp) = nuclearTrace (cycleOp σ τ c ∅ M a hp) :=
    (cycle_hasSum σ τ c I.val M a hp I.property.2).unique (cycle_hasSum σ τ c ∅ M a hp h0)
  simp_rw [he]
  rw [← Finset.sum_mul, Fiber.weighted_column_cancel τ _
    (pow_pos (Fact.out : p.Prime).pos b) hv hn, Grid.full_iff, ite_mul, zero_mul]

def superTrace (b : ℕ) [NeZero b] (hp : 2 ≤ p) :=
  ∑ a : J → Fin (p ^ b), ∑ I : Fiber.ColumnLayer τ (p ^ b) (Grid.digits a),
    Fiber.columnWeight τ (fun j => teichLift p (β j)) I *
    ∑ N : B → Mask σ, affineSign σ p N *
      nuclearTrace (cycleOp σ τ c I.val (missing σ N) a hp)

theorem superTrace_hasSum (b : ℕ) [NeZero b] (hp : 2 ≤ p) :
    HasSum (fun k : Grid.Terms b A B J =>
      Grid.diagTerm σ τ c β k / (Table.scale A B (p ^ b) : ℂ_[p]))
      (superTrace σ τ c β b hp) := by
  unfold superTrace
  refine (hasSum_sum fun a _ => hasSum_sum fun I _ => (hasSum_sum fun N _ =>
    (cycle_hasSum σ τ c I.val (missing σ N) a hp I.property.2).mul_left
      (affineSign σ p N)).mul_left (Fiber.columnWeight τ (fun j => teichLift p (β j)) I)).congr_fun
    fun k => ?_
  exact (layers_sum σ τ c β k).symm

theorem superTrace_eq_independent (b : ℕ) [NeZero b] (hp : 2 ≤ p) :
    superTrace σ τ c β b hp = Grid.independent σ τ b c β := by
  rw [← (superTrace_hasSum σ τ c β b hp).tsum_eq, tsum_div_const, Grid.independent]

end GpFruit.Word
end
end

/- WordCycles -/
section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Word
open Silent

variable {p b : ℕ} [Fact p.Prime] {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (σ : Perm A) (τ : Perm J)

def selected (M : Cycles σ → Finset B) (l : B) :=
  univ.filter fun z => l ∈ M z

def byCycle (B : Type) [Fintype B] : (Cycles σ → Finset B) ≃ (B → Mask σ) where
  toFun M l := ⟨Fiber.cycleUnion σ (selected σ M l), Fiber.cycleUnion_stable σ _⟩
  invFun N z := univ.filter (fun l => z ∈ (N l).val.image (cycleId σ))
  left_inv M := by
    funext z
    ext l
    simp only [mem_filter, mem_univ, true_and, Fiber.image_cycleUnion, selected]
  right_inv N := by
    funext l
    apply Subtype.ext
    have h : selected σ (fun z => univ.filter (fun k => z ∈ (N k).val.image (cycleId σ))) l =
        (N l).val.image (cycleId σ) := by
      ext z
      simp [selected]
    exact (congrArg (Fiber.cycleUnion σ) h).trans (Fiber.cycleUnion_image σ _ (N l).property)

lemma missing_byCycle (M : Cycles σ → Finset B) :
    missing σ (byCycle σ B M) = fun i => M (cycleId σ i) := by
  funext i
  ext l
  rw [mem_missing]
  change i ∈ Fiber.cycleUnion σ (selected σ M l) ↔ _
  simp [Fiber.mem_cycleUnion, selected]

lemma selected_card (M : Cycles σ → Finset B) :
    (∑ l, (selected σ M l).card) = ∑ z, (M z).card := by
  have hs (l : B) (z : Cycles σ) : z ∈ selected σ M l ↔ l ∈ M z := by simp [selected]
  simp_rw [← Raw.count_missing, hs]
  rw [sum_comm]

variable [DecidableEq A]

lemma sign_byCycle (p : ℕ) [Fact p.Prime] (M : Cycles σ → Finset B) :
    affineSign σ p (byCycle σ B M) = ∏ z, (-1 : ℂ_[p]) ^ (M z).card := by
  have h (l : B) : maskSign σ p (byCycle σ B M l) = (-1 : ℂ_[p]) ^ (selected σ M l).card := by
    have hw := Fiber.restriction_weight σ (1 : ℂ_[p]) (selected σ M l)
    simp only [one_pow, prod_const] at hw
    exact hw
  simp only [affineSign, h, prod_pow_eq_pow_sum, selected_card]

variable [DecidableEq J] [Nonempty A]

theorem independent_rows (c : A → B → Option J → Bar p) (β : J → Bar p)
    (b : ℕ) [NeZero b] (hp : 2 ≤ p) :
    Grid.independent σ τ b c β =
      ∑ a : J → Fin (p ^ b), ∑ I : Fiber.ColumnLayer τ (p ^ b) (Grid.digits a),
        Fiber.columnWeight τ (fun j => teichLift p (β j)) I *
        ∑ M : Cycles σ → Finset B, (∏ z, (-1 : ℂ_[p]) ^ (M z).card) *
          ∑' x : A → Raw.Index B J, ∏ i,
            matrixEntry (rowOp τ (c i) I.val (M (cycleId σ i)) a hp) (x (σ i)) (x i) := by
  rw [← superTrace_eq_independent σ τ c β b hp, superTrace]
  refine sum_congr rfl fun a _ => sum_congr rfl fun I _ => ?_
  refine congrArg (Fiber.columnWeight τ (fun j => teichLift p (β j)) I * ·) ?_
  symm
  refine Fintype.sum_equiv (byCycle σ B) _ _ fun M => ?_
  rw [sign_byCycle, missing_byCycle,
    ← (cycle_tensor σ τ c I.val (fun i => M (cycleId σ i)) a hp).tsum_eq]

theorem independent_cycles (c : B → Option J → Bar p) (β : J → Bar p)
    (b : ℕ) [NeZero b] (hp : 2 ≤ p) :
    Grid.independent σ τ b (fun _ => c) β =
      ∑ a : J → Fin (p ^ b), ∑ I : Fiber.ColumnLayer τ (p ^ b) (Grid.digits a),
        Fiber.columnWeight τ (fun j => teichLift p (β j)) I *
        ∑ M : Cycles σ → Finset B, (∏ z, (-1 : ℂ_[p]) ^ (M z).card) *
          ∑' x : A → Raw.Index B J, ∏ i,
            matrixEntry (rowOp τ c I.val (M (cycleId σ i)) a hp) (x (σ i)) (x i) :=
  independent_rows σ τ (fun _ => c) β b hp

end GpFruit.Word
end
end

/- Loops -/
section
open Finset Equiv Filter GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical Topology
noncomputable section
namespace GpFruit.Loops
open Descent Silent

variable {p n : ℕ} [Fact p.Prime] {A I : Type} [Fintype A]

abbrev Operator (p : ℕ) [Fact p.Prime] (I : Type) := Raw.Space p I →L[ℂ_[p]] Raw.Space p I

lemma cofinite_sum {X : A → Type} {u : (∀ i, X i) → ℂ_[p]} {W : ∀ i, X i → ℝ}
    (hW : ∀ i, Tendsto (W i) cofinite (𝓝 0))
    (hu : ∀ x i, ‖u x‖ ≤ W i (x i)) : Summable u := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    tendsto_zero_iff_norm_tendsto_zero,Metric.tendsto_nhds]
  intro ε hε
  have hf (i : A) : {a | ¬ W i a < ε}.Finite :=
    (hW i).eventually (gt_mem_nhds hε)
  let s := Fintype.piFinset fun i => (hf i).toFinset
  filter_upwards [s.finite_toSet.compl_mem_cofinite] with x hx
  rw [Real.dist_eq,sub_zero,abs_norm]
  by_contra! he
  exact hx (Fintype.mem_piFinset.mpr fun i =>
    (hf i).mem_toFinset.mpr (not_lt.mpr (he.trans (hu x i))))

lemma product_le (f : A → ℂ_[p]) (h : ∀ i, ‖f i‖ ≤ 1) (i : A) :
    ‖∏ j, f j‖ ≤ ‖f i‖ := by
  rw [norm_prod,← mul_prod_erase _ _ (mem_univ i)]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => h j)

lemma sums_pi {X : A → Type} {f : ∀ i, X i → ℂ_[p]} {L : A → ℂ_[p]}
    (h : ∀ i, HasSum (f i) (L i)) (hf : ∀ i x, ‖f i x‖ ≤ 1) :
    HasSum (fun x : ∀ i, X i => ∏ i, f i (x i)) (∏ i, L i) := by
  have hs : Summable (fun x : ∀ i, X i => ∏ i, f i (x i)) := by
    apply cofinite_sum (W:=fun i z => ‖f i z‖)
    · intro i
      have he := (h i).summable
      rwa [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
        tendsto_zero_iff_norm_tendsto_zero] at he
    exact fun x => product_le _ (fun i => hf i (x i))
  have hc : Tendsto (Fintype.piFinset (α:=A) (δ:=X)) atTop atTop := by
    apply tendsto_atTop.2
    intro s
    filter_upwards [eventually_ge_atTop (fun i => s.image (fun x => x i))] with t ht
    exact fun x hx => Fintype.mem_piFinset.mpr fun i =>
      ht i (mem_image.mpr ⟨x,hx,rfl⟩)
  have hl := hs.hasSum.comp hc
  simp only [Function.comp_def,← Finset.prod_univ_sum] at hl
  have hr : Tendsto (fun s : ∀ i, Finset (X i) => ∏ i, ∑ x ∈ s i, f i x)
      atTop (𝓝 (∏ i, L i)) := by
    refine tendsto_finsetProd _ fun i _ => (h i).comp ?_
    apply tendsto_atTop.2
    intro s
    filter_upwards [eventually_ge_atTop (Function.update (fun i => (∅ : Finset (X i))) i s)]
      with t ht
    simpa only [Function.update_self] using ht i
  exact (tendsto_nhds_unique hl hr) ▸ hs.hasSum

lemma prod_grid {X Y : Type} {f : X × Y → ℂ_[p]} {g : X → ℂ_[p]}
    (hf : Summable f) {L : ℂ_[p]} (hg : HasSum g L)
    (he : ∀ x, HasSum (fun y => f (x,y)) (g x)) : HasSum f L := by
  have ht := hf.tsum_prod
  simp_rw [fun x => (he x).tsum_eq] at ht
  rw [← hg.tsum_eq,← ht]
  exact hf.hasSum

variable {U : Operator p I}

lemma elem_le (U : Operator p I) (y x : I) :
    ‖matrixEntry U y x‖ ≤ rowSup U y := by
  simpa only [PosReal.one_val,div_one,mul_one] using weighted_matrixEntry_le_rowSup U y x

def arc (U : Operator p I) (x y : I) (z : Fin n → I) : ℂ_[p] :=
  ∏ i : Fin (n+1), matrixEntry U ((Fin.snoc z y : Fin (n+1) → I) i) ((Fin.cons x z : Fin (n+1) → I) i)

lemma arc_snoc (U : Operator p I) (x y w : I) (z : Fin n → I) :
    arc U x y (Fin.snoc z w : Fin (n+1) → I) = matrixEntry U y w * arc U x w z := by
  rw [arc,Fin.prod_univ_castSucc,Fin.cons_snoc_eq_snoc_cons,mul_comm]
  simp only [Fin.snoc_last,Fin.snoc_castSucc,arc]

lemma summable_arc (hu : IsNuclear U) (hn : ‖U‖ ≤ 1) (x y : I) :
    Summable (arc (n:=n) U x y) := by
  apply cofinite_sum (W:=fun _ => rowSup U) (fun _ => hu)
  intro z i
  let f (a : Fin (n+1)) := matrixEntry U ((Fin.snoc z y : Fin (n+1) → I) a) ((Fin.cons x z : Fin (n+1) → I) a)
  have h : ∀ i, ‖f i‖ ≤ 1 := fun i => (elem_le U _ _).trans ((rowSup_le_norm _ _).trans hn)
  refine (product_le f h i.castSucc).trans ?_
  simp only [f,Fin.snoc_castSucc]
  exact elem_le U _ _

theorem arc_hasSum (hu : IsNuclear U) (hn : ‖U‖ ≤ 1) (n : ℕ) (x y : I) :
    HasSum (arc (n:=n) U x y) (matrixEntry (U^(n+1)) y x) := by
  induction n generalizing y with
  | zero =>
    have hz (z : Fin 0 → I) : (Fin.snoc z y : Fin 1 → I) 0 = y := by
      change (Fin.snoc z y : Fin 1 → I) (Fin.last 0) = y
      rw [Fin.snoc_last]
    simpa [arc,hz] using hasSum_fintype (arc (n:=0) U x y)
  | succ n ih =>
    let e := Fin.snocEquiv (n:=n) (fun _ => I)
    apply e.hasSum_iff.mp
    have hs := e.summable_iff.mpr (summable_arc (n:=n+1) hu hn x y)
    have he : U^(n+1+1) = U.comp (U^(n+1)) := by rw [pow_succ']; rfl
    rw [he,matrixEntry_comp]
    have hg := summable_matrixEntry_mul U ((U^(n+1)) (pt _ x)) y
    refine prod_grid hs hg.hasSum fun w => ?_
    refine ((ih w).mul_left (matrixEntry U y w)).congr_fun fun z => ?_
    exact arc_snoc U x y w z

def loop (σ : Perm A) (U : Operator p I) (x : A → I) :=
  ∏ i, matrixEntry U (x (σ i)) (x i)

lemma summable_loop (σ : Perm A) (hu : IsNuclear U) (hn : ‖U‖ ≤ 1) :
    Summable (loop σ U) := by
  apply cofinite_sum (W:=fun _ => rowSup U) (fun _ => hu)
  intro x i
  refine (product_le (fun j => matrixEntry U (x (σ j)) (x j))
    (fun _ => (elem_le U _ _).trans ((rowSup_le_norm _ _).trans hn)) (σ.symm i)).trans ?_
  rw [apply_symm_apply]
  exact elem_le U _ _

theorem loop_rotate (hu : IsNuclear U) (hn : ‖U‖ ≤ 1) (n : ℕ) :
    HasSum (loop (finRotate (n+1)) U) (nuclearTrace (U^(n+1))) := by
  let e := Fin.consEquiv (n:=n) (fun _ => I)
  apply e.hasSum_iff.mp
  have hs := e.summable_iff.mpr (summable_loop (finRotate (n+1)) hu hn)
  have hd : Summable (fun x => matrixEntry (U^(n+1)) x x) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
      tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => elem_le _ _ _) (hu.pow (Nat.succ_pos n))
  refine prod_grid hs hd.hasSum fun x => ?_
  refine (arc_hasSum hu hn n x x).congr_fun fun z => ?_
  simp only [arc,Fin.snoc_eq_cons_rotate,loop,e,Fin.consEquiv_apply,Function.comp_apply]

variable (σ : Perm A)

lemma full_period (hs : reaches σ) (a : A) :
    Function.minimalPeriod σ a = Fintype.card A := by
  have hu : roundSet σ a = univ := by
    refine eq_univ_of_forall fun i => ?_
    obtain ⟨n,rfl⟩ := hs a i
    induction n with
    | zero => simp only [pow_zero,Perm.one_apply]; exact round_start σ a
    | succ n ih => rw [pow_succ',Perm.mul_apply]; exact round_stable σ a _ ih
  have he := congrArg Finset.card hu
  rw [roundSet,card_image_of_injOn (round_inj σ a),card_range,card_univ] at he
  exact he

def ordering (hs : reaches σ) (a : A) (hc : Fintype.card A = n+1) :
    Fin (n+1) ≃ A := by
  refine Equiv.ofBijective (fun i => (σ^i.val) a)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by rw [Fintype.card_fin,hc]⟩)
  intro i j he
  have hm := (full_period σ hs a).trans hc
  exact Fin.ext (round_inj σ a (mem_range.mpr (hm.symm ▸ i.isLt))
    (mem_range.mpr (hm.symm ▸ j.isLt)) (by simpa only [Perm.coe_pow] using he))

lemma ordering_step (hs : reaches σ) (a : A) (hc : Fintype.card A = n+1) (i : Fin (n+1)) :
    ordering σ hs a hc (finRotate _ i) = σ (ordering σ hs a hc i) := by
  change (σ^(finRotate _ i).val) a = σ ((σ^i.val) a)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [finRotate_last,Fin.val_zero,pow_zero,Perm.one_apply,Fin.val_last,
      ← Perm.mul_apply,← pow_succ',← hc,cycle_return σ hs]
  rw [show finRotate (n+1) j.castSucc = j.succ from finRotate_of_lt j.isLt,Fin.val_succ,Fin.val_castSucc,pow_succ',Perm.mul_apply]

theorem single_loop [Nonempty A] (hs : reaches σ) (hu : IsNuclear U) (hn : ‖U‖ ≤ 1) :
    HasSum (loop σ U) (nuclearTrace (U ^ Fintype.card A)) := by
  let a := Classical.arbitrary A
  let n := Fintype.card A - 1
  have hc : Fintype.card A = n+1 := (Nat.sub_add_cancel Fintype.card_pos).symm
  let e := ordering σ hs a hc
  let E : (A → I) ≃ (Fin (n+1) → I) := Equiv.arrowCongr e.symm (Equiv.refl I)
  rw [hc]
  refine (E.hasSum_iff.mpr (loop_rotate hu hn n)).congr_fun fun x => ?_
  change (∏ i, matrixEntry U (x (σ i)) (x i)) =
    ∏ j, matrixEntry U (x (e (finRotate _ j))) (x (e j))
  rw [← Equiv.prod_comp e (fun i => matrixEntry U (x (σ i)) (x i))]
  simp only [e,ordering_step]

def partition (I : Type) : (A → I) ≃ (∀ c : Cycles σ, Rows σ c → I) where
  toFun x _ i := x i.val
  invFun := glue σ
  left_inv _ := rfl
  right_inv _ := funext fun c => funext (glue_on σ _ c)

def many (V : Cycles σ → Operator p I) (x : A → I) : ℂ_[p] :=
  ∏ i, matrixEntry (V (cycleId σ i)) (x (σ i)) (x i)

theorem traces (V : Cycles σ → Operator p I) (hu : ∀ c, IsNuclear (V c)) (hn : ∀ c, ‖V c‖ ≤ 1) :
    HasSum (many σ V) (∏ c, nuclearTrace ((V c)^Fintype.card (Rows σ c))) := by
  have h (c : Cycles σ) :
      HasSum (loop (cyclePerm σ c) (V c)) (nuclearTrace ((V c)^Fintype.card (Rows σ c))) := by
    let _ := cycle_nonempty σ c
    exact single_loop _ (cycle_reaches σ c) (hu c) (hn c)
  have he (c : Cycles σ) (x : Rows σ c → I) : ‖loop (cyclePerm σ c) (V c) x‖ ≤ 1 := by
    rw [loop,norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ =>
      (elem_le _ _ _).trans ((rowSup_le_norm _ _).trans (hn c))
  refine ((partition σ I).hasSum_iff.mpr (sums_pi h he)).congr_fun fun x => ?_
  rw [many,← Fintype.prod_fiberwise (cycleId σ)]
  refine prod_congr rfl fun c _ => prod_congr rfl fun i _ => ?_
  rw [i.property]
  rfl

theorem signed_traces {B : Type} [Fintype B] (V : Finset B → Operator p I)
    (hu : ∀ m, IsNuclear (V m)) (hn : ∀ m, ‖V m‖ ≤ 1) :
    (∑ M : Cycles σ → Finset B, (∏ c, (-1:ℂ_[p]) ^ (M c).card) *
      ∑' x, many σ (fun z => V (M z)) x) =
    ∏ c, ∑ m : Finset B, (-1:ℂ_[p]) ^ m.card *
      nuclearTrace ((V m)^Fintype.card (Rows σ c)) := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun M _ => by
    rw [(traces σ (fun z => V (M z)) (fun _ => hu _) (fun _ => hn _)).tsum_eq,prod_mul_distrib]

end GpFruit.Loops
end
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPCartier
section
-- Adapted from DswStepPerturbedSawinSum/Cartier by @xiao-qiu-qiu 10423e4295.


/- RawChain -/
section
open Finset GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Raw
open LinearTheta

variable {p : ℕ} [Fact p.Prime] {B J : Type}
variable {a : J → ℕ} {x y : Index B J} {l : B} {j : Option J} {k : Digit B J}

def slide (n : ℕ) (l : B) (j : Option J) (x : Index B J) : Index B J :=
  (fun i => x.1 i + if i = l then n else 0, fun v => x.2 v + if some v = j then n else 0)

lemma shift_injective (l : B) (j : Option J) : Function.Injective (shift l j) := by
  intro x y h
  apply Prod.ext
  · funext i
    exact Nat.add_right_cancel (congrArg (fun z => z.1 i) h :
      x.1 i + (if i=l then 1 else 0) = y.1 i + (if i=l then 1 else 0))
  funext v
  exact Nat.add_right_cancel (congrArg (fun z => z.2 v) h :
    x.2 v + (if some v=j then 1 else 0) = y.2 v + (if some v=j then 1 else 0))

def pull {R : Type} [Zero R] (l : B) (j : Option J) (f : Index B J → R) (y : Index B J) :=
  if h : ∃ z, shift l j z = y then f h.choose else 0

lemma pull_shift {R : Type} [Zero R] (l : B) (j : Option J) (f : Index B J → R)
    (x : Index B J) : pull l j f (shift l j x) = f x := by
  have h : ∃ z, shift l j z = shift l j x := ⟨x,rfl⟩
  rw [pull,dite_eq_left h,shift_injective l j h.choose_spec]

lemma pull_zero {R : Type} [Zero R] (f : Index B J → R)
    (h : ¬ ∃ z, shift l j z = y) : pull l j f y = 0 := dite_eq_right h

def bump (n : ℕ) (s : B × Option J) (k : Digit B J) : Digit B J :=
  fun u => k u + if u = s then n else 0

def dropAt (n : ℕ) (s : B × Option J) (k : Digit B J) : Digit B J :=
  fun u => k u - if u = s then n else 0

lemma drop_bump (n : ℕ) (s : B × Option J) (k : Digit B J) :
    dropAt n s (bump n s k) = k := by
  funext u
  simp [dropAt,bump]

lemma bump_drop {n : ℕ} {s : B × Option J} (h : n ≤ k s) :
    bump n s (dropAt n s k) = k := by
  funext u
  by_cases hu : u = s
  · simp [hu,bump,dropAt,Nat.sub_add_cancel h]
  simp [bump,dropAt,hu]

lemma bump_injective (n : ℕ) (s : B × Option J) : Function.Injective (bump n s) :=
  (show Function.LeftInverse (dropAt n s) (bump n s) from drop_bump n s).injective

variable [Fintype B] [Fintype J] {c : B → Option J → Bar p}

lemma advances_bump (p : ℕ) (a : J → ℕ) (x y : Index B J) (k : Digit B J)
    (n : ℕ) (l : B) (j : Option J) :
    advances p a x y (bump n (l,j) k) ↔ advances p a (slide n l j x) y k := by
  unfold advances
  apply and_congr
  · apply forall_congr'
    intro i
    by_cases h : i = l
    · simp [bump,slide,h,sum_add_distrib,add_comm,add_left_comm,add_assoc]
    simp [bump,slide,h]
  apply forall_congr'
  intro v
  by_cases h : some v = j
  · simp [bump,slide,h,sum_add_distrib,add_comm,add_left_comm,add_assoc]
  simp [bump,slide,h]

lemma slide_carry (p : ℕ) (a : J → ℕ) (x y : Index B J) (k : Digit B J)
    (l : B) (j : Option J) :
    advances p a (slide p l j x) (shift l j y) k ↔ advances p a x y k := by
  unfold advances slide shift
  apply and_congr
  · apply forall_congr'
    intro i
    by_cases h : i = l <;> simp [h,mul_add,← add_assoc]
  apply forall_congr'
  intro v
  by_cases h : some v = j <;> simp [h,mul_add,← add_assoc,add_right_comm] <;> omega

lemma advances.preimage (ha : ∀ v, a v < p) (h : advances p a (slide p l j x) y k) :
    ∃ z, shift l j z = y := by
  have hl : 0 < y.1 l := by
    by_contra! h₀
    have e := h.1 l
    simp [slide,show y.1 l = 0 by omega] at e
    have hp := (Fact.out : p.Prime).pos
    omega
  have hj (v : J) (hv : some v = j) : 0 < y.2 v := by
    by_contra! h₀
    have e := h.2 v
    simp [slide,hv,show y.2 v = 0 by omega] at e
    have hv' := ha v
    omega
  refine ⟨(fun i => y.1 i - if i = l then 1 else 0,
    fun v => y.2 v - if some v = j then 1 else 0),?_⟩
  apply Prod.ext
  · funext i
    by_cases hi : i=l
    · simp [shift,hi,Nat.sub_add_cancel hl]
    simp [shift,hi]
  funext v
  by_cases hv : some v=j
  · simp [shift,hv,Nat.sub_add_cancel (hj v hv)]
  simp [shift,hv]

lemma raw_carry (ha : ∀ v, a v < p) (c : B → Option J → Bar p)
    (l : B) (j : Option J) (x y : Index B J) :
    raw c a y (slide p l j x) = pull l j (fun z => raw c a z x) y := by
  by_cases h : ∃ z, shift l j z = y
  · obtain ⟨z,rfl⟩ := h
    rw [pull_shift]
    exact tsum_congr fun k => by simp only [slice,slide_carry]
  rw [pull_zero _ h,raw]
  have hz : slice c a y (slide p l j x) = 0 := by
    funext k
    exact ite_eq_right fun hk => h (hk.preimage ha)
  simp [hz]

def atom (c : B → Option J → Bar p) (k : Digit B J) (s : B × Option J) : ℂ_[p] :=
  co p (k s) * teichLift p (c s.1 s.2) ^ k s

def termBack (c : B → Option J → Bar p) (s : B × Option J) (n : ℕ) (k : Digit B J) :=
  if n ≤ k s then term c (dropAt n s k) else 0

lemma term_at (c : B → Option J → Bar p) (k : Digit B J) (s : B × Option J) :
    term c k = atom c k s * ∏ u ∈ univ.erase s, atom c k u := by
  rw [mul_prod_erase _ _ (mem_univ _),Fintype.prod_prod_type]
  rfl

lemma termBack_at (c : B → Option J → Bar p) (s : B × Option J)
    (n : ℕ) (k : Digit B J) :
    teichLift p (c s.1 s.2)^n * termBack c s n k =
      (if n ≤ k s then co p (k s - n) else 0) *
        teichLift p (c s.1 s.2)^(k s) * ∏ u ∈ univ.erase s, atom c k u := by
  rw [termBack]
  split
  · rename_i hn
    have he : (∏ u ∈ univ.erase s, atom c (dropAt n s k) u) =
        ∏ u ∈ univ.erase s, atom c k u :=
      prod_congr rfl fun u hu => by simp [atom,dropAt,(mem_erase.mp hu).1]
    rw [term_at c _ s,he,show atom c (dropAt n s k) s =
      co p (k s - n) * teichLift p (c s.1 s.2)^(k s-n) by simp [atom,dropAt]]
    have hq : teichLift p (c s.1 s.2)^(k s) =
        teichLift p (c s.1 s.2)^n * teichLift p (c s.1 s.2)^(k s-n) := by
      rw [← pow_add,Nat.add_sub_of_le hn]
    rw [hq]
    ring
  simp

lemma term_rec (c : B → Option J → Bar p) (s : B × Option J) (k : Digit B J) :
    (k s:ℂ_[p]) * term c k =
      dworkGamma p * teichLift p (c s.1 s.2) * termBack c s 1 k -
      (p:ℂ_[p]) * dworkGamma p * teichLift p (c s.1 s.2)^p * termBack c s p k := by
  have he := termBack_at c s 1 k
  rw [pow_one] at he
  rw [mul_assoc (dworkGamma p),he,mul_assoc ((p:ℂ_[p]) * dworkGamma p),termBack_at]
  rw [term_at c k s,atom,← mul_assoc,← mul_assoc,log_formula]
  split_ifs <;> ring

def sliceBack (c : B → Option J → Bar p) (a : J → ℕ) (y x : Index B J)
    (s : B × Option J) (n : ℕ) (k : Digit B J) :=
  if advances p a x y k then termBack c s n k else 0

lemma sum_back (c : B → Option J → Bar p) (a : J → ℕ) (y x : Index B J)
    (s : B × Option J) (n : ℕ) :
    HasSum (sliceBack c a y x s n) (raw c a y (slide n s.1 s.2 x)) := by
  have h : Function.support (sliceBack c a y x s n) ⊆ Set.range (bump n s) := by
    intro k hk
    by_cases hh : n ≤ k s
    · exact ⟨_,bump_drop hh⟩
    exact (hk (by simp [sliceBack,termBack,hh])).elim
  have hz (k) (hk : k ∉ Set.range (bump n s)) : sliceBack c a y x s n k = 0 :=
    Classical.byContradiction fun he => hk (h he)
  apply ((bump_injective n s).hasSum_iff hz).mp
  refine (summable_slice c a y (slide n s.1 s.2 x)).hasSum.congr_fun fun k => ?_
  rcases s with ⟨l,j⟩
  simp only [sliceBack,Function.comp_apply,advances_bump,termBack,drop_bump,slice]
  rw [ite_eq_left (show n ≤ bump n (l,j) k (l,j) by simp [bump])]

def moment (c : B → Option J → Bar p) (a : J → ℕ) (y x : Index B J)
    (s : B × Option J) : ℂ_[p] :=
  ∑' k : Digit B J, (k s:ℂ_[p]) * slice c a y x k

theorem moment_hasSum (c : B → Option J → Bar p) (a : J → ℕ) (y x : Index B J)
    (s : B × Option J) :
    HasSum (fun k : Digit B J => (k s:ℂ_[p]) * slice c a y x k)
      (dworkGamma p * teichLift p (c s.1 s.2) * raw c a y (shift s.1 s.2 x) -
        (p:ℂ_[p]) * dworkGamma p * teichLift p (c s.1 s.2)^p *
          raw c a y (slide p s.1 s.2 x)) := by
  refine (((sum_back c a y x s 1).mul_left (dworkGamma p * teichLift p (c s.1 s.2))).sub
    ((sum_back c a y x s p).mul_left ((p:ℂ_[p]) * dworkGamma p *
      teichLift p (c s.1 s.2)^p))).congr_fun fun k => ?_
  simp only [sliceBack,slice]
  split
  · exact term_rec _ _ _
  simp

theorem moment_eq (ha : ∀ v, a v < p) (c : B → Option J → Bar p)
    (y x : Index B J) (l : B) (j : Option J) :
    moment c a y x (l,j) =
      dworkGamma p * teichLift p (c l j) * raw c a y (shift l j x) -
        (p:ℂ_[p]) * dworkGamma p * teichLift p (c l j)^p *
          pull l j (fun z => raw c a z x) y := by
  rw [← raw_carry ha]
  exact (moment_hasSum c a y x (l,j)).tsum_eq

theorem row_moment (c : B → Option J → Bar p) (a : J → ℕ)
    (y x : Index B J) (l : B) :
    (∑ j, moment c a y x (l,j)) =
      ((p:ℂ_[p]) * y.1 l - x.1 l) * raw c a y x := by
  have hm (j) : HasSum (fun k : Digit B J => (k (l,j):ℂ_[p]) * slice c a y x k)
      (moment c a y x (l,j)) := (moment_hasSum c a y x (l,j)).summable.hasSum
  refine HasSum.unique (hasSum_sum fun j _ => hm j) ?_
  refine ((summable_slice c a y x).hasSum.mul_left _).congr_fun fun k => ?_
  rw [← sum_mul,← Nat.cast_sum,slice]
  split
  · rename_i h
    have he : ((∑ j, k (l,j)):ℕ) + x.1 l = p*y.1 l := h.1 l
    congr 1
    exact eq_sub_of_add_eq (by exact_mod_cast he)
  simp

theorem col_moment (c : B → Option J → Bar p) (a : J → ℕ)
    (y x : Index B J) (j : J) :
    (∑ l, moment c a y x (l,some j)) =
      ((p:ℂ_[p]) * y.2 j + a j - x.2 j) * raw c a y x := by
  have hm (l) : HasSum (fun k : Digit B J => (k (l,some j):ℂ_[p]) * slice c a y x k)
      (moment c a y x (l,some j)) := (moment_hasSum c a y x (l,some j)).summable.hasSum
  refine HasSum.unique (hasSum_sum fun l _ => hm l) ?_
  refine ((summable_slice c a y x).hasSum.mul_left _).congr_fun fun k => ?_
  rw [← sum_mul,← Nat.cast_sum,slice]
  split
  · rename_i h
    congr 1
    exact eq_sub_of_add_eq (by exact_mod_cast h.2 j)
  simp

end GpFruit.Raw
end

open Finset GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Raw

variable {p t : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]
variable {a : J → ℕ} {x y : Index B J} {l : B} {j : Option J} {k : Digit B J}
variable {c : B → Option J → Bar p} {M : Finset B}

lemma mass_shift (l : B) (j : Option J) (x : Index B J) :
    mass (shift l j x) = mass x + 1 := by
  simp [mass,shift,sum_add_distrib]

lemma deg_shift_le (l : B) (j : Option J) (x : Index B J) :
    degX (shift l j x) ≤ degX x + 1 := by
  cases j <;> simp [degX,shift,sum_add_distrib]

lemma valid.shifted (h : valid t M x) (l : B) (j : Option J) :
    valid t M (shift l j x) := by
  refine ⟨fun i hi => (h.1 i hi).trans_le (Nat.le_add_right _ _),?_⟩
  have he := h.2
  rw [mass_shift]
  have hd := deg_shift_le l j x
  omega

lemma valid.erase (h : valid t M x) (hl : 0 < x.1 l) :
    valid t (M.erase l) x := by
  refine ⟨fun i hi => ?_,h.2⟩
  by_cases he : i=l
  · exact he.symm ▸ hl
  exact h.1 i fun hm => hi (mem_erase.mpr ⟨he,hm⟩)

lemma valid.raised (h : valid (t+1) M x) (j : Option J) : valid t M (raiseX j x) := by
  have he : degX (raiseX j x) ≤ degX x + 1 := by
    cases j <;> simp [degX,raiseX,sum_add_distrib]
  have hd := h.2
  exact ⟨h.1,show degX (raiseX j x) + t ≤ Raw.mass x by omega⟩

def permits (p t : ℕ) (a : J → ℕ) := (p-1)*t ≤ ∑ j, a j

lemma advances.degree (h : advances p a x y k) :
    p * degX y + (∑ j, a j) ≤ (∑ i, ∑ j, k (i,j)) + degX x := by
  rw [degX,mul_sum,← sum_add_distrib]
  simp only [← h.2,sum_add_distrib,degX]
  apply Nat.add_le_add_right
  rw [sum_comm]
  exact sum_le_sum fun i _ => by rw [Fintype.sum_option]; exact Nat.le_add_left _ _

lemma advances.valid (h : advances p a x y k) (ht : permits p t a) (hx : valid t M x) :
    valid t M y := by
  refine ⟨fun l hl => ?_,?_⟩
  · have h₁ := h.1 l
    by_contra! hy
    rw [show y.1 l = 0 by omega,mul_zero] at h₁
    have h₂ := hx.1 l hl
    omega
  have hp := (Fact.out : p.Prime).pos
  apply Nat.le_of_mul_le_mul_left _ hp
  have ht' : p*t ≤ (∑ j, a j) + t := by
    unfold permits at ht
    simpa only [← Nat.succ_mul,show (p-1).succ=p by omega] using Nat.add_le_add_right ht t
  rw [mul_add,← h.mass_eq]
  exact (Nat.add_le_add_left ht' _).trans (by
    rw [← add_assoc]
    refine (Nat.add_le_add_right h.degree _).trans ?_
    rw [add_assoc]
    exact Nat.add_le_add_left hx.2 _)

def core (c : B → Option J → Bar p) (M : Finset B) (a : J → ℕ) (y x : Index B J) :=
  normFac p M y x * raw c a y x

def powerUp (c : B → Option J → Bar p) (l : B) (j : Option J) := c l j ^ p

lemma entry_eq (c : B → Option J → Bar p) (ht : permits p t a)
    (hx : valid t M x) (y : Index B J) : entry c t M a y x = core c M a y x := by
  by_cases h : valid t M y
  · exact ite_eq_left ⟨h,hx⟩
  have he : slice c a y x = 0 := by
    funext k
    exact ite_eq_right fun hk => h (hk.valid ht hx)
  simp [entry,core,h,raw,he]

lemma shift_in (p : ℕ) [Fact p.Prime] (M : Finset B) (x y : Index B J)
    (l : B) (j : Option J) :
    normFac p M y (shift l j x) = normFac p M y x * dworkGamma p := by
  rw [normFac,normFac,mass_shift,pow_succ]
  ring

lemma shift_out (p : ℕ) [Fact p.Prime] (M : Finset B) (x y : Index B J)
    (l : B) (j : Option J) :
    normFac p M (shift l j y) x * dworkGamma p = normFac p M y x := by
  rw [normFac,normFac,mass_shift,pow_succ]
  have he := gamma_ne p
  field_simp

lemma erase_fac (p : ℕ) [Fact p.Prime] (hl : l ∈ M) (x y : Index B J) :
    (p:ℂ_[p]) * normFac p (M.erase l) y x = normFac p M y x := by
  have he := Finset.card_erase_add_one hl
  unfold normFac
  conv_rhs => rw [← he,pow_succ]
  ring

lemma core_erase (c : B → Option J → Bar p) (a : J → ℕ) (hl : l ∈ M) (x y : Index B J) :
    (p:ℂ_[p]) * core c (M.erase l) a y x = core c M a y x := by
  rw [core,core,← mul_assoc,erase_fac p hl]

lemma core_pull (c : B → Option J → Bar p) (M : Finset B) (a : J → ℕ)
    (x y : Index B J) (l : B) (j : Option J) :
    pull l j (fun z => core c M a z x) y =
      normFac p M y x * dworkGamma p * pull l j (fun z => raw c a z x) y := by
  by_cases h : ∃ z, shift l j z = y
  · obtain ⟨z,rfl⟩ := h
    rw [pull_shift,pull_shift,shift_out,core]
  rw [pull_zero _ h,pull_zero _ h,mul_zero]

lemma moment_normal (ha : ∀ v, a v < p) (c : B → Option J → Bar p) (M : Finset B)
    (y x : Index B J) (l : B) (j : Option J) :
    normFac p M y x * moment c a y x (l,j) =
      teichLift p (c l j) * core c M a y (shift l j x) -
      (p:ℂ_[p]) * (teichLift p (powerUp c l j) * pull l j (fun z => core c M a z x) y) := by
  rw [moment_eq ha,core_pull,powerUp,teichLift_pow,core,shift_in]
  ring

theorem core_row (ha : ∀ v, a v < p) (c : B → Option J → Bar p) (M : Finset B)
    (y x : Index B J) (l : B) :
    (x.1 l:ℂ_[p]) * core c M a y x +
        (∑ j, teichLift p (c l j) * core c M a y (shift l j x)) =
      (p:ℂ_[p]) * ((y.1 l:ℂ_[p]) * core c M a y x +
        ∑ j, teichLift p (powerUp c l j) * pull l j (fun z => core c M a z x) y) := by
  have h := congrArg (fun v => normFac p M y x * v) (row_moment c a y x l)
  simp only [mul_sum,moment_normal ha,sum_sub_distrib] at h
  rw [← mul_sum (a:=(p:ℂ_[p]))] at h
  rw [show core c M a y x = normFac p M y x * raw c a y x from rfl]
  linear_combination h

theorem core_col (ha : ∀ v, a v < p) (c : B → Option J → Bar p) (M : Finset B)
    (y x : Index B J) (j : J) :
    (x.2 j:ℂ_[p]) * core c M a y x +
        (∑ l, teichLift p (c l (some j)) * core c M a y (shift l (some j) x)) =
      ((p:ℂ_[p]) * y.2 j + a j) * core c M a y x +
        (p:ℂ_[p]) * ∑ l, teichLift p (powerUp c l (some j)) *
          pull l (some j) (fun z => core c M a z x) y := by
  have h := congrArg (fun v => normFac p M y x * v) (col_moment c a y x j)
  simp only [mul_sum,moment_normal ha,sum_sub_distrib] at h
  rw [← mul_sum (a:=(p:ℂ_[p]))] at h
  rw [show core c M a y x = normFac p M y x * raw c a y x from rfl]
  linear_combination h

theorem entry_row (ha : ∀ v, a v < p) (ht : permits p t a)
    (c : B → Option J → Bar p) (hl : l ∈ M) (hx : valid t M x) (y : Index B J) :
    (x.1 l:ℂ_[p]) * entry c t (M.erase l) a y x +
        (∑ j, teichLift p (c l j) * entry c t (M.erase l) a y (shift l j x)) =
      (y.1 l:ℂ_[p]) * entry c t M a y x +
        ∑ j, teichLift p (powerUp c l j) * pull l j (fun z => entry c t M a z x) y := by
  have he : (p:ℂ_[p]) * ((x.1 l:ℂ_[p]) * entry c t (M.erase l) a y x) =
      (x.1 l:ℂ_[p]) * core c M a y x := by
    by_cases h : x.1 l = 0
    · simp [h]
    rw [entry_eq c ht (hx.erase (Nat.pos_of_ne_zero h)),mul_left_comm,core_erase c a hl]
  have hf (j : Option J) : valid t (M.erase l) (shift l j x) :=
    (hx.shifted l j).erase (by simp [shift])
  apply mul_left_cancel₀ (show (p:ℂ_[p]) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [mul_add,he,mul_sum]
  have hg (j : Option J) :
      (p:ℂ_[p]) * (teichLift p (c l j) * entry c t (M.erase l) a y (shift l j x)) =
        teichLift p (c l j) * core c M a y (shift l j x) := by
    rw [entry_eq c ht (hf j),mul_left_comm,core_erase c a hl]
  simp only [hg,entry_eq c ht hx]
  exact core_row ha _ _ _ _ _

theorem entry_col (ha : ∀ v, a v < p) (ht : permits p t a)
    (c : B → Option J → Bar p) (hx : valid t M x) (y : Index B J) (j : J) :
    (x.2 j:ℂ_[p]) * entry c t M a y x +
        (∑ l, teichLift p (c l (some j)) * entry c t M a y (shift l (some j) x)) =
      ((p:ℂ_[p]) * y.2 j + a j) * entry c t M a y x +
        (p:ℂ_[p]) * ∑ l, teichLift p (powerUp c l (some j)) *
          pull l (some j) (fun z => entry c t M a z x) y := by
  simp only [entry_eq c ht hx,entry_eq c ht (hx.shifted _ _)]
  exact core_col ha _ _ _ _ _

end GpFruit.Raw
end

open Finset GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Raw

variable {p t : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]
variable {a : J → ℕ} {x y : Index B J} {l : B} {j : J} {k : Digit B J}
variable {c : B → Option J → Bar p} {M : Finset B}

def up (a : J → ℕ) (j : J) := fun i => a i + if i = j then 1 else 0

def reset (a : J → ℕ) (j : J) := fun i => if i = j then 0 else a i

lemma raise_none (x : Index B J) : raiseX none x = x := by
  simp [raiseX]

lemma raise_injective (j : Option J) : Function.Injective (raiseX j : Index B J → Index B J) := by
  intro x y h
  apply Prod.ext
  · have he := congrArg Prod.fst h
    exact he
  funext i
  exact Nat.add_right_cancel (congrArg (fun z => z.2 i) h :
    x.2 i + (if some i=j then 1 else 0) = y.2 i + (if some i=j then 1 else 0))

lemma permits.up (h : permits p t a) (j : J) : permits p t (Raw.up a j) :=
  h.trans (sum_le_sum fun _ _ => Nat.le_add_right _ _)

lemma permits.lower (h : permits p (t+1) a) : permits p t a :=
  (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans h

lemma permits.reset (h : permits p (t+1) a) (hj : a j = p-1) : permits p t (Raw.reset a j) := by
  have he : ∑ i, a i = (∑ i, Raw.reset a j i) + (p-1) := by
    rw [← add_sum_erase _ a (mem_univ j),hj,
      ← add_sum_erase _ (Raw.reset a j) (mem_univ j),add_comm (p-1)]
    have hg : Raw.reset a j j = 0 := by simp [Raw.reset]
    rw [hg,zero_add]
    exact congrArg (fun n => n + (p-1)) <|
      sum_congr rfl fun i hi => by simp [Raw.reset,(mem_erase.mp hi).1]
  unfold permits at h
  rw [he,Nat.mul_succ] at h
  exact Nat.le_of_add_le_add_right h

lemma advances_up (p : ℕ) (a : J → ℕ) (x y : Index B J) (k : Digit B J) (j : J) :
    advances p (up a j) (raiseX (some j) x) y k ↔ advances p a x y k := by
  simp only [advances,up,raiseX,Option.some.injEq,← add_assoc,add_left_inj]

lemma advances_reset (p : ℕ) (a : J → ℕ) (x y : Index B J) (k : Digit B J)
    (j : J) (hj : a j = p-1) (hp : 0 < p) :
    advances p (reset a j) (raiseX (some j) x) (raiseX (some j) y) k ↔ advances p a x y k := by
  unfold advances
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  by_cases h : i=j
  · simp only [h,raiseX,Option.some.injEq,reset,mul_add,ite_true,mul_one,hj]
    omega
  simp [raiseX,reset,h]

lemma advances.raise_range {p : ℕ} {a : J → ℕ}
    (h : advances p (reset a j) (raiseX (some j) x) y k) :
    ∃ z, raiseX (some j) z = y := by
  have ht : 0 < y.2 j := by
    by_contra! hz
    have he := h.2 j
    simp [raiseX,reset,show y.2 j=0 by omega] at he
  refine ⟨(y.1,fun i => y.2 i - if i=j then 1 else 0),Prod.ext rfl ?_⟩
  funext i
  by_cases hi : i=j
  · simp [raiseX,hi,Nat.sub_add_cancel ht]
  simp [raiseX,hi]

theorem no_carry (ht : permits p t a) (c : B → Option J → Bar p)
    (hx : valid (t+1) M x) (j : J) (y : Index B J) :
    entry c t M (up a j) y (raiseX (some j) x) =
      entry c t M a y (raiseX none x) := by
  rw [entry_eq c (ht.up j) (hx.raised _),entry_eq c ht (hx.raised _),raise_none]
  simp only [core,normFac,mass,raw,slice,advances_up]
  rfl

theorem carry_zero (ht : permits p (t+1) a) (c : B → Option J → Bar p)
    (hx : valid (t+1) M x) (y : Index B J) :
    entry c t M a y (raiseX none x) = entry c (t+1) M a y x := by
  rw [entry_eq c ht.lower (hx.raised _),entry_eq c ht hx,raise_none]

theorem carry_hit (ht : permits p (t+1) a) (c : B → Option J → Bar p)
    (hx : valid (t+1) M x) (hj : a j = p-1) (y : Index B J) :
    entry c t M (reset a j) (raiseX (some j) y) (raiseX (some j) x) =
      entry c (t+1) M a y x := by
  rw [entry_eq c (ht.reset hj) (hx.raised _),entry_eq c ht hx]
  have hp := (Fact.out : p.Prime).pos
  simp only [core,normFac,mass,raw,slice,advances_reset p a _ _ _ _ hj hp]
  rfl

theorem carry_miss (c : B → Option J → Bar p)
    (hy : ¬ ∃ z, raiseX (some j) z = y) (a : J → ℕ)
    (t : ℕ) (M : Finset B) (x : Index B J) :
    entry c t M (reset a j) y (raiseX (some j) x) = 0 := by
  have h : slice c (reset a j) y (raiseX (some j) x) = 0 := by
    funext k
    exact ite_eq_right fun hk => hy hk.raise_range
  simp [entry,raw,h]

section CLM

variable {I K : Type}

abbrev basis (p : ℕ) [Fact p.Prime] (i : I) : Space p I := pt _ i

abbrev Op (p : ℕ) [Fact p.Prime] (I : Type) := Space p I →L[ℂ_[p]] Space p I

def along (p : ℕ) [Fact p.Prime] (f : I → K) : Space p I →L[ℂ_[p]] Space p K :=
  WeightedC0.mkCLM (fun i => basis p (f i)) 1 zero_le_one
    (fun i => by simp only [basis,pt_norm,PosReal.one_val,mul_one,le_refl])

lemma along_basis (p : ℕ) [Fact p.Prime] (f : I → K) (i : I) :
    along p f (basis p i) = basis p (f i) :=
  mk_points _ _ _ _

lemma along_coord {f : I → K} (hf : Function.Injective f) (v : Space p I) (i : I) :
    along p f v (f i) = v i := by
  have h : (WeightedC0.coordCLM (f i)).comp (along p f) = WeightedC0.coordCLM i := by
    apply eq_points
    intro j
    change along p f (basis p j) (f i) = basis p j i
    rw [along_basis,basis,basis,pt_apply,pt_apply,hf.eq_iff]
  exact DFunLike.congr_fun h v

lemma along_miss (f : I → K) {i : K} (hi : ¬ ∃ j, f j = i) (v : Space p I) :
    along p f v i = 0 := by
  have h : (WeightedC0.coordCLM i).comp (along p f) = 0 := by
    apply eq_points
    intro j
    change along p f (basis p j) i = 0
    rw [along_basis,basis,pt_apply,ite_eq_right (fun he => hi ⟨j,he.symm⟩)]
  exact DFunLike.congr_fun h v

def diagonal (p : ℕ) [Fact p.Prime] (f : I → ℕ) : Op p I :=
  WeightedC0.diagCLM (fun x => (f x:ℂ_[p])) 1 zero_le_one
    (fun x => norm_natCast_padicComplex_le_one p (f x))

lemma diagonal_basis (p : ℕ) [Fact p.Prime] (f : I → ℕ) (i : I) :
    diagonal p f (basis p i) = (f i:ℂ_[p]) • basis p i := by
  apply WeightedC0.ext
  intro j
  change (f j:ℂ_[p]) * basis p i j = (f i:ℂ_[p]) * basis p i j
  rw [basis,pt_apply]
  split
  · subst j; rfl
  simp

def restrictOp (p : ℕ) [Fact p.Prime] (t : ℕ) (M : Finset B) : Op p (Index B J) :=
  WeightedC0.diagCLM (fun x => if valid t M x then 1 else 0) 1 zero_le_one
    (fun _ => by split <;> simp)

lemma restricted (t : ℕ) (M : Finset B) (v : Space p (Index B J)) (h : lives t M v) :
    restrictOp p t M v = v := by
  apply WeightedC0.ext
  intro i
  change (if valid t M i then (1:ℂ_[p]) else 0) * v i = v i
  split
  · rw [one_mul]
  rw [zero_mul,h i ‹_›]

lemma on_lives {U V : Space p (Index B J) →L[ℂ_[p]] Space p K}
    (h : ∀ i, valid t M i → U (basis p i) = V (basis p i))
    (v : Space p (Index B J)) (hv : lives t M v) : U v = V v := by
  have he : U.comp (restrictOp p t M) = V.comp (restrictOp p t M) := by
    apply eq_points
    intro i
    have hi : restrictOp p t M (basis p i) =
        (if valid t M i then (1:ℂ_[p]) else 0) • basis p i := by
      apply WeightedC0.ext
      intro j
      change (if valid t M j then (1:ℂ_[p]) else 0) * basis p i j =
        (if valid t M i then (1:ℂ_[p]) else 0) * basis p i j
      rw [basis,pt_apply]
      by_cases hj : j=i <;> simp [hj]
    change U (restrictOp p t M (basis p i)) = V (restrictOp p t M (basis p i))
    rw [hi]
    split
    · rw [one_smul,h i ‹_›]
    simp
  simpa only [ContinuousLinearMap.comp_apply,restricted t M v hv] using DFunLike.congr_fun he v

end CLM

end GpFruit.Raw
end

open Finset GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Raw

variable {p t : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]
variable {a : J → ℕ} {x y : Index B J} {l : B} {j : J}
variable {c : B → Option J → Bar p} {M : Finset B}

def operator (hp : 5 ≤ p) (c : B → Option J → Bar p) (t : ℕ) (M : Finset B)
    (a : J → ℕ) := (transfer hp c t M a).choose

lemma nuclear (hp : 5 ≤ p) (c : B → Option J → Bar p) (t : ℕ) (M : Finset B)
    (a : J → ℕ) : IsNuclear (operator hp c t M a) :=
  (transfer hp c t M a).choose_spec.1

lemma norm_operator (hp : 5 ≤ p) (c : B → Option J → Bar p) (t : ℕ) (M : Finset B)
    (a : J → ℕ) : ‖operator hp c t M a‖ ≤ 1 :=
  (transfer hp c t M a).choose_spec.2.1

lemma matrix (hp : 5 ≤ p) (c : B → Option J → Bar p) (t : ℕ) (M : Finset B)
    (a : J → ℕ) (y x : Index B J) :
    matrixEntry (operator hp c t M a) y x = entry c t M a y x :=
  (transfer hp c t M a).choose_spec.2.2 y x

lemma op_basis (hp : 5 ≤ p) (c : B → Option J → Bar p) (t : ℕ) (M : Finset B)
    (a : J → ℕ) (x y : Index B J) :
    operator hp c t M a (basis p x) y = entry c t M a y x := matrix _ _ _ _ _ _ _

lemma op_bounds (hp : 5 ≤ p) (c : B → Option J → Bar p) (t : ℕ) (M : Finset B)
    (a : J → ℕ) (v : Space p (Index B J)) (y : Index B J) :
    ‖operator hp c t M a v y‖ ≤ bound p t M y * ‖v‖ := by
  have h : rowSup (operator hp c t M a) y ≤ bound p t M y := by
    apply (rowSup_le_iff (bound_nonneg _ _ _ _)).mpr
    intro x
    simpa only [PosReal.one_val,div_one,mul_one,matrix] using bound_entry hp c t M a y x
  have he := norm_apply_coord_mul_le_rowSup (operator hp c t M a) v y
  simp only [PosReal.one_val,mul_one] at he
  exact he.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

lemma op_lives (hp : 5 ≤ p) (c : B → Option J → Bar p) (t : ℕ) (M : Finset B)
    (a : J → ℕ) (v : Space p (Index B J)) : lives t M (operator hp c t M a v) := by
  intro y hy
  have he := op_bounds hp c t M a v y
  simpa [bound,hy] using he

lemma move_coord (l : B) (j : Option J) (v : Space p (Index B J)) (y : Index B J) :
    along p (shift l j) v y = pull l j v y := by
  by_cases h : ∃ z, shift l j z = y
  · obtain ⟨z,rfl⟩ := h
    rw [pull_shift,along_coord (shift_injective _ _)]
  rw [pull_zero _ h,along_miss _ h]

def Dy (c : B → Option J → Bar p) (l : B) : Op p (Index B J) :=
  diagonal p (fun x => x.1 l) +
    ∑ j, teichLift p (c l j) • along p (shift l j)

def Dx (c : B → Option J → Bar p) (j : J) : Op p (Index B J) :=
  diagonal p (fun x => x.2 j) +
    ∑ l, teichLift p (c l (some j)) • along p (shift l (some j))

lemma dy_pt (c : B → Option J → Bar p) (l : B) (x : Index B J) :
    Dy c l (basis p x) = (x.1 l:ℂ_[p]) • basis p x +
      ∑ j, teichLift p (c l j) • basis p (shift l j x) := by
  simp only [Dy,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,diagonal_basis,along_basis]

lemma dx_pt (c : B → Option J → Bar p) (j : J) (x : Index B J) :
    Dx c j (basis p x) = (x.2 j:ℂ_[p]) • basis p x +
      ∑ l, teichLift p (c l (some j)) • basis p (shift l (some j) x) := by
  simp only [Dx,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,diagonal_basis,along_basis]

lemma dy_eval (c : B → Option J → Bar p) (l : B) (v : Space p (Index B J)) (y : Index B J) :
    Dy c l v y = (y.1 l:ℂ_[p]) * v y +
      ∑ j, teichLift p (c l j) * pull l j v y := by
  simp only [Dy,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,WeightedC0.add_apply,WeightedC0.sum_apply,
    WeightedC0.smul_apply,move_coord]
  rfl

lemma dx_eval (c : B → Option J → Bar p) (j : J) (v : Space p (Index B J)) (y : Index B J) :
    Dx c j v y = (y.2 j:ℂ_[p]) * v y +
      ∑ l, teichLift p (c l (some j)) * pull l (some j) v y := by
  simp only [Dx,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,WeightedC0.add_apply,WeightedC0.sum_apply,
    WeightedC0.smul_apply,move_coord]
  rfl

theorem chain_Y (hp : 5 ≤ p) (ha : ∀ j, a j < p) (ht : permits p t a)
    (c : B → Option J → Bar p) (hl : l ∈ M) (v : Space p (Index B J)) (hv : lives t M v) :
    operator hp c t (M.erase l) a (Dy c l v) = Dy (powerUp c) l (operator hp c t M a v) := by
  refine on_lives (U:=(operator hp c t (M.erase l) a).comp (Dy c l))
    (V:=(Dy (powerUp c) l).comp (operator hp c t M a)) ?_ v hv
  intro x hx
  apply WeightedC0.ext
  intro y
  have hh : ⇑(operator hp c t M a (basis p x)) = fun z => entry c t M a z x :=
    funext (op_basis _ _ _ _ _ x)
  simp only [ContinuousLinearMap.comp_apply,dy_pt,map_add,map_smul,map_sum,
    WeightedC0.add_apply,WeightedC0.sum_apply,WeightedC0.smul_apply,dy_eval,hh,op_basis]
  exact entry_row ha ht c hl hx y

theorem chain_X (hp : 5 ≤ p) (ha : ∀ j, a j < p) (ht : permits p t a)
    (c : B → Option J → Bar p) (j : J) (v : Space p (Index B J)) (hv : lives t M v) :
    operator hp c t M a (Dx c j v) =
      (p:ℂ_[p]) • Dx (powerUp c) j (operator hp c t M a v) +
        (a j:ℂ_[p]) • operator hp c t M a v := by
  refine on_lives (U:=(operator hp c t M a).comp (Dx c j))
    (V:=(p:ℂ_[p]) • (Dx (powerUp c) j).comp (operator hp c t M a) +
        (a j:ℂ_[p]) • operator hp c t M a) ?_ v hv
  intro x hx
  apply WeightedC0.ext
  intro y
  have hh : ⇑(operator hp c t M a (basis p x)) = fun z => entry c t M a z x :=
    funext (op_basis _ _ _ _ _ x)
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,dx_pt,map_add,map_smul,map_sum,WeightedC0.add_apply,
    WeightedC0.sum_apply,WeightedC0.smul_apply,dx_eval,hh,op_basis]
  rw [entry_col ha ht c hx y j]
  ring

theorem chain_up (hp : 5 ≤ p) (ht : permits p t a)
    (c : B → Option J → Bar p) (j : J) (v : Space p (Index B J)) (hv : lives (t+1) M v) :
    operator hp c t M (up a j) (along p (raiseX (some j)) v) = operator hp c t M a v := by
  refine on_lives (U:=(operator hp c t M (up a j)).comp (along p (raiseX (some j))))
    (V:=operator hp c t M a) ?_ v hv
  intro x hx
  apply WeightedC0.ext
  intro y
  rw [ContinuousLinearMap.comp_apply,along_basis,op_basis,op_basis]
  simpa only [raise_none] using no_carry ht c hx j y

theorem chain_zero (hp : 5 ≤ p) (ht : permits p (t+1) a)
    (c : B → Option J → Bar p) (v : Space p (Index B J)) (hv : lives (t+1) M v) :
    operator hp c t M a v = operator hp c (t+1) M a v := by
  refine on_lives (U:=operator hp c t M a) (V:=operator hp c (t+1) M a) ?_ v hv
  intro x hx
  apply WeightedC0.ext
  intro y
  rw [op_basis,op_basis]
  simpa only [raise_none] using carry_zero ht c hx y

set_option maxHeartbeats 1200000 in
theorem chain_hit (hp : 5 ≤ p) (ht : permits p (t+1) a)
    (c : B → Option J → Bar p) (hj : a j = p-1)
    (v : Space p (Index B J)) (hv : lives (t+1) M v) :
    operator hp c t M (reset a j) (along p (raiseX (some j)) v) =
      along p (raiseX (some j)) (operator hp c (t+1) M a v) := by
  let E : Op p (Index B J) := along p (raiseX (some j))
  let F := operator hp c t M (reset a j)
  let G := operator hp c (t+1) M a
  have he (x : Index B J) (hx : valid (t+1) M x) :
      (F.comp E) (basis p x) = (E.comp G) (basis p x) := by
    apply WeightedC0.ext
    intro y
    simp only [F,E,G,ContinuousLinearMap.comp_apply,along_basis,op_basis]
    by_cases h : ∃ z, raiseX (some j) z = y
    · obtain ⟨z,rfl⟩ := h
      rw [along_coord (raise_injective _),op_basis,carry_hit ht c hx hj]
    rw [along_miss _ h,carry_miss _ h]
  have hh := on_lives (U:=F.comp E) (V:=E.comp G) he v hv
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply] at hh
  exact hh

end GpFruit.Raw
end
end

/- RawOrbit -/
section
open Finset GammaDwork Equiv GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Raw

abbrev Family (p : ℕ) [Fact p.Prime] (B J : Type) := Finset B → Op p (Index B J)

variable {p b t n : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]
variable {c c' c'' : B → Option J → Bar p} {M : Finset B} {a a' : J → ℕ}
variable {U V : Family p B J} {π τ : Perm J} {Q Q' : ℕ}

structure Branch (c c' : B → Option J → Bar p) (t : ℕ) (π : Perm J)
    (Q : ℕ) (a : J → ℕ) (U : Family p B J) : Prop where
  norm : ∀ M, ‖U M‖ ≤ 1
  stable : ∀ M v, lives t M v → lives t M (U M v)
  y : ∀ M i, i ∈ M → ∀ v, lives t M v →
    U (M.erase i) (Dy c i v) = Dy c' i (U M v)
  x : ∀ M j v, lives t M v →
    U M (Dx c j v) = (Q:ℂ_[p]) • Dx c' (π j) (U M v) + (a j:ℂ_[p]) • U M v

structure Active (t : ℕ) (U : Family p B J) : Prop where
  nuclear : ∀ M, IsNuclear (U M)
  range : ∀ M v, lives t M (U M v)
  input : ∀ M x, ¬valid t M x → U M (basis p x) = 0

lemma Branch.comp (h₁ : Branch c c' t π Q a U) (h₂ : Branch c' c'' t τ Q' a' V) :
    Branch c c'' t (τ * π) (Q * Q') (fun j => a j + Q * a' (π j))
      (fun M => (V M).comp (U M)) := by
  refine ⟨fun M => ?_,fun M v hv => h₂.stable _ _ (h₁.stable _ _ hv),?_,?_⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_one₀ (h₂.norm _) (norm_nonneg _) (h₁.norm _))
  · intro M i hi v hv
    simp only [ContinuousLinearMap.comp_apply,h₁.y M i hi v hv,h₂.y M i hi _ (h₁.stable M v hv)]
  intro M j v hv
  simp only [ContinuousLinearMap.comp_apply,h₁.x M j v hv,map_add,map_smul,
    h₂.x M (π j) _ (h₁.stable M v hv),Perm.mul_apply,Nat.cast_mul,Nat.cast_add]
  module

lemma Active.then_branch (h₁ : Active t U) (h₂ : Branch c' c'' t τ Q' a' V) :
    Active t (fun M => (V M).comp (U M)) := by
  refine ⟨fun M => (h₁.nuclear M).comp_left _,fun M v => h₂.stable _ _ (h₁.range _ _),?_⟩
  intro M x hx
  simp only [ContinuousLinearMap.comp_apply,h₁.input _ _ hx,map_zero]

lemma step_branch (hp : 5 ≤ p) (c : B → Option J → Bar p)
    (ha : ∀ j, a j < p) (ht : permits p t a) :
    Branch c (powerUp c) t 1 p a (fun M => operator hp c t M a) :=
  ⟨fun _ => norm_operator _ _ _ _ _,fun _ _ _ => op_lives _ _ _ _ _ _,
    fun _ _ hi _ hv => chain_Y hp ha ht c hi _ hv,
    fun _ j _ hv => chain_X hp ha ht c j _ hv⟩

lemma step_active (hp : 5 ≤ p) (c : B → Option J → Bar p) (t : ℕ) (a : J → ℕ) :
    Active t (fun M => operator hp c t M a) := by
  refine ⟨fun M => nuclear hp c t M a,fun M => op_lives hp c t M a,?_⟩
  intro M x hx
  apply WeightedC0.ext
  intro y
  simp only [op_basis,entry,hx,and_false,ite_false,WeightedC0.zero_apply]

def roll (π : Perm J) : Perm (Index B J) where
  toFun x := (x.1, fun j => x.2 (π j))
  invFun x := (x.1, fun j => x.2 (π.symm j))
  left_inv x := by simp
  right_inv x := by simp

lemma roll_valid (π : Perm J) (x : Index B J) :
    valid t M (roll π x) ↔ valid t M x := by
  have hd : degX (roll π x) = degX x := Equiv.sum_comp π x.2
  rw [valid,valid,hd]
  rfl

lemma roll_shift (π : Perm J) (i : B) (j : Option J) (x : Index B J) :
    (roll π).symm (shift i j x) = shift i (Option.map π j) ((roll π).symm x) := by
  refine Prod.ext rfl ?_
  funext k
  cases j with
  | none => simp [roll,shift]
  | some j =>
    change x.2 (π.symm k) + (if some (π.symm k)=some j then 1 else 0) =
      x.2 (π.symm k) + (if some k=some (π j) then 1 else 0)
    simp only [Option.some.injEq,π.symm_apply_eq]

lemma roll_raise (π : Perm J) (j : Option J) (x : Index B J) :
    (roll π).symm (raiseX j x) = raiseX (Option.map π j) ((roll π).symm x) := by
  refine Prod.ext rfl ?_
  funext k
  cases j with
  | none => simp [roll,raiseX]
  | some j =>
    change x.2 (π.symm k) + (if some (π.symm k)=some j then 1 else 0) =
      x.2 (π.symm k) + (if some k=some (π j) then 1 else 0)
    simp only [Option.some.injEq,π.symm_apply_eq]

abbrev close (p : ℕ) [Fact p.Prime] (π : Perm J) : Op p (Index B J) :=
  Word.relabel p (roll π)

lemma close_basis (p : ℕ) [Fact p.Prime] (π : Perm J) (x : Index B J) :
    close p π (basis p x) = basis p ((roll π).symm x) := by
  rw [close,Word.relabel,basis,mk_points]
  rfl

lemma close_val (π : Perm J) (x : Index B J) (v : Space p (Index B J)) :
    close p π v x = v (roll π x) := by
  have h : (WeightedC0.coordCLM x).comp (close p π) = WeightedC0.coordCLM (roll π x) := by
    apply eq_points
    intro y
    change close p π (basis p y) x = basis p y (roll π x)
    rw [close_basis,basis,basis,pt_apply,pt_apply]
    simp only [← Equiv.apply_eq_iff_eq_symm_apply]
  exact DFunLike.congr_fun h v

def Twist (π : Perm J) (c c' : B → Option J → Bar p) :=
  ∀ i j, c' i (Option.map π j) = c i j

lemma close_Y (h : Twist π c c') (i : B) (v : Space p (Index B J)) :
    close p π (Dy c i v) = Dy c' i (close p π v) := by
  have he : (close p π).comp (Dy c i) = (Dy c' i).comp (close p π) := by
    apply eq_points
    intro x
    change close p π (Dy c i (basis p x)) = Dy c' i (close p π (basis p x))
    rw [dy_pt,close_basis,dy_pt,map_add,map_smul,close_basis,map_sum]
    congr 1
    let e := Equiv.optionCongr π
    rw [← Equiv.sum_comp e (fun j =>
      teichLift p (c' i j) • basis p (shift i j ((roll π).symm x)))]
    apply sum_congr rfl
    intro j _
    have hj : e j = Option.map π j := by cases j <;> rfl
    rw [map_smul,close_basis,roll_shift,hj,h]
  exact DFunLike.congr_fun he v

lemma close_X (h : Twist π c c') (j : J) (v : Space p (Index B J)) :
    close p π (Dx c j v) = Dx c' (π j) (close p π v) := by
  have he : (close p π).comp (Dx c j) = (Dx c' (π j)).comp (close p π) := by
    apply eq_points
    intro x
    change close p π (Dx c j (basis p x)) = Dx c' (π j) (close p π (basis p x))
    have hj : ((roll π).symm x).2 (π j) = x.2 j := by
      change x.2 (π.symm (π j)) = _
      rw [symm_apply_apply]
    rw [dx_pt,close_basis,dx_pt,map_add,map_smul,close_basis,map_sum,hj]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have hc : c' i (some (π j)) = c i (some j) := h i (some j)
    rw [map_smul,close_basis,roll_shift,Option.map_some,hc]
  exact DFunLike.congr_fun he v

theorem close_branch (h : Twist π c c') (t : ℕ) :
    Branch c c' t π 1 (fun _ => 0) (fun _ => close p π) := by
  refine ⟨fun _ => WeightedC0.norm_mkCLM_le _ _ _ _,?_,?_,?_⟩
  · intro M v hv x hx
    rw [close_val]
    exact hv _ (mt (roll_valid π x).mp hx)
  · exact fun M i _ v _ => close_Y h i v
  intro M j v _
  rw [close_X h,Nat.cast_one,Nat.cast_zero,one_smul,zero_smul,add_zero]

def evolve (c : B → Option J → Bar p) (n : ℕ) := fun i j => c i j ^ p^n

lemma evolve_succ (c : B → Option J → Bar p) (n : ℕ) :
    powerUp (evolve c n) = evolve c (n+1) := by
  funext i j
  rw [evolve,powerUp,evolve,pow_succ,← pow_mul]

def walk (hp : 5 ≤ p) (c : B → Option J → Bar p) (t : ℕ) (f : ℕ → J → ℕ) (n : ℕ) :
    Family p B J :=
  fun M => Word.compose (fun k => operator hp (evolve c k) t M (f k)) n

lemma walk_succ (hp : 5 ≤ p) (c : B → Option J → Bar p) (t : ℕ) (f : ℕ → J → ℕ) (n : ℕ) :
    walk hp c t f (n+1) = fun M =>
      (operator hp (evolve c n) t M (f n)).comp (walk hp c t f n M) := rfl

theorem walk_branch (hp : 5 ≤ p) (c : B → Option J → Bar p)
    {f : ℕ → J → ℕ} (hf : ∀ k < n, (∀ j, f k j < p) ∧ permits p t (f k)) :
    Branch c (evolve c n) t 1 (p^n) (Word.carrySum p n f) (walk hp c t f n) := by
  induction n with
  | zero =>
    have he : evolve c 0 = c := by funext i j; simp [evolve]
    rw [he]
    refine ⟨fun M => ContinuousLinearMap.norm_id_le,fun _ _ hv => hv,
      fun _ _ _ _ _ => rfl,?_⟩
    intro M j v _
    simp [Word.carrySum,walk,Word.compose]
  | succ n ih =>
    have h := (ih (fun k hk => hf k (by omega))).comp
      (step_branch hp (evolve c n) (hf n (Nat.lt_succ_self n)).1 (hf n (Nat.lt_succ_self n)).2)
    rw [evolve_succ,one_mul,← pow_succ] at h
    rw [Word.carrySum_succ,walk_succ]
    exact h

lemma walk_active (hp : 5 ≤ p) (c : B → Option J → Bar p)
    (f : ℕ → J → ℕ) (t : ℕ) (hn : 0 < n) : Active t (walk hp c t f n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [walk_succ]
    refine ⟨fun M => (nuclear _ _ _ _ _).comp_right _,fun M v => op_lives _ _ _ _ _ _,?_⟩
    intro M x hx
    have hh (r : ℕ) : walk hp c t f (r+1) M (basis p x) = 0 := by
      induction r with
      | zero =>
        rw [walk_succ,ContinuousLinearMap.comp_apply]
        exact (step_active hp (evolve c 0) t (f 0)).input M x hx
      | succ r ih =>
        rw [walk_succ,ContinuousLinearMap.comp_apply,ih,map_zero]
    exact hh n

def cycle (hp : 5 ≤ p) (π : Perm J) (c : B → Option J → Bar p) (t : ℕ)
    (f : ℕ → J → ℕ) (n : ℕ) : Family p B J :=
  fun M => (close p π).comp (walk hp c t f n M)

theorem cycle_branch (hp : 5 ≤ p) (h : Twist π (evolve c n) c)
    {f : ℕ → J → ℕ} (hf : ∀ k < n, (∀ j, f k j < p) ∧ permits p t (f k)) :
    Branch c c t π (p^n) (Word.carrySum p n f) (cycle hp π c t f n) := by
  have hh := (walk_branch hp c hf).comp (close_branch h t)
  simp only [mul_one,Nat.mul_zero,Nat.add_zero] at hh
  exact hh

theorem cycle_active (hp : 5 ≤ p) (h : Twist π (evolve c n) c)
    (f : ℕ → J → ℕ) (t : ℕ) (hn : 0 < n) :
    Active t (cycle hp π c t f n) :=
  (walk_active hp c f t hn).then_branch (close_branch h t)

end GpFruit.Raw
end
end

/- RawCyclic -/
section
open Finset Equiv GammaDwork GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Digits
open Word

variable {p b n m q Q : ℕ} {J : Type} {I : Finset J}

def merge (π : Perm J) (a : J → Fin q) (d : J → Fin Q) (j : J) : Fin (q * Q) :=
  ⟨(a j).val + q * (d (π j)).val, by
    have he := Nat.mul_le_mul_left q (d (π j)).isLt
    rw [Nat.mul_succ] at he
    have hh := (a j).isLt
    omega⟩

lemma low (π : Perm J) (a : J → Fin q) (d : J → Fin Q) (j : J) :
    (merge π a d j).val % q = (a j).val := by
  rw [merge,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (a j).isLt]

lemma high (π : Perm J) (a : J → Fin q) (d : J → Fin Q) (j : J) :
    (merge π a d j).val / q = (d (π j)).val := by
  rw [merge,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt (a j).isLt),
    Nat.div_eq_of_lt (a j).isLt,zero_add]

def append (p : ℕ) (π : Perm J) (a : J → Fin (p^n)) (d : J → Fin (p^m)) :
    J → Fin (p^(n+m)) :=
  fun j => Fin.cast (pow_add p n m).symm (merge π a d j)

variable [Fact p.Prime]

def split (p n m : ℕ) [Fact p.Prime] (π : Perm J) :
    ((J → Fin (p^n)) × (J → Fin (p^m))) ≃ (J → Fin (p^(n+m))) where
  toFun u := append p π u.1 u.2
  invFun z := (fun j => ⟨(z j).val % p^n,Nat.mod_lt _ (pow_pos (Fact.out : p.Prime).pos _)⟩,
    fun j => ⟨(z (π.symm j)).val / p^n,by
      apply (Nat.div_lt_iff_lt_mul (pow_pos (Fact.out : p.Prime).pos _)).mpr
      rw [Nat.mul_comm,← pow_add]
      exact (z _).isLt⟩)
  left_inv u := by
    apply Prod.ext
    · exact funext fun j => Fin.ext (low π _ _ j)
    refine funext fun j => Fin.ext ?_
    exact (high π u.1 u.2 (π.symm j)).trans (by rw [apply_symm_apply])
  right_inv z := by
    funext j
    apply Fin.ext
    simp only [append,merge,Fin.val_cast,symm_apply_apply,Nat.mod_add_div]

lemma first_digit (π : Perm J) (a : J → Fin (p^n)) (d : J → Fin (p^m)) {i : ℕ}
    (hi : i < n) : digit p (append p π a d) i = digit p a i := by
  funext j
  rw [digit,digit,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,← pow_succ]
  have h : (append p π a d j).val % p^n = (a j).val := low π _ _ _
  rw [← h,Nat.mod_mod_of_dvd _ (pow_dvd_pow p hi)]

lemma last_digit (π : Perm J) (a : J → Fin (p^n)) (d : J → Fin (p^m)) (i : ℕ) (j : J) :
    digit p (append p π a d) (n+i) j = digit p d i (π j) := by
  have h : (append p π a d j).val / p^n = (d (π j)).val := high π _ _ _
  rw [digit,digit,pow_add p n i,← Nat.div_div_eq_div_mul,h]

lemma maximal (π : Perm J) (a : J → Fin q) (d : J → Fin Q) (j : J) :
    (merge π a d j).val = q * Q - 1 ↔
    (a j).val = q - 1 ∧ (d (π j)).val = Q - 1 := by
  have hq := Nat.zero_lt_of_lt (a j).isLt
  have hQ := Nat.zero_lt_of_lt (d (π j)).isLt
  have hh : q*Q-1 = q-1 + q*(Q-1) := by
    rw [Nat.mul_sub,Nat.mul_one]
    have h := Nat.le_mul_of_pos_right q hQ
    omega
  rw [hh]
  constructor
  · intro h
    have hl := low π a d j
    have hr := high π a d j
    rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)] at hl
    rw [h,Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt (by omega),zero_add] at hr
    exact ⟨hl.symm,hr.symm⟩
  rintro ⟨h₁,h₂⟩
  simp only [merge,h₁,h₂]

def send (π : Perm J) (I : Finset J) := I.map π.toEmbedding

lemma mem_send (π : Perm J) (I : Finset J) (j : J) : π j ∈ send π I ↔ j ∈ I := by
  simp [send]

lemma send_card (π : Perm J) (I : Finset J) : (send π I).card = I.card := card_map _

lemma send_mul (π τ : Perm J) (I : Finset J) : send (τ*π) I = send τ (send π I) := by
  rw [send,send,send,map_map]
  rfl

lemma send_fixed (π : Perm J) (I : Finset J) :
    send π I = I ↔ ∀ j, π j ∈ I ↔ j ∈ I := by
  constructor
  · intro h j
    simpa only [h] using mem_send π I j
  intro h
  ext j
  obtain ⟨u,rfl⟩ := π.surjective j
  exact (mem_send π I u).trans (h u).symm

lemma layer_append (π : Perm J) (a : J → Fin (p^n)) (d : J → Fin (p^m)) :
    Layer (p^(n+m)) I (Grid.digits (append p π a d)) ↔
      Layer (p^n) I (Grid.digits a) ∧ Layer (p^m) (send π I) (Grid.digits d) := by
  have he (j) : Grid.digits (append p π a d) j = p^(n+m)-1 ↔
      Grid.digits a j = p^n-1 ∧ Grid.digits d (π j) = p^m-1 := by
    have hx : Grid.digits (append p π a d) j = (merge π a d j).val := rfl
    rw [hx,pow_add]
    exact maximal π a d j
  constructor
  · intro h
    refine ⟨fun j hj => ((he j).mp (h j hj)).1,?_⟩
    intro j hj
    obtain ⟨i,rfl⟩ := π.surjective j
    exact ((he i).mp (h i ((mem_send π I i).mp hj))).2
  rintro ⟨ha,hd⟩ j hj
  exact (he _).mpr ⟨ha j hj,hd _ ((mem_send π I j).mpr hj)⟩

lemma max_div (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    (x*y-1)/x = y-1 ∧ (x*y-1) % x = x-1 := by
  have hh : x*y-1 = x-1 + x*(y-1) := by
    rw [Nat.mul_sub,Nat.mul_one]
    have h := Nat.le_mul_of_pos_right x hy
    omega
  rw [hh,Nat.add_mul_div_left _ _ hx,Nat.div_eq_of_lt (by omega),zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl,rfl⟩

lemma max_digit {i : ℕ} (hi : i < b) {z : J → Fin (p^b)} {j : J}
    (h : (z j).val = p^b-1) : digit p z i j = p-1 := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ b from hi)
  rw [digit,h,hk,Nat.add_assoc,pow_add,(max_div _ _ (pow_pos hp _) (pow_pos hp _)).1,
    pow_add,pow_one]
  exact (max_div _ _ hp (pow_pos hp _)).2

lemma read_digit [Fintype J] {z : J → Fin (p^b)}
    (h : Layer (p^b) I (Grid.digits z)) (i : ℕ) (hi : i < b) :
    (∀ j, digit p z i j < p) ∧ Raw.permits p I.card (digit p z i) := by
  refine ⟨fun _ => Nat.mod_lt _ (Fact.out : p.Prime).pos,?_⟩
  calc (p-1) * I.card = ∑ _ ∈ I, (p-1) := by rw [sum_const,smul_eq_mul,mul_comm]
       _ = ∑ j ∈ I, digit p z i j := sum_congr rfl fun j hj =>
         (max_digit hi (show (z j).val = _ from h j hj)).symm
       _ ≤ ∑ j, digit p z i j := sum_le_sum_of_subset (subset_univ _)

lemma beta (π : Perm J) [Fintype J] [DecidableEq J] (a : J → Fin (p^n)) (d : J → Fin (p^m))
    (β : J → ℂ_[p]) (ht : ∀ j, β (π j) = β j ^ p^n) :
    (∏ j ∈ Iᶜ, β j ^ Grid.digits (append p π a d) j) =
       (∏ j ∈ Iᶜ, β j ^ Grid.digits a j) *
       (∏ j ∈ (send π I)ᶜ, β j ^ Grid.digits d j) := by
  have he : (send π I)ᶜ = send π Iᶜ := by
    ext j
    obtain ⟨i,rfl⟩ := π.surjective j
    rw [mem_compl,mem_send,mem_send,mem_compl]
  rw [he,send,prod_map,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  change β j ^ ((a j).val + p^n * (d (π j)).val) =
      β j ^ (a j).val * β (π j) ^ (d (π j)).val
  rw [ht,pow_add,pow_mul]

end GpFruit.Digits
end

open Finset Equiv GammaDwork GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Raw

variable {p t n m : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]
variable {π τ : Perm J} {c c' c'' : B → Option J → Bar p} {a a' : J → ℕ}

def repDigit (π : Perm J) : Perm (Digit B J) where
  toFun k u := k (u.1,Option.map π.symm u.2)
  invFun k u := k (u.1,Option.map π u.2)
  left_inv k := by funext u; rcases u with ⟨i,_|j⟩ <;> simp
  right_inv k := by funext u; rcases u with ⟨i,_|j⟩ <;> simp

lemma rep_val (π : Perm J) (k : Digit B J) (i : B) (j : Option J) :
    repDigit π k (i,optionCongr π j) = k (i,j) := by
  cases j with
  | none => rfl
  | some j =>
    change k (i,some (π.symm (π j))) = _
    rw [symm_apply_apply]

lemma term_rep (h : Twist π c c') (k : Digit B J) :
    term c' (repDigit π k) = term c k := by
  unfold term
  refine prod_congr rfl fun i _ => ?_
  rw [← Equiv.prod_comp (optionCongr π) (fun j =>
    LinearTheta.co p (repDigit π k (i,j)) * teichLift p (c' i j) ^ repDigit π k (i,j))]
  apply prod_congr rfl
  intro j _
  rw [rep_val,show optionCongr π j = Option.map π j by cases j <;> rfl,h]

lemma advances_rep {P : ℕ} (ha : ∀ j, a' (π j) = a j) (k : Digit B J) (x y : Index B J) :
    advances P a' ((roll π).symm x) ((roll π).symm y) (repDigit π k) ↔ advances P a x y k := by
  have hr (i : B) : (∑ j, repDigit π k (i,j)) = ∑ j, k (i,j) := by
    rw [← Equiv.sum_comp (optionCongr π) (fun j => repDigit π k (i,j))]
    exact sum_congr rfl fun j _ => rep_val π k i j
  have hc (j : J) : (∑ i, repDigit π k (i,some (π j))) = ∑ i, k (i,some j) :=
    sum_congr rfl fun i _ => rep_val π k i (some j)
  have he (z : Index B J) (j : J) : ((roll π).symm z).2 (π j) = z.2 j := by
    change z.2 (π.symm (π j)) = _
    rw [symm_apply_apply]
  simp only [advances,hr]
  apply and_congr Iff.rfl
  refine ⟨fun h j => ?_,fun h j => ?_⟩
  · simpa only [hc,he,ha] using h (π j)
  obtain ⟨l,rfl⟩ := π.surjective j
  rw [hc,he,he,ha]
  exact h l

lemma raw_rep (h : Twist π c c') (ha : ∀ j, a' (π j) = a j) (x y : Index B J) :
    raw c' a' ((roll π).symm y) ((roll π).symm x) = raw c a y x := by
  unfold raw
  rw [← (repDigit π).tsum_eq (slice c' a' ((roll π).symm y) ((roll π).symm x))]
  apply tsum_congr
  intro k
  simp only [slice,advances_rep ha,term_rep h]

lemma entry_rep (h : Twist π c c') (ha : ∀ j, a' (π j) = a j) (t : ℕ)
    (M : Finset B) (x y : Index B J) :
    entry c' t M a' ((roll π).symm y) ((roll π).symm x) = entry c t M a y x := by
  have hv (z : Index B J) : valid t M ((roll π).symm z) ↔ valid t M z := roll_valid π.symm z
  rw [entry,entry,hv,hv,raw_rep h ha]
  rfl

theorem close_operator (hp : 5 ≤ p) (h : Twist π c c') (ha : ∀ j, a' (π j) = a j)
    (t : ℕ) (M : Finset B) (v : Space p (Index B J)) :
    close p π (operator hp c t M a v) = operator hp c' t M a' (close p π v) := by
  have he : (close p π).comp (operator hp c t M a) =
      (operator hp c' t M a').comp (close p π) := by
    apply eq_points
    intro x
    apply WeightedC0.ext
    intro y
    obtain ⟨z,rfl⟩ := (roll π).symm.surjective y
    change close p π (operator hp c t M a (basis p x)) ((roll π).symm z) =
      operator hp c' t M a' (close p π (basis p x)) ((roll π).symm z)
    rw [close_val,close_basis,apply_symm_apply,op_basis,op_basis,entry_rep h ha]
  exact DFunLike.congr_fun he v

lemma close_mul (τ π : Perm J) (v : Space p (Index B J)) :
    close p (τ*π) v = close p τ (close p π v) := by
  apply WeightedC0.ext
  intro y
  rw [close_val,close_val,close_val]
  rfl

lemma Twist.after (h : Twist π (evolve c n) c') (m : ℕ) :
    Twist π (evolve c (n+m)) (evolve c' m) := by
  intro i j
  rw [evolve,h,evolve,evolve,pow_add,pow_mul]

lemma Twist.join (h : Twist π (evolve c n) c') (h' : Twist τ (evolve c' m) c'') :
    Twist (τ*π) (evolve c (n+m)) c'' := by
  intro i j
  rw [show Option.map (τ*π) j = Option.map τ (Option.map π j) by cases j <;> rfl,
    h',h.after m]

lemma Twist.repeat (h : Twist π (evolve c n) c) (k : ℕ) :
    Twist (π^k) (evolve c (n*k)) c := by
  induction k with
  | zero =>
    rw [pow_zero,Nat.mul_zero]
    intro i j
    cases j <;> simp [evolve]
  | succ k ih =>
    rw [pow_succ',Nat.mul_succ]
    exact ih.join h

lemma walk_congr (hp : 5 ≤ p) (c : B → Option J → Bar p) (t : ℕ)
    {f g : ℕ → J → ℕ} (hf : ∀ i < n, f i = g i) :
    walk hp c t f n = walk hp c t g n := by
  have he {S : Type} (u v : ℕ → Word.Op p S) (r : ℕ) (h : ∀ i < r, u i = v i) :
      Word.compose u r = Word.compose v r := by
    induction r with
    | zero => rw [Word.compose,Word.compose]
    | succ r ih =>
      rw [Word.compose,Word.compose,h r (Nat.lt_succ_self r),ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
  funext M
  unfold walk
  refine he _ _ _ ?_
  intro i hi
  exact congrArg (operator hp (evolve c i) t M) (hf i hi)

theorem walk_add (hp : 5 ≤ p) (h : Twist π (evolve c n) c') (t : ℕ)
    {f g r : ℕ → J → ℕ} (hf : ∀ i < n, f i = g i)
    (hr : ∀ i < m, ∀ j, f (n+i) j = r i (π j)) (M : Finset B) (v : Space p (Index B J)) :
    close p π (walk hp c t f (n+m) M v) =
      walk hp c' t r m M (close p π (walk hp c t g n M v)) := by
  induction m with
  | zero =>
    rw [Nat.add_zero,walk_congr hp c t hf]
    rfl
  | succ m ih =>
    rw [← Nat.add_assoc,walk_succ,walk_succ,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,close_operator hp (h.after m)
        (a':=r m) (fun j => (hr m (by omega) j).symm),ih (fun i hi => hr i (by omega))]

theorem cycle_add (hp : 5 ≤ p) (h : Twist π (evolve c n) c') (τ : Perm J) (t : ℕ)
    (z : J → Fin (p^n)) (d : J → Fin (p^m)) :
    cycle hp (τ*π) c t (Word.digit p (Digits.append p π z d)) (n+m) =
      fun M => (cycle hp τ c' t (Word.digit p d) m M).comp
        (cycle hp π c t (Word.digit p z) n M) := by
  funext M
  apply ContinuousLinearMap.ext
  intro v
  simp only [cycle,ContinuousLinearMap.comp_apply,close_mul]
  rw [walk_add hp h t (g:=Word.digit p z) (r:=Word.digit p d) (m:=m)
    (fun i hi => Digits.first_digit π z d hi) (fun i _ j => Digits.last_digit π z d i j)]

theorem cycle_digits (hp : 5 ≤ p) (h : Twist π (evolve c n) c')
    {z : J → Fin (p^n)} {I : Finset J} (hz : Word.Layer (p^n) I (Grid.digits z)) :
    Branch c c' I.card π (p^n) (Grid.digits z) (cycle hp π c I.card (Word.digit p z) n) := by
  have he := (walk_branch hp c (Digits.read_digit hz)).comp (close_branch h I.card)
  simp only [mul_one,Nat.mul_zero,Nat.add_zero,Word.digit_sum] at he
  exact he

theorem cycle_active' (hp : 5 ≤ p) (h : Twist π (evolve c n) c')
    (f : ℕ → J → ℕ) (t : ℕ) (hn : 0 < n) :
    Active t (cycle hp π c t f n) :=
  (walk_active hp c f t hn).then_branch (close_branch h t)

end GpFruit.Raw
end
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Oriented
section
noncomputable section
open Finset Equiv Polynomial GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime]
variable {π : Perm (Fin m)} {α β : Fin m → Bar p}

open GpFruit
variable [NeZero b]

lemma Regular.based (h : Regular b π α β) : Marked.Based π α β b :=
  ⟨h.distinct,h.roots,h.values,h.units⟩

lemma Regular.normalized (h : Regular b π α β) (hd : d ≤ n) :
    (measured b n d π α β : ℂ_[p]) =
      ((-1:ℂ_[p])^m * (Perm.sign π:ℤ) * (-1:ℂ_[p])^d) *
      ((Marked.wordSum n d b α β:ℂ_[p]) / (Marked.multiple n d:ℂ_[p])) := by
  obtain ⟨g,_,hs,hr,a,_,hv⟩ := h.polys (base p b) (base_card p b) n
  have hj (z : Bar p) : z ∈ (g.map (base p b)).roots ↔ ∃ j, α j = z := by
    rw [hr,rootPoly_roots,bag,Multiset.mem_map]
    simp
  have hw : Marked.multiple n d * signedClass n d g a = Marked.wordSum n d b α β :=
    signedClass_words (base p b) (base_card p b) hd hs a α β hj
      (fun i => congrFun hv.symm i)
  rw [← hw,Int.cast_mul,mul_div_cancel_left₀ _ (Marked.multiple_ne p n d),← hv,
    measured_eq _ (base_card p b) hd hs a π α hj]
  simp only [Word.twist,Fintype.card_fin,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]

lemma cancel_parity (p t : ℕ) [Fact p.Prime] (hd : d < n) :
    (-1:ℂ_[p])^(t+1) * (-1:ℂ_[p])^d * (-1:ℂ_[p])^Marked.parity t n d = 1 := by
  have he : t+1+d+Marked.parity t n d = 2*(n*(t+1)) := by
    unfold Marked.parity
    rw [Nat.sub_mul,Nat.one_mul]
    have hle := Nat.mul_le_mul_right (t+1) (show 1 ≤ n by omega)
    rw [Nat.one_mul] at hle
    rw [Nat.mul_succ] at hle ⊢
    omega
  rw [← pow_add,← pow_add,he,pow_mul,neg_one_sq,one_pow]

variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

def sign (p : ℕ) [Fact p.Prime] (τ : Perm (Fin (t+1))) (n : ℕ) : ℂ_[p] :=
  ((Perm.sign τ:ℤ):ℂ_[p]) * Marked.twist τ n ℂ_[p]

lemma Regular.projected (h : Regular b τ x y) (hp : 2 ≤ p) (hd : d < n) :
    (measured b n d τ x y:ℂ_[p]) =
      sign p τ n * Marked.projected b n d τ x y := by
  rw [h.normalized hd.le,← Marked.projected_words hp hd.le hd h.based,sign]
  linear_combination ((Perm.sign τ:ℤ):ℂ_[p]) * Marked.twist τ n ℂ_[p] *
    Marked.projected b n d τ x y * cancel_parity p t hd

theorem Regular.projection (h : Regular b τ x y) (hp : 2 ≤ p) (hd : d < n)
    (j : ℕ) [NeZero j] :
    (signal b n d τ x y j:ℂ_[p]) =
    sign p τ n ^ j * Marked.projected (b*j) n d (τ^j) x y := by
  rw [signal_pos,(h.power j).projected hp hd,sign,sign,Marked.twist_pow,
    map_pow,Units.val_pow_eq_pow_val,Int.cast_pow,mul_pow]

end GammaProg.Labels
end
end
