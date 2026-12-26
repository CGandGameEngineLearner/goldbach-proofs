import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Counting
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.TraceSeries

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPSilent
section
-- Adapted from DswStepPerturbedSawinSum/Signs by @xiao-qiu-qiu 10423e4295.

/- Silent -/
section
noncomputable section
namespace GpFruit.Silent

open Finset GammaProg.RH GammaProg.RH.Toric
open Descent Fibre Table
open scoped Classical BigOperators

variable {p d : ℕ} [Fact p.Prime] [NeZero d]
variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (σ : Equiv.Perm A) (τ : Equiv.Perm J)
variable {β γ : J → Bar p}

/- A point with prescribed column products supported on a stable set of rows. -/
theorem supported_point (S : A → Prop) (hs : ∀ i, S (σ i) ↔ S i) (ho : ∃ i, S i)
    (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0) :
    ∃ u : Pts σ τ d β, ∀ i, ¬ S i → ∀ j, u.val i j = 1 := by
  obtain ⟨o,ho⟩ := ho
  obtain ⟨t⟩ := points_ex (σ.subtypePerm hs) τ ⟨o,ho⟩ (NeZero.pos d) hβ hb
  let u (i : A) (j : J) := if h : S i then t.val ⟨i,h⟩ j else 1
  have hu (i : A) (hi : S i) (j : J) : u i j = t.val ⟨i,hi⟩ j := dite_eq_left hi
  have hz (i : A) (hi : ¬ S i) (j : J) : u i j = 1 := dite_eq_right hi
  refine ⟨⟨u,⟨?_,?_⟩⟩,hz⟩
  · intro i j
    by_cases hi : S i
    · rw [hu _ ((hs i).mpr hi),hu _ hi]
      exact t.property.move ⟨i,hi⟩ j
    rw [hz _ (mt (hs i).mp hi),hz _ hi,one_pow]
  intro j
  rw [← Fintype.prod_subtype_mul_prod_subtype S (fun i => u i j),
    prod_eq_one (f := fun i : {i // ¬ S i} => u i.val j) (fun i _ => hz _ i.property _),
    mul_one,← t.property.prod]
  exact prod_congr rfl fun i _ => hu _ i.property _

variable (c : A → B → Option J → Bar p)

omit [Fintype A] [Fintype B] [NeZero d] in
theorem zero_row_turn (y : B → V σ p d) (i : A) :
    (∀ b, (y b).val (σ i) = 0) ↔ ∀ b, (y b).val i = 0 := by
  constructor
  · intro h b
    exact eq_zero_of_pow_eq_zero ((move σ (y b) i).symm.trans (h b))
  intro h b
  rw [move,h b,zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

theorem sum_eq_of_zero_row (y : B → V σ p d) (hy : ∃ i, ∀ b, (y b).val i = 0)
    (ψ : Bar p → ℂ) (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0)
    (hγ : invariant τ (p^d) γ) (hg : ∀ j, γ j ≠ 0) :
    (∑ x : Pts σ τ d β, ψ (pairing σ c x.val y)) =
      ∑ x : Pts σ τ d γ, ψ (pairing σ c x.val y) := by
  let S (i : A) := ∀ b, (y b).val i = 0
  obtain ⟨u,hu⟩ := supported_point σ τ S (zero_row_turn σ y) hy hβ hb
  obtain ⟨v,hv⟩ := supported_point σ τ S (zero_row_turn σ y) hy hγ hg
  let e := fibreEquiv σ τ u v hb hg
  refine Fintype.sum_equiv e _ _ fun x => congrArg ψ ?_
  unfold Table.pairing
  refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_
  by_cases hi : S i
  · rw [hi b,zero_mul,zero_mul]
  have he (j : J) : (e x).val i j = x.val i j := by
    change x.val i j / u.val i j * v.val i j = _
    rw [hu i hi,hv i hi,div_one,mul_one]
  simp only [evalLine,he]

def emptyRows (y : B → V σ p d) : Finset A :=
  univ.filter fun i => ∀ b, (y b).val i = 0

def full (y : B → V σ p d) : Prop := ∀ i, ∃ b, (y b).val i ≠ 0

omit [NeZero d] in
theorem full_iff (y : B → V σ p d) : full σ y ↔ emptyRows σ y = ∅ := by
  simp [full,emptyRows,Finset.filter_eq_empty_iff]

def restrictSum (c : A → B → Option J → Bar p) (β : J → Bar p)
    (Y : Finset (B → V σ p d)) (ψ : Bar p → ℂ) : ℂ :=
  ∑ y ∈ Y, ∑ x : Pts σ τ d β, ψ (pairing σ c x.val y)

def fullSum (c : A → B → Option J → Bar p) (β : J → Bar p)
    (d : ℕ) [NeZero d] (ψ : Bar p → ℂ) : ℂ :=
  restrictSum σ τ c β ((univ : Finset (B → V σ p d)).filter (full σ)) ψ

variable (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0)
  (hγ : invariant τ (p^d) γ) (hg : ∀ j, γ j ≠ 0)

include hβ hb hγ hg in
theorem restrict_eq (Y : Finset (B → V σ p d)) (hy : ∀ y ∈ Y, ¬ full σ y)
    (ψ : Bar p → ℂ) :
    restrictSum σ τ c β Y ψ = restrictSum σ τ c γ Y ψ := by
  refine sum_congr rfl fun y h => sum_eq_of_zero_row σ τ c y ?_ ψ hβ hb hγ hg
  simpa [full] using hy y h

include hβ hb hγ hg in
theorem emptyRows_eq (s : Finset A) (hs : s.Nonempty) (ψ : Bar p → ℂ) :
    restrictSum σ τ c β (univ.filter fun y : B → V σ p d => emptyRows σ y = s) ψ =
      restrictSum σ τ c γ (univ.filter fun y : B → V σ p d => emptyRows σ y = s) ψ := by
  apply restrict_eq σ τ c hβ hb hγ hg
  intro y hy h
  exact hs.ne_empty (((mem_filter.mp hy).2).symm.trans ((full_iff σ y).mp h))

include hβ hb hγ hg in
theorem restrict_sub (Y : Finset (B → V σ p d)) (ψ : Bar p → ℂ) :
    restrictSum σ τ c β Y ψ - restrictSum σ τ c γ Y ψ =
      restrictSum σ τ c β (Y.filter (full σ)) ψ -
        restrictSum σ τ c γ (Y.filter (full σ)) ψ := by
  unfold restrictSum
  rw [← sum_sub_distrib,← sum_sub_distrib,sum_filter]
  refine sum_congr rfl fun y hy => ?_
  split
  · rfl
  next hn =>
    exact sub_eq_zero.mpr (sum_eq_of_zero_row σ τ c y (by simpa [full] using hn)
      ψ hβ hb hγ hg)

theorem fourier_total (h : follows σ τ (p^d) c) (ι : ℂ_[p] ≃+* ℂ) :
    restrictSum σ τ c β (univ : Finset (B → V σ p d)) (charAt ι d) =
      ((satisfying σ τ d β c).card : ℂ) * scale A B (p^d) := by
  unfold restrictSum
  rw [sum_comm]
  simp_rw [per_point σ τ c h _ ι]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

include hβ hb hγ hg in
theorem fourier_diff (h : follows σ τ (p^d) c) (ι : ℂ_[p] ≃+* ℂ) :
    (((satisfying σ τ d β c).card : ℂ) - (satisfying σ τ d γ c).card) *
      scale A B (p^d) =
      fullSum σ τ c β d (charAt ι d) - fullSum σ τ c γ d (charAt ι d) := by
  rw [sub_mul,← fourier_total σ τ c h ι,← fourier_total σ τ c h ι]
  exact restrict_sub σ τ c hβ hb hγ hg univ _

include hβ hb hγ hg in
theorem words_diff (h : follows σ τ (p^d) c) (ι : ℂ_[p] ≃+* ℂ)
    {a : J → Bar p} (ha : invariant τ (p^d) a) (hc : ∀ i b, Line a (c i b))
    (hg' : ∀ i, RowGood (c i)) (hB : Fintype.card B + 1 = Fintype.card J) (r : J) :
    (((words σ d a β).card : ℂ) - (words σ d a γ).card) * scale A B (p^d) =
      fullSum σ τ c β d (charAt ι d) - fullSum σ τ c γ d (charAt ι d) := by
  rw [satisfy_eq σ τ c ha hc hg' hB r,satisfy_eq σ τ c ha hc hg' hB r]
  exact fourier_diff σ τ c hβ hb hγ hg h ι

def errorSum (c : A → B → Option J → Bar p) (β : J → Bar p) (d : ℕ) [NeZero d] :=
  ((satisfying σ τ d β c).card : ℂ) * scale A B (p^d) - Fintype.card (Pts σ τ d β)

include hβ hb hγ hg in
theorem error_diff [Nonempty A] (h : follows σ τ (p^d) c) (ι : ℂ_[p] ≃+* ℂ) :
    errorSum σ τ c β d - errorSum σ τ c γ d =
      fullSum σ τ c β d (charAt ι d) - fullSum σ τ c γ d (charAt ι d) := by
  obtain ⟨u⟩ := points_ex σ τ (Classical.arbitrary A) (NeZero.pos d) hβ hb
  obtain ⟨v⟩ := points_ex σ τ (Classical.arbitrary A) (NeZero.pos d) hγ hg
  unfold errorSum
  rw [Fintype.card_congr (fibreEquiv σ τ u v hb hg),sub_sub_sub_cancel_right,← sub_mul]
  exact fourier_diff σ τ c hβ hb hγ hg h ι

end GpFruit.Silent
end
end

/- SilentCycles -/
section
noncomputable section
namespace GpFruit.Silent

open Finset GammaProg.RH GammaProg.RH.Toric
open Descent Fibre Table
open scoped Classical BigOperators

variable {p d : ℕ} [Fact p.Prime] [NeZero d]
variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (σ : Equiv.Perm A) (τ : Equiv.Perm J)

/- Include cycles of length one. The length is the size of the actual fibre. -/
abbrev Cycles := Quotient (Equiv.Perm.SameCycle.setoid σ)

def cycleId (i : A) : Cycles σ := Quotient.mk _ i

abbrev Rows (z : Cycles σ) := {i : A // cycleId σ i = z}

omit [Fintype A] in
theorem cycleId_step (i : A) : cycleId σ (σ i) = cycleId σ i :=
  Quotient.sound ((Equiv.Perm.SameCycle.refl σ i).apply_left)

def cyclePerm (z : Cycles σ) : Equiv.Perm (Rows σ z) :=
  σ.subtypePerm (fun i => by rw [cycleId_step])

omit [Fintype A] in
theorem cycle_nonempty (z : Cycles σ) : Nonempty (Rows σ z) := by
  obtain ⟨i,rfl⟩ := Quotient.exists_rep z
  exact ⟨⟨i,rfl⟩⟩

theorem cycle_reaches (z : Cycles σ) : reaches (cyclePerm σ z) := by
  intro i j
  have h : σ.SameCycle i.val j.val := Quotient.exact (i.property.trans j.property.symm)
  obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
  refine ⟨n,Subtype.ext ?_⟩
  rw [cyclePerm,Equiv.Perm.subtypePerm_pow]
  exact hn

theorem sum_lengths : (∑ z : Cycles σ, Fintype.card (Rows σ z)) = Fintype.card A := by
  simpa using Fintype.sum_fiberwise (cycleId σ) (fun _ => (1 : ℕ))

theorem num_cycles_le : Fintype.card (Cycles σ) ≤ Fintype.card A :=
  Fintype.card_le_of_surjective (cycleId σ) Quotient.exists_rep

def glue {X : Type} (w : ∀ z : Cycles σ, Rows σ z → X) (i : A) : X :=
  w (cycleId σ i) ⟨i,rfl⟩

omit [Fintype A] in
theorem glue_on {X : Type} (w : ∀ z : Cycles σ, Rows σ z → X)
    (z : Cycles σ) (i : Rows σ z) : glue σ w i.val = w z i := by
  rcases i with ⟨i,rfl⟩
  rfl

abbrev UnitsV (p d : ℕ) [Fact p.Prime] := {x : V σ p d // ∀ i, x.val i ≠ 0}

def unitCycles : UnitsV σ p d ≃ (∀ z : Cycles σ, OpenV (cyclePerm σ z) p d) where
  toFun x z := ⟨⟨fun i => x.val.val i.val,fun i => move σ x.val i.val⟩,by
    obtain ⟨i⟩ := cycle_nonempty σ z
    intro h
    exact x.property i.val (congrFun (congrArg Subtype.val h) i)⟩
  invFun w := by
    let u (z : Cycles σ) := (w z).val.val
    refine ⟨⟨glue σ u,?_⟩,fun i =>
      all_ne _ (cycle_reaches σ (cycleId σ i)) (w _) ⟨i,rfl⟩⟩
    intro i
    let z := cycleId σ i
    let k : Rows σ z := ⟨i,rfl⟩
    exact (glue_on σ u z (cyclePerm σ z k)).trans (move _ (w z).val k)
  left_inv x := rfl
  right_inv w := by
    funext z
    exact Subtype.ext (Subtype.ext (funext (glue_on σ (fun t => (w t).val.val) z)))

def unitProduct (q : ℕ) : ℕ :=
  ∏ z : Cycles σ, (q ^ Fintype.card (Rows σ z) - 1)

theorem card_units :
    Fintype.card (UnitsV σ p d) = unitProduct σ (p^d) := by
  rw [Fintype.card_congr (unitCycles σ),Fintype.card_pi,unitProduct]
  refine prod_congr rfl fun z _ => ?_
  have he := Fintype.card_subtype_compl (fun v : V (cyclePerm σ z) p d => v = 0)
  rw [Fintype.card_subtype_eq,card_V] at he
  exact he

omit [Fintype A] [NeZero d] in
theorem step_pow {v : A → Bar p} (hv : invariant σ (p^d) v) (i : A) (n : ℕ) :
    v ((σ ^ n) i) = v i ^ (p^(d*n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,hv,ih,Nat.mul_succ,pow_add,← pow_mul]

theorem cycle_return (hs : reaches σ) (o : A) : (σ ^ Fintype.card A) o = o := by
  have hu : roundSet σ o = univ := by
    refine eq_univ_of_forall fun i => ?_
    obtain ⟨n,rfl⟩ := hs o i
    induction n with
    | zero => exact round_start σ o
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact round_stable σ o _ ih
  have hc := congrArg Finset.card hu
  rw [roundSet,card_image_of_injOn (round_inj σ o),card_range,card_univ] at hc
  rw [← hc,Equiv.Perm.coe_pow]
  exact Function.isPeriodicPt_minimalPeriod σ o

def atRow [Nonempty A] (hs : reaches σ) (o : A) : V σ p d ≃ Ext p (d * Fintype.card A) 1 := by
  let f (v : V σ p d) : Ext p (d * Fintype.card A) 1 :=
    ⟨v.val o,(fixed_std (NeZero.pos (d * Fintype.card A))).mpr (by
      rw [← step_pow σ v.property o,cycle_return σ hs o])⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · intro x y h
    have he : x.val o = y.val o := congrArg Subtype.val h
    refine Subtype.ext (funext fun i => ?_)
    obtain ⟨n,rfl⟩ := hs o i
    rw [step_pow σ x.property,step_pow σ y.property,he]
  rw [card_V,std_card p (NeZero.pos (d * Fintype.card A)),pow_mul]

abbrev Matrices (p d : ℕ) [Fact p.Prime] := UnitsV (Equiv.prodCongr σ τ) p d

def matrix (x : Matrices σ τ p d) (i : A) (j : J) := x.val.val (i,j)

omit [Fintype A] [Fintype J] [NeZero d] in
theorem matrix_move (x : Matrices σ τ p d) (i : A) (j : J) :
    matrix σ τ x (σ i) (τ j) = matrix σ τ x i j ^ (p^d) :=
  x.val.property (i,j)

omit [Fintype A] [Fintype J] [NeZero d] in
theorem matrix_pow (x : V (Equiv.prodCongr σ τ) p d) (i : A) (j : J) (n : ℕ) :
    x.val ((σ ^ n) i,(τ ^ n) j) = x.val (i,j) ^ (p^(d*n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ' τ,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
    change x.val (Equiv.prodCongr σ τ ((σ ^ n) i,(τ ^ n) j)) = _
    rw [move,ih,Nat.mul_succ,pow_add,← pow_mul]

def firstRow [Nonempty A] (hs : reaches σ) (o : A) :
    V (Equiv.prodCongr σ τ) p d ≃ V (τ ^ Fintype.card A) p (d * Fintype.card A) := by
  let f (x : V (Equiv.prodCongr σ τ) p d) : V (τ ^ Fintype.card A) p (d * Fintype.card A) :=
    ⟨fun j => x.val (o,j),fun j => by
      simpa only [cycle_return σ hs o] using matrix_pow σ τ x o j (Fintype.card A)⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · intro x y h
    have he (j) : x.val (o,j) = y.val (o,j) := congrFun (congrArg Subtype.val h) j
    apply Subtype.ext
    funext ij
    obtain ⟨i,j⟩ := ij
    obtain ⟨n,rfl⟩ := hs o i
    obtain ⟨j,rfl⟩ := (τ ^ n).surjective j
    rw [matrix_pow,matrix_pow,he]
  rw [card_V,card_V,Fintype.card_prod,← pow_mul,← pow_mul,Nat.mul_assoc]

def firstRowUnits [Nonempty A] (hs : reaches σ) (o : A) :
    Matrices σ τ p d ≃ UnitsV (τ ^ Fintype.card A) p (d * Fintype.card A) := by
  refine (firstRow σ τ hs o).subtypeEquiv (fun x => ⟨fun hx j => hx (o,j),?_⟩)
  intro hx ij
  obtain ⟨i,j⟩ := ij
  obtain ⟨n,rfl⟩ := hs o i
  obtain ⟨j,rfl⟩ := (τ ^ n).surjective j
  rw [matrix_pow]
  exact pow_ne_zero _ (hx j)

theorem card_matrices [Nonempty A] (hs : reaches σ) (o : A) :
    Fintype.card (Matrices σ τ p d) =
      unitProduct (τ ^ Fintype.card A) ((p^d) ^ Fintype.card A) := by
  rw [Fintype.card_congr (firstRowUnits σ τ hs o),card_units,pow_mul]

def fixCount := Fintype.card {j : J // τ j = j}

/- Each cycle contributes one factor. Q is the field size after extending
   along a row cycle, and the permutation here is the corresponding power. -/
def cycleWeight (Q b : ℕ) : ℂ :=
  ((Q - fixCount τ : ℕ) : ℂ) * (Q^b : ℕ) - unitProduct τ Q

theorem product_loss {I : Type} (s : Finset I) (u : I → ℕ) {Q : ℕ} (hQ : 1 ≤ Q)
    (hu : ∀ i, Q ≤ u i) :
    Q * (∏ i ∈ s, u i) ≤ Q * (∏ i ∈ s, (u i - 1)) + s.card * ∏ i ∈ s, u i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi]
    let T := ∏ j ∈ s, u j
    let U := ∏ j ∈ s, (u j - 1)
    have hle : U ≤ T := prod_le_prod fun j _ => Nat.sub_le _ _
    have he : u i * (Q * U) = Q * ((u i - 1) * U) + Q * U := by
      rw [← mul_add Q,← add_one_mul,Nat.sub_add_cancel (hQ.trans (hu i))]
      ring
    calc
      Q * (u i * T) = u i * (Q * T) := by ring
      _ ≤ u i * (Q * U + s.card * T) := Nat.mul_le_mul_left _ ih
      _ = Q * ((u i - 1) * U) + Q * U + u i * (s.card * T) := by rw [mul_add,he]
      _ ≤ Q * ((u i - 1) * U) + u i * T + u i * (s.card * T) :=
        Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul (hu i) hle)) le_rfl
      _ = Q * ((u i - 1) * U) + (s.card + 1) * (u i * T) := by ring

theorem unit_bounds {Q b : ℕ} (hQ : 1 ≤ Q) (hm : b + 1 = Fintype.card J) :
    unitProduct τ Q ≤ Q * Q^b ∧ Q * Q^b ≤ unitProduct τ Q + Fintype.card J * Q^b := by
  let u (z : Cycles τ) := Q ^ Fintype.card (Rows τ z)
  have hu (z : Cycles τ) : Q ≤ u z := by
    have hz := Fintype.card_pos_iff.mpr (cycle_nonempty τ z)
    exact Nat.le_self_pow (by omega) _
  have hp : (∏ z : Cycles τ, u z) = Q * Q^b := by
    unfold u
    rw [prod_pow_eq_pow_sum,sum_lengths,← hm,pow_succ']
  have hl := product_loss univ u hQ hu
  rw [hp,card_univ] at hl
  constructor
  · rw [← hp]
    exact prod_le_prod fun _ _ => Nat.sub_le _ _
  apply Nat.le_of_mul_le_mul_left _ hQ
  calc
    Q * (Q * Q^b) ≤ Q * unitProduct τ Q + Fintype.card (Cycles τ) * (Q * Q^b) := hl
    _ ≤ Q * unitProduct τ Q + Fintype.card J * (Q * Q^b) :=
      Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (num_cycles_le τ))
    _ = Q * (unitProduct τ Q + Fintype.card J * Q^b) := by ring

theorem norm_cycleWeight {Q b : ℕ} (hQ : 1 ≤ Q) (hm : b + 1 = Fintype.card J) :
    ‖cycleWeight τ Q b‖ ≤ (Fintype.card J : ℝ) * (Q^b : ℕ) := by
  obtain ⟨hu,hl⟩ := unit_bounds τ hQ hm
  have hf : fixCount τ ≤ Fintype.card J := Fintype.card_subtype_le _
  have h₁ : (Q - fixCount τ) * Q^b ≤ unitProduct τ Q + Fintype.card J * Q^b :=
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans hl
  have h₂ : unitProduct τ Q ≤ (Q - fixCount τ) * Q^b + Fintype.card J * Q^b := by
    rw [← add_mul]
    exact hu.trans (Nat.mul_le_mul_right _ (by omega))
  rw [cycleWeight,← Nat.cast_mul,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add,add_comm]
    exact_mod_cast h₁
  · rw [sub_le_iff_le_add,add_comm]
    exact_mod_cast h₂

end GpFruit.Silent
end
end

/- SilentTables -/
section
noncomputable section
namespace GpFruit.Silent

open Finset GammaProg.RH GammaProg.RH.Toric
open Descent Fibre Table
open scoped Classical BigOperators

variable {p d : ℕ} [Fact p.Prime] [NeZero d]
variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (σ : Equiv.Perm A) (τ : Equiv.Perm J)
variable {β γ : J → Bar p}
open GammaDwork

/- Forgetting the column products identifies the disjoint union of unit
   fibres with all twisted matrices having nonzero entries. -/
def columns (x : Matrices σ τ p d) : UnitsV τ p d := by
  refine ⟨⟨fun j => ∏ i, matrix σ τ x i j,?_⟩,?_⟩
  · intro j
    change (∏ i, matrix σ τ x i (τ j)) = (∏ i, matrix σ τ x i j) ^ (p^d)
    rw [← Equiv.prod_comp σ (fun i => matrix σ τ x i (τ j)),← prod_pow]
    exact prod_congr rfl fun i _ => matrix_move σ τ x i j
  intro j
  exact prod_ne_zero_iff.mpr fun i _ => x.property (i,j)

def asPoint (x : Matrices σ τ p d) : Pts σ τ d (columns σ τ x).val.val :=
  ⟨matrix σ τ x,⟨matrix_move σ τ x,fun _ => rfl⟩⟩

def fromPoint (t : Σ b : UnitsV τ p d, Pts σ τ d b.val.val) : Matrices σ τ p d :=
  ⟨⟨fun ij => t.2.val ij.1 ij.2,fun ij => t.2.property.move ij.1 ij.2⟩,
    fun ij => t.2.property.nz σ τ t.1.property ij.1 ij.2⟩

def allFibres : (Σ b : UnitsV τ p d, Pts σ τ d b.val.val) ≃ Matrices σ τ p d := by
  refine Equiv.ofBijective (fromPoint σ τ) ⟨?_,fun x => ⟨⟨columns σ τ x,asPoint σ τ x⟩,rfl⟩⟩
  rintro ⟨b,x⟩ ⟨t,y⟩ h
  have he (i j) : x.val i j = y.val i j :=
    congrArg (fun u : Matrices σ τ p d => matrix σ τ u i j) h
  have ht : b = t := by
    refine Subtype.ext (Subtype.ext (funext fun j => ?_))
    rw [← x.property.prod,← y.property.prod]
    exact prod_congr rfl fun i _ => he i j
  subst t
  exact congrArg (Sigma.mk b) (Subtype.ext (funext fun i => funext (he i)))

theorem sum_fibres (f : (A → J → Bar p) → ℂ) :
    (∑ b : UnitsV τ p d, ∑ x : Pts σ τ d b.val.val, f x.val) =
      ∑ x : Matrices σ τ p d, f (matrix σ τ x) := by
  rw [← Fintype.sum_sigma' (f := fun (b : UnitsV τ p d) (x : Pts σ τ d b.val.val) => f x.val)]
  exact Fintype.sum_equiv (allFibres σ τ) _ _ fun _ => rfl

abbrev Active (B : Type) (p d : ℕ) [Fact p.Prime] := {y : B → V σ p d // full σ y}

variable (c : A → B → Option J → Bar p)

def freeSum (c : A → B → Option J → Bar p) (d : ℕ) [NeZero d] (ψ : Bar p → ℂ) : ℂ :=
  ∑ x : Matrices σ τ p d, ∑ y : Active σ B p d,
    ψ (pairing σ c (matrix σ τ x) y.val)

theorem fullSum_points (ψ : Bar p → ℂ) :
    fullSum σ τ c β d ψ =
      ∑ x : Pts σ τ d β, ∑ y : Active σ B p d, ψ (pairing σ c x.val y.val) := by
  unfold fullSum restrictSum
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  exact sum_subtype (p := fun y : B → V σ p d => full σ y) _ (fun y => by simp)
    (fun y => ψ (pairing σ c x.val y))

theorem sum_fullSum (ψ : Bar p → ℂ) :
    (∑ b : UnitsV τ p d, fullSum σ τ c b.val.val d ψ) = freeSum σ τ c d ψ := by
  simp_rw [fullSum_points]
  exact sum_fibres σ τ (fun x => ∑ y : Active σ B p d, ψ (pairing σ c x y.val))

/- The two row restrictions use exactly the same cycle indices. -/
def matrixCycles : Matrices σ τ p d ≃
    (∀ z : Cycles σ, Matrices (cyclePerm σ z) τ p d) where
  toFun x z := ⟨⟨fun ij => matrix σ τ x ij.1.val ij.2,
    fun ij => matrix_move σ τ x ij.1.val ij.2⟩,fun ij => x.property (ij.1.val,ij.2)⟩
  invFun w := by
    let u (z : Cycles σ) := matrix (cyclePerm σ z) τ (w z)
    refine ⟨⟨fun ij => glue σ u ij.1 ij.2,?_⟩,fun ij =>
      (w (cycleId σ ij.1)).property (⟨ij.1,rfl⟩,ij.2)⟩
    rintro ⟨i,j⟩
    let z := cycleId σ i
    let k : Rows σ z := ⟨i,rfl⟩
    exact (congrFun (glue_on σ u z (cyclePerm σ z k)) (τ j)).trans
      (matrix_move (cyclePerm σ z) τ (w z) k j)
  left_inv x := rfl
  right_inv w := by
    funext z
    refine Subtype.ext (Subtype.ext (funext fun ij => ?_))
    exact congrFun (glue_on σ (fun t => matrix (cyclePerm σ t) τ (w t)) z ij.1) ij.2

def activeCycles : Active σ B p d ≃ (∀ z : Cycles σ, Active (cyclePerm σ z) B p d) where
  toFun y z := ⟨fun b => ⟨fun i => (y.val b).val i.val,fun i => move σ (y.val b) i.val⟩,
    fun i => y.property i.val⟩
  invFun w := by
    let u (b : B) (z : Cycles σ) := ((w z).val b).val
    refine ⟨fun b => ⟨glue σ (u b),?_⟩,fun i => (w (cycleId σ i)).property ⟨i,rfl⟩⟩
    intro i
    let z := cycleId σ i
    let k : Rows σ z := ⟨i,rfl⟩
    exact (glue_on σ (u b) z (cyclePerm σ z k)).trans (move _ ((w z).val b) k)
  left_inv y := rfl
  right_inv w := by
    funext z
    exact Subtype.ext (funext fun b => Subtype.ext
      (funext (glue_on σ (fun t => ((w t).val b).val) z)))

def cut (z : Cycles σ) (i : Rows σ z) := c i.val

omit [Fintype A] [Fintype B] [Fintype J] [NeZero d] in
theorem cut_follows (h : follows σ τ (p^d) c) (z : Cycles σ) :
    follows (cyclePerm σ z) τ (p^d) (cut σ c z) :=
  fun i => h i.val

omit [NeZero d] in
theorem pairing_cycles (x : Matrices σ τ p d) (y : Active σ B p d) :
    pairing σ c (matrix σ τ x) y.val =
      ∑ z : Cycles σ, pairing (cyclePerm σ z) (cut σ c z)
        (matrix (cyclePerm σ z) τ (matrixCycles σ τ x z)) (activeCycles σ y z).val := by
  unfold Table.pairing
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  exact (Fintype.sum_fiberwise (cycleId σ) (fun i =>
    (y.val b).val i * evalLine c (matrix σ τ x) b i)).symm

omit [NeZero d] in
theorem charAt_sum {I : Type} [Fintype I] (ι : ℂ_[p] ≃+* ℂ)
    (f : I → Bar p) (hf : ∀ i, f i ∈ FqSubfield p d 1) :
    charAt ι d (∑ i, f i) = ∏ i, charAt ι d (f i) := by
  let g (i : I) : Ext p d 1 := ⟨f i,hf i⟩
  have he : (∑ i, g i).val = ∑ i, f i := by simp [g]
  rw [← he,charAt_val,basis_sum]
  exact prod_congr rfl fun i _ => (charAt_val ι (g i)).symm

theorem freeSum_cycles (h : follows σ τ (p^d) c) (ι : ℂ_[p] ≃+* ℂ) :
    freeSum σ τ c d (charAt ι d) =
      ∏ z : Cycles σ, freeSum (cyclePerm σ z) τ (cut σ c z) d (charAt ι d) := by
  unfold freeSum
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (matrixCycles σ τ) _ _ fun x => ?_
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (activeCycles σ) _ _ fun y => ?_
  rw [pairing_cycles]
  apply charAt_sum
  intro z
  exact pair_fixed (cyclePerm σ z) τ (cut σ c z) (cut_follows σ τ c h z)
    (asPoint _ τ (matrixCycles σ τ x z)) (NeZero.pos d) _

end GpFruit.Silent
end
end

/- SilentAverage -/
section
noncomputable section
namespace GpFruit.Silent

open Finset GammaProg.RH GammaProg.RH.Toric
open Descent Fibre Table
open scoped Classical BigOperators

variable {p d : ℕ} [Fact p.Prime] [NeZero d]
variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (σ : Equiv.Perm A) (τ : Equiv.Perm J)
variable {β γ : J → Bar p}

variable {a : J → Bar p} (ha : invariant τ (p^d) a) (hinj : Function.Injective a)
variable (c : A → B → Option J → Bar p) (h : follows σ τ (p^d) c)
variable (hc : ∀ i b, Line a (c i b)) (hg : ∀ i, RowGood (c i))
variable (hB : Fintype.card B + 1 = Fintype.card J)

def goodWords (d : ℕ) [NeZero d] (a : J → Bar p) : Finset (V σ p d) :=
  univ.filter fun u => ∀ i j, u.val i ≠ a j

include ha in
theorem sum_words :
    (∑ b : UnitsV τ p d, (words σ d a b.val.val).card) = (goodWords σ d a).card := by
  let W (b : UnitsV τ p d) := words σ d a b.val.val
  have hd : ((univ : Finset (UnitsV τ p d)) : Set _).PairwiseDisjoint W := by
    intro b _ t _ hbt
    refine disjoint_left.mpr fun u hb ht => hbt ?_
    refine Subtype.ext (Subtype.ext (funext fun j => ?_))
    exact ((mem_filter.mp hb).2 j).symm.trans ((mem_filter.mp ht).2 j)
  have he : (univ.biUnion W) = goodWords σ d a := by
    ext u
    constructor
    · intro hu
      obtain ⟨b,_,hb⟩ := mem_biUnion.mp hu
      refine mem_filter.mpr ⟨mem_univ _,fun i j => sub_ne_zero.mp ?_⟩
      exact (matrixOf σ τ (β := b.val.val) (a := a) u hb ha).property.nz σ τ b.property i j
    intro hu
    have hn := (mem_filter.mp hu).2
    let x : Matrices σ τ p d :=
      ⟨⟨fun ij => u.val ij.1 - a ij.2,by
        rintro ⟨i,j⟩
        change u.val (σ i) - a (τ j) = (u.val i - a j)^(p^d)
        rw [move,ha,sub_pow_char_pow]⟩,fun ij => sub_ne_zero.mpr (hn ij.1 ij.2)⟩
    exact mem_biUnion.mpr ⟨columns σ τ x,mem_univ _,mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩⟩
  rw [← he,card_biUnion hd]

include ha hinj in
theorem card_goodWords [Nonempty A] (hs : reaches σ) (o : A) :
    (goodWords σ d a).card = (p^d)^Fintype.card A - fixCount (τ ^ Fintype.card A) := by
  let L := Fintype.card A
  let E : V σ p d ≃ Ext p (d*L) 1 := atRow σ hs o
  let F := {j : J // (τ ^ L) j = j}
  let root (j : F) : Ext p (d*L) 1 :=
    ⟨a j.val,(fixed_std (NeZero.pos (d * L))).mpr (by rw [← step_pow τ ha,j.property])⟩
  let excluded (j : F) := E.symm (root j)
  have hin : Function.Injective excluded := by
    intro i j he
    exact Subtype.ext (hinj (congrArg Subtype.val (E.symm.injective he)))
  have hbad (u : V σ p d) :
      u ∈ univ.image excluded ↔ ∃ i j, u.val i = a j := by
    constructor
    · intro hu
      obtain ⟨j,_,rfl⟩ := mem_image.mp hu
      exact ⟨o,j.val,congrArg Subtype.val (E.apply_symm_apply (root j))⟩
    rintro ⟨i,j,hij⟩
    obtain ⟨n,hn⟩ := hs i o
    let k := (τ ^ n) j
    have hk : u.val o = a k := by
      rw [← hn,step_pow σ u.property,hij]
      exact (step_pow τ ha j n).symm
    have hfix : (τ ^ L) k = k := by
      apply hinj
      rw [step_pow τ ha,← hk,← step_pow σ u.property]
      exact congrArg u.val (cycle_return σ hs o)
    refine mem_image.mpr ⟨⟨k,hfix⟩,mem_univ _,?_⟩
    exact E.symm_apply_eq.mpr (Subtype.ext hk.symm)
  have he : goodWords σ d a = (univ.image excluded)ᶜ := by
    ext u
    simp only [goodWords,mem_filter,mem_univ,true_and,mem_compl,hbad,not_exists,ne_eq]
  change (goodWords σ d a).card = (p^d)^Fintype.card A - Fintype.card F
  rw [he,card_compl,card_image_of_injective _ hin,card_univ,card_V]

omit [Fintype A] [Fintype B] [NeZero d] in
theorem full_on_cycle (hs : reaches σ) (o : A) (y : B → V σ p d) :
    full σ y ↔ y ≠ 0 := by
  constructor
  · intro hy he
    obtain ⟨b,hb⟩ := hy o
    subst y
    exact hb rfl
  intro hy i
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hy
  exact ⟨b,all_ne σ hs ⟨y b,hb⟩ i⟩

include ha h hc hg hB in
theorem fullSum_cycle (hs : reaches σ) (o : A) (r : J) (ι : ℂ_[p] ≃+* ℂ) :
    fullSum σ τ c β d (charAt ι d) =
      ((words σ d a β).card : ℂ) * scale A B (p^d) - Fintype.card (Pts σ τ d β) := by
  have hset : (univ : Finset (B → V σ p d)).filter (full σ) = univ.erase 0 := by
    ext y
    simp [full_on_cycle σ hs o]
  rw [satisfy_eq σ τ c ha hc hg hB r,← fourier_total σ τ c h ι,fullSum,hset]
  unfold restrictSum
  rw [sum_erase_eq_sub (mem_univ _)]
  simp [Table.pairing,at_zero]

include ha hinj h hc hg hB in
theorem freeSum_cycle [Nonempty A] (hs : reaches σ) (o : A) (r : J) (ι : ℂ_[p] ≃+* ℂ) :
    freeSum σ τ c d (charAt ι d) =
      cycleWeight (τ ^ Fintype.card A) ((p^d)^Fintype.card A) (Fintype.card B) := by
  have hpts : (∑ b : UnitsV τ p d, Fintype.card (Pts σ τ d b.val.val)) =
      unitProduct (τ ^ Fintype.card A) ((p^d)^Fintype.card A) := by
    rw [← Fintype.card_sigma (α := fun b : UnitsV τ p d => Pts σ τ d b.val.val),
      Fintype.card_congr (allFibres σ τ),card_matrices σ τ hs o]
  rw [← sum_fullSum]
  simp_rw [fullSum_cycle σ τ ha c h hc hg hB hs o r ι]
  rw [sum_sub_distrib,← sum_mul,← Nat.cast_sum,← Nat.cast_sum,sum_words σ τ ha,
    card_goodWords σ τ ha hinj hs o,hpts,cycleWeight,scale,pow_mul]

include ha hinj h hc hg hB in
theorem fullSum_product (ι : ℂ_[p] ≃+* ℂ) :
    (∑ b : UnitsV τ p d, fullSum σ τ c b.val.val d (charAt ι d)) =
      ∏ z : Cycles σ, cycleWeight (τ ^ Fintype.card (Rows σ z))
        ((p^d) ^ Fintype.card (Rows σ z)) (Fintype.card B) := by
  rw [sum_fullSum,freeSum_cycles σ τ c h ι]
  have hJ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  refine prod_congr rfl fun z _ => ?_
  have hz := cycle_nonempty σ z
  exact freeSum_cycle (cyclePerm σ z) τ ha hinj (cut σ c z) (cut_follows σ τ c h z)
    (fun i => hc i.val) (fun i => hg i.val) hB (cycle_reaches σ z)
    (Classical.arbitrary _) (Classical.arbitrary J) ι

theorem scale_product (B : Type) [Fintype B] (q : ℕ) :
    (∏ z : Cycles σ, ((q ^ Fintype.card (Rows σ z)) ^ Fintype.card B)) =
      scale A B q := by
  rw [prod_pow,prod_pow_eq_pow_sum,sum_lengths,scale,pow_mul]

include ha hinj h hc hg hB in
theorem fullSum_bound (ι : ℂ_[p] ≃+* ℂ) :
    ‖∑ b : UnitsV τ p d, fullSum σ τ c b.val.val d (charAt ι d)‖ ≤
      (Fintype.card J : ℝ)^Fintype.card A * scale A B (p^d) := by
  rw [fullSum_product σ τ ha hinj c h hc hg hB ι,norm_prod]
  have hQ (z : Cycles σ) : 1 ≤ (p^d)^Fintype.card (Rows σ z) :=
    pow_pos (pow_pos (Fact.out : p.Prime).pos _) _
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun z _ =>
    norm_cycleWeight (τ ^ Fintype.card (Rows σ z)) (hQ z) hB)).trans ?_
  rw [prod_mul_distrib,prod_const,card_univ,← Nat.cast_prod,scale_product σ B]
  have hm : (1:ℝ) ≤ Fintype.card J := by exact_mod_cast (show 1 ≤ Fintype.card J by omega)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (num_cycles_le σ)) (Nat.cast_nonneg _)

def meanFull (c : A → B → Option J → Bar p) (d : ℕ) [NeZero d] (ψ : Bar p → ℂ) : ℂ :=
  (∑ b : UnitsV τ p d, fullSum σ τ c b.val.val d ψ) /
    (scale A B (p^d) : ℂ) / (Fintype.card (UnitsV τ p d) : ℂ)

include ha hinj h hc hg hB in
theorem meanFull_bound (ι : ℂ_[p] ≃+* ℂ) :
    ‖meanFull σ τ c d (charAt ι d)‖ ≤
      (Fintype.card J : ℝ)^Fintype.card A / Fintype.card (UnitsV τ p d) := by
  have hs : 0 < scale A B (p^d) := pow_pos (pow_pos (Fact.out : p.Prime).pos _) _
  rw [meanFull,norm_div,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right
    ((div_le_iff₀ (Nat.cast_pos.mpr hs)).mpr (fullSum_bound σ τ ha hinj c h hc hg hB ι))
    (Nat.cast_nonneg _)

theorem units_pos : 0 < Fintype.card (UnitsV τ p d) := by
  exact Fintype.card_pos_iff.mpr
    ⟨⟨⟨fun _ => 1,fun _ => (one_pow _).symm⟩,fun _ => one_ne_zero⟩⟩

include ha hinj h hc hg hB in
theorem meanFull_uniform (ι : ℂ_[p] ≃+* ℂ) :
    ‖meanFull σ τ c d (charAt ι d)‖ ≤ (Fintype.card J : ℝ)^Fintype.card A := by
  have hn : (1:ℝ) ≤ Fintype.card (UnitsV τ p d) := by
    exact_mod_cast (show 1 ≤ Fintype.card (UnitsV τ p d) from units_pos τ)
  exact (meanFull_bound σ τ ha hinj c h hc hg hB ι).trans
    (div_le_self (by positivity) hn)

/- Average the comparison identity before estimating any summand. -/
include ha h hc hg hB in
theorem words_centered (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0)
    (ι : ℂ_[p] ≃+* ℂ) :
    ((words σ d a β).card : ℂ) - (goodWords σ d a).card / (Fintype.card (UnitsV τ p d) : ℂ) =
      fullSum σ τ c β d (charAt ι d) / (scale A B (p^d) : ℂ) - meanFull σ τ c d (charAt ι d) := by
  have hJ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have he (b : UnitsV τ p d) := words_diff σ τ c (γ := b.val.val) hβ hb b.val.property b.property h ι
    ha hc hg hB (Classical.arbitrary J)
  have hs := sum_congr (rfl : (univ : Finset (UnitsV τ p d)) = univ) (fun b _ => he b)
  rw [← sum_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← Nat.cast_sum,
    sum_words σ τ ha,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at hs
  have hS : (scale A B (p^d) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (pow_ne_zero (Fintype.card A * Fintype.card B) (pow_ne_zero d (Fact.out : p.Prime).ne_zero))
  have hN : (Fintype.card (UnitsV τ p d) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (units_pos τ).ne'
  unfold meanFull
  field_simp
  linear_combination hs

include ha hinj h hc hg hB in
theorem words_centered_bound (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0)
    (ι : ℂ_[p] ≃+* ℂ) :
    ‖((words σ d a β).card : ℂ) - (goodWords σ d a).card / (Fintype.card (UnitsV τ p d) : ℂ)‖ ≤
      ‖fullSum σ τ c β d (charAt ι d)‖ / scale A B (p^d) +
        (Fintype.card J : ℝ)^Fintype.card A / Fintype.card (UnitsV τ p d) := by
  rw [words_centered σ τ ha c h hc hg hB hβ hb ι]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (meanFull_bound σ τ ha hinj c h hc hg hB ι))
  rw [norm_div,Complex.norm_natCast]

end GpFruit.Silent
end
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPSparse
section
-- Adapted from DswStepPerturbedSawinSum/Witt by @xiao-qiu-qiu 10423e4295.

/- FanFace -/
section
open Finset GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit

variable {I J S T : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype T]

structure FanFace (F : Fan I S) (G : Fan J T) where
  seed : T ↪ S
  embed : (J → ℤ) →+ (I → ℤ)
  inj : Function.Injective embed
  ray : ∀ t, embed (G.ray t) = F.ray (seed t)
  fold : F.cone →+ G.cone
  back : ∀ t, fold (F.point (seed t)) = G.point t
  mask : Mask F.cone
  live : ∀ e, mask.onFace (F.point e) ↔ e ∈ Set.range seed

namespace FanFace

variable {F : Fan I S} {G : Fan J T} (D : FanFace F G)

def liftMask (P : Mask G.cone) : Mask F.cone where
  onFace m := D.mask.onFace m ∧ P.onFace (D.fold m)
  zero := ⟨D.mask.zero,by rw [map_zero]; exact P.zero⟩
  add x y := by
    rw [D.mask.add,map_add,P.add]
    tauto

omit [Fintype S] [Fintype T] in
lemma liftMask_on (P : Mask G.cone) (e : T) :
    (D.liftMask P).onFace (F.point (D.seed e)) ↔ P.onFace (G.point e) := by
  change D.mask.onFace _ ∧ P.onFace _ ↔ _
  rw [D.live,D.back,and_iff_right (Set.mem_range_self e)]

include D in
theorem unimod (hF : F.unimod) : G.unimod := by
  intro P
  obtain ⟨U⟩ := hF (D.liftMask P)
  let box := U.box.preimage D.seed D.seed.injective.injOn
  have mem (t : T) : t ∈ box ↔ D.seed t ∈ U.box := mem_preimage
  have image : box.image D.seed = U.box := by
    ext e
    constructor
    · rintro he
      obtain ⟨t,ht,rfl⟩ := mem_image.mp he
      exact (mem _).mp ht
    intro he
    obtain ⟨t,rfl⟩ := (D.live e).mp (U.supported e he).1
    exact mem_image.mpr ⟨t,(mem t).mpr he,rfl⟩
  refine ⟨⟨box,fun i => (U.dual (D.seed i)).comp D.embed,?_,?_,?_⟩⟩
  · intro i hi
    exact (D.liftMask_on P i).mp (U.supported _ ((mem i).mp hi))
  · intro i hi j hj
    rw [AddMonoidHom.comp_apply,D.ray,U.unit _ ((mem i).mp hi) _ ((mem j).mp hj)]
    simp
  intro j hj
  have hu := U.recover (D.seed j) ((D.liftMask_on P j).mpr hj)
  rw [← image,sum_image D.seed.injective.injOn] at hu
  apply D.inj
  simp only [map_sum,map_zsmul,D.ray,AddMonoidHom.comp_apply]
  exact hu

variable {L : Type} [Field L]

def liftChar (x : AddChar G.cone L) : AddChar F.cone L where
  toFun m := if D.mask.onFace m then x (D.fold m) else 0
  map_zero_eq_one' := by rw [ite_eq_left D.mask.zero,map_zero,AddChar.map_zero_eq_one]
  map_add_eq_mul' a b := by
    rw [D.mask.add,map_add,AddChar.map_add_eq_mul]
    by_cases h : D.mask.onFace a <;> simp [h]

omit [Fintype S] [Fintype T] in
lemma liftChar_on (x : AddChar G.cone L) (t : T) :
    D.liftChar x (F.point (D.seed t)) = x (G.point t) := by
  change (if D.mask.onFace _ then x _ else 0) = _
  rw [D.live,ite_eq_left (Set.mem_range_self _),D.back]

theorem ND {c : S → L} (hF : F.ND c) : G.ND (c ∘ D.seed) := by
  intro x h₀ hm hd t
  let y : AddChar G.cone L := ⟨x,h₀,hm⟩
  change y (G.point t) = 0
  rw [← D.liftChar_on]
  refine hF (D.liftChar y) (D.liftChar y).map_zero_eq_one
    (D.liftChar y).map_add_eq_mul ?_ _
  intro i
  let f (e : S) := (F.ray e i : L) * c e * D.liftChar y (F.point e)
  change ∑ e, f e = 0
  have hsub : ∑ e ∈ univ.image D.seed, f e = ∑ e, f e := by
    refine sum_subset (subset_univ _) ?_
    intro e _ he
    have hno : ¬ D.mask.onFace (F.point e) := by
      rw [D.live]
      rintro ⟨t,rfl⟩
      exact he (mem_image_of_mem _ (mem_univ t))
    have hx : D.liftChar y (F.point e) = 0 := ite_eq_right hno
    unfold f
    rw [hx,mul_zero]
  rw [← hsub,sum_image D.seed.injective.injOn]
  let l : (J → ℤ) →+ ℤ := (LinearMap.proj (R:=ℤ) i).toAddMonoidHom.comp D.embed
  have hstat : stationary G (c ∘ D.seed) y := hd
  have h := stationary_along hstat l
  have hl (t : T) : l (G.ray t) = F.ray (D.seed t) i := congrFun (D.ray t) i
  simpa only [hl,Function.comp_apply,f,D.liftChar_on] using h

include D in
omit [Fintype S] [Fintype T] in
theorem ray_inj (h : Function.Injective F.ray) : Function.Injective G.ray := by
  intro a b he
  exact D.seed.injective (h (by rw [← D.ray,← D.ray,he]))

end FanFace

namespace ConeMap

variable {F : Fan I S} {G : Fan J T}

def collect (K : Type) [CommRing K] (f : I → J) : (I → K) →ₗ[K] (J → K) where
  toFun x j := ∑ i, if f i = j then x i else 0
  map_add' x y := by
    ext j
    simp only [Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split <;> simp
  map_smul' r x := by
    ext j
    simp [mul_sum,mul_ite]

omit [Fintype J] in
lemma cast (f : I → J) (x : I → ℤ) :
    castQ J (collect ℤ f x) = collect ℚ f (castQ I x) := by
  ext i
  simp [collect,coord_cast]

def descend (f : I → J) (e : S → T) (h : ∀ t, collect ℤ f (F.ray t) = G.ray (e t)) :
    F.cone →+ G.cone where
  toFun m := ⟨collect ℤ f m.val,by
    intro l hl
    rw [cast]
    apply m.property (l.comp (collect ℚ f))
    intro a
    rw [LinearMap.comp_apply,Fan.vectors,Function.comp_apply,← cast,h]
    exact hl (e a)⟩
  map_zero' := Subtype.ext (map_zero (collect ℤ f))
  map_add' m n := Subtype.ext (map_add (collect ℤ f) m.val n.val)

omit [Fintype J] in
lemma basis (f : I → J) (i : I) : collect ℤ f (singleZ i) = singleZ (f i) := by
  ext j
  change (∑ t, if f t = j then singleZ i t else 0) = _
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [singleZ,Pi.single_apply,eq_comm]
  intro t _ ht
  simp [singleZ,Pi.single_apply,ht]

lemma section_of (f : I → J) (g : J → I) (h : Function.LeftInverse g f) (x : I → ℤ) :
    collect ℤ g (collect ℤ f x) = x := by
  conv_lhs => rw [← z_expansion x]
  simp only [map_sum,map_zsmul,basis,h _]
  exact z_expansion x

end ConeMap
end GpFruit
end
end

/- SparseTable -/
section
open Finset GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Sparse

variable {A B J : Type}
open Table (Core)
open ConeMap

structure Cover (A B : Type) where
  live : Finset (A × B)
  hit : ∀ i : A, ∃ b, (i,b) ∈ live

variable (o : A) (s : Cover A B)

abbrev Slot (s : Cover A B) := ↥s.live
abbrev Dim (o : A) (s : Cover A B) (J : Type) := Slot s ⊕ Core o × J
abbrev Key (s : Cover A B) (J : Type) := Slot s × Option J

def home (i : A) : Slot s := ⟨(i,(s.hit i).choose),(s.hit i).choose_spec⟩

def choose (a : A × B) : Slot s := if h : a ∈ s.live then ⟨a,h⟩ else home s a.1

lemma chosen (u : Slot s) : choose s u.val = u := dite_eq_left u.property

lemma place (a : A × B) : (choose s a).val.1 = a.1 := by
  unfold choose
  split <;> rfl

def inc : Dim o s J → Table.Axis o B J := Sum.map Subtype.val id
def ret : Table.Axis o B J → Dim o s J := Sum.map (choose s) id

lemma leftInv : Function.LeftInverse (ret (J:=J) o s) (inc o s) := by
  rintro (u|z)
  · exact congrArg Sum.inl (chosen s u)
  rfl

def pushKey : Key s J ↪ Table.Key A B J where
  toFun e := (e.1.val,e.2)
  inj' := by
    intro x y h
    change (x.1.val,x.2) = (y.1.val,y.2) at h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z : Table.Key A B J => z.2) h)

def pullKey (e : Table.Key A B J) : Key s J := (choose s e.1,e.2)

lemma pullPush (e : Key s J) : pullKey s (pushKey s e) = e := by
  exact Prod.ext (chosen s e.1) rfl

def row (u : Slot s) : Dim o s J → ℤ := singleZ (.inl u)
def col (i : A) (j : J) : Dim o s J → ℤ := Table.col o i j ∘ inc o s

def opt (i : A) : Option J → Dim o s J → ℤ
  | none => 0
  | some j => col o s i j

def term (e : Key s J) := row (J:=J) o s e.1 + opt o s e.1.val.1 e.2

lemma left (e : Key s J) (u : Slot s) :
    term o s e (.inl u) = if u = e.1 then 1 else 0 := by
  rcases e with ⟨a,_|j⟩ <;>
    simp [term,row,opt,col,Function.comp_apply,Table.col,inc,singleZ,Pi.single_apply]

lemma single_col (i : Core o) (j : J) : col o s i.val j = singleZ (.inr (i,j)) := by
  rw [col,Table.col_single]
  funext a
  rcases a with u|z <;> simp [inc,singleZ,Pi.single_apply]

variable [Fintype A] [Fintype B] [Fintype J]

omit [Fintype B] in
lemma full : Submodule.span ℚ (Set.range (castQ (Dim o s J) ∘ term o s)) = ⊤ := by
  let V := Submodule.span ℚ (Set.range (castQ (Dim o s J) ∘ term o s))
  have ht (e : Key s J) : castQ _ (term o s e) ∈ V :=
    Submodule.subset_span (Set.mem_range_self (f:=castQ _ ∘ term o s) e)
  have hrow (u : Slot s) : castQ _ (row (J:=J) o s u) ∈ V := by
    simpa only [term,opt,add_zero] using ht (u,none)
  have hf (a : Dim o s J) : castQ _ (singleZ a) ∈ V := by
    rcases a with u|⟨i,j⟩
    · exact hrow u
    have h := V.sub_mem (ht (home s i.val,some j)) (hrow (home s i.val))
    change castQ _ (row o s (home s i.val) + col o s i.val j) - castQ _ (row o s _) ∈ V at h
    rwa [map_add,add_sub_cancel_left,single_col] at h
  apply top_unique
  intro x _
  have h : ∑ a, x a • castQ _ (singleZ a) = x := by
    funext j
    simp [singleZ,coord_cast,Pi.single_apply]
  exact h ▸ V.sum_mem fun i _ => V.smul_mem _ (hf _)

def fan : Fan (Dim o s J) (Key s J) where
  ray := term o s
  linear := Sum.elim (fun _ => 1) (fun _ => 0)
  unit e := by simp [Fintype.sum_sum_type,left]
  full := full o s

def pick : Dim o s J → Key s J
  | .inl u => (u,none)
  | .inr (i,j) => (home s i.val,some j)

omit [Fintype B] in
lemma marking {p : ℕ} [Fact p.Prime] :
    (fan (J:=J) o s).marking (p:=p) (pick o s) := by
  intro x y h
  have hr (u : Slot s) : x (row (J:=J) o s u) = y (row o s u) := by
    have e : x (term o s (u,none)) = y (term o s (u,none)) := h (.inl u)
    simpa only [term,opt,add_zero] using e
  have he (a : Dim o s J) : x (singleZ a) = y (singleZ a) := by
    rcases a with u|⟨i,j⟩
    · exact hr u
    have ht : x (row o s (home s i.val) + col o s i.val j) =
        y (row o s (home s i.val) + col o s i.val j) := h (.inr (i,j))
    rw [AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,hr,single_col] at ht
    exact mul_left_cancel₀ (char_nz y _) ht
  apply AddChar.ext
  intro m
  rw [char_expansion,char_expansion y]
  exact prod_congr rfl fun i _ => by rw [he]

lemma fold_col (i : A) (j : J) :
    collect ℤ (ret o s) (Table.col (B:=B) o i j) = col o s i j := by
  funext a
  rcases a with u|z <;>
    simp [ConeMap.collect,Fintype.sum_sum_type,ret,col,inc,Table.col]

lemma embed_col (i : A) (j : J) :
    collect ℤ (inc o s) (col o s i j) = Table.col (B:=B) o i j := by
  funext a
  rcases a with u|z <;>
    simp [ConeMap.collect,Fintype.sum_sum_type,col,inc,Table.col]

lemma fold_term (e : Table.Key A B J) :
    collect ℤ (ret o s) (Table.term o e) = term o s (pullKey s e) := by
  rcases e with ⟨a,_|j⟩ <;>
    simp only [Table.term,Table.row,Table.opt,term,opt,row,pullKey,
      map_add,map_zero,basis,place,fold_col] <;> rfl

lemma embed_term (e : Key s J) :
    collect ℤ (inc o s) (term o s e) = Table.term o (pushKey s e) := by
  rcases e with ⟨a,_|j⟩ <;>
    simp only [Table.term,Table.row,Table.opt,term,opt,row,pushKey,
      map_add,map_zero,basis,embed_col] <;> rfl

variable [Nonempty B]

def keep : Mask (Table.Grid o B J) where
  onFace x := ∀ a ∉ s.live, x.val (.inl a) = 0
  zero := fun _ _ => rfl
  add x y := by
    have h (x : Table.Grid o B J) (a : A × B) : 0 ≤ x.val (.inl a) := by
      have he := x.property (LinearMap.proj (R:=ℚ) (.inl a)) (fun e => by
        change 0 ≤ (Table.term o e (.inl a):ℚ)
        rw [Table.term_left]; split <;> norm_num)
      exact_mod_cast (show 0 ≤ (x.val (.inl a):ℚ) from he)
    constructor
    · intro H
      constructor <;> intro a ha <;>
        have he : x.val (.inl a) + y.val (.inl a) = 0 := H a ha <;>
        linarith [h x a,h y a]
    rintro ⟨hx,hy⟩ a ha
    change x.val (.inl a) + y.val (.inl a) = 0
    rw [hx a ha,hy a ha,add_zero]

lemma keep_at (e : Table.Key A B J) :
    (keep o s).onFace ((Table.fan o).point e) ↔ e ∈ Set.range (pushKey s) := by
  change (∀ a ∉ s.live, Table.term o e (.inl a) = 0) ↔ _
  constructor
  · intro h
    have hu : e.1 ∈ s.live := by
      by_contra hn
      simpa [Table.term_left] using h e.1 hn
    exact ⟨(⟨e.1,hu⟩,e.2),rfl⟩
  rintro ⟨t,rfl⟩ a ha
  rw [Table.term_left,ite_eq_right]
  exact fun h => ha (h.symm ▸ t.1.property)

def face : FanFace (Table.fan (B:=B) (J:=J) o) (fan (J:=J) o s) where
  seed := pushKey s
  embed := (collect ℤ (inc o s)).toAddMonoidHom
  inj := Function.LeftInverse.injective (g:=collect ℤ (ret o s))
    (section_of (inc o s) (ret o s) (leftInv o s))
  ray := embed_term o s
  fold := descend (ret o s) (pullKey s) (fold_term o s)
  back t := Subtype.ext ((fold_term o s (pushKey s t)).trans
    (congrArg (term o s) (pullPush s t)))
  mask := keep o s
  live := keep_at o s

end GpFruit.Sparse
end
end

/- SparseSpin -/
section
open Finset GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Sparse
open Descent Fibre
open Table (Core)

variable {A B J : Type} (o : A) (s : Cover A B)
variable (σ : Equiv.Perm A) (τ : Equiv.Perm J)

def stable (s : Cover A B) (σ : Equiv.Perm A) : Prop :=
  ∀ a : A × B, (σ a.1,a.2) ∈ s.live ↔ a ∈ s.live

variable {s σ} (hs : stable s σ)

def rotate (hs : stable s σ) : Equiv.Perm (Slot s) :=
  Equiv.subtypeEquiv (Equiv.prodCongr σ (Equiv.refl B)) (fun a => (hs a).symm)

lemma rot (u : Slot s) : (rotate hs u).val = (σ u.val.1,u.val.2) := rfl

lemma back (u : Slot s) :
    ((rotate hs).symm u).val = (σ.symm u.val.1,u.val.2) := rfl

variable [Fintype A] [Fintype B] [Fintype J]

def turn (s : Cover A B) (σ : Equiv.Perm A) :=
  (ConeMap.collect ℤ (ret o s)).comp
    ((Table.act (B:=B) o σ τ).comp (ConeMap.collect ℤ (inc o s)))

lemma turn_row (u : Slot s) :
    turn o τ s σ (row o s u) = row o s ((rotate hs).symm u) := by
  change ConeMap.collect ℤ (ret o s) (Table.act o σ τ (ConeMap.collect ℤ (inc o s)
    (singleZ (.inl u)))) = _
  rw [ConeMap.basis,Table.act_single]
  change ConeMap.collect ℤ (ret (J:=J) o s) (singleZ (.inl ((rotate hs).symm u).val)) = _
  rw [ConeMap.basis]
  exact congrArg (fun t => row o s t) (chosen s ((rotate hs).symm u))

lemma turn_col (i : A) (j : J) :
    turn o τ s σ (col o s i j) = col o s (σ.symm i) (τ.symm j) := by
  change ConeMap.collect ℤ (ret o s) (Table.act o σ τ (ConeMap.collect ℤ (inc o s)
    (col o s i j))) = _
  rw [embed_col,Table.act_col,fold_col]

def spin (hs : stable s σ) : Spin (fan (J:=J) o s) where
  l := turn o τ s σ
  e := Equiv.prodCongr (rotate hs).symm (Equiv.optionCongr τ.symm)
  ray := by
    rintro ⟨a,_|j⟩ <;>
      change turn o τ s σ (term o s _) = term o s _ <;>
      simp only [term,opt,map_add,map_zero,turn_row o τ hs,turn_col] <;> rfl

variable {p d : ℕ} [Fact p.Prime] {β : J → Bar p}

abbrev Point (o : A) (τ : Equiv.Perm J) (hs : stable s σ) (p d : ℕ) [Fact p.Prime] :=
  {z : AddChar (Dim o s J → ℤ) (Bar p) // (spin o τ hs).twisted (p^d) z}

variable {o τ hs} (z : Point o τ hs p d)

lemma row_turn (u : Slot s) :
    z.val (row o s (rotate hs u)) = z.val (row o s u) ^ (p^d) := by
  have h : z.val (turn o τ s σ (row o s (rotate hs u))) ^ (p^d) =
    z.val (row o s (rotate hs u)) := z.property _
  rw [turn_row o τ hs,Equiv.symm_apply_apply] at h
  exact h.symm

lemma col_turn (i : A) (j : J) :
    z.val (col o s (σ i) (τ j)) = z.val (col o s i j) ^ (p^d) := by
  have h : z.val (turn o τ s σ (col o s (σ i) (τ j))) ^ (p^d) =
    z.val (col o s (σ i) (τ j)) := z.property _
  rw [turn_col,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at h
  exact h.symm

omit [Fintype B] [Fintype J] in
lemma col_product {L : Type} [Field L] (w : AddChar (Dim o s J → ℤ) L) (j : J) :
    (∏ i, w (col o s i j)) = 1 := by
  have he : ∑ i, col o s i j = 0 := by
    funext a
    rw [Finset.sum_apply]
    have h := congrFun (Table.sum_col (B:=B) o j) (inc o s a)
    rw [Finset.sum_apply] at h
    exact h
  rw [← basis_sum,he,AddChar.map_zero_eq_one]

def table (t : Pts σ τ d β) : Pts σ τ d β where
  val i j := t.val i j * z.val (col o s i j)
  property := by
    constructor
    · intro i j
      dsimp only
      rw [t.property.move,col_turn,mul_pow]
    intro j
    rw [prod_mul_distrib,t.property.prod,col_product,mul_one]

abbrev Inputs (s : Cover A B) (σ : Equiv.Perm A) (p d : ℕ) [Fact p.Prime] :=
  {y : B → V σ p d // ∀ i b, (y b).val i ≠ 0 ↔ (i,b) ∈ s.live}

def mult (b : B) (i : A) : Bar p :=
  if h : (i,b) ∈ s.live then z.val (row o s ⟨(i,b),h⟩) else 0

lemma mult_slot (u : Slot s) :
    mult z u.val.2 u.val.1 = z.val (row o s u) := dite_eq_left u.property

def vector : Inputs s σ p d := by
  have hh (b : B) (i : A) : mult z b (σ i) = (mult z b i)^(p^d) := by
    by_cases he : (i,b) ∈ s.live
    · have hs' : (σ i,b) ∈ s.live := (hs (i,b)).mpr he
      rw [mult,mult,dite_eq_left he,dite_eq_left hs']
      exact row_turn z ⟨(i,b),he⟩
    have hs' : (σ i,b) ∉ s.live := mt (hs (i,b)).mp he
    rw [mult,mult,dite_eq_right he,dite_eq_right hs',zero_pow
      (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  refine ⟨fun b => ⟨mult z b,hh b⟩,?_⟩
  intro i b
  change mult z b i ≠ 0 ↔ _
  unfold mult
  split
  · rename_i h
    exact iff_of_true (char_nz z.val _) h
  · simp_all

def pointMap (t : Pts σ τ d β) (z : Point o τ hs p d) :
    Pts σ τ d β × Inputs s σ p d := (table z t,vector z)

omit [Fintype B] [Fintype J] in
lemma complete_col (w : AddChar (Dim o s J → ℤ) (Bar p)) (j : J) (f : A → Bar p)
    (hp : ∏ i, f i = 1) (hc : ∀ i, i ≠ o → w (col o s i j) = f i) :
    w (col o s o j) = f o := by
  have hu := (col_product w j).trans hp.symm
  rw [← mul_prod_erase _ _ (mem_univ o),← mul_prod_erase _ f (mem_univ o)] at hu
  have hh : ∏ i ∈ univ.erase o, f i ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    prod_ne_zero_iff.mp (hp.symm ▸ one_ne_zero) i (mem_univ _)
  have he : (∏ i ∈ univ.erase o, w (col o s i j)) = ∏ i ∈ univ.erase o, f i :=
    prod_congr rfl fun i hi => hc i (mem_erase.mp hi).1
  rw [he] at hu
  exact mul_right_cancel₀ hh hu

lemma twisted_of_axis (w : AddChar (Dim o s J → ℤ) (Bar p))
    (hr : ∀ u, w (row o s (rotate hs u)) = w (row o s u)^(p^d))
    (hc : ∀ i j, w (col o s (σ i) (τ j)) = w (col o s i j)^(p^d)) :
    (spin o τ hs).twisted (p^d) w := by
  have hx (i : Dim o s J) : w (turn o τ s σ (singleZ i)) ^ (p^d) = w (singleZ i) := by
    rcases i with u|⟨i,j⟩
    · change w (turn o τ s σ (row o s u)) ^ (p^d) = w (row o s u)
      rw [turn_row o τ hs,← hr,Equiv.apply_symm_apply]
    rw [← single_col,turn_col,← hc,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  intro m
  change w (turn o τ s σ m) ^ (p^d) = w m
  conv_lhs => rw [← z_expansion m,map_sum,basis_sum,← prod_pow]
  rw [char_expansion w m]
  refine prod_congr rfl fun i _ => ?_
  rw [map_zsmul,AddChar.map_zsmul_eq_zpow,← zpow_natCast,← zpow_mul,mul_comm,
    zpow_mul,zpow_natCast,hx]

end GpFruit.Sparse
end

open Finset GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Sparse
open Descent Fibre

variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (o : A) {s : Cover A B} {σ : Equiv.Perm A} (τ : Equiv.Perm J) (hs : stable s σ)
variable {p d : ℕ} [Fact p.Prime] {β : J → Bar p}
variable (t : Pts σ τ d β) (hb : ∀ j, β j ≠ 0)

include hb in
lemma onto : Function.Surjective (pointMap (o:=o) (hs:=hs) t) := by
  rintro ⟨x,y⟩
  let w₀ : Dim o s J → (Bar p)ˣ := Sum.elim
    (fun u => Units.mk0 ((y.val u.val.2).val u.val.1) ((y.property _ _).mpr u.property))
    (fun a => Units.mk0 (x.val a.1.val a.2 / t.val a.1.val a.2)
      (div_ne_zero (x.property.nz σ τ hb _ _) (t.property.nz σ τ hb _ _)))
  let w := monom w₀
  have hr (u : Slot s) : w (row o s u) = (y.val u.val.2).val u.val.1 :=
    monom_single w₀ (.inl u)
  have hc (i j) : w (col o s i j) = x.val i j / t.val i j := by
    have H (a : A) (ha : a ≠ o) : w (col o s a j) = x.val a j / t.val a j := by
      rw [single_col o s (⟨a,ha⟩ : Table.Core o)]
      exact monom_single w₀ _
    by_cases hi : i = o
    · subst i
      exact complete_col w j (fun i => x.val i j / t.val i j) (by
        rw [prod_div_distrib,x.property.prod,t.property.prod,div_self (hb j)]) H
    exact H i hi
  have ht : (spin o τ hs).twisted (p^d) w := by
    apply twisted_of_axis w
    · intro u
      rw [hr,hr,rot]
      exact move σ _ _
    intro i j
    rw [hc,hc,x.property.move,t.property.move,div_pow]
  refine ⟨⟨w,ht⟩,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · funext i j
    change t.val i j * w (col o s i j) = x.val i j
    rw [hc,mul_div_cancel₀ _ (t.property.nz σ τ hb _ _)]
  funext b
  apply Subtype.ext
  funext i
  change mult (⟨w,ht⟩ : Point o τ hs p d) b i = (y.val b).val i
  by_cases hi : (i,b) ∈ s.live
  · rw [mult,dite_eq_left hi]
    exact hr ⟨(i,b),hi⟩
  rw [mult,dite_eq_right hi]
  exact (not_ne_iff.mp (mt (y.property i b).mp hi)).symm

include hb in
lemma oneToOne : Function.Injective (pointMap (o:=o) (hs:=hs) t) := by
  intro z w h
  have hh : table z t = table w t := congrArg Prod.fst h
  have he : vector z = vector w := congrArg Prod.snd h
  have hc (i j) : z.val (col o s i j) = w.val (col o s i j) :=
    mul_left_cancel₀ (t.property.nz σ τ hb i j)
      (congrFun (congrFun (congrArg Subtype.val hh) i) j)
  have hr (u : Slot s) : z.val (row o s u) = w.val (row o s u) := by
    rw [← mult_slot,← mult_slot]
    exact congrFun (congrArg Subtype.val
      (congrFun (congrArg Subtype.val he) u.val.2)) u.val.1
  apply Subtype.ext
  apply AddChar.ext
  intro m
  rw [char_expansion z.val,char_expansion w.val]
  refine prod_congr rfl ?_
  rintro (u|⟨i,j⟩) _
  · exact congrArg (· ^ _) (hr u)
  rw [← single_col,hc]

def equiv (o : A) (hs : stable s σ) (t : Pts σ τ d β) (hb : ∀ j, β j ≠ 0) :
    (spin o τ hs).Points p (p^d) ≃ Pts σ τ d β × Inputs s σ p d :=
  ((spin o τ hs).torusEquiv p (p^d)).trans
    (Equiv.ofBijective (pointMap t) ⟨oneToOne o τ hs t hb,onto o τ hs t hb⟩)

variable (c : A → B → Option J → Bar p)

lemma isolated (z : Point o τ hs p d) (u : Slot s) :
    (∑ j, Table.coef c t.val (u.val,j) * z.val (term o s (u,j))) =
      mult z u.val.2 u.val.1 * Table.evalLine c (table z t).val u.val.2 u.val.1 := by
  rw [Fintype.sum_option,Table.evalLine,mult_slot,mul_add,mul_sum]
  congr 1
  · rw [Table.coef,Table.damp,term,opt,add_zero,mul_one,mul_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Table.coef,term,AddChar.map_add_eq_mul]
  change c u.val.1 u.val.2 (some j) * t.val u.val.1 j *
      (z.val (row o s u) * z.val (col o s u.val.1 j)) =
    z.val (row o s u) * (c u.val.1 u.val.2 (some j) *
      (t.val u.val.1 j * z.val (col o s u.val.1 j)))
  ring

lemma phase (hb : ∀ j, β j ≠ 0) (x : (spin o τ hs).Points p (p^d)) :
    let e := equiv τ o hs t hb x
    ∑ j, (spin o τ hs).strand (Table.coef c t.val ∘ pushKey s) x j =
      Table.pairing σ c e.1.val e.2.val := by
  let z : Point o τ hs p d := (spin o τ hs).torusEquiv _ _ x
  let f (u : A × B) := mult z u.2 u.1 * Table.evalLine c (table z t).val u.2 u.1
  change (∑ j, Table.coef c t.val (j.1.val,j.2) * z.val (term o s j)) =
    ∑ b, ∑ i, mult z b i * Table.evalLine c (table z t).val b i
  rw [Fintype.sum_prod_type,sum_comm (s:=univ) (t:=univ)
    (f:=fun b i => mult z b i * Table.evalLine c (table z t).val b i)]
  have h : ∑ u : Slot s, f u.val = ∑ u : A × B, f u := by
    rw [sum_coe_sort]
    apply sum_subset (subset_univ _)
    rintro ⟨i,b⟩ _ hn
    simp [f,mult,hn]
  rw [Fintype.sum_prod_type] at h
  exact (sum_congr rfl (fun u _ => isolated o τ hs t c z u)).trans h

variable [NeZero d]

def total (s : Cover A B) (σ : Equiv.Perm A) (τ : Equiv.Perm J)
    (c : A → B → Option J → Bar p) (β : J → Bar p) (d : ℕ) [NeZero d] (ψ : Bar p → ℂ) :=
  ∑ x : Pts σ τ d β, ∑ y : Inputs s σ p d, ψ (Table.pairing σ c x.val y.val)

include hs hb in
lemma as_sum (ι : ℂ_[p] ≃+* ℂ) (ψ : Bar p → ℂ) :
    (spin o τ hs).rawSum (Table.coef c t.val ∘ pushKey s) ψ (p^d) = total s σ τ c β d ψ := by
  let _ := (spin o τ hs).enumerate ι (NeZero.pos d)
  rw [Spin.rawSum,finsum_eq_sum_of_fintype,total,← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (equiv τ o hs t hb) _ _ fun x =>
    congrArg ψ (phase o τ hs t c hb x)

variable [Nonempty B] [Nontrivial A]

include hs hb t in
theorem estimate (ι : ℂ_[p] ≃+* ℂ)
    (h : Table.follows σ τ (p^d) c)
    (hp : Table.Perfect (Table.transport (padicResidueLift p) c) (padicResidueLift p ∘ β)) :
    ‖total s σ τ c β d (charAt ι d)‖ ≤
      (fan (J:=J) o s).bound * Real.sqrt ((p^d:ℕ):ℝ) ^ Fintype.card (Dim o s J) := by
  let f := padicResidueLift p
  have hm (j) : (∏ i, (f ∘ t.val i) j) = (f ∘ β) j := by
    simp only [Function.comp_apply,← map_prod,t.property.prod]
  obtain ⟨hn,hg⟩ := hp.apply o hm (fun j => (map_ne_zero f).mpr (hb j))
  rw [← Table.coef_map] at hg
  have hz (e) : Table.coef c t.val e ≠ 0 := by
    apply (map_ne_zero f).mp
    change (f ∘ Table.coef c t.val) e ≠ 0
    rw [Table.coef_map]
    exact hn e
  have hv : (spin o τ hs).valid (Table.coef c t.val ∘ pushKey s) (p^d) :=
    fun e => Table.shift_coef o σ τ t c h (pushKey s e)
  have hne : Nonempty (Key s J) := ⟨(home s o,none)⟩
  rw [← as_sum o τ hs t hb c ι]
  exact (spin o τ hs).raw_bound _ ι (NeZero.pos d) hv
    ((face (J:=J) o s).unimod (Table.table_unimod o))
    ((face (J:=J) o s).ray_inj (Table.term_inj o))
    (fun e => hz (pushKey s e)) ((face (J:=J) o s).ND hg) (marking o s)

end GpFruit.Sparse
end

open Finset GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Sparse
open Descent Fibre


variable {p d : ℕ} [Fact p.Prime] [NeZero d]
variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (o : A) (σ : Equiv.Perm A) (τ : Equiv.Perm J)
variable {a β : J → Bar p} (c : A → B → Option J → Bar p)

def occupied (y : B → V σ p d) : Finset (A × B) :=
  univ.filter fun u => (y u.2).val u.1 ≠ 0

def family (b : Finset (A × B)) : Prop := ∀ i, ∃ j, (i,j) ∈ b

def size (o : A) (J : Type) [Fintype J] (b : Finset (A × B)) : ℕ :=
  if h : family b then (fan (J:=J) o ⟨b,h⟩).bound else 0

def totalBound (o : A) (B J : Type) [Fintype B] [Fintype J] :=
  ∑ b : Finset (A × B), size o J b

lemma capacity (s : Cover A B) (hB : Fintype.card B + 1 = Fintype.card J) :
    Fintype.card (Dim o s J) ≤ (Fintype.card A - Fintype.card J) +
      2 * (Fintype.card A * Fintype.card B) := by
  have h := Fintype.card_le_of_injective (inc (J:=J) o s) (leftInv o s).injective
  refine h.trans ?_
  simpa only [Table.Axis,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,card_univ]
    using Table.axis_estimate o univ hB

lemma scale_le (s : Cover A B) (hB : Fintype.card B + 1 = Fintype.card J) {q : ℕ}
    (hq : 1 ≤ q) :
    Real.sqrt q ^ Fintype.card (Dim o s J) ≤
      Real.sqrt q ^ (Fintype.card A - Fintype.card J) * (Table.scale A B q:ℝ) := by
  refine (pow_le_pow_right₀ (Real.one_le_sqrt.mpr (show (1:ℝ) ≤ q by exact_mod_cast hq))
    (capacity o s hB)).trans ?_
  rw [pow_add,pow_mul,Real.sq_sqrt (by positivity),Table.scale,Nat.cast_pow]

omit [NeZero d] in
lemma occupied_iff (y : B → V σ p d) (i : A) (b : B) :
    (i,b) ∈ occupied σ y ↔ (y b).val i ≠ 0 := by simp [occupied]

lemma stable_at (y : B → V σ p d) (s : Cover A B) (e : occupied σ y = s.live) :
    stable s σ := by
  rintro ⟨i,b⟩
  rw [← e,occupied_iff,occupied_iff,move]
  exact pow_ne_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

def batch (c : A → B → Option J → Bar p) (β : J → Bar p) (d : ℕ) [NeZero d]
    (ψ : Bar p → ℂ) (b : Finset (A × B)) :=
  Silent.restrictSum σ τ c β
    (((univ : Finset (B → V σ p d)).filter (Silent.full σ)).filter
      (fun y => occupied σ y = b)) ψ

lemma batch_sum (β : J → Bar p) (ψ : Bar p → ℂ) :
    ∑ b : Finset (A × B), batch σ τ c β d ψ b = Silent.fullSum σ τ c β d ψ :=
  sum_fiberwise _ (occupied σ) _

lemma batch_eq (β : J → Bar p) (s : Cover A B) (ψ : Bar p → ℂ) :
    batch σ τ c β d ψ s.live = total s σ τ c β d ψ := by
  let Y := ((univ : Finset (B → V σ p d)).filter (Silent.full σ)).filter
      (fun y => occupied σ y = s.live)
  let P (y : B → V σ p d) := ∀ i b, (y b).val i ≠ 0 ↔ (i,b) ∈ s.live
  have h (y : B → V σ p d) : y ∈ Y ↔ P y := by
    simp only [Y,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨_,he⟩ i b
      rw [← he,occupied_iff]
    intro hp
    constructor
    · intro i
      obtain ⟨b,hb⟩ := s.hit i
      exact ⟨b,(hp i b).mpr hb⟩
    ext ⟨i,b⟩
    exact (occupied_iff σ y i b).trans (hp i b)
  rw [batch,Silent.restrictSum,sum_comm,total]
  apply sum_congr rfl
  intro x _
  exact sum_subtype Y h (fun y => ψ (Table.pairing σ c x.val y))

variable [Nonempty B] [Nontrivial A]
variable (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0)
    (h : Table.follows σ τ (p^d) c)
    (hp : Table.Perfect (Table.transport (padicResidueLift p) c) (padicResidueLift p ∘ β))
    (hB : Fintype.card B + 1 = Fintype.card J)

include hβ hb h hp hB in
lemma batch_le (ι : ℂ_[p] ≃+* ℂ) (b : Finset (A × B)) :
    ‖batch σ τ c β d (charAt ι d) b‖ ≤ size o J b *
      (Real.sqrt ((p^d:ℕ):ℝ) ^ (Fintype.card A - Fintype.card J) *
        (Table.scale A B (p^d) : ℝ)) := by
  let Y := (((univ : Finset (B → V σ p d)).filter (Silent.full σ)).filter
      (fun y => occupied σ y = b))
  by_cases he : Y.Nonempty
  · obtain ⟨y,hy⟩ := he
    obtain ⟨hh,hb'⟩ := mem_filter.mp hy
    have hf := (mem_filter.mp hh).2
    have hm : family b := by
      intro i
      obtain ⟨v,hv⟩ := hf i
      exact ⟨v,hb' ▸ (occupied_iff σ y i v).mpr hv⟩
    let s : Cover A B := ⟨b,hm⟩
    obtain ⟨t⟩ := points_ex σ τ o (NeZero.pos d) hβ hb
    have hs := stable_at σ y s hb'
    rw [show b = s.live from rfl,batch_eq,size,dite_eq_left hm]
    exact (estimate o τ hs t hb c ι h hp).trans
      (mul_le_mul_of_nonneg_left (scale_le o s hB (pow_pos (Fact.out : p.Prime).pos _))
        (Nat.cast_nonneg _))
  have hz : batch σ τ c β d (charAt ι d) b = 0 := by
    unfold batch Silent.restrictSum
    exact sum_eq_zero fun y hy => (he ⟨y,hy⟩).elim
  rw [hz,norm_zero]
  positivity

include hβ hb h hp hB in
lemma full_le (ι : ℂ_[p] ≃+* ℂ) :
    ‖Silent.fullSum σ τ c β d (charAt ι d)‖ ≤ totalBound o B J *
      (Real.sqrt ((p^d:ℕ):ℝ) ^ (Fintype.card A - Fintype.card J) *
        (Table.scale A B (p^d) : ℝ)) := by
  rw [← batch_sum]
  exact (norm_sum_le _ _).trans (by
    rw [totalBound,Nat.cast_sum,Finset.sum_mul]
    exact sum_le_sum fun b _ => batch_le o σ τ c hβ hb h hp hB ι b)

def constant (o : A) (B J : Type) [Fintype B] [Fintype J] : ℝ :=
  totalBound o B J + (Fintype.card J:ℝ) ^ Fintype.card A

include hβ hb hB in
theorem word_bound (ha : invariant τ (p^d) a) (hi : Function.Injective a)
    (hh : Table.Eligible B (padicResidueLift p) σ τ (p^d) a β) :
    ‖((Table.words σ d a β).card : ℂ) - (Silent.goodWords σ d a).card /
        (Fintype.card (Silent.UnitsV τ p d) : ℂ)‖ ≤
      constant o B J * Real.sqrt ((p^d:ℕ):ℝ) ^ (Fintype.card A - Fintype.card J) := by
  obtain ⟨u,hu,hc,hg⟩ := hh
  obtain ⟨ι⟩ := PhasePath.cp_equiv p
  have hm := full_le o σ τ u hβ hb hc hg hB ι
  have h₁ := Silent.words_centered_bound σ τ ha hi u hc hu (Table.Perfect.back _ hg).good
    hB hβ hb ι
  have h₂ : 0 < Table.scale A B (p^d) := pow_pos (pow_pos (Fact.out : p.Prime).pos _) _
  rw [← mul_assoc] at hm
  rw [constant,add_mul]
  refine h₁.trans (add_le_add ((div_le_iff₀ (Nat.cast_pos.mpr h₂)).mpr hm) ?_)
  refine (div_le_self (by positivity) (Nat.one_le_cast.mpr (Silent.units_pos τ))).trans ?_
  apply le_mul_of_one_le_right (by positivity)
  exact one_le_pow₀ (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr
    (pow_pos (Fact.out : p.Prime).pos _)))

end GpFruit.Sparse
end
end

end
