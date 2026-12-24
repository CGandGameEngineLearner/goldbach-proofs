import Conjectures.Goldbach.DswStepGammaProgression.Counting
import Conjectures.Goldbach.DswStepGammaProgression.TraceSeries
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
