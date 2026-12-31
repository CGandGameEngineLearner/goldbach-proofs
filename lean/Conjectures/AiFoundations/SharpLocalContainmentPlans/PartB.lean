import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Combinatorics.SetFamily.DualVC
import Mathlib.Data.Nat.Log
import Conjectures.AiFoundations.SharpLocalContainmentPlans.PartA

section
namespace ThresholdWitness
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {I A B Y : Type*} [Fintype I] [Fintype B] [Fintype Y] [Nonempty Y]
variable {r t l : ℕ} (R : I → A → Prop)

lemma exact_axis [DecidableEq B] [Nonempty B] (b : B) (T : Fin r × B → A)
    (few : (basis R T r).card ≤ t) :
    qty (fun f => Alone R b r (shuffle b f T)) ≤ t := by
  let Q (W : Finset (Fin r × B)) (f : Fin r → B) := r ≤ W.card ∧ ∀ p ∈ W, f p.1 = p.2
  have one (W : Finset (Fin r × B)) (hw : W ∈ basis R T r) : qty (Q W) ≤ 1 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=r) (Fintype.card_pos (α:=B)))
    rw [mul_one]
    have ub := qty_pins (wide R T hw)
    rw [Fintype.card_fun,Fintype.card_fin] at ub
    exact (Nat.mul_le_mul_left _ (qty_mono fun _ h => h.2)).trans ub
  have cov := qty_union (P:=fun f => Alone R b r (shuffle b f T)) Q
    (fun f h => by
      obtain ⟨S,hs,sz,pin⟩ := moved R h
      obtain ⟨W,hw,sub⟩ := shrink R T hs sz
      exact ⟨W,hw,wide R T hw,fun p hp => pin p (sub hp)⟩) one
  rw [mul_one] at cov
  exact cov.trans few

def joint (r : ℕ) (a : Fin r → A) := ∃ i, ∀ p, R i (a p)

lemma fraction (f : Y → A) (few : Forward R r l r t) (hl : 1 < l)
    (light : ∀ i, 2*(r*l)*qty (fun y => R i (f y)) ≤ Fintype.card Y) :
    l^r * qty (fun a : Fin r → Y => joint R r (f ∘ a)) ≤ 2*t*Fintype.card (Fin r → Y) := by
  let C := Fin (l-1)
  let Q (i) (y) := R i (f y)
  let W := Fin r × Option C
  let P (T : W → Y) (g : Fin r → Option C) := Alone (A:=Fin r) Q (none : Option C) r (shuffle none g T)
  have an (T : W → Y) : qty (P T) ≤ t :=
    exact_axis Q none T (show (basis Q T r).card ≤ t from few (f ∘ T))
  have count := sum_le_sum (s:=univ) fun T _ => an T
  rw [qty_swap P] at count
  have eq (g : Fin r → Option C) : qty (fun T => P T g) = qty (Alone (A:=Fin r) Q (none : Option C) r) :=
    qty_equiv (shuffle none g) _
  have card : Fintype.card (Fin r → Option C) = l^r := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_option,Fintype.card_fin,
      Nat.sub_add_cancel (show 1 ≤ l by omega)]
  simp only [eq,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,card] at count
  let bad (a : Fin r → Y) := joint R r (f ∘ a)
  let U := Fin r × C → Y
  have lift : Fintype.card U * qty bad ≤ 2*qty (Alone (A:=Fin r) Q (none : Option C) r) := by
    rw [← qty_equiv join,qty_curry (fun a z => Alone (A:=Fin r) Q (none : Option C) r (join (a,z))),qty_sum bad,
      mul_sum,mul_sum]
    apply sum_le_sum
    intro a _
    by_cases h : bad a
    · obtain ⟨i,miss⟩ := h
      have all : r ≤ qty (fun p => Q i (a p)) := by
        have src : marks (fun p => Q i (a p)) = univ := eq_univ_of_forall fun p => mem_marks.mpr (miss p)
        rw [qty,src,card_fin]
      rw [ite_eq_left (show bad a from ⟨i,miss⟩),mul_one]
      have sz : Fintype.card (Fin r × C) ≤ r*l := by
        rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have clean := rare (Q i) ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 sz)).trans (light i))
      exact clean.trans (Nat.mul_le_mul_left 2 (qty_mono fun z hz => alone_left Q a z i all hz))
    rw [ite_eq_right h,mul_zero]
    exact Nat.zero_le _
  have cw : Fintype.card (W → Y) = Fintype.card (Fin r → Y)*Fintype.card U := by
    rw [← Fintype.card_congr (join (A:=Fin r) (X:=Y) (C:=C)),Fintype.card_prod]
  rw [cw] at count
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α:=U))
  change l^r * qty bad * _ ≤ _
  rw [mul_assoc (l^r),mul_comm (qty bad)]
  apply (Nat.mul_le_mul_left _ lift).trans
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ count).trans_eq (by ring)

end
end ThresholdWitness
end

section
namespace SmallWitness
open Finset PairWitness
open scoped Classical
noncomputable section

variable {p b a c t h : ℕ}

lemma bernoulli_left (q : ℕ) (hq : q*a ≤ p) :
    p^q*(p-q*a) ≤ (p-a)^q*p := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul] at hq
    have e : p*(p-(q*a+a)) ≤ (p-q*a)*(p-a) := by
      rw [Nat.mul_sub,Nat.mul_sub,Nat.sub_mul, Nat.mul_add]
      have le := Nat.mul_le_mul_right a (Nat.sub_le p (q*a))
      rw [mul_comm (q*a)]
      omega
    rw [pow_succ,mul_assoc,Nat.succ_mul]
    apply (Nat.mul_le_mul_left _ e).trans
    rw [← mul_assoc,pow_succ (p-a),mul_right_comm _ (p-a)]
    exact Nat.mul_le_mul_right _ (ih (by omega))

lemma loss_exp (hp : 0 < p) (hc : 2 ≤ c) (lo : p ≤ c*(p-a)) :
    p^p ≤ c^(4*a)*(p-a)^p := by
  have ha : a < p := by
    by_contra! bad
    rw [Nat.sub_eq_zero_of_le bad,mul_zero] at lo
    omega
  by_cases za : a = 0
  · simp [za]
  by_cases small : 2*a ≤ p
  · let q := p/(2*a)
    have low : 2*(q*a) ≤ p := by
      rw [mul_comm q,← mul_assoc]; exact Nat.mul_div_le _ _
    have high : p ≤ q*(4*a) := by
      have s : 0 < q := Nat.div_pos small (by omega)
      have u : p < (q+1)*(2*a) := (Nat.div_lt_iff_lt_mul (by omega)).mp (lt_add_one q)
      have v := Nat.mul_le_mul_right (2*a) (show q+1 ≤ 2*q by omega)
      exact u.le.trans (v.trans_eq (by ring))
    have mid : p^q ≤ c*(p-a)^q := by
      apply Nat.le_of_mul_le_mul_right _ hp
      calc
        _ ≤ p^q*(2*(p-q*a)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2*(p^q*(p-q*a)) := by ring
        _ ≤ c*((p-a)^q*p) := Nat.mul_le_mul hc (bernoulli_left q (by omega))
        _ = _ := by ring
    have up := Nat.pow_le_pow_left mid (4*a)
    rw [← pow_mul,mul_pow,← pow_mul] at up
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le high
    rw [hr,pow_add,pow_add,← mul_assoc] at up
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=r) (show 0 < p-a by omega))
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) r)).trans up
  · apply (Nat.pow_le_pow_left lo p).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

lemma product_bound (hp : 0 < p) (hc : 2 ≤ c) (f : Fin t → ℕ)
    (lo : ∀ i, p ≤ c*(p-f i)) (cost : 4*∑ i, f i ≤ h*p) :
    p^t ≤ c^h * ∏ i, (p-f i) := by
  apply (Nat.pow_le_pow_iff_left hp.ne').mp
  have P := prod_le_prod (s:=univ) (fun i _ => loss_exp hp hc (lo i))
  rw [prod_const,card_univ,Fintype.card_fin,prod_mul_distrib,prod_pow_eq_pow_sum,
    prod_pow,← mul_sum,← pow_mul,mul_comm p t,pow_mul] at P
  rw [mul_pow,← pow_mul c]
  exact P.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) cost))

end
end SmallWitness
end

section
namespace SmallWitness
open Finset PairWitness
open scoped Classical
noncomputable section

variable {p t j r : ℕ}

abbrev Sites (t p : ℕ) := Fin t × Fin p
abbrev Holes (t j : ℕ) := ↥(powersetCard j (univ : Finset (Fin t)))
abbrev Code (t p : ℕ) := Fin t → Fin p
abbrev Entry (t j p : ℕ) := Holes t j × Code t p

def penalty (j : ℕ) := (2*j+2)^(4*j+2)

lemma penalty_pos (j : ℕ) : 0 < penalty j := by unfold penalty; positivity

lemma holes_size (D : Holes t j) : D.val.card = j :=
  (mem_powersetCard.mp D.property).2

lemma holes_count : Fintype.card (Holes t j) ≤ t^j := by
  rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
  exact Nat.choose_le_pow _ _

def strip (W : Finset (Sites t p)) (i : Fin t) :=
  marks fun a => (i,a) ∈ W

lemma strip_sum (W : Finset (Sites t p)) : ∑ i, (strip W i).card = W.card := by
  have q := qty_curry (fun i a => (i,a) ∈ W)
  have eq : marks (fun z : Sites t p => (z.1,z.2) ∈ W) = W := by ext; simp
  unfold qty at q
  rw [eq] at q
  exact q.symm

lemma choose_holes (hj : j ≤ t) (W : Finset (Sites t p)) (cost : 2*W.card ≤ (2*j+1)*p) :
    ∃ D : Holes t j, ∀ i ∉ D.val, p ≤ (2*j+2)*(p-(strip W i).card) := by
  let f (i : Fin t) := (strip W i).card
  let H := marks fun i => (2*j+1)*p < (2*j+2)*f i
  have thin : H.card ≤ j := by
    by_contra! high
    have big := sum_lt_sum_of_nonempty (f:=fun _ => (2*j+1)*p)
      (g:=fun i => (2*j+2)*f i) (card_pos.mp (show 0 < H.card by omega))
      (fun _ hi => by simpa [H] using hi)
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] at big
    have sub : ∑ i ∈ H, f i ≤ W.card := by
      rw [← strip_sum W]
      exact sum_le_sum_of_subset (subset_univ _)
    apply big.not_ge
    calc
      _ ≤ (2*j+2)*W.card := Nat.mul_le_mul_left _ sub
      _ = (j+1)*(2*W.card) := by ring
      _ ≤ (j+1)*((2*j+1)*p) := Nat.mul_le_mul_left _ cost
      _ ≤ _ := Nat.mul_le_mul_right _ high
  have enough : j ≤ (univ : Finset (Fin t)).card := by simpa
  obtain ⟨D,sub,all,sz⟩ := exists_subsuperset_card_eq (subset_univ _) thin enough
  refine ⟨⟨D,mem_powersetCard.mpr ⟨all,sz⟩⟩,fun i out => ?_⟩
  have q : (2*j+2)*(strip W i).card ≤ (2*j+1)*p :=
    le_of_not_gt fun large => out (sub (mem_marks.mpr large))
  rw [Nat.mul_sub]
  have eq : (2*j+2)*p=(2*j+1)*p+p := by ring
  omega

def row (a : Entry t j p) :=
  marks fun z : Sites t p => z.1 ∉ a.1.val ∧ a.2 z.1 = z.2

def free (D : Holes t j) (W : Finset (Sites t p)) (i : Fin t) :=
  if i ∈ D.val then (∅ : Finset (Fin p)) else strip W i

lemma plenty_of_codes (hp : 0 < p) (hj : j ≤ t)
    (W : Finset (Sites t p)) (cost : 2*W.card ≤ (2*j+1)*p) :
    ∃ D : Holes t j, Fintype.card (Code t p) ≤ penalty j *
      qty (fun f : Code t p => ¬Meets W (row (D,f))) := by
  obtain ⟨D,bd⟩ := choose_holes hj W cost
  refine ⟨D,?_⟩
  let g (i) := (free D W i).card
  have lo (i) : p ≤ (2*j+2)*(p-g i) := by
    by_cases hi : i ∈ D.val
    · simp only [g,free,ite_eq_left hi,card_empty,Nat.sub_zero]
      exact Nat.le_mul_of_pos_left _ (by omega)
    · simpa [g,free,hi] using bd i hi
  have total : ∑ i, g i ≤ W.card := by
    rw [← strip_sum]
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ D.val <;> simp [g,free,hi]
  have sum : 4*∑ i, g i ≤ (4*j+2)*p := by
    rw [show (4*j+2)*p = 2*((2*j+1)*p) by ring]
    omega
  have good := product_bound hp (show 2 ≤ 2*j+2 by omega) g lo sum
  let A (i) := (free D W i)ᶜ
  have ok : Fintype.piFinset A ⊆ marks (fun f : Code t p => ¬Meets W (row (D,f))) := by
    intro f hf
    apply mem_marks.mpr
    rintro ⟨⟨i,a⟩,hw,ha⟩
    have z : i ∉ D.val ∧ f i = a := by simpa [row] using ha
    have miss : f i ∉ free D W i := mem_compl.mp (Fintype.mem_piFinset.mp hf i)
    exact miss (by simp [free,z.1,z.2,strip,hw])
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  apply good.trans
  apply Nat.mul_le_mul_left
  apply le_trans _ (card_le_card ok)
  rw [Fintype.card_piFinset]
  simp [A,g,card_compl]

end
end SmallWitness
end

section
namespace ThresholdWitness
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {A B Y I : Type*} {n r : ℕ}

lemma projected [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] [Fintype Y]
    (P : (B → Y) → Prop) (e : B → A) (inj : Function.Injective e) :
    Fintype.card (B → Y) * qty (fun f : A → Y => P (f ∘ e)) =
      Fintype.card (A → Y) * qty P := by
  let swap : ((A → Y) × (B → Y)) → ((A → Y) × (B → Y)) :=
    fun t => (Function.extend e t.2 t.1,t.1 ∘ e)
  have inv : Function.Involutive swap := by
    intro t
    apply Prod.ext
    · funext a
      by_cases h : ∃ b, e b = a
      · obtain ⟨b,rfl⟩ := h
        exact inj.extend_apply (t.1 ∘ e) _ b
      simp only [swap,Function.extend_apply' _ _ _ h]
    funext b
    exact inj.extend_apply t.2 t.1 b
  have z := qty_equiv (inv.toPerm swap) (fun t => P t.2)
  change qty (fun t : (A → Y) × (B → Y) => P (t.1 ∘ e)) = qty (fun t : (A → Y) × (B → Y) => P t.2) at z
  rw [qty_curry (fun f : A → Y => fun _ : B → Y => P (f ∘ e)),qty_curry
    (fun _ : A → Y => fun g : B → Y => P g),qty_swap (fun f : A → Y => fun _ : B → Y => P (f ∘ e))] at z
  simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] using z

def group_bad (R : I → A → Prop) (S : Holes n r) (f : Fin n → A) :=
  ∃ i, ∀ p ∈ S.val, R i (f p)

def slot (S : Holes n r) (i : Fin r) : Fin n :=
  ((equivFinOfCardEq (holes_size S)).symm i).val

lemma slot_inj (S : Holes n r) : Function.Injective (slot S) := by
  intro i j h
  exact (equivFinOfCardEq (holes_size S)).symm.injective (Subtype.ext h)

lemma slot_mem (S : Holes n r) (i : Fin r) : slot S i ∈ S.val :=
  ((equivFinOfCardEq (holes_size S)).symm i).property

lemma slot_onto (S : Holes n r) (u : Fin n) (h : u ∈ S.val) :
    ∃ i, slot S i = u := by
  refine ⟨equivFinOfCardEq (holes_size S) ⟨u,h⟩,?_⟩
  simp [slot]

lemma slot_count [Fintype Y] [Nonempty Y] {L D : ℕ}
    (R : I → A → Prop) (S : Holes n r) (f : Y → A)
    (small : L * qty (fun z : Fin r → Y => joint R r (f ∘ z)) ≤ D*Fintype.card (Fin r → Y)) :
    L*qty (fun z : Fin n → Y => group_bad R S (f ∘ z)) ≤ D*Fintype.card (Fin n → Y) := by
  let P (z : Fin r → Y) := joint R r (f ∘ z)
  have eq : qty (fun z : Fin n → Y => group_bad R S (f ∘ z)) =
      qty (fun z : Fin n → Y => P (z ∘ slot S)) := by
    apply qty_congr
    intro z
    constructor
    · rintro ⟨i,all⟩
      exact ⟨i,fun p => all _ (slot_mem S p)⟩
    rintro ⟨i,all⟩
    refine ⟨i,fun p hp => ?_⟩
    obtain ⟨q,rfl⟩ := slot_onto S p hp
    exact all q
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=Fin r → Y))
  rw [eq,mul_left_comm,projected P _ (slot_inj S),mul_left_comm L]
  exact (Nat.mul_le_mul_left (Fintype.card (Fin n → Y)) small).trans_eq (by ring)

end
end ThresholdWitness
end

section
namespace BatchBarrier
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

open ThresholdWitness
variable {n k r s d : ℕ}

abbrev Tagged (n k r : ℕ) := Holes n r × (Fin r → Fin k)

def rowOf (a : Tagged n k r) : Finset (Fin n × Fin k) :=
  univ.image fun i => (slot a.1 i,a.2 i)

theorem row_card (a : Tagged n k r) : (rowOf a).card = r := by
  unfold rowOf
  rw [card_image_of_injective _ (fun _ _ h => slot_inj _ (congrArg Prod.fst h)),card_fin]

theorem row_proj (a : Tagged n k r) : (rowOf a).image Prod.fst = a.1.val := by
  ext v
  rw [rowOf,image_image]
  exact ⟨fun h => by obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact slot_mem _ _,
    fun h => by obtain ⟨i,rfl⟩ := slot_onto _ v h; exact mem_image_of_mem _ (mem_univ i)⟩

lemma row_inj : Function.Injective (rowOf (n:=n) (k:=k) (r:=r)) := by
  rintro ⟨S,u⟩ ⟨T,v⟩ eq
  have st : S = T := Subtype.ext (by rw [← show (rowOf (S,u)).image Prod.fst = S.val from row_proj _,
    ← show (rowOf (T,v)).image Prod.fst = T.val from row_proj _,eq])
  subst T
  congr 1
  funext b
  have src : (slot S b,u b) ∈ rowOf (S,v) := by rw [← eq]; exact mem_image_of_mem _ (mem_univ b)
  obtain ⟨t,_,h⟩ := mem_image.mp src
  have root : t = b := slot_inj S (congrArg Prod.fst h)
  subst t
  exact (congrArg Prod.snd h).symm

def inside (k r : ℕ) (S : Holes n s) := marks fun a : Tagged n k r => a.1.val ⊆ S.val

theorem inside_size (k r : ℕ) (S : Holes n s) :
    Nat.choose s r * k^r ≤ (inside k r S).card := by
  let Q := powersetCard r S.val
  let f (u : ↥Q) : Holes n r :=
    ⟨u.val,mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp u.property).2⟩⟩
  let g (a : ↥Q × (Fin r → Fin k)) : ↥(inside k r S) :=
    ⟨(f a.1,a.2), mem_marks.mpr (mem_powersetCard.mp a.1.property).1⟩
  have inj : Function.Injective g := by
    intro a b h
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun z : ↥(inside k r S) => z.val.1.val) h)
    exact congrArg (fun z : ↥(inside k r S) => z.val.2) h
  have ub := Fintype.card_le_of_injective g inj
  unfold Q at ub
  rwa [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,card_powersetCard,holes_size,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at ub

def adjacent (d : ℕ) (a : Tagged n k r) :=
  marks fun b : Tagged n k r => d ≤ (rowOf a ∩ rowOf b).card

def loadBound (n k r d : ℕ) := Nat.choose r d * Nat.choose (n*k) (r-d)

lemma neighbors (a : Tagged n k r) :
    (adjacent d a).card ≤ loadBound n k r d := by
  let A := powersetCard d (rowOf a)
  let B := powersetCard (r-d) (univ : Finset (Fin n × Fin k))
  let f (z : Finset (Fin n × Fin k) × Finset (Fin n × Fin k)) := z.1 ∪ z.2
  have sub : (adjacent d a).image rowOf ⊆ (A ×ˢ B).image f := by
    intro V hv
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    have hit : d ≤ (rowOf a ∩ rowOf b).card := by simpa [adjacent] using hb
    obtain ⟨W,su,sz⟩ := exists_subset_card_eq hit
    have left := su.trans inter_subset_left
    have right := su.trans inter_subset_right
    have eq : (rowOf b \ W).card = r-d := by rw [card_sdiff_of_subset right,row_card,sz]
    exact mem_image.mpr ⟨(W,rowOf b \ W),mem_product.mpr ⟨mem_powersetCard.mpr ⟨left,sz⟩,
      mem_powersetCard.mpr ⟨subset_univ _,eq⟩⟩,union_sdiff_of_subset right⟩
  have cmp := (card_le_card sub).trans card_image_le
  unfold A B at cmp
  rwa [card_image_of_injective _ row_inj,card_product,card_powersetCard,card_powersetCard,
    row_card,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at cmp

theorem near_closed (dr : d ≤ r) : closed (adjacent (n:=n) (k:=k) (r:=r) d) := by
  exact ⟨fun a => mem_marks.mpr (by rw [inter_self,row_card]; exact dr),
    fun a b h => mem_marks.mpr (by rw [inter_comm]; simpa [adjacent] using h)⟩

end
end BatchBarrier
end

section
namespace BatchBarrier
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] (N : X → Finset X) (c : ℕ)

lemma cost (ok : closed N) (B : Finset X) (x : X) :
    c * occ N c B x ≤ Z N c B := by
  by_cases out : x ∉ B
  · rw [switch N c ok out]
    exact z_mono N c subset_union_left
  have eq : insert x B = B := insert_eq_of_mem (not_not.mp out)
  have p := partition N c B x
  rw [eq] at p
  rw [show occ N c B x = 0 by omega, mul_zero]
  exact Nat.zero_le _

lemma cost_set (ok : closed N) (B U : Finset X) :
    c * Z N c B ≤ c * Z N c (B ∪ U) + U.card * Z N c B := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih =>
    have upper := (cost N c ok (B ∪ U) x).trans (z_mono N c subset_union_left)
    have part := congrArg (fun z => c*z) (partition N c (B ∪ U) x)
    rw [card_insert_of_notMem hx,add_mul,one_mul,union_insert]
    rw [mul_add] at part
    omega

variable {c}

theorem chance (ok : closed N) (hc : 0 < c) (small : ∀ x, 2*(N x).card ≤ c)
    {B : Finset X} {x : X} (out : x ∉ B) :
    Z N c B ≤ 2*c*occ N c B x := by
  have lim := cost_set N c ok B (N x)
  have sym := Nat.mul_le_mul_right (Z N c B) (small x)
  rw [mul_assoc] at sym
  rw [mul_assoc,switch N c ok out]
  apply Nat.le_of_mul_le_mul_left _ hc
  rw [mul_left_comm c 2]
  omega

theorem several (ok : closed N) (hc : 0 < c) (small : ∀ x, 2*(N x).card ≤ c)
    {B U : Finset X} (dis : Disjoint U B) :
    U.card * Z N c (B ∪ U) + 2*c*Z N c (B ∪ U) ≤ 2*c*Z N c B := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih =>
    have split := disjoint_insert_left.mp dis
    have out : x ∉ B ∪ U := fun h => (mem_union.mp h).elim split.1 hx
    have p := chance N ok hc small out
    have eq := congrArg (fun z => 2*c*z) (partition N c (B ∪ U) x)
    rw [mul_add] at eq
    have prev := ih split.2
    rw [card_insert_of_notMem hx,add_mul,one_mul,union_insert]
    have less := z_mono N c (subset_insert x (B ∪ U))
    have less' := Nat.mul_le_mul_left U.card less
    omega

lemma halve (ok : closed N) (hc : 0 < c) (small : ∀ x, 2*(N x).card ≤ c)
    {B U : Finset X} (dis : Disjoint U B) (big : 2*c ≤ U.card) :
    2*Z N c (B ∪ U) ≤ Z N c B := by
  have bound := several N ok hc small dis
  have left := Nat.mul_le_mul_right (Z N c (B ∪ U)) big
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*c by omega)
  rw [mul_left_comm (2*c) 2]
  omega

end
end BatchBarrier
end

section
namespace BatchBarrier
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {X I : Type*} [Fintype X] [DecidableEq X] (N : X → Finset X) {c h : ℕ}

lemma decay (ok : closed N) (hc : 0 < c) (small : ∀ x, 2*(N x).card ≤ c)
    (B : Finset X) (large : 2*c*h ≤ B.card) :
    2^h * Z N c B ≤ Z N c ∅ := by
  induction h generalizing B with
  | zero =>
    rw [pow_zero,one_mul]
    exact z_mono N c (empty_subset B)
  | succ h ih =>
    rw [Nat.mul_succ] at large
    obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show 2*c*h ≤ B.card by omega)
    have size : 2*c ≤ (B \ T).card := by
      rw [card_sdiff_of_subset sub]; omega
    have hr := halve N ok hc small disjoint_sdiff_self_left size
    rw [union_sdiff_of_subset sub] at hr
    rw [pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ hr).trans (ih T sz.ge)

variable [Fintype I]

lemma avoid_union (c : ℕ) (U : I → Finset X)
    (miss : ∀ S, separated N S → ∃ i, Disjoint S (U i)) :
    Z N c ∅ ≤ ∑ i, Z N c (U i) := by
  have eq (i : I) : Z N c (U i) =
      ∑ S ∈ allowed N ∅, if Disjoint S (U i) then weight c S else 0 := by
    have f : allowed N (U i) = (allowed N ∅).filter fun S => Disjoint S (U i) := by
      ext S; simp [allowed]
    rw [Z,f,sum_filter]
  simp_rw [eq]
  rw [sum_comm]
  apply sum_le_sum
  intro S hs
  obtain ⟨i,hi⟩ := miss S (mem_marks.mp hs).1
  apply le_trans _ (single_le_sum (f:=fun j => if Disjoint S (U j) then weight c S else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ i))
  simp [hi]

theorem independent_hit (ok : closed N) (hc : 0 < c) (small : ∀ x, 2*(N x).card ≤ c)
    (few : Fintype.card I < 2^h) (U : I → Finset X) (large : ∀ i, 2*c*h ≤ (U i).card) :
    ∃ S, separated N S ∧ ∀ i, ∃ x ∈ S, x ∈ U i := by
  by_contra! bad
  have miss (S) (hs : separated N S) : ∃ i, Disjoint S (U i) := by
    obtain ⟨i,hi⟩ := bad S hs
    exact ⟨i,disjoint_left.mpr hi⟩
  have all := Nat.mul_le_mul_left (2^h) (avoid_union N c U miss)
  rw [mul_sum] at all
  have high := all.trans (sum_le_sum fun i _ => decay N ok hc small _ (large i))
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at high
  exact (Nat.mul_lt_mul_of_pos_right few (z_pos N c ∅ hc)).not_ge high

end
end BatchBarrier
end

section
namespace ThresholdWitness
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {A I Y : Type*} {j w r L D : ℕ} (R : I → A → Prop)

lemma alter (hr : 0 < r) (g : Fin (j+w) → A)
    (few : qty (fun S : Holes (j+w) r => group_bad R S g) ≤ w) :
    Many R j r := by
  let bad := marks (fun S : Holes (j+w) r => group_bad R S g)
  let pick (S : Holes (j+w) r) := slot S ⟨0,hr⟩
  let del := bad.image pick
  have cap : del.card ≤ w := card_image_le.trans few
  have rem : j ≤ ((univ : Finset (Fin (j+w))) \ del).card := by
    refine le_trans ?_ (le_card_sdiff _ _)
    rw [card_fin]
    omega
  obtain ⟨U,sub,sz⟩ := exists_subset_card_eq rem
  let W : Holes (j+w) j := ⟨U,mem_powersetCard.mpr ⟨subset_univ _,sz⟩⟩
  refine ⟨g ∘ slot W,fun i => ?_⟩
  by_contra! fail
  obtain ⟨P,all,card⟩ := exists_subset_card_eq fail
  have cp : (P.image (slot W)).card = r := (card_image_of_injective _ (slot_inj W)).trans card
  let Q : Holes (j+w) r := ⟨P.image (slot W),mem_powersetCard.mpr ⟨subset_univ _,cp⟩⟩
  have seen : Q ∈ bad := by
    refine mem_marks.mpr ⟨i,?_⟩
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact (mem_marks (p:=fun p => R i ((g ∘ slot W) p))).mp (all ht)
  have chosen : pick Q ∈ del := mem_image_of_mem _ seen
  have hq : pick Q ∈ P.image (slot W) := slot_mem Q _
  obtain ⟨p,_,eq⟩ := mem_image.mp hq
  exact (mem_sdiff.mp (sub (show pick Q ∈ U by rw [← eq]; exact slot_mem W p))).2 chosen

lemma rare_count [Fintype Y] [Nonempty Y] (f : Y → A) (hr : 0 < r)
    (small : L * qty (fun z : Fin r → Y => joint R r (f ∘ z)) ≤ D*Fintype.card (Fin r → Y))
    (gap : D*Nat.choose (j+w) r < (w+1)*L) : Many R j r := by
  let N := Fin (j+w) → Y
  let P (S : Holes (j+w) r) (z : N) := group_bad R S (f ∘ z)
  by_contra fail
  have large (z : N) : w+1 ≤ qty (fun S => P S z) := by
    exact Nat.lt_of_not_ge fun h => fail (alter R hr (f ∘ z) h)
  have many := sum_le_sum (s:=univ) (fun z _ => large z)
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,← qty_swap P] at many
  have once (S : Holes (j+w) r) : L*qty (P S) ≤ D*Fintype.card N := slot_count R S f small
  have total := sum_le_sum (s:=univ) (fun S _ => once S)
  rw [← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_coe,
    card_powersetCard,card_fin] at total
  have bad := (Nat.mul_le_mul_left L many).trans total
  exact (Nat.mul_lt_mul_of_pos_right gap (Fintype.card_pos (α:=N))).not_ge
    ((by ring : (w+1)*L*Fintype.card N = L*(Fintype.card N*(w+1))).trans_le
      (bad.trans_eq (by ring)))

end
end ThresholdWitness
end

section
namespace ThresholdWitness
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

universe u
variable {I : Type u} {A : Type*} [Fintype I] (R : I → A → Prop) {j w l u r T F : ℕ}

lemma hard_many (few : Forward R r l r T) (hr : 0 < r) (hl : 1 < l) (gap : 2*T*Nat.choose (j+w) r < (w+1)*l^r)
    (fail : ¬Many R j r) :
    heavy (fun a i => i ∈ missesOf R a) (2*(4*(r*l))) := by
  by_contra low
  let h := Fintype.card I+1
  have ph : 0 < h := Nat.succ_pos _
  have pc : 0 < 4*(r*l) := by positivity
  have cnt : Fintype.card I ≤ 2^h := (Nat.le_succ _).trans Nat.lt_two_pow_self.le
  obtain ⟨f,bd⟩ := few_rounds (missesOf R) pc cnt h low
  have light (i) : 2*(r*l)*qty (fun y => R i (f y)) ≤ Fintype.card (Fin (4*(r*l)*h)) := by
    have eq := qty_congr (fun y => (mem_marks (p:=fun a => R a (f y)) (y:=i)))
    rw [← eq,Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ (bd i)).trans_eq (by ring)
  let : Nonempty (Fin (4*(r*l)*h)) := ⟨⟨0,Nat.mul_pos pc ph⟩⟩
  exact fail (rare_count R f hr (fraction R f few hl light) gap)

theorem robust_many (hr : 0 < r) (hl : 1 < l) (hu : 1 < u)
    (rows : Forward R r l r T) (first : 2*T*Nat.choose (j+w) r < (w+1)*l^r)
    (cols : Backward R (32*(r*l)*u) (u/4) F) (second : 2*F < 2^(u/4))
    (localPass : LocalPass R (32*(r*l)*u)) : Many R j r := by
  obtain ⟨a,_⟩ := localPass ∅ (by simp)
  by_contra fail
  obtain ⟨weights,pos,high⟩ := hard_many R rows hr hl first fail
  have live : Nonempty I := by
    by_contra h
    exact fail ⟨fun _ => a,fun i => (h ⟨i⟩).elim⟩
  obtain ⟨i⟩ := live
  let : Nonempty (Tickets weights) := ⟨⟨i,⟨0,pos i⟩⟩⟩
  let f (x : Tickets weights) := x.1
  have mass (b) : Fintype.card (Tickets weights) ≤ 16*(r*l)*qty (fun x => R (f x) b) := by
    have eq := qty_congr (fun y : Tickets weights =>
      (mem_marks (p:=fun i => R i b) (y:=y.1)))
    unfold f
    rw [← eq,ticket_count,ticket_hit weights (fun i => i ∈ marks fun a => R a b)]
    exact (high b).trans (Nat.mul_le_mul_right _ (by omega))
  exact from_heavy R f (by positivity) hu cols second mass localPass

end
end ThresholdWitness
end

section
namespace ThresholdWitness
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {I A : Type*} {p r j w l h d e T : ℕ}

lemma frequent_label [DecidableEq A] (f : Fin j → A) (hr : 0 < r)
    (slots : (r-1)*(p-1) < j) (small : (univ.image f).card < p) :
    ∃ a, r ≤ qty (fun z => f z = a) := by
  by_contra! no
  let U := univ.image f
  have toU : ∀ z ∈ univ, f z ∈ U := fun z hz => mem_image_of_mem f hz
  have total : ∑ a ∈ U, qty (fun z => f z = a) = j := by
    have m := sum_fiberwise_of_maps_to toU (fun _ => (1:ℕ))
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_fin] at m
    apply Eq.trans _ m
    apply sum_congr rfl
    intro a _
    unfold qty
    congr 1
    ext z; simp
  have cap := sum_le_sum (s:=U) fun a _ =>
    (show qty (fun z => f z = a) ≤ r-1 by have := no a; omega)
  rw [total,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm] at cap
  exact slots.not_ge (cap.trans (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt small)))

def HasPQ (E : A → Finset I) (p r : ℕ) :=
  ∀ U : Finset A, U.card = p → ∃ i, r ≤ (U.filter fun a => i ∈ E a).card

variable (E : A → Finset I)

lemma on_positions (non : ∀ a, (E a).Nonempty) (pq : HasPQ E p r)
    (hr : 0 < r) (slots : (r-1)*(p-1) < j) :
    ¬Many (fun i a => i ∈ E a) j r := by
  rintro ⟨f,ok⟩
  by_cases size : p ≤ (univ.image f).card
  · obtain ⟨U,sub,sz⟩ := exists_subset_card_eq size
    obtain ⟨i,big⟩ := pq U sz
    apply (ok i).not_ge
    apply big.trans
    apply le_trans _ (card_image_le (f:=f) (s:=marks (fun z => i ∈ E (f z))))
    apply card_le_card
    intro a ha
    obtain ⟨h,hit⟩ := mem_filter.mp ha
    obtain ⟨z,_,rfl⟩ := mem_image.mp (sub h)
    exact mem_image_of_mem _ (mem_marks.mpr hit)
  obtain ⟨a,many⟩ := frequent_label f hr slots (Nat.lt_of_not_ge size)
  obtain ⟨i,hit⟩ := non a
  exact (ok i).not_ge (many.trans (qty_mono fun z eq => by rwa [eq]))

variable [Fintype A] [Fintype I]

theorem piercing (vc : primal E ≤ e) (non : ∀ a, (E a).Nonempty) (pq : HasPQ E p r)
    (hr : 0 < r) (slots : (r-1)*(p-1) < j) (hl : 1 < l)
    (few : Forward (fun i a => i ∈ E a) r l r T)
    (gap : 2*T*Nat.choose (j+w) r < (w+1)*l^r)
    (fit : 256*(r*l)*(e+2)+1 ≤ 2^h) :
    Hit E (lengthBound r l h e) := by
  let R (i : I) (a : A) := i ∈ E a
  let u := SmallWitness.rounds h e 1
  let m := 32*(r*l)*u
  have cols : Backward R m (u/4) ((2*m+1)^e) := by
    intro H inst f g
    apply le_trans (basis_le _ _)
    refine le_trans ?_ (show (traces (fun a i => i ∈ E a) g).card ≤ (2*m+1)^e from ?_)
    · apply card_le_card
      intro B hb
      obtain ⟨a,rfl⟩ := mem_traces.mp hb
      exact mem_traces.mpr ⟨f a,rfl⟩
    have lim := slots_bound _ g vc
    rwa [Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_unit,mul_comm m] at lim
  have second := twice_below (k:=1) (e:=e) (j:=r) (l:=l) (s:=h) (by simpa)
  rw [pow_one] at second
  by_contra no
  have good : LocalPass R m := by
    intro S hs
    by_contra! bad
    exact no ⟨S,hs,fun a => by obtain ⟨i,hb,hi⟩ := bad a; exact ⟨i,hb,hi⟩⟩
  exact on_positions E non pq hr slots (robust_many R hr hl (by unfold u SmallWitness.rounds; omega)
    few gap cols second good)

theorem piercing_vc (vc : primal E ≤ e) (du : dual E ≤ d)
    (non : ∀ a, (E a).Nonempty) (pq : HasPQ E p r) (hr : 0 < r)
    (slots : (r-1)*(p-1) < j) (hl : 1 < l)
    (gap : 2*(r*l+1)^d*Nat.choose (j+w) r < (w+1)*l^r)
    (fit : 256*(r*l)*(e+2)+1 ≤ 2^h) :
    Hit E (lengthBound r l h e) := by
  apply piercing E vc non pq hr slots hl _ gap fit
  intro z
  apply le_trans (basis_le _ _)
  have b := slots_bound _ z du
  rwa [Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_fin,
    Nat.sub_add_cancel (show 1 ≤ l by omega)] at b

end
end ThresholdWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section

variable {I X : Type*} {q m s : ℕ}

def unary (R : Finset X) (F : X → Finset X) (B : Finset X) : Finset X :=
  R ∪ B.biUnion F

def Correct [LinearOrder I] (E : I → Finset X) (R : Finset X) (F : X → Finset X) : Prop :=
  ∀ B i, Before E B i → ¬Meets B (E i) → Meets (unary R F B) (E i)

def G (F : X → Finset X) (x : X) := insert x (F x)

def Exposed [LinearOrder I] (E : I → Finset X) (R : Finset X) (F : X → Finset X)
    (i : I) : Prop :=
  ¬Meets R (E i) ∧ ∀ j < i, ∃ x ∈ E j, ¬Meets (G F x) (E i)

theorem unary_iff [Fintype X] [LinearOrder I] (E : I → Finset X) (R : Finset X)
    (F : X → Finset X) : Correct E R F ↔ ¬∃ i, Exposed E R F i := by
  constructor
  · rintro ok ⟨i,hr,bad⟩
    let B := marks (fun x => ¬Meets (G F x) (E i))
    have before : Before E B i := by
      intro j hj
      obtain ⟨x,hx,p⟩ := bad j hj
      exact ⟨x,mem_marks.mpr p,hx⟩
    have denied (x : X) (hx : x ∈ B) : ¬Meets (G F x) (E i) := by
      exact (mem_marks (p:=fun y => ¬Meets (G F y) (E i))).mp hx
    have miss : ¬Meets B (E i) := by
      rintro ⟨x,hx,hi⟩
      exact denied x hx ⟨x,mem_insert_self _ _,hi⟩
    obtain ⟨y,hy,hi⟩ := ok B i before miss
    rcases mem_union.mp hy with h|h
    · exact hr ⟨y,h,hi⟩
    obtain ⟨x,hx,ht⟩ := mem_biUnion.mp h
    exact denied x hx ⟨y,mem_insert_of_mem ht,hi⟩
  · intro safe B i before miss
    by_contra fail
    apply safe
    refine ⟨i,fun h => ?_,fun j hj => ?_⟩
    · obtain ⟨x,hx,hi⟩ := h
      exact fail ⟨x,mem_union_left _ hx,hi⟩
    · obtain ⟨x,hx,hj'⟩ := before j hj
      refine ⟨x,hj',?_⟩
      rintro ⟨y,hy,hi⟩
      rcases mem_insert.mp hy with rfl|p
      · exact miss ⟨_,hx,hi⟩
      exact fail ⟨y,mem_union_right _ (mem_biUnion.mpr ⟨x,hx,p⟩),hi⟩

def Thin (E : I → Finset X) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ E i, x ∈ E j → ∀ y ∈ E i, y ∈ E j → x = y

theorem dim_two [Fintype I] [Fintype X] (R : I → X → Prop)
    (thin : ∀ i j, i ≠ j → ∀ x, R i x → R j x → ∀ y, R i y → R j y → x = y) :
    dim R ≤ 2 := by
  unfold dim vcDim
  apply Finset.sup_le_iff.mpr
  intro S hs
  by_contra! big
  obtain ⟨x,hx,y,hy,z,hz,ne,xz,yz⟩ := two_lt_card.mp big
  have sh := mem_shatterer.mp hs
  obtain ⟨A,ha,sub⟩ := sh.exists_superset
  obtain ⟨i,rfl⟩ := mem_traces.mp ha
  have pair : ({x,y} : Finset X) ⊆ S := by
    intro u hu
    rcases mem_insert.mp hu with rfl|h
    · exact hx
    · exact (mem_singleton.mp h).symm ▸ hy
  obtain ⟨B,hb,eq⟩ := sh pair
  obtain ⟨j,rfl⟩ := mem_traces.mp hb
  have use (u : X) (hu : u ∈ S) : R j u ↔ u=x ∨ u=y := by
    have w := congrArg (fun t => u ∈ t) eq
    simpa [hu] using w
  have all (u : X) (hu : u ∈ S) : R i u := by
    have h := mem_marks.mp (sub hu)
    exact h
  have ij : i ≠ j := by
    rintro rfl
    exact ((use z hz).mp (all z hz)).elim (Ne.symm xz) (Ne.symm yz)
  exact ne (thin i j ij x (all x hx) ((use x hx).mpr (.inl rfl)) y (all y hy)
    ((use y hy).mpr (.inr rfl)))

lemma Thin.bounds [Fintype I] [Fintype X] {E : I → Finset X} (h : Thin E) :
    primal E ≤ 2 ∧ dual E ≤ 2 := by
  refine ⟨dim_two _ h,dim_two _ ?_⟩
  intro x y xy i xi yi j xj yj
  by_contra ne
  exact xy (h i j ne x xi xj y yi yj)

abbrev Book (X : Type*) (q : ℕ) := Option X → {U : Finset X // U.card ≤ q}

def root (b : Book X q) : Finset X := (b none).val
def page (b : Book X q) (x : X) : Finset X := (b (some x)).val
def span (b : Book X q) (x : X) := G (page b) x

lemma span_size (b : Book X q) (x : X) : (span b x).card ≤ q+1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (b (some x)).property 1)

lemma book_count [Fintype X] (q : ℕ) :
    Fintype.card (Book X q) ≤ (Fintype.card X+1)^(q*(Fintype.card X+1)) := by
  rw [Fintype.card_fun,Fintype.card_option,pow_mul]
  apply Nat.pow_le_pow_left
  let A := univ.filter fun U : Finset X => U.card ≤ q
  rw [Fintype.card_subtype]
  exact count_slots A fun _ h => (mem_filter.mp h).2

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] {s : ℕ}

def avoids (D : Finset (X × X)) (f : Fin s → X) : Prop :=
  ∀ i j, i ≠ j → (f i,f j) ∉ D

lemma on_pair (D : Finset (X × X)) (i j : Fin s) (ne : i ≠ j) :
    qty (fun f : Fin s → X => (f i,f j) ∈ D) ≤ D.card*Fintype.card X^(s-2) := by
  let T := marks (fun f : Fin s → X => (f i,f j) ∈ D)
  let U : Finset (Fin s) := {i,j}
  let g : ↥T → ↥D × ({k : Fin s // k ∉ U} → X) := fun f =>
    (⟨(f.val i,f.val j),by have h := mem_marks.mp f.property; exact h⟩,fun k => f.val k.val)
  have inj : Function.Injective g := by
    intro u v eq
    apply Subtype.ext
    funext k
    by_cases h : k ∈ U
    · rcases mem_insert.mp h with rfl|h'
      · exact congrArg (fun p => p.1.val.1) eq
      rw [mem_singleton.mp h']
      exact congrArg (fun p => p.1.val.2) eq
    · exact congrArg (fun p => p.2 ⟨k,h⟩) eq
  have h := Fintype.card_le_of_injective g inj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,
    Fintype.card_subtype_compl (fun k => k ∈ U),Fintype.card_coe,Fintype.card_fin,card_pair ne] at h
  exact h

lemma conflict (D : Finset (X × X)) (s : ℕ) :
    qty (fun f : Fin s → X => ¬avoids D f) ≤ s^2*(D.card*Fintype.card X^(s-2)) := by
  let Q (p : Fin s × Fin s) (f : Fin s → X) :=
    p.1 ≠ p.2 ∧ (f p.1,f p.2) ∈ D
  have cover (f : Fin s → X) (h : ¬avoids D f) : ∃ p ∈ univ, Q p f := by
    unfold avoids at h
    push Not at h
    obtain ⟨i,j,ne,p⟩ := h
    exact ⟨(i,j),mem_univ _,ne,p⟩
  have each (p : Fin s × Fin s) (_ : p ∈ univ) :
      qty (Q p) ≤ D.card*Fintype.card X^(s-2) := by
    by_cases h : p.1 = p.2
    · simp [qty_sum,Q,h]
    exact (qty_mono (fun _ hx => hx.2)).trans (on_pair D _ _ h)
  have h := qty_union Q cover each
  simpa only [card_univ,Fintype.card_prod,Fintype.card_fin,sq] using h

lemma clean_count (U : Finset X) (s : ℕ) :
    U.card^s ≤ qty (fun f : Fin s → X => ∀ i, f i ∈ U) := by
  let A := marks (fun f : Fin s → X => ∀ i, f i ∈ U)
  let v : (Fin s → ↥U) → ↥A := fun f =>
    ⟨fun i => (f i).val,mem_marks.mpr fun i => (f i).property⟩
  have inj : Function.Injective v := by
    intro f g eq
    funext i
    exact Subtype.ext (congrArg (fun a => a.val i) eq)
  have z := Fintype.card_le_of_injective v inj
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at z
  exact z

theorem enough_power {a : ℕ} (U : Finset X) (D : Finset (X × X)) (hs : 2 ≤ s)
    (many : Fintype.card X^s ≤ 2^a*U.card^s)
    (sparse : 2^(a+1)*(s^2*D.card) ≤ Fintype.card X^2) :
    Fintype.card (Fin s → X) ≤
      2^(a+1)*qty (fun f : Fin s → X => (∀ i, f i ∈ U) ∧ avoids D f) := by
  let M := Fintype.card X
  let P (f : Fin s → X) := ∀ i, f i ∈ U
  let Q (f : Fin s → X) := avoids D f
  have lose : 2^(a+1)*qty (fun f => ¬Q f) ≤ M^s := by
    apply (Nat.mul_le_mul_left _ (conflict D s)).trans
    rw [← mul_assoc (s^2),← mul_assoc]
    apply (Nat.mul_le_mul_right _ sparse).trans
    rw [← pow_add,Nat.add_sub_of_le hs]
  have get : M^s ≤ 2^a*qty P := by
    apply many.trans
    exact Nat.mul_le_mul_left _ (clean_count U s)
  have split : qty P ≤ qty (fun f => P f ∧ Q f)+qty (fun f => ¬Q f) := by
    apply le_trans _ (card_union_le (marks (fun f => P f ∧ Q f)) (marks (fun f => ¬Q f)))
    apply card_le_card
    intro f hf
    by_cases h : Q f
    · exact mem_union_left _ (mem_marks.mpr ⟨mem_marks.mp hf,h⟩)
    exact mem_union_right _ (mem_marks.mpr h)
  rw [Fintype.card_fun,Fintype.card_fin]
  change M^s ≤ 2^(a+1)*qty (fun f => P f ∧ Q f)
  have b := Nat.mul_le_mul_left (2^a) split
  rw [mul_add] at b
  rw [pow_succ] at lose ⊢
  nlinarith only [b,get,lose]

theorem enough (U : Finset X) (D : Finset (X × X)) (hs : 2 ≤ s)
    (many : Fintype.card X ≤ 2*U.card)
    (sparse : 2^(s+1)*(s^2*D.card) ≤ Fintype.card X^2) :
    Fintype.card (Fin s → X) ≤
      2^(s+1)*qty (fun f : Fin s → X => (∀ i, f i ∈ U) ∧ avoids D f) := by
  apply enough_power U D hs _ sparse
  rw [← mul_pow]
  exact Nat.pow_le_pow_left many s

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {s q m : ℕ} (b : Book X q)

def inbox (y : X) := marks (fun x => y ∈ span b x)
def crowd (s : ℕ) := marks (fun y => s ≤ (inbox b y).card)

lemma crowd_bound (s : ℕ) : (crowd b s).card*s ≤ Fintype.card X*(q+1) := by
  let P (x y : X) := y ∈ span b x
  have mass : ∑ y, (inbox b y).card = ∑ x, (span b x).card := by
    rw [show ∑ y, (inbox b y).card = ∑ y, qty (fun x => P x y) from rfl,
      ← qty_swap P]
    apply sum_congr rfl
    intro x _
    have eq : marks (P x) = span b x := by ext y; rw [mem_marks]
    rw [qty,eq]
  calc
    _ = ∑ _ ∈ crowd b s, s := by simp
    _ ≤ ∑ y ∈ crowd b s, (inbox b y).card := by
      apply sum_le_sum
      intro y hy
      have h := mem_marks.mp hy
      exact h
    _ ≤ ∑ y, (inbox b y).card := sum_le_sum_of_subset (subset_univ _)
    _ = _ := mass
    _ ≤ ∑ _ : X, (q+1) := sum_le_sum fun x _ => span_size b x
    _ = _ := by simp

def free (s : ℕ) := univ \ (crowd b s ∪ root b)

lemma free_size (hs : 4*(q+1) ≤ s) (room : 4*q ≤ Fintype.card X) :
    Fintype.card X ≤ 2*(free b s).card := by
  have t := (Nat.mul_le_mul_left (crowd b s).card hs).trans (crowd_bound b s)
  have u : 4*(crowd b s).card ≤ Fintype.card X := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q+1 by omega)
    apply le_trans _ t
    exact le_of_eq (by ring)
  have root_le : (root b).card ≤ q := (b none).property
  have z := card_union_le (crowd b s) (root b)
  rw [free,card_sdiff_of_subset (subset_univ _),card_univ]
  omega

def cloud (A : Finset X) := A.biUnion (span b)

variable (E : Fin m → Finset X)

def forbidden : Finset (X × X) :=
  univ.image (fun x : X => (x,x)) ∪ univ.biUnion fun i => cloud b (E i) ×ˢ cloud b (E i)

lemma forbid_bound (sz : ∀ i, (E i).card ≤ s) :
    (forbidden b E).card ≤ Fintype.card X + m*(s*(q+1))^2 := by
  unfold forbidden
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (card_image_le.trans card_univ.le)
  have small (i : Fin m) : (cloud b (E i)).card ≤ s*(q+1) :=
    (card_biUnion_le_card_mul _ _ _ (fun x _ => span_size b x)).trans (Nat.mul_le_mul_right _ (sz i))
  apply (card_biUnion_le_card_mul _ _ ((s*(q+1))^2) (fun i _ => ?_)).trans
  · rw [card_fin]
  · rw [card_product,sq]; exact Nat.mul_le_mul (small i) (small i)

def gain (s : ℕ) (W : Finset X) : Prop :=
  W.card = s ∧ (∀ i, ∀ x ∈ E i, x ∈ W → ∀ y ∈ E i, y ∈ W → x = y) ∧
  ¬Meets (root b) W ∧ ∀ i, ∃ x ∈ E i, ¬Meets (span b x) W

theorem good_draw (hs : 0 < s) (sz : ∀ i, s ≤ (E i).card) (f : Fin s → X)
    (ok : ∀ p, f p ∈ free b s) (safe : avoids (forbidden b E) f) :
    gain (s:=s) b E (univ.image f) := by
  let W := univ.image f
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    apply safe i j ne
    rw [eq]
    exact mem_union_left _ (mem_image.mpr ⟨f j,mem_univ _,rfl⟩)
  have allowed (x : X) (hx : x ∈ W) : x ∉ crowd b s ∪ root b := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    exact (mem_sdiff.mp (ok p)).2
  have unique (i : Fin m) (x : X) (hx : x ∈ cloud b (E i)) (xt : x ∈ W)
      (y : X) (hy : y ∈ cloud b (E i)) (yt : y ∈ W) : x = y := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp xt
    obtain ⟨r,_,rfl⟩ := mem_image.mp yt
    by_contra ne
    exact safe p r (fun e => ne (congrArg f e)) (mem_union_right _
      (mem_biUnion.mpr ⟨i,mem_univ _,mem_product.mpr ⟨hx,hy⟩⟩))
  have sub (i : Fin m) : E i ⊆ cloud b (E i) :=
    fun x hx => mem_biUnion.mpr ⟨x,hx,mem_insert_self _ _⟩
  refine ⟨by rw [card_image_of_injective _ inj,card_fin],
    fun i x hx xt y hy yt => unique i x (sub i hx) xt y (sub i hy) yt,?_,?_⟩
  · rintro ⟨x,hx,xt⟩
    exact allowed x xt (mem_union_right _ hx)
  intro i
  by_cases h : Meets (cloud b (E i)) W
  · obtain ⟨y,hy,yt⟩ := h
    have small : ¬s ≤ (inbox b y).card := fun he =>
      allowed y yt (mem_union_left _ (mem_marks.mpr he))
    by_contra! fail
    apply small
    apply (sz i).trans
    apply card_le_card
    intro x hx
    obtain ⟨z,hz,zt⟩ := fail x hx
    have eq := unique i z (mem_biUnion.mpr ⟨x,hx,hz⟩) zt y hy yt
    exact mem_marks.mpr (eq ▸ hz)
  · obtain ⟨x,hx⟩ := card_pos.mp (hs.trans_le (sz i))
    refine ⟨x,hx,?_⟩
    rintro ⟨y,hy,yt⟩
    exact h ⟨y,mem_biUnion.mpr ⟨x,hx,hy⟩,yt⟩

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section

variable {T A X : Type*} {q m s : ℕ}

lemma several [Fintype A] [Nonempty A] (B : Finset T) (P : T → A → Prop) (c : ℕ)
    (each : ∀ t ∈ B, Fintype.card A ≤ c*qty (P t)) :
    ∃ a, B.card ≤ c*(B.filter (fun t => P t a)).card := by
  have split :
      (∑ t ∈ B, qty (P t)) = ∑ a, (B.filter (fun t => P t a)).card := by
    simp only [qty_sum,card_filter]
    exact sum_comm
  have le := sum_le_sum each
  rw [← mul_sum,split,mul_sum] at le
  have eq : (∑ _t ∈ B, Fintype.card A) = ∑ _ : A, B.card := by simp [mul_comm]
  rw [eq] at le
  by_contra! h
  exact le.not_gt (sum_lt_sum_of_nonempty univ_nonempty (fun a _ => h a))

def remain [Fintype X] (E : Fin m → Finset X) (q : ℕ) : Finset (Book X q) :=
  marks fun b => ¬∃ i, Exposed E (root b) (page b) i

def append (E : Fin m → Finset X) (W : Finset X) :=
  Fin.snoc (α:=fun _ => Finset X) E W

@[simp] lemma append_old (E : Fin m → Finset X) (W : Finset X) (i : Fin m) :
    append E W i.castSucc = E i := Fin.snoc_castSucc _ _ _

@[simp] lemma append_new (E : Fin m → Finset X) (W : Finset X) :
    append E W (Fin.last m) = W := Fin.snoc_last _ _

def Legal (E : Fin m → Finset X) (s : ℕ) := Thin E ∧ ∀ i, (E i).card = s

lemma extend {E : Fin m → Finset X} {W : Finset X} (old : Legal E s) (b : Book X q)
    (gainful : gain b E s W) : Legal (append E W) s := by
  obtain ⟨sz,ok,_⟩ := gainful
  constructor
  · intro i j ne
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · exact (ne rfl).elim
    · rename_i j
      rw [append_old,append_new]
      exact fun x xt hx y yt hy => ok j x hx xt y hy yt
    · rename_i i
      rw [append_old,append_new]
      exact ok i
    · rename_i i j
      rw [append_old,append_old]
      exact old.1 i j (fun e => ne (congrArg Fin.castSucc e))
  · intro i
    cases i using Fin.lastCases
    · rw [append_new,sz]
    · rw [append_old,old.2]

variable [Fintype X] (E : Fin m → Finset X)

lemma remain_sub (q s : ℕ) (W : Finset X) :
    remain (append E W) q ⊆ (remain E q).filter (fun b => ¬gain b E s W) := by
  intro b hb
  have live := mem_marks.mp hb
  apply mem_filter.mpr
  constructor
  · apply mem_marks.mpr
    rintro ⟨i,head,prev⟩
    apply live
    refine ⟨i.castSucc,?_⟩
    unfold Exposed
    rw [append_old]
    refine ⟨head,?_⟩
    intro j hj
    cases j using Fin.lastCases with
    | last => exact ((Fin.castSucc_lt_last i).not_ge hj.le).elim
    | cast j =>
      rw [append_old]
      exact prev j (Fin.castSucc_lt_castSucc_iff.mp hj)
  · rintro ⟨_,_,head,prev⟩
    apply live
    refine ⟨Fin.last m,?_⟩
    unfold Exposed
    rw [append_new]
    refine ⟨head,?_⟩
    intro j hj
    cases j using Fin.lastCases with
    | last => exact (lt_irrefl _ hj).elim
    | cast j => rw [append_old]; exact prev j

lemma kills_many [Nonempty X] (hs : 4*(q+1) ≤ s) (room : 4*q ≤ Fintype.card X)
    (sparse : 2^(s+1)*(s^2*(Fintype.card X+m*(s*(q+1))^2)) ≤ Fintype.card X^2)
    (old : Legal E s) (live : (remain E q).Nonempty) :
    ∃ W, Legal (append E W) s ∧ 2^(s+1)*(remain (append E W) q).card ≤
      (2^(s+1)-1)*(remain E q).card := by
  let B := remain E q
  let P (b : Book X q) (f : Fin s → X) := gain b E s (univ.image f)
  let c := 2^(s+1)
  have each (b : Book X q) (_ : b ∈ B) : Fintype.card (Fin s → X) ≤ c*qty (P b) := by
    have z := (Nat.mul_le_mul_left c (Nat.mul_le_mul_left (s^2)
      (forbid_bound b E (fun i => (old.2 i).le)))).trans sparse
    have h := enough (free b s) (forbidden b E) (show 2 ≤ s by omega) (free_size b hs room) z
    exact h.trans (Nat.mul_le_mul_left c (qty_mono fun f h =>
      good_draw b E (by omega) (fun i => (old.2 i).ge) f h.1 h.2))
  obtain ⟨f,bound⟩ := several B P c each
  let W := univ.image f
  have pos : 0 < B.card := card_pos.mpr live
  have non : (B.filter (fun b => P b f)).Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no,card_empty,mul_zero] at bound
    omega
  obtain ⟨b,hb⟩ := non
  refine ⟨W,extend old b (mem_filter.mp hb).2,?_⟩
  let l := (B.filter (fun b => P b f)).card
  let r := (B.filter (fun b => ¬P b f)).card
  have eq : l+r = B.card := by
    unfold l r
    rw [card_filter,card_filter,← sum_add_distrib]
    trans ∑ _ ∈ B, (1:ℕ)
    · apply sum_congr rfl
      intro t _
      by_cases h : P t f <;> simp [h]
    · simp
  have small : (remain (append E W) q).card ≤ r := card_le_card (remain_sub E q s W)
  change c*_ ≤ (c-1)*B.card
  apply (Nat.mul_le_mul_left c small).trans
  rw [Nat.sub_mul,one_mul]
  apply Nat.le_sub_of_add_le
  change B.card ≤ c*l at bound
  exact (Nat.add_le_add_left bound _).trans_eq (by rw [← mul_add,add_comm r l,eq])

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] [Nonempty X] {q s : ℕ}

theorem eliminate (p : ℕ) (hs : 4*(q+1) ≤ s) (room : 4*q ≤ Fintype.card X)
    (sparse : 2^(s+1)*(s^2*(Fintype.card X+p*(s*(q+1))^2)) ≤ Fintype.card X^2) :
    ∃ m ≤ p, ∃ E : Fin m → Finset X, Legal E s ∧
      (2^(s+1))^p*(remain E q).card ≤ (2^(s+1)-1)^p*Fintype.card (Book X q) := by
  induction p with
  | zero =>
    refine ⟨0,le_rfl,Fin.elim0,⟨fun i => i.elim0,fun i => i.elim0⟩,?_⟩
    rw [pow_zero,pow_zero,one_mul,one_mul]
    exact card_le_univ _
  | succ p ih =>
    have prev := (Nat.mul_le_mul_left (2^(s+1)) (Nat.mul_le_mul_left (s^2)
      (Nat.add_le_add_left (Nat.mul_le_mul_right ((s*(q+1))^2) (Nat.le_succ p))
        (Fintype.card X)))).trans sparse
    obtain ⟨m,mp,E,old,bd⟩ := ih prev
    by_cases live : (remain E q).Nonempty
    · have pen := (Nat.mul_le_mul_left (2^(s+1)) (Nat.mul_le_mul_left (s^2)
        (Nat.add_le_add_left (Nat.mul_le_mul_right ((s*(q+1))^2) mp) (Fintype.card X)))).trans prev
      obtain ⟨W,ok,cut⟩ := kills_many E hs room pen old live
      refine ⟨m+1,Nat.succ_le_succ mp,append E W,ok,?_⟩
      let c := 2^(s+1)
      calc
        _ = c^p*(c*(remain (append E W) q).card) := by rw [pow_succ,mul_assoc]
        _ ≤ c^p*((c-1)*(remain E q).card) := Nat.mul_le_mul_left _ cut
        _ = (c-1)*(c^p*(remain E q).card) := by ring
        _ ≤ (c-1)*((c-1)^p*Fintype.card (Book X q)) := Nat.mul_le_mul_left _ bd
        _ = (c-1)^(p+1)*Fintype.card (Book X q) := by rw [pow_succ]; ring
    · exact ⟨m,mp.trans (Nat.le_succ _),E,old,by simp [not_nonempty_iff_eq_empty.mp live]⟩

theorem no_unary {p t : ℕ} (hs : 4*(q+1) ≤ s) (room : 4*q ≤ Fintype.card X)
    (sparse : 2^(s+1)*(s^2*(Fintype.card X+p*(s*(q+1))^2)) ≤ Fintype.card X^2)
    (iters : 2^(s+1)*t ≤ p)
    (few : (Fintype.card X+1)^(q*(Fintype.card X+1)) < 2^t) :
    ∃ m ≤ p, ∃ E : Fin m → Finset X, Legal E s ∧
      ∀ (R : Finset X) (F : X → Finset X), R.card ≤ q → (∀ x, (F x).card ≤ q) →
        ¬Correct E R F := by
  obtain ⟨m,mp,E,ok,bd⟩ := eliminate p hs room sparse
  refine ⟨m,mp,E,ok,?_⟩
  intro R F hR hF good
  let b : Book X q := fun z => match z with
    | none => ⟨R,hR⟩
    | some x => ⟨F x,hF x⟩
  have live : b ∈ remain E q := mem_marks.mpr ((unary_iff E R F).mp good)
  have pos : 1 ≤ (remain E q).card := card_pos.mpr ⟨b,live⟩
  let c := 2^(s+1)
  have cp : 1 < c := Nat.one_lt_two_pow (by omega)
  have book : Fintype.card (Book X q) < 2^t := lt_of_le_of_lt (book_count q) few
  have gap := Nat.mul_lt_mul_of_pos_left book (Nat.pow_pos (n:=p) (show 0 < c-1 by omega))
  rw [mul_comm _ (2^t)] at gap
  have fail := lt_of_lt_of_le gap (ProperList.miss_times (show 0 < c by omega) iters)
  apply fail.not_ge
  exact (Nat.le_mul_of_pos_right _ pos).trans bd

end
end PairWitness
end

section
namespace PairWitness
open Finset
noncomputable section

variable {q : ℕ}

private lemma s_le (hq : 0 < q) : 4*(q+1) ≤ 2^(3*q) := by
  calc
    _ ≤ 2^2*2^q := Nat.mul_le_mul_left 4 Nat.lt_two_pow_self
    _ = 2^(2+q) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private lemma space (hq : 0 < q) :
    let N := 2^(64*q)
    let s := 4*(q+1)
    let p := 2^(96*q)
    2^(s+1)*(s^2*(N+p*(s*(q+1))^2)) ≤ N^2 := by
  let N := 2^(64*q)
  let s := 4*(q+1)
  let p := 2^(96*q)
  have a : s*(q+1) ≤ 2^(4*q) := by
    rw [show 4*q = 3*q+q by omega,pow_add]
    exact Nat.mul_le_mul (s_le hq) Nat.lt_two_pow_self
  have b : p*(s*(q+1))^2 ≤ 2^(104*q) := by
    apply (Nat.mul_le_mul_left p (Nat.pow_le_pow_left a 2)).trans
    unfold p
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have c : N+p*(s*(q+1))^2 ≤ 2^(105*q) := by
    have d : N ≤ 2^(104*q) := Nat.pow_le_pow_right (by decide) (by omega)
    apply (Nat.add_le_add d b).trans
    rw [← mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have d := Nat.mul_le_mul (Nat.pow_le_pow_left (s_le hq) 2) c
  apply (Nat.mul_le_mul_left (2^(s+1)) d).trans
  unfold s
  rw [← pow_mul,← pow_add,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma catalog (hq : 0 < q) :
    let N := 2^(64*q)
    (N+1)^(q*(N+1)) < 2^(2^(86*q)) := by
  let N := 2^(64*q)
  have next : N+1 ≤ 2^(64*q+1) := by
    rw [pow_succ]
    have pos : 0 < N := Nat.pow_pos (by decide)
    unfold N at *
    omega
  have small : 64*q+1 ≤ 2^(7*q) := by
    calc
      _ ≤ 2^6*(q+1) := by omega
      _ ≤ 2^6*2^q := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have exp : (64*q+1)*(q*(N+1)) < 2^(86*q) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul small (Nat.mul_le_mul Nat.lt_two_pow_self.le next))
    rw [← pow_add,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  apply lt_of_le_of_lt (Nat.pow_le_pow_left next (q*(N+1)))
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) exp

theorem sharp (hq : 0 < q) :
    ∃ m ≤ 2^(96*q), ∃ E : Fin m → Finset (Fin (2^(64*q))),
      (∀ i, (E i).card = 4*(q+1)) ∧ Thin E ∧ primal E ≤ 2 ∧ dual E ≤ 2 ∧
      ∀ R F, R.card ≤ q → (∀ x, (F x).card ≤ q) → ¬Correct E R F := by
  let N := 2^(64*q)
  let X := Fin N
  let s := 4*(q+1)
  let t := 2^(86*q)
  let p := 2^(96*q)
  have pos : 0 < N := Nat.pow_pos (by decide)
  let : Nonempty X := ⟨⟨0,pos⟩⟩
  have room : 4*q ≤ Fintype.card X := by
    rw [Fintype.card_fin]
    exact (show 4*q ≤ 4*(q+1) by omega).trans ((s_le hq).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have iters : 2^(s+1)*t ≤ p := by
    unfold t p s
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨m,mp,E,ok,bad⟩ := no_unary (p:=p) (s:=s) le_rfl room
    (by rw [Fintype.card_fin]; exact space hq) iters (by rw [Fintype.card_fin]; exact catalog hq)
  exact ⟨m,mp,E,ok.2,ok.1,ok.1.bounds.1,ok.1.bounds.2,bad⟩

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section
variable {I X : Type*} {d : ℕ}

lemma fires_mono (R : Finset X) (L : X → X → Finset X) {B A : Finset X} (sub : B ⊆ A) :
    fires R L B ⊆ fires R L A := by
  intro z hz
  rcases mem_union.mp hz with h|h
  · exact header L A h
  obtain ⟨x,hx,p⟩ := mem_biUnion.mp h
  obtain ⟨y,hy,q⟩ := mem_biUnion.mp p
  exact emit R ⟨x,sub hx,y,sub hy,q⟩

lemma two_support (R : Finset X) (L : X → X → Finset X) {B : Finset X} {z : X}
    (hz : z ∈ fires R L B) : ∃ A ⊆ B, A.card ≤ 2 ∧ z ∈ fires R L A := by
  rcases mem_union.mp hz with h|h
  · exact ⟨∅,empty_subset _,by simp,header L _ h⟩
  obtain ⟨x,hx,p⟩ := mem_biUnion.mp h
  obtain ⟨y,hy,q⟩ := mem_biUnion.mp p
  refine ⟨{x,y},?_,(card_insert_le _ _).trans (by simp),?_⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl|eq
    · exact hx
    · rw [mem_singleton.mp eq]; exact hy
  exact emit R ⟨x,mem_insert_self _ _,y,mem_insert_of_mem (mem_singleton_self _),q⟩

variable [Fintype X] [Fintype I] (E : I → Finset X)

lemma primal_image : primal E = (univ.image E).vcDim := by
  have eq : traces (fun i x => x ∈ E i) id = univ.image E := by
    ext S
    have h (i : I) : (marks fun x => id x ∈ E i) = E i := by ext x; simp
    simp only [mem_traces,h,mem_image,mem_univ,true_and]
  unfold primal dim
  rw [eq]

private lemma dim_eval {Z : Type*} [Fintype Z] [DecidableEq Z] (R : X → Z → Prop) :
    dim R = (traces R id).vcDim :=
  congrArg (fun f : DecidableEq Z => @Finset.vcDim Z f (traces R id)) (Subsingleton.elim _ _)

lemma indexed_dual (h : primal E ≤ d) : dual E ≤ 2^(d+1)-1 := by
  let A := univ.image E
  let R (x : X) (S : Finset X) := S ∈ A ∧ x ∈ S
  have f (i : I) : E i ∈ A := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have rel : (fun x i => R (id x) (E i)) = fun x i => x ∈ E i := by
    funext x i
    simp only [id_eq,R,f,true_and]
  have eq : traces R id = A.dualFamily univ := by
    have h' (x : X) : (marks fun S => R x (id S)) = A.filter fun S => x ∈ S := by
      ext S
      simp [R]
    ext S
    simp only [mem_traces,h',mem_dualFamily,mem_univ,true_and]
  have t := dim_pull R id E
  rw [rel] at t
  apply t.trans
  rw [dim_eval,eq]
  rw [primal_image] at h
  exact vcDim_dualFamily_le _ _ h

theorem first_error [LinearOrder I] (hd : primal E ≤ d) :
    ∃ P : Finset X → Finset X, Monotone P ∧
      (∀ B z, z ∈ P B → ∃ A ⊆ B, A.card ≤ 2 ∧ z ∈ P A) ∧
      (∀ B, (P B).card ≤ 2^35*(d+1)*(2^(d+1))^2*(1+B.card^2)) ∧
      ∀ B i, Before E B i → ¬Meets B (E i) → ¬Meets (P B) (E i) → E i = ∅ := by
  cases isEmpty_or_nonempty X with
  | inl empty =>
    refine ⟨fun _ => ∅,fun _ _ _ => le_rfl,fun _ _ h => (notMem_empty _ h).elim,
      fun _ => by simp,fun _ i _ _ _ => ?_⟩
    exact not_nonempty_iff_eq_empty.mp (fun ⟨x,_⟩ => isEmptyElim x)
  | inr ok =>
    let J := {i : I // (E i).Nonempty}
    let F (i : J) := E i.val
    have d1 : primal F ≤ d :=
      (dim_pull (fun i x => x ∈ E i) (fun i : J => i.val) id).trans hd
    have d2 := indexed_dual F d1
    obtain ⟨R,L,hits,bound⟩ := quadratic F (fun i => i.property)
    refine ⟨fires R L,fun _ _ sub => fires_mono R L sub,fun _ _ => two_support R L,fun B => ?_,?_⟩
    · have p : 0 < 2^(d+1) := Nat.pow_pos (by decide)
      have t : dual F+1 ≤ 2^(d+1) := by omega
      exact (bound B).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right d1 _)) (Nat.pow_le_pow_left t _)))
    intro B i before _ fail
    apply not_nonempty_iff_eq_empty.mp
    intro hi
    exact fail (hits B ⟨i,hi⟩ fun j hj => before j.val hj)

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section

variable {I X : Type*} [Fintype I] [Fintype X] (E : I → Finset X)

lemma four_cases {x y : X} (ne : x ≠ y)
    (all : ∀ p q : Prop, ∃ i, (x ∈ E i ↔ p) ∧ (y ∈ E i ↔ q)) : 2 ≤ primal E := by
  have sh : (univ.image E).Shatters {x,y} := by
    intro T sub
    obtain ⟨i,hx,hy⟩ := all (x ∈ T) (y ∈ T)
    refine ⟨E i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,?_⟩
    ext u
    by_cases h : u ∈ ({x,y} : Finset X)
    · rw [mem_inter,and_iff_right h]
      rcases mem_insert.mp h with rfl|p
      · exact hx
      rw [mem_singleton.mp p]
      exact hy
    · exact iff_of_false (fun e => h (mem_inter.mp e).1) (fun e => h (sub e))
  rw [primal_image,← card_pair ne]
  exact sh.card_le_vcDim

def pair_hits := ∃ x y, ∀ i, x ∈ E i ∨ y ∈ E i

def column (x : X) := marks fun i => x ∈ E i

omit [Fintype X] in
lemma mem_column {i : I} {x : X} : i ∈ column E x ↔ x ∈ E i := mem_marks

lemma dominant (hd : primal E ≤ 1) (hard : ¬pair_hits E)
    {i : I} (hi : (E i).Nonempty) :
    ∃ x ∈ E i, ∀ j, Meets (E i) (E j) → x ∈ E j := by
  obtain ⟨x,hx,best⟩ := exists_max_image (E i) (fun z => (column E z).card) hi
  refine ⟨x,hx,?_⟩
  rintro j ⟨y,hy,yj⟩
  by_contra xj
  have ne : x ≠ y := fun eq => xj (eq ▸ yj)
  have part : ¬column E x ⊆ column E y := by
    intro sub
    have eq := eq_of_subset_of_card_le sub (best y hy)
    apply xj
    apply (mem_column E).mp
    rw [eq]
    exact (mem_column E).mpr yj
  obtain ⟨t,ht,nt⟩ := not_subset.mp part
  have xt := (mem_column E).mp ht
  have yt : y ∉ E t := fun h => nt ((mem_column E).mpr h)
  have zero : ∃ r, x ∉ E r ∧ y ∉ E r := by
    by_contra! no
    exact hard ⟨x,y,fun r => or_iff_not_imp_left.mpr (no r)⟩
  obtain ⟨r,xr,yr⟩ := zero
  have lower : 2 ≤ primal E := by
    apply four_cases E ne
    intro p q
    by_cases hp : p <;> by_cases hq : q
    · exact ⟨i,iff_of_true hx hp,iff_of_true hy hq⟩
    · exact ⟨t,iff_of_true xt hp,iff_of_false yt hq⟩
    · exact ⟨j,iff_of_false xj hp,iff_of_true yj hq⟩
    · exact ⟨r,iff_of_false xr hp,iff_of_false yr hq⟩
  omega

variable [LinearOrder I]

omit [Fintype X] [Fintype I] in
private lemma cheap (base extra : X) (t : I) (first : ∀ i, t ≤ i) (start : base ∈ E t)
    (both : ∀ i, base ∈ E i ∨ extra ∈ E i) :
    Correct E {base} (fun _ => {extra}) := by
  intro B i before _
  by_cases h : base ∈ E i
  · exact ⟨base,mem_union_left _ (mem_singleton_self _),h⟩
  have lt := lt_of_le_of_ne (first i) (fun eq => h (eq ▸ start))
  obtain ⟨x,hx,_⟩ := before t lt
  exact ⟨extra,mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_singleton_self _⟩),
    (both i).resolve_left h⟩

omit [Fintype X] in
theorem by_component (inh : ∀ i, (E i).Nonempty) (w : I → X)
    (dom : ∀ i j, Meets (E i) (E j) → w i ∈ E j) :
    ∃ R L, R.card ≤ 1 ∧ (∀ x, (L x).card ≤ 1) ∧ Correct E R L := by
  let A := univ.filter fun j => ∀ k < j, ¬Meets (E j) (E k)
  let head := A.filter fun j => ∀ k ∈ A, j ≤ k
  let follow (x : X) := A.filter fun j =>
    ∃ k ∈ A, k < j ∧ x ∈ E k ∧ ∀ i ∈ A, i < j → i ≤ k
  have sep (i : I) (hi : i ∈ A) (j : I) (hj : j ∈ A) (x : X)
      (xi : x ∈ E i) (xj : x ∈ E j) : i = j := by
    rcases lt_trichotomy i j with lt|eq|gt
    · exact ((mem_filter.mp hj).2 i lt ⟨x,xj,xi⟩).elim
    · exact eq
    exact ((mem_filter.mp hi).2 j gt ⟨x,xi,xj⟩).elim
  refine ⟨head.image w,fun x => (follow x).image w,card_image_le.trans ?_,
    fun x => card_image_le.trans ?_,?_⟩
  · apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨ai,u⟩ := mem_filter.mp hi
    obtain ⟨aj,v⟩ := mem_filter.mp hj
    exact le_antisymm (u _ aj) (v _ ai)
  · apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨ai,k,hk,ki,xk,p⟩ := mem_filter.mp hi
    obtain ⟨aj,l,hl,lj,xl,q⟩ := mem_filter.mp hj
    have eq := sep k hk l hl x xk xl
    subst l
    exact le_antisymm (le_of_not_gt (fun gt => lj.not_ge (p j aj gt)))
      (le_of_not_gt (fun gt => ki.not_ge (q i ai gt)))
  intro B i before _
  let J := univ.filter fun j => Meets (E j) (E i)
  obtain ⟨z,hz⟩ := inh i
  have ii : i ∈ J := mem_filter.mpr ⟨mem_univ _,z,hz,hz⟩
  let j := J.min' ⟨i,ii⟩
  have ji : j ≤ i := min'_le J i ii
  have hit : w j ∈ E i := dom _ _ (mem_filter.mp (J.min'_mem ⟨i,ii⟩)).2
  have aj : j ∈ A := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun k lt link => ?_⟩
    have kj : k ∈ J := mem_filter.mpr ⟨mem_univ _,w j,dom _ _ link,hit⟩
    exact lt.not_ge (min'_le J k kj)
  refine ⟨w j,?_,hit⟩
  let P := A.filter (fun k => k < j)
  by_cases ne : P.Nonempty
  · let k := P.max' ne
    have hk : k ∈ P := P.max'_mem ne
    obtain ⟨ak,lt⟩ := mem_filter.mp hk
    obtain ⟨x,hx,xk⟩ := before k (lt_of_lt_of_le lt ji)
    have fj : j ∈ follow x := mem_filter.mpr ⟨aj,k,ak,lt,xk,fun l al lj =>
      le_max' P l (mem_filter.mpr ⟨al,lj⟩)⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨j,fj,rfl⟩⟩)
  · have hj : j ∈ head := mem_filter.mpr ⟨aj,fun k hk => le_of_not_gt fun lt =>
      ne ⟨k,mem_filter.mpr ⟨hk,lt⟩⟩⟩
    exact mem_union_left _ (mem_image.mpr ⟨j,hj,rfl⟩)

theorem dimension_one (inh : ∀ i, (E i).Nonempty) (hd : primal E ≤ 1) :
    ∃ R L, R.card ≤ 1 ∧ (∀ x, (L x).card ≤ 1) ∧ Correct E R L := by
  cases isEmpty_or_nonempty I with
  | inl emp =>
    exact ⟨∅,fun _ => ∅,by simp,fun _ => by simp,fun _ i => isEmptyElim i⟩
  | inr non =>
    by_cases small : pair_hits E
    · obtain ⟨x,y,both⟩ := small
      let t := (univ : Finset I).min' univ_nonempty
      have least (i : I) : t ≤ i := min'_le univ i (mem_univ _)
      rcases both t with h|h
      · exact ⟨{x},fun _ => {y},by simp,fun _ => by simp,cheap E _ _ _ least h both⟩
      exact ⟨{y},fun _ => {x},by simp,fun _ => by simp,
        cheap E _ _ _ least h (fun i => (both i).symm)⟩
    · choose w _ dom using fun i => dominant E hd small (inh i)
      exact by_component E inh w dom

end
end PairWitness
end

section
namespace SmallWitness
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X I : Type*} [Fintype X] [Fintype I]
variable (E : I → Finset X) {d : ℕ}

theorem thin_primal (few : ∀ i j, i ≠ j → (E i ∩ E j).card < d) : primal E ≤ d := by
  rw [primal_image]
  unfold vcDim
  apply Finset.sup_le_iff.mpr
  intro S hs
  by_contra! more
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have sh := mem_shatterer.mp hs
  obtain ⟨A,ha,sub⟩ := sh.exists_superset
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨B,hb,cut⟩ := sh (erase_subset x S)
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  have ne : i ≠ j := by
    rintro rfl
    have q := mem_inter.mpr ⟨hx,sub hx⟩
    exact notMem_erase x S (cut ▸ q)
  have bd := few i j ne
  have lt : S.card-1 ≤ (E i ∩ E j).card := by
    rw [← card_erase_of_mem hx,← cut]
    exact card_le_card (inter_subset_inter sub (Subset.refl _))
  omega

theorem thin_dual {b : ℕ} (hb : 0 < b) (lim : d ≤ 2^(b-1))
    (few : ∀ i j, i ≠ j → (E i ∩ E j).card < d) : dual E ≤ b := by
  unfold dual dim vcDim
  apply Finset.sup_le_iff.mpr
  intro S hs
  by_contra! more
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < S.card by omega)
  have pair : ({i,j} : Finset I) ⊆ S := by
    intro z hz
    rcases mem_insert.mp hz with rfl|k
    · exact hi
    · exact (mem_singleton.mp k).symm ▸ hj
  let U := S \ {i,j}
  have su : U ⊆ S := sdiff_subset
  let V (x : X) := U.filter fun z => x ∈ E z
  have sub : U.powerset ⊆ (E i ∩ E j).image V := by
    intro T ht
    have h := mem_powerset.mp ht
    obtain ⟨A,ha,cut⟩ := (mem_shatterer.mp hs) (union_subset pair (h.trans su))
    obtain ⟨x,rfl⟩ := mem_traces.mp ha
    have read (z : I) (hz : z ∈ S) : x ∈ E z ↔ z = i ∨ z = j ∨ z ∈ T := by
      have u := congrArg (fun W => z ∈ W) cut
      simpa [hz,or_assoc] using u
    refine mem_image.mpr ⟨x,mem_inter.mpr ⟨(read _ hi).mpr (.inl rfl),
      (read _ hj).mpr (.inr (.inl rfl))⟩,?_⟩
    ext z
    simp only [V,mem_filter]
    constructor
    · rintro ⟨hz,hx⟩
      have out := (mem_sdiff.mp hz).2
      rcases (read z (su hz)).mp hx with rfl|rfl|q
      · exact (out (mem_insert_self _ _)).elim
      · exact (out (mem_insert_of_mem (mem_singleton_self _))).elim
      · exact q
    · exact fun q => ⟨h q,(read z (su (h q))).mpr (.inr (.inr q))⟩
  have high := (card_le_card sub).trans card_image_le
  rw [card_powerset,show U.card=S.card-2 by unfold U; rw [card_sdiff_of_subset pair,card_pair ne]] at high
  exact (few i j ne).not_ge (lim.trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans high))

end
end SmallWitness
end

section
namespace BatchBarrier
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

open ThresholdWitness

variable {n k r d s h j : ℕ}

lemma holes_exact : Fintype.card (Holes n s) = Nat.choose n s := by
  rw [Fintype.card_coe,card_powersetCard,card_fin]

theorem tagged_net (dr : d ≤ r) (degree : 0 < loadBound n k r d)
    (few : Nat.choose n s < 2^h) (big : 4*loadBound n k r d*h ≤ Nat.choose s r * k^r) :
    ∃ P : Finset (Tagged n k r),
      (∀ a ∈ P, ∀ b ∈ P, a ≠ b → (rowOf a ∩ rowOf b).card < d) ∧
      ∀ S : Holes n s, ∃ a ∈ P, a.1.val ⊆ S.val := by
  have cnt : Fintype.card (Holes n s) < 2^h := by rwa [holes_exact]
  have enough (S : Holes n s) : 2*(2*loadBound n k r d)*h ≤ (inside k r S).card :=
    (by rw [← mul_assoc]; exact big : 2*(2*loadBound n k r d)*h ≤ Nat.choose s r*k^r).trans
      (inside_size _ _ S)
  obtain ⟨P,ok,cover⟩ := independent_hit (adjacent d) (near_closed dr)
    (show 0 < 2*loadBound n k r d by omega) (fun a => Nat.mul_le_mul_left 2 (neighbors a))
    cnt (inside k r) enough
  refine ⟨P,?_,?_⟩
  · intro a ha b hb ne
    exact Nat.lt_of_not_ge fun large => ne (ok a ha b hb (mem_marks.mpr large))
  intro S
  obtain ⟨a,ha,inside'⟩ := cover S
  exact ⟨a,ha,by simpa [inside] using inside'⟩

variable {V I : Type*} [DecidableEq V] (H : I → Finset (V × Fin k))

def owners (i : I) := (H i).image Prod.fst

def different := ∀ i, Set.InjOn (Prod.fst : V × Fin k → V) (↑(H i) : Set (V × Fin k))
def spread (j r : ℕ) :=
  ∀ f : Fin j → V, ∃ i, r ≤ qty (fun z => f z ∈ owners H i)

lemma by_groups (hr : 0 < r) (bound : (r-1)*(s-1) < j)
    (all : ∀ v, ∃ i, v ∈ owners H i)
    (large : ∀ S : Finset V, S.card = s → ∃ i, owners H i ⊆ S ∧ r ≤ (owners H i).card) :
    spread H j r := by
  intro f
  by_cases big : s ≤ (univ.image f).card
  · obtain ⟨S,sub,cs⟩ := exists_subset_card_eq big
    obtain ⟨i,inside',hi⟩ := large S cs
    refine ⟨i,hi.trans ?_⟩
    apply le_trans _ (card_image_le (f:=f) (s:=marks fun z => f z ∈ owners H i))
    apply card_le_card
    intro v hv
    obtain ⟨z,_,rfl⟩ := mem_image.mp (sub (inside' hv))
    exact mem_image_of_mem _ (mem_marks.mpr hv)
  obtain ⟨v,sz⟩ := frequent_label f hr bound (Nat.lt_of_not_ge big)
  obtain ⟨i,hi⟩ := all v
  exact ⟨i,sz.trans (qty_mono fun z eq => by rwa [eq])⟩

end
end BatchBarrier
end

section
namespace LinearTests
open Finset PairWitness SmallWitness BatchBarrier
open scoped Classical
noncomputable section

variable {N L a b t : ℕ}

def near (A : Holes N L) := marks fun B : Holes N L => 2 ≤ (A.val ∩ B.val).card

def cap (N L : ℕ) := L.choose 2 * N.choose (L-2)

theorem proper (hl : 2 ≤ L) : closed (near (N:=N) (L:=L)) :=
  ⟨fun A => mem_marks.mpr (by rw [inter_self,holes_size]; exact hl),
    fun A B h => mem_marks.mpr (by rw [inter_comm]; simpa [near] using h)⟩

theorem how_many (A : Holes N L) : (near A).card ≤ cap N L := by
  let P := powersetCard 2 A.val
  let Q := powersetCard (L-2) (univ : Finset (Fin N))
  let f (z : Finset (Fin N) × Finset (Fin N)) := z.1 ∪ z.2
  have sub : (near A).image Subtype.val ⊆ (P ×ˢ Q).image f := by
    intro V hv
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hv
    have hit : 2 ≤ (A.val ∩ B.val).card := by simpa [near] using hB
    obtain ⟨W,su,sz⟩ := exists_subset_card_eq hit
    have left := su.trans inter_subset_left
    have right := su.trans inter_subset_right
    have eq : (B.val \ W).card = L-2 := by rw [card_sdiff_of_subset right,holes_size,sz]
    exact mem_image.mpr ⟨(W,B.val \ W),mem_product.mpr ⟨mem_powersetCard.mpr ⟨left,sz⟩,
      mem_powersetCard.mpr ⟨subset_univ _,eq⟩⟩,union_sdiff_of_subset right⟩
  have cmp := (card_le_card sub).trans card_image_le
  unfold P Q at cmp
  rwa [card_image_of_injective _ Subtype.val_injective,card_product,card_powersetCard,
    card_powersetCard,holes_size,card_fin] at cmp

def target (L : ℕ) (W : Finset (Fin N)) (t : ℕ) :=
  marks fun E : Holes N L => t ≤ (E.val ∩ W).card

lemma many_choices {W : Finset (Fin N)} (ht : t ≤ L)
    (large : a*t ≤ W.card) (room : a*t + b*(L-t) ≤ N) (ha : 0 < a) (hb : 0 < b) :
    a^t * b^(L-t) ≤ (target L W t).card := by
  obtain ⟨U,sub,sz⟩ := exists_subset_card_eq large
  let P := powersetCard t U
  let Q := powersetCard (L-t) Uᶜ
  have hp : a^t ≤ P.card := by rw [show P.card = U.card.choose t from card_powersetCard _ _]; exact SignaturePool.ratio_lower ha sz.ge
  have hq : b^(L-t) ≤ Q.card := by
    unfold Q
    rw [card_powersetCard,card_compl,Fintype.card_fin]
    exact SignaturePool.ratio_lower hb (by omega)
  let f (z : ↥P × ↥Q) := z.1.val ∪ z.2.val
  have lr (z : ↥P × ↥Q) : z.1.val ⊆ U ∧ z.1.val.card = t ∧ z.2.val ⊆ Uᶜ ∧ z.2.val.card = L-t :=
    ⟨(mem_powersetCard.mp z.1.property).1,(mem_powersetCard.mp z.1.property).2,mem_powersetCard.mp z.2.property⟩
  have into (z : ↥P × ↥Q) : ∃ E ∈ target L W t, E.val = f z := by
    obtain ⟨hu,c,hv,d⟩ := lr z
    have dis := disjoint_left.mpr (fun _ hx hy => mem_compl.mp (hv hy) (hu hx))
    have size : (f z).card = L := by unfold f; rw [card_union_of_disjoint dis,c,d,Nat.add_sub_of_le ht]
    refine ⟨⟨f z,mem_powersetCard_univ.mpr size⟩,mem_marks.mpr ?_,rfl⟩
    exact c.ge.trans (card_le_card (subset_inter subset_union_left (hu.trans sub)))
  choose g ok eq using into
  have inj : Function.Injective g := by
    intro x y same
    have h : f x = f y := by rw [← eq,← eq,same]
    have l (z : ↥P × ↥Q) : f z ∩ U = z.1.val ∧ f z ∩ Uᶜ = z.2.val := by
      obtain ⟨hu,_,hv,_⟩ := lr z
      constructor <;> ext v <;> simp only [f,mem_inter,mem_union,mem_compl] <;>
        have := fun a => hu (a : v ∈ z.1.val) <;> have := fun a => mem_compl.mp (hv (a : v ∈ z.2.val)) <;> tauto
    exact Prod.ext (Subtype.ext (by rw [← (l x).1,h,(l y).1]))
      (Subtype.ext (by rw [← (l x).2,h,(l y).2]))
  let v (z : ↥P × ↥Q) : ↥(target L W t) := ⟨g z,ok z⟩
  have cnt := Fintype.card_le_of_injective v (fun _ _ h => inj (congrArg Subtype.val h))
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at cnt
  exact (Nat.mul_le_mul hp hq).trans cnt

end
end LinearTests
end

section
namespace LinearTests
open Finset PairWitness SmallWitness BatchBarrier
open scoped Classical
noncomputable section

variable {M L j t : ℕ}

lemma split_scale (large : 2^(16*L) ≤ M) (hl : 4 ≤ L) (jl : j ≤ L) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ 2^j*a ≤ M ∧ a+a ≤ M ∧ b+b ≤ M ∧
      M ≤ 4*2^j*a ∧ M ≤ 4*b := by
  have high : 4*2^j ≤ M := by
    apply le_trans _ large
    rw [show 4=2^2 from rfl,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let a := M/(4*2^j)+1
  let b := M/4+1
  have cap : 4*2^j*a ≤ 2*M := by
    unfold a
    rw [Nat.mul_succ]
    have := Nat.mul_div_le M (4*2^j)
    omega
  have cmp : a ≤ 2^j*a := Nat.le_mul_of_pos_left _ (by positivity)
  have hi : 4*b ≤ 2*M := by
    unfold b
    rw [Nat.mul_succ]
    have := Nat.mul_div_le M 4
    have : 4 ≤ M := (Nat.le_mul_of_pos_right 4 (by positivity : 0 < 2^j)).trans high
    omega
  rw [mul_assoc] at cap
  exact ⟨a,b,Nat.succ_pos _,Nat.succ_pos _,by omega,by omega,by omega,
    (Nat.lt_mul_div_succ M (by positivity)).le,(Nat.lt_mul_div_succ M (by decide)).le⟩

theorem plenty (large : 2^(16*L) ≤ M) (hl : 4 ≤ L) (jl : j ≤ L)
    (W : Finset (Fin (M*L))) (wide : M*L ≤ 2^j * W.card) (ht : t ≤ L) (jt : j*t ≤ L) :
    M^L ≤ 8^L * (target L W t).card := by
  obtain ⟨a,b,ha,hb,fit,aa,bb,h1,h2⟩ := split_scale large hl jl
  have left : a*t ≤ W.card := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^j)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul fit ht).trans wide
  have all : a*t+b*(L-t) ≤ M*L := by
    have one := Nat.mul_le_mul_right t aa
    have two := Nat.mul_le_mul_right (L-t) bb
    have eq := Nat.sub_add_cancel ht
    nlinarith only [one,two,congrArg (fun n => M*n) eq]
  have total := many_choices ht left all ha hb
  calc
    _ = M^t*M^(L-t) := by rw [← pow_add,Nat.add_sub_of_le ht]
    _ ≤ (4*2^j*a)^t*(4*b)^(L-t) := Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.pow_le_pow_left h2 _)
    _ = (4^L*2^(j*t)) * (a^t*b^(L-t)) := by
      have e : 4^L=4^t*4^(L-t) := by rw [← pow_add,Nat.add_sub_of_le ht]
      rw [mul_pow (4*2^j),mul_pow 4 (2^j), mul_pow 4 b,pow_mul,e]
      ring
    _ ≤ (4^L*2^L) * (target L W t).card :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) jt)) total
    _ = _ := by rw [← mul_pow]; rfl

end
end LinearTests
end

section
namespace LinearTests
open Finset PairWitness SmallWitness BatchBarrier
open scoped Classical
noncomputable section

variable {M L : ℕ}

lemma load_est (hm : 0 < M) (hl : 4 ≤ L) :
    cap (M*L) L ≤ L^2 * (8*M)^(L-2) := by
  apply Nat.mul_le_mul (Nat.choose_le_pow _ _)
  have enough : M*L ≤ 2*M*(L-2) := by
    rw [mul_comm 2 M,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  exact (SignaturePool.ratio_upper (by positivity) enough).trans
    (Nat.pow_le_pow_left (le_of_eq (by ring)) _)

lemma spare (large : 2^(16*L) ≤ M) (hl : 4 ≤ L) :
    12*L^3*8^(L-2)*8^L ≤ M := by
  have a : 12 ≤ 2^(4*L) := le_trans (by decide : 12 ≤ 2^4)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have b : L^3 ≤ (2^L)^3 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have c : 8^(L-2) ≤ 8^L := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul a b) c)).trans
  apply le_trans _ large
  rw [show 8=2^3 from rfl]
  simp only [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem room (large : 2^(16*L) ≤ M) (hl : 4 ≤ L) :
    8^L * (2*(2*cap (M*L) L)*(2*(M*L)+1)) ≤ M^L := by
  have hm : 0 < M := lt_of_lt_of_le (by positivity) large
  have pos : 0 < M*L := by positivity
  have le : 2*(M*L)+1 ≤ 3*(M*L) := by omega
  calc
    _ ≤ 8^L * (2*(2*(L^2*(8*M)^(L-2)))*(3*(M*L))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (load_est hm hl))) le)
    _ = (12*L^3*8^(L-2)*8^L)*M^(L-2)*M := by rw [mul_pow]; ring
    _ ≤ M*M^(L-2)*M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (spare large hl))
    _ = M^L := by rw [← pow_succ',← pow_succ,show L-2+1+1=L by omega]

lemma cap_pos (hl : 4 ≤ L) (hm : 0 < M) : 0 < cap (M*L) L :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos
    ((Nat.sub_le L 2).trans (Nat.le_mul_of_pos_left _ hm)))

end
end LinearTests
end

section
namespace LinearTests
open Finset PairWitness SmallWitness BatchBarrier
open scoped Classical
noncomputable section

variable {M N L : ℕ}

abbrev Test (N L : ℕ) := {z : Fin (L+1) × Finset (Fin N) //
  0 < z.1.val ∧ N ≤ 2^z.1.val*z.2.card}

def enough (N L : ℕ) (z : Test N L) := target L z.val.2 (L/z.val.1.val)

lemma few_tests (le : L ≤ N) :
    Fintype.card (Test N L) < 2^(2*N+1) := by
  have b := Fintype.card_le_of_injective (Subtype.val : Test N L → _) Subtype.val_injective
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_finset,Fintype.card_fin] at b
  have hl : L+1 ≤ 2^N := lt_of_le_of_lt le Nat.lt_two_pow_self
  apply lt_of_le_of_lt (b.trans (Nat.mul_le_mul_right _ hl))
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

def linear (H : Finset (Finset (Fin N))) :=
  ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1

def rich (H : Finset (Finset (Fin N))) (L : ℕ) :=
  ∀ j : ℕ, 0 < j → j ≤ L → ∀ W : Finset (Fin N), N ≤ 2^j * W.card →
    ∃ E ∈ H, L/j ≤ (E ∩ W).card

theorem scales (large : 2^(16*L) ≤ M) (hl : 4 ≤ L) :
    ∃ H : Finset (Finset (Fin (M*L))), linear H ∧ (∀ E ∈ H, E.card = L) ∧ rich H L := by
  have hm : 0 < M := lt_of_lt_of_le (by positivity) large
  have upper (z : Test (M*L) L) :
      2*(2*cap (M*L) L)*(2*(M*L)+1) ≤ (enough (M*L) L z).card := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 8^L)
    exact (room large hl).trans (plenty large hl (Nat.le_of_lt_succ z.val.1.isLt)
      z.val.2 z.property.2 (Nat.div_le_self _ _) (Nat.mul_div_le _ _))
  obtain ⟨P,ok,hits⟩ := independent_hit near (proper (L:=L) (by omega))
    (Nat.mul_pos (by decide : 0 < 2) (cap_pos hl hm))
    (fun A => Nat.mul_le_mul_left _ (how_many A)) (few_tests (Nat.le_mul_of_pos_left L hm))
    (enough (M*L) L) upper
  refine ⟨P.image Subtype.val,?_,?_,?_⟩
  · intro A hA B hB ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hB
    by_contra! ge
    exact ne (congrArg Subtype.val (ok _ hx _ hy (mem_marks.mpr ge)))
  · intro E hE
    obtain ⟨x,_,rfl⟩ := mem_image.mp hE
    exact holes_size _
  intro j pj jl W high
  let z : Test (M*L) L := ⟨(⟨j,by omega⟩,W),pj,high⟩
  obtain ⟨E,hE,good⟩ := hits z
  have le := mem_marks.mp good
  exact ⟨E.val,mem_image_of_mem _ hE,le⟩

end
end LinearTests
end

section
namespace LinearTests
open Finset PairWitness SmallWitness BatchBarrier
open scoped Classical
noncomputable section

variable {M N L a j t : ℕ} {H : Finset (Finset (Fin N))}

def serves (H : Finset (Finset (Fin N))) (W : Finset (Fin N)) :=
  ∀ x ∈ W, ∃ E ∈ H, x ∈ E

lemma peel (hit : rich H L) (lo : 0 < j) (hi : j ≤ L) (W : Finset (Fin N)) :
    ∃ C ⊆ H, ∃ V ⊆ W, 2^j*V.card < N ∧ C.card*(L/j) ≤ W.card ∧ serves C (W \ V) := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases low : 2^j*W.card < N
    · exact ⟨∅,empty_subset _,W,Subset.refl _,low,by simp,by simp [serves]⟩
    obtain ⟨E,hE,high⟩ := hit j lo hi W (le_of_not_gt low)
    have pos := Nat.div_pos hi lo
    have ne := card_pos.mp (pos.trans_le high)
    obtain ⟨x,hx⟩ := ne
    obtain ⟨inE,inW⟩ := mem_inter.mp hx
    have lt : W \ E ⊂ W := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h inW)).2 inE⟩
    obtain ⟨C,hC,V,hV,sz,cost,good⟩ := ih _ lt
    refine ⟨insert E C,insert_subset hE hC,V,hV.trans sdiff_subset,sz,?_,?_⟩
    · apply (Nat.mul_le_mul_right _ (card_insert_le _ _)).trans
      rw [Nat.succ_mul]
      apply (Nat.add_le_add cost high).trans
      rw [inter_comm,card_sdiff_add_card_inter]
    intro y hy
    obtain ⟨inY,out⟩ := mem_sdiff.mp hy
    by_cases h : y ∈ E
    · exact ⟨E,mem_insert_self _ _,h⟩
    obtain ⟨Z,hZ,hyZ⟩ := good y (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨inY,h⟩,out⟩)
    exact ⟨Z,mem_insert_of_mem hZ,hyZ⟩

lemma one_round (lo : 0 < j) (hi : j ≤ L) (hl : 0 < L)
    (small : 2^a*N ≤ M*L) (charge : t*(L/j) ≤ N) :
    2^a*t ≤ 2*j*M := by
  have ge : L ≤ 2*j*(L/j) := by
    have h := Nat.lt_mul_div_succ L lo
    have cmp := Nat.le_mul_of_pos_right j (Nat.div_pos hi lo)
    rw [Nat.mul_succ] at h
    nlinarith
  apply Nat.le_of_mul_le_mul_right _ hl
  calc
    _ ≤ 2^a*t*(2*j*(L/j)) := Nat.mul_le_mul_left _ ge
    _ = 2*j*(2^a*(t*(L/j))) := by ring
    _ ≤ 2*j*(M*L) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ charge).trans small)
    _ = _ := by ring

def extra (H : Finset (Finset (Fin N))) := H ∪ univ.image (fun x : Fin N => ({x} : Finset _))

lemma linear_extra (ok : linear H) : linear (extra H) := by
  intro A hA B hB ne
  rcases mem_union.mp hA with a|a
  · rcases mem_union.mp hB with b|b
    · exact ok _ a _ b ne
    obtain ⟨x,_,rfl⟩ := mem_image.mp b
    exact (card_le_card inter_subset_right).trans (card_singleton x).le
  obtain ⟨x,_,rfl⟩ := mem_image.mp a
  exact (card_le_card inter_subset_left).trans (card_singleton x).le

end
end LinearTests
end

section
namespace LinearTests
open Finset PairWitness SmallWitness BatchBarrier
open scoped Classical
noncomputable section

variable {M L a j : ℕ} {H : Finset (Finset (Fin (M*L)))}

theorem cover_layers (hit : rich H L) (hl : 0 < L) (eq : j+a=L)
    (W : Finset (Fin (M*L))) (size : 2^j*W.card ≤ M*L) :
    ∃ C ⊆ extra H, serves C W ∧ 2^j*C.card ≤ 4*(j+2)*M := by
  induction a generalizing j W with
  | zero =>
    have same : j = L := by omega
    let f (x : Fin (M*L)) := ({x} : Finset _)
    have sub : W.image f ⊆ extra H := (image_mono f (subset_univ _)).trans subset_union_right
    refine ⟨W.image f,sub,fun x hx => ⟨_,mem_image_of_mem f hx,mem_singleton_self _⟩,?_⟩
    apply ((Nat.mul_le_mul_left _ card_image_le).trans size).trans
    rw [mul_comm M]
    exact Nat.mul_le_mul_right _ (by omega)
  | succ a ih =>
    have jl : j+1 ≤ L := by omega
    obtain ⟨C,hC,V,hV,sz,cost,good⟩ := peel hit (Nat.succ_pos _) jl W
    obtain ⟨D,hD,served,extraCost⟩ := ih (j:=j+1) (by omega) V sz.le
    have pay := one_round (Nat.succ_pos _) jl hl size cost
    refine ⟨C ∪ D,union_subset (hC.trans subset_union_left) hD,?_,?_⟩
    · intro x hx
      by_cases ins : x ∈ V
      · obtain ⟨E,hE,ok⟩ := served x ins
        exact ⟨E,mem_union_right _ hE,ok⟩
      obtain ⟨E,hE,ok⟩ := good x (mem_sdiff.mpr ⟨hx,ins⟩)
      exact ⟨E,mem_union_left _ hE,ok⟩
    apply (Nat.mul_le_mul_left _ (card_union_le C D)).trans
    rw [mul_add]
    rw [pow_succ] at extraCost
    nlinarith only [pay,extraCost]

structure usable (M L : ℕ) (H : Finset (Finset (Fin (M*L)))) : Prop where
  thin : linear H
  short : ∀ E ∈ H, E.card ≤ L
  dense : ∀ W : Finset (Fin (M*L)), M*L ≤ 2*W.card → ∃ E ∈ H, E ⊆ W ∧ E.card = L
  sparse : ∀ W : Finset (Fin (M*L)), 2^10*W.card ≤ M*L → ∃ C ⊆ H, serves C W ∧ 4*C.card ≤ M

theorem system (large : 2^(16*L) ≤ M) (hl : 10 ≤ L) :
    ∃ H : Finset (Finset (Fin (M*L))), usable M L H := by
  obtain ⟨H,ok,sz,hit⟩ := scales large (by omega : 4 ≤ L)
  refine ⟨extra H,linear_extra ok,?_,?_,?_⟩
  · intro E hE
    rcases mem_union.mp hE with old|new
    · exact (sz _ old).le
    obtain ⟨x,_,rfl⟩ := mem_image.mp new
    rw [card_singleton]
    omega
  · intro W high
    obtain ⟨E,hE,big⟩ := hit 1 (by decide) (by omega) W (by simpa)
    rw [Nat.div_one] at big
    have eq := eq_of_subset_of_card_le inter_subset_left ((sz E hE).le.trans big)
    exact ⟨E,mem_union_left _ hE,eq ▸ inter_subset_right,sz E hE⟩
  intro W small
  obtain ⟨C,sub,cov,low⟩ := cover_layers hit (by omega) (Nat.add_sub_of_le hl) W small
  exact ⟨C,sub,cov,by norm_num at low; omega⟩

end
end LinearTests
end

section
namespace PairWitness.Sparse
open Finset
open scoped Classical
noncomputable section

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] {k u : ℕ}

omit [DecidableEq A] [Fintype B] in
lemma events {P : A → Prop} (T : Finset B) (Q : B → A → Prop)
    (cover : ∀ a, P a → ∃ b ∈ T, Q b a) (hu : 0 < u)
    (small : ∀ b ∈ T, u*T.card*qty (Q b) ≤ Fintype.card A) :
    u*qty P ≤ Fintype.card A := by
  by_cases pos : 0 < T.card
  · have h := qty_union Q cover (n:=Fintype.card A/(u*T.card)) (fun b hb => by
      rw [Nat.le_div_iff_mul_le (Nat.mul_pos hu pos),mul_comm]
      exact small b hb)
    apply (Nat.mul_le_mul_left u h).trans
    rw [← mul_assoc]
    exact Nat.mul_div_le _ _
  · have z : qty P = 0 := by
      apply card_eq_zero.mpr
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨a,ha⟩
      obtain ⟨b,hb,_⟩ := cover a (mem_marks.mp ha)
      exact pos (card_pos.mpr ⟨b,hb⟩)
    simp [z]

lemma specified (P : B → Prop) (T : Finset A) :
    Fintype.card B^T.card*qty (fun f : A → B => ∀ i ∈ T, P (f i)) ≤
      qty P^T.card*Fintype.card (A → B) := by
  let ok := marks (fun f : A → B => ∀ i ∈ T, P (f i))
  let g : ↥ok → (↥T → ↥(marks P)) × ({i : A // i ∉ T} → B) :=
    fun v => (fun i => ⟨v.val i.val,mem_marks.mpr ((mem_marks.mp v.property) _ i.property)⟩,
      fun i => v.val i.val)
  have inj : Function.Injective g := by
    intro f h eq
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ T
    · exact congrArg (fun z => (z.1 ⟨i,hi⟩).val) eq
    · exact congrArg (fun z => z.2 ⟨i,hi⟩) eq
  have b := Fintype.card_le_of_injective g inj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,
    Fintype.card_coe,Fintype.card_subtype_compl (fun i => i ∈ T),Fintype.card_coe] at b
  apply (Nat.mul_le_mul_left _ b).trans
  rw [mul_left_comm,← pow_add,Nat.add_sub_of_le (card_le_univ T),Fintype.card_fun]
  exact le_rfl

omit [Fintype A] [Fintype B] [DecidableEq A] in
lemma ratio {n : ℕ} (k : ℕ) : k^k*n.choose k ≤ (8*n)^k := by
  by_cases hk : 0 < k
  · by_cases fit : k ≤ n
    · let d := n/k+1
      have hi : n ≤ d*k := by rw [mul_comm]; exact (Nat.lt_mul_div_succ _ hk).le
      have step : k*d ≤ 2*n := by
        unfold d
        rw [Nat.mul_succ]
        have := Nat.mul_div_le n k
        omega
      apply (Nat.mul_le_mul_left _ (SignaturePool.ratio_upper (Nat.succ_pos _) hi)).trans
      rw [← mul_pow]
      apply Nat.pow_le_pow_left
      change k*(4*d) ≤ 8*n
      nlinarith only [step]
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le fit)]
  · simp [Nat.eq_zero_of_not_pos hk]

lemma many_hits [Nonempty B] (P : B → Prop) (k : ℕ) :
    Fintype.card B^k*qty (fun f : A → B => k ≤ qty (fun i => P (f i))) ≤
      (Fintype.card A).choose k*(qty P^k*Fintype.card (A → B)) := by
  let Q (T : Finset A) (f : A → B) := ∀ i ∈ T, P (f i)
  let C := powersetCard k (univ : Finset A)
  have cov (f : A → B) (bad : k ≤ qty (fun i => P (f i))) : ∃ T ∈ C, Q T f := by
    obtain ⟨T,sub,eq⟩ := exists_subset_card_eq bad
    exact ⟨T,mem_powersetCard_univ.mpr eq,fun _ h => (mem_marks (p:=fun i => P (f i))).mp (sub h)⟩
  have le := qty_union Q cov
    (n:=qty P^k * Fintype.card (A → B) / Fintype.card B^k) (fun T ht => by
      rw [Nat.le_div_iff_mul_le (Nat.pow_pos Fintype.card_pos),mul_comm,
        ← mem_powersetCard_univ.mp ht]
      exact specified _ _)
  apply (Nat.mul_le_mul_left _ le).trans
  rw [mul_left_comm,show C.card = (Fintype.card A).choose k by rw [card_powersetCard,card_univ]]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

theorem overload [Nonempty B] (P : B → Prop) (hk : 0 < k)
    (room : u*(8*Fintype.card A)*qty P ≤ k*Fintype.card B) :
    u^k*qty (fun f : A → B => k ≤ qty (fun i => P (f i))) ≤ Fintype.card (A → B) := by
  let C := (Fintype.card A).choose k
  let M := Fintype.card (A → B)
  let T := Fintype.card B
  let W := qty (fun f : A → B => k ≤ qty (fun i => P (f i)))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=k) (Nat.mul_pos hk Fintype.card_pos : 0 < k*T))
  calc
    _ = (u^k*k^k)*(T^k*W) := by rw [mul_pow]; unfold W T; ring
    _ ≤ (u^k*k^k)*(C*(qty P^k*M)) := Nat.mul_le_mul_left _ (many_hits P k)
    _ = u^k*(k^k*C)*qty P^k*M := by ring
    _ ≤ u^k*(8*Fintype.card A)^k*qty P^k*M :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ratio k)))
    _ = (u*(8*Fintype.card A)*qty P)^k*M := by simp only [mul_pow]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left room k)

end
end PairWitness.Sparse
end

section
namespace LinearTests
open Finset PairWitness SmallWitness BatchBarrier
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] {k c h : ℕ} (N : X → Finset X)

def contained (c : ℕ) (T : Finset X) :=
  ∑ S ∈ allowed N ∅ with T ⊆ S, BatchBarrier.weight c S

lemma require_bound (c : ℕ) (T : Finset X) :
    c^T.card * contained N c T ≤ Z N c ∅ := by
  let U := (allowed N ∅).filter fun S => T ⊆ S
  let f (S : Finset X) := S \ T
  have eq (S : Finset X) (h : S ∈ U) : T ∪ f S = S := union_sdiff_of_subset (mem_filter.mp h).2
  have inj : Set.InjOn f (U : Set (Finset X)) := by
    intro S hs V hv same
    exact (eq S hs).symm.trans ((congrArg (T ∪ ·) same).trans (eq V hv))
  have sub : U.image f ⊆ allowed N ∅ := by
    intro A ha
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
    have ok := (mem_marks.mp (mem_filter.mp hs).1).1
    exact mem_marks.mpr ⟨fun x hx y hy => ok _ (sdiff_subset hx) _ (sdiff_subset hy),disjoint_empty_right _⟩
  apply le_trans _ (sum_le_sum_of_subset (f:=BatchBarrier.weight c) sub)
  rw [sum_image inj,contained,mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro S hS
  have size := card_le_card (mem_filter.mp hS).2
  have hi := card_le_univ S
  simp only [BatchBarrier.weight,f,card_sdiff_of_subset (mem_filter.mp hS).2,← pow_add]
  congr 1
  omega

variable {I : Type*} [Fintype I] (U : I → Finset X) (B : Finset (Finset X))

lemma total_bad (c : ℕ) (miss : ∀ S, separated N S →
    (∃ i, Disjoint S (U i)) ∨ ∃ T ∈ B, T ⊆ S) :
    Z N c ∅ ≤ (∑ i, Z N c (U i)) + ∑ T ∈ B, contained N c T := by
  have eq (i : I) : Z N c (U i) =
      ∑ S ∈ allowed N ∅, if Disjoint S (U i) then BatchBarrier.weight c S else 0 := by
    have h : allowed N (U i) = (allowed N ∅).filter fun S => Disjoint S (U i) := by
      ext S; simp [allowed]
    unfold Z; rw [h,sum_filter]
  simp_rw [eq,contained,sum_filter]
  rw [sum_comm, sum_comm (s:=B),← sum_add_distrib]
  apply sum_le_sum
  intro S hs
  rcases miss S (mem_marks.mp hs).1 with ⟨i,hi⟩|⟨T,hT,sub⟩
  · apply le_add_right
    apply le_trans _ (single_le_sum (f:=fun j => if Disjoint S (U j) then BatchBarrier.weight c S else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ i))
    simp [hi]
  apply le_add_left
  apply le_trans _ (single_le_sum (f:=fun T => if T ⊆ S then BatchBarrier.weight c S else 0)
    (fun _ _ => Nat.zero_le _) hT)
  simp [sub]

theorem joint [DecidableEq X] (ok : closed N) (hc : 0 < c)
    (small : ∀ x, 2*(N x).card ≤ c)
    (few : 2*Fintype.card I < 2^h) (large : ∀ i, 2*c*h ≤ (U i).card)
    (sizes : ∀ T ∈ B, T.card = k) (rare : 2*B.card < c^k) :
    ∃ S, separated N S ∧ (∀ i, ∃ x ∈ S, x ∈ U i) ∧ ∀ T ∈ B, ¬T ⊆ S := by
  by_contra! bad
  have miss (S) (sep : separated N S) :
      (∃ i, Disjoint S (U i)) ∨ ∃ T ∈ B, T ⊆ S := by
    by_cases take : ∀ i, ∃ x ∈ S, x ∈ U i
    · exact Or.inr (bad S sep take)
    push Not at take
    obtain ⟨i,hi⟩ := take
    exact Or.inl ⟨i,disjoint_left.mpr hi⟩
  have lo := total_bad N U B c miss
  have pos := z_pos N c ∅ hc
  have left : 2*(∑ i, Z N c (U i)) < Z N c ∅ := by
    have bound := sum_le_sum (s:=univ) fun i _ => decay N ok hc small _ (large i)
    rw [← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ] at bound
    apply Nat.lt_of_mul_lt_mul_left (a:=2^h)
    rw [mul_left_comm]
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 bound)
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right few pos
  have right : 2*(∑ T ∈ B, contained N c T) < Z N c ∅ := by
    have bound := sum_le_sum (s:=B) fun T hT =>
      (show c^k * contained N c T ≤ Z N c ∅ by rw [← sizes _ hT]; exact require_bound N c T)
    rw [← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at bound
    apply Nat.lt_of_mul_lt_mul_left (a:=c^k)
    rw [mul_left_comm]
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 bound)
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right rare pos
  omega

end
end LinearTests
end

section
namespace LinearTests
open Finset PairWitness SmallWitness BatchBarrier
open scoped Classical
noncomputable section

variable {N L a b k c : ℕ}

def internal (L : ℕ) (A : Holes N a) := marks (fun E : Holes N L => E.val ⊆ A.val)

lemma count_internal (L : ℕ) (A : Holes N a) : (internal L A).card = a.choose L := by
  have eq : (internal L A).image Subtype.val = powersetCard L A.val := by
    ext E
    constructor
    · intro h
      obtain ⟨F,hF,rfl⟩ := mem_image.mp h
      have good := mem_marks.mp hF
      exact mem_powersetCard.mpr ⟨good,holes_size _⟩
    intro h
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
    exact mem_image.mpr ⟨⟨E,mem_powersetCard_univ.mpr sz⟩,mem_marks.mpr sub,rfl⟩
  rw [← card_image_of_injective (internal L A) Subtype.val_injective,eq,card_powersetCard,holes_size]

def traps (N L b k : ℕ) :=
  univ.biUnion fun W : Holes N b => powersetCard k (internal L W)

lemma trap_count : (traps N L b k).card ≤ N.choose b * (b.choose L).choose k := by
  have tot : Fintype.card (Holes N b) = N.choose b := holes_exact
  rw [← tot,← card_univ]
  apply card_biUnion_le_card_mul
  intro W _
  rw [card_powersetCard,count_internal]

structure Spread (N L a b k : ℕ) (P : Finset (Holes N L)) : Prop where
  thin : ∀ E ∈ P, ∀ F ∈ P, E ≠ F → (E.val ∩ F.val).card < 2
  inside : ∀ W : Finset (Fin N), a ≤ W.card → ∃ E ∈ P, E.val ⊆ W
  growth : ∀ T ⊆ P, T.card = k → b < (T.biUnion Subtype.val).card

theorem expansion (hl : 2 ≤ L) (hb : b ≤ N) (hc : 0 < c) (small : 2*cap N L ≤ c)
    (large : 2*c*(N+2) ≤ a.choose L)
    (rare : 2*(N.choose b * (b.choose L).choose k) < c^k) :
    ∃ P, Spread N L a b k P := by
  have low : Fintype.card (Holes N a) ≤ 2^N := by
    have bd := Fintype.card_le_of_injective (Subtype.val : Holes N a → _) Subtype.val_injective
    rwa [Fintype.card_finset,Fintype.card_fin] at bd
  have few : 2*Fintype.card (Holes N a) < 2^(N+2) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 low)
    rw [pow_add,mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
  have risk := lt_of_le_of_lt (Nat.mul_le_mul_left 2 trap_count) rare
  obtain ⟨P,sep,take,avoid⟩ := joint near (internal L) (traps N L b k) (proper hl) hc
    (fun _ => (Nat.mul_le_mul_left 2 (how_many _)).trans small) few
    (fun W => (count_internal L W).symm ▸ large)
    (fun T h => by
      obtain ⟨W,_,inside⟩ := mem_biUnion.mp h
      exact (mem_powersetCard.mp inside).2) risk
  refine ⟨P,fun E he F hf ne => Nat.lt_of_not_ge (fun h => ne (sep E he F hf (mem_marks.mpr h))),?_,?_⟩
  · intro W high
    obtain ⟨V,sub,sz⟩ := exists_subset_card_eq high
    obtain ⟨E,hE,inV⟩ := take ⟨V,mem_powersetCard_univ.mpr sz⟩
    have ok := mem_marks.mp inV
    exact ⟨E,hE,ok.trans sub⟩
  intro T hT size
  by_contra! lowUnion
  obtain ⟨V,sub,_,sz⟩ := exists_subsuperset_card_eq (subset_univ _) lowUnion
    (hb.trans_eq (card_fin _).symm)
  let W : Holes N b := ⟨V,mem_powersetCard_univ.mpr sz⟩
  apply avoid T _ hT
  refine mem_biUnion.mpr ⟨W,mem_univ _,mem_powersetCard.mpr ⟨?_,size⟩⟩
  intro E hE
  exact mem_marks.mpr (fun _ hx => sub (mem_biUnion.mpr ⟨E,hE,hx⟩))

end
end LinearTests
end

section
namespace LinearTests
open Finset PairWitness SmallWitness BatchBarrier
open scoped Classical
noncomputable section

variable {x y u v L m b t N A : ℕ}

lemma ratios (steps : ∀ i < L, u*(x-i) ≤ v*(y-i)) :
    u^L*x.choose L ≤ v^L*y.choose L := by
  induction L with
  | zero => simp
  | succ k ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    have le := Nat.mul_le_mul (ih (fun i hi => steps i (by omega))) (steps k (by omega))
    rw [mul_assoc,mul_assoc (v^_),Nat.choose_succ_right_eq,Nat.choose_succ_right_eq,pow_succ,pow_succ]
    exact (show _ = (u^k*x.choose k)*(u*(x-k)) by ring).trans_le (le.trans_eq (by ring))

lemma many_big (size : N+2*L ≤ 2*A) : N.choose L ≤ 2^L*A.choose L := by
  have comp := ratios (x:=N) (y:=A) (L:=L) (u:=1) (v:=2) (fun i hi => by omega)
  simpa using comp

lemma scale_two (hm : 0 < m) (space : 3*m*b ≤ 2*A) :
    (2^(32*t)*m^(64*t))*b.choose (64*t) ≤ A.choose (64*t) := by
  have step (i : ℕ) (_ : i < 64*t) : 3*m*(b-i) ≤ 2*(A-i) := by
    by_cases le : b ≤ i
    · simp [Nat.sub_eq_zero_of_le le]
    rw [Nat.mul_sub,Nat.mul_sub]
    have := Nat.mul_le_mul_right i (by omega : 2 ≤ 3*m)
    omega
  have le := ratios step
  have high : 2^(64*t)*(2^(32*t)*m^(64*t)) ≤ (3*m)^(64*t) := by
    rw [show 64*t=2*(32*t) by ring,pow_mul 2 2,pow_mul m 2,pow_mul (3*m) 2,← mul_pow,← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) _
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(64*t))
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ high).trans le

lemma near_step (small : 2*x ≤ N) :
    N*N.choose x ≤ 2*(x+1)*N.choose (x+1) := by
  have le := Nat.mul_le_mul_left (N.choose x) (show N ≤ 2*(N-x) by omega)
  calc
    _ = N.choose x * N := mul_comm _ _
    _ ≤ N.choose x * (2*(N-x)) := le
    _ = 2*(N.choose x*(N-x)) := by ring
    _ = _ := by rw [← Nat.choose_succ_right_eq]; ring

theorem relative_cap (hl : 2 ≤ L) (small : 2*L ≤ N) :
    N^2*cap N L ≤ 4*L^4*N.choose L := by
  have next (i : ℕ) (hi : i < L) : N*N.choose i ≤ 2*L*N.choose (i+1) :=
    (near_step (by omega)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi))
  have a := next (L-2) (by omega)
  have b := next (L-2+1) (by omega)
  rw [show L-2+1+1=L by omega] at b
  calc
    _ = L.choose 2*N*(N*N.choose (L-2)) := by unfold cap; ring
    _ ≤ L^2*N*(2*L*N.choose (L-2+1)) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)) a
    _ = (L^2*(2*L))*(N*N.choose (L-2+1)) := by ring
    _ ≤ (L^2*(2*L))*(2*L*N.choose L) := Nat.mul_le_mul_left _ b
    _ = _ := by ring

end
end LinearTests
end

section
namespace LinearTests
open Finset PairWitness SmallWitness BatchBarrier
open scoped Classical
noncomputable section

variable {N A L t : ℕ}

lemma slack (ht : 0 < t) : 32*(64*t)^4 * 2^(64*t) ≤ 2^(128*t) := by
  have a : 32 ≤ 2^(5*t) := le_trans (by decide : 32 ≤ 2^5) (Nat.pow_le_pow_right (by decide) (by omega))
  have b : 64*t ≤ 2^(7*t) := by
    have x : 64 ≤ 2^(6*t) := le_trans (by decide : 64 ≤ 2^6) (Nat.pow_le_pow_right (by decide) (by omega))
    exact (Nat.mul_le_mul x Nat.lt_two_pow_self.le).trans_eq
      (by rw [← pow_add,show 6*t+t=7*t by ring])
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul a (Nat.pow_le_pow_left b 4))).trans
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem price (hl : 2 ≤ L) (small : 2*L ≤ N) (fit : N+2*L ≤ 2*A)
    (width : 32*L^4*2^L ≤ N) :
    ∃ c : ℕ, 0 < c ∧ 2*cap N L ≤ c ∧
      2*c*(N+2) ≤ A.choose L ∧ A.choose L ≤ 4*(N+2)*c := by
  have hn : 0 < N := by omega
  have pos : 0 < cap N L := Nat.mul_pos (Nat.choose_pos hl) (Nat.choose_pos (by omega))
  have le : 2*(N+2)*(2*cap N L) ≤ A.choose L := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < N^2)
    calc
      _ = 4*(N+2)*(N^2*cap N L) := by ring
      _ ≤ 4*(2*N)*(4*L^4*N.choose L) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (by omega)) (relative_cap hl small)
      _ ≤ 4*(2*N)*(4*L^4*(2^L*A.choose L)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (many_big fit))
      _ = N*(32*L^4*2^L)*A.choose L := by ring
      _ ≤ N*N*A.choose L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ width)
      _ = _ := by rw [sq]
  let c := A.choose L/(2*(N+2))
  have hc : 2*cap N L ≤ c := (Nat.le_div_iff_mul_le (by positivity : 0 < 2*(N+2))).mpr
    (by rw [mul_comm]; exact le)
  have pc : 0 < c := by omega
  refine ⟨c,pc,hc,?_,?_⟩
  · rw [show 2*c*(N+2) = 2*(N+2)*c by ring]
    exact Nat.mul_div_le _ _
  have hi : A.choose L ≤ 2*(N+2)*(c+1) := (Nat.lt_mul_div_succ _ (by positivity)).le
  apply hi.trans
  exact (Nat.mul_le_mul_left _ (show c+1 ≤ 2*c by omega)).trans_eq (by ring)

end
end LinearTests
end

section
namespace LinearTests
open Finset PairWitness SmallWitness BatchBarrier
open scoped Classical
noncomputable section

variable {N k m t c J : ℕ}

lemma saving (ht : 0 < t) (hm : 0 < m) :
    256*(8*m)^t*m*t < 2^(32*t)*m^(64*t) := by
  have h : 256 ≤ 2^(8*t) := le_trans (by decide : 256 ≤ 2^8)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have first : 256*8^t*t < 2^(32*t) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ h) Nat.lt_two_pow_self.le)
    rw [show 8=2^3 from rfl]
    simp only [← pow_mul,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  rw [mul_pow,show 256*(8^t*m^t)*m*t = (256*8^t*t)*m^(t+1) by rw [pow_succ]; ring]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right first (by positivity))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (by omega)))

lemma small_target (ht : 0 < t) (hm : 0 < m) (hk : 0 < k) (hc : 0 < c)
    (sz : N = 2*m*(k*t)) (thin : 2^(32*t)*m^(64*t)*J ≤ 4*(N+2)*c) :
    2*(8*m)^t*(8*J) < k*c := by
  have high : N+2 ≤ 4*k*m*t := by
    have h : 0 < k*m*t := by positivity
    rw [sz,show 2*m*(k*t)=2*(k*m*t) by ring,show 4*k*m*t=4*(k*m*t) by ring]; omega
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(32*t)*m^(64*t))
  calc
    _ = 2*(8*m)^t*8*(2^(32*t)*m^(64*t)*J) := by ring
    _ ≤ 2*(8*m)^t*8*(4*(4*k*m*t)*c) := Nat.mul_le_mul_left _
      (thin.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ high)))
    _ = 256*(8*m)^t*m*t*(k*c) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (saving ht hm) (by positivity)

lemma safe (ht : 0 < t) (hm : 0 < m) (hk : 0 < k) (hc : 0 < c)
    (sz : N = 2*m*(k*t)) (thin : 2^(32*t)*m^(64*t)*J ≤ 4*(N+2)*c) :
    2*(N.choose (k*t)*J.choose k) < c^k := by
  have small := small_target ht hm hk hc sz thin
  have first : N.choose (k*t) ≤ ((8*m)^t)^k := by
    rw [show 8*m=4*(2*m) by ring,← pow_mul,mul_comm t]
    exact SignaturePool.ratio_upper (by positivity) sz.le
  apply Nat.lt_of_mul_lt_mul_left (a:=k^k)
  calc
    _ = 2*(N.choose (k*t))*(k^k*J.choose k) := by ring
    _ ≤ 2^k*((8*m)^t)^k*(8*J)^k := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.le_pow hk) first) (PairWitness.Sparse.ratio k)
    _ = (2*(8*m)^t*(8*J))^k := by simp only [mul_pow]
    _ < (k*c)^k := Nat.pow_lt_pow_left small hk.ne'
    _ = k^k*c^k := mul_pow _ _ _

end
end LinearTests
end

section
namespace LinearTests
open Finset PairWitness SmallWitness BatchBarrier
open scoped Classical
noncomputable section

variable {N k m t : ℕ}

def lengthN (k m t : ℕ) := 2*m*(k*t)

theorem balanced (ht : 16 ≤ t) (hm : 0 < m) (hk : 0 < k) (size : 2^(128*t) ≤ k*m)
    (sz : N = lengthN k m t) :
    ∃ P, Spread N (64*t) (N-N/8) (k*t) k P := by
  have pos : 0 < t := by omega
  have big : 2^(128*t) ≤ N := by
    rw [sz,lengthN,show 2*m*(k*t)=k*m*(2*t) by ring]
    exact size.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have htN : 128*t ≤ N := Nat.lt_two_pow_self.le.trans big
  have more : 256*t ≤ N := by
    apply le_trans _ big
    rw [show 128*t=64*t+64*t by ring,pow_add,show 256*t=4*(64*t) by ring]
    have base : 64*t ≤ 2^(64*t) := Nat.lt_two_pow_self.le
    exact Nat.mul_le_mul (le_trans (by omega) base) base
  have width := (slack pos).trans big
  obtain ⟨c,hc,near,low,high⟩ := price (L:=64*t) (A:=N-N/8) (by omega) (by omega)
    (by omega) width
  have left : 3*m*(k*t) ≤ 2*(N-N/8) := by
    have half : N=2*(m*(k*t)) := by rw [sz,lengthN]; ring
    rw [show 3*m*(k*t)=3*(m*(k*t)) by ring]
    omega
  have bound := (scale_two (t:=t) hm left).trans high
  have few := safe pos hm hk hc sz bound
  have fits : k*t ≤ N := by rw [sz,lengthN]; exact Nat.le_mul_of_pos_left _ (by positivity)
  exact expansion (by omega) fits hc near low few

end
end LinearTests
end
