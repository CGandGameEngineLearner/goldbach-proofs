import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Sum

section
namespace ProperList
open Finset

private lemma first_terms (x n : ℕ) : (x+n+1)*x^n ≤ (x+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ x n,pow_succ (x+1) (n+1)]
    calc
      _ ≤ (x+(n+1)+1)*(x^n*x)+(n+1)*x^n := Nat.le_add_right _ _
      _ = (x+n+1)*x^n*(x+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

lemma miss_half {c : ℕ} (hc : 0 < c) : 2*(c-1)^c ≤ c^c := by
  cases c with
  | zero => omega
  | succ x =>
    rw [Nat.succ_sub_one,pow_succ x,mul_left_comm]
    calc
      _ = (x+x)*x^x := by ring
      _ ≤ (x+x+1)*x^x := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ _ := first_terms x x

lemma miss_times {c a t : ℕ} (hc : 0 < c) (h : c*t ≤ a) :
    2^t*(c-1)^a ≤ c^a := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,pow_add c,← mul_assoc,pow_mul,pow_mul c,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (miss_half hc) _)
    (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

variable {V J I : Type*} [Fintype V] [Fintype J]

lemma count_avoiding [DecidableEq V] (R : Finset V) (j : J) (bad : Finset (V → J))
    (avoid : ∀ f ∈ bad, ∀ x ∈ R, f x ≠ j) :
    bad.card ≤ (Fintype.card J-1)^R.card *
      Fintype.card J^(Fintype.card V-R.card) := by
  classical
  let g : ↥bad → (↥R → {y : J // y ≠ j}) × ({x : V // x ∉ R} → J) :=
    fun f => (fun x => ⟨f.val x.val,avoid f.val f.property x.val x.property⟩,
      fun x => f.val x.val)
  have inj : Function.Injective g := by
    intro f h eq
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ R
    · exact congrArg (fun v => (v.1 (⟨x,hx⟩ : ↥R)).val) eq
    · exact congrArg (fun v => v.2 (⟨x,hx⟩ : {x : V // x ∉ R})) eq
  have u := Fintype.card_le_of_injective g inj
  have neq : Fintype.card {y : J // y ≠ j} = Fintype.card J-1 := by
    rw [Fintype.card_subtype_compl (fun y => y = j),Fintype.card_subtype_eq]
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,neq,
    Fintype.card_subtype_compl (fun x => x ∈ R),Fintype.card_coe] at u
  exact u

theorem simultaneous [Fintype I] [Nonempty J] (sets : I → Finset V)
    (t a : ℕ) (size : Fintype.card J*t ≤ a)
    (few : Fintype.card I*Fintype.card J < 2^t) :
    ∃ paint : V → J, ∀ i, a ≤ (sets i).card →
      ∀ j, ∃ x ∈ sets i, paint x = j := by
  classical
  let c := Fintype.card J
  let b := c^Fintype.card V
  have hc : 0 < c := Fintype.card_pos
  have hb : 0 < b := Nat.pow_pos hc
  let bad := fun q : I × J => (univ : Finset (V → J)).filter fun f =>
    a ≤ (sets q.1).card ∧ ∀ x ∈ sets q.1, f x ≠ q.2
  have small (q : I × J) (_ : q ∈ (univ : Finset (I × J))) :
      (bad q).card ≤ b/2^t := by
    apply (Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide))).mpr
    rw [mul_comm]
    by_cases ne : (bad q).Nonempty
    · obtain ⟨f,hf⟩ := ne
      have lo := (mem_filter.mp hf).2.1
      have bd := count_avoiding (sets q.1) q.2 (bad q) (fun _ h => (mem_filter.mp h).2.2)
      let n := (sets q.1).card
      calc
        _ ≤ 2^t*((c-1)^n*c^(Fintype.card V-n)) := Nat.mul_le_mul_left _ bd
        _ = (2^t*(c-1)^n)*c^(Fintype.card V-n) := (mul_assoc _ _ _).symm
        _ ≤ c^n * c^(Fintype.card V-n) := Nat.mul_le_mul_right _ (miss_times hc (size.trans lo))
        _ = b := by rw [← pow_add,Nat.add_sub_of_le (card_le_univ _)]
    · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,mul_zero]
      exact Nat.zero_le _
  have union : (univ.biUnion bad).card < (univ : Finset (V → J)).card := by
    apply lt_of_le_of_lt (card_biUnion_le_card_mul univ bad _ small)
    rw [card_univ,Fintype.card_prod,card_univ,Fintype.card_fun]
    apply Nat.lt_of_mul_lt_mul_right (a := 2^t)
    rw [mul_assoc]
    calc
      _ ≤ (Fintype.card I*c)*b := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ < 2^t*b := Nat.mul_lt_mul_of_pos_right few hb
      _ = b*2^t := mul_comm _ _
  obtain ⟨f,_,good⟩ := exists_mem_notMem_of_card_lt_card union
  refine ⟨f,fun i hi j => ?_⟩
  by_contra! skip
  exact good (mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨mem_univ _,hi,skip⟩⟩)

end ProperList
end

section
namespace SignaturePool
open Finset

variable {A C V : Type*} [DecidableEq V] [DecidableEq C]

private lemma best_colour (I : Finset A) (B : Finset C) (ne : B.Nonempty)
    (target : A → C) (mu : C → ℚ) (w : A → ℚ)
    (valid : ∀ i ∈ I, target i ∈ B) (nonneg : ∀ c ∈ B, 0 ≤ mu c)
    (mass : ∑ c ∈ B, mu c ≤ 1) (positive : ∀ i ∈ I, 0 ≤ w i) :
    ∃ c ∈ B, ∑ i ∈ I, mu (target i)*w i ≤
      ∑ i ∈ I, if target i = c then w i else 0 := by
  let score := fun c => ∑ i ∈ I, if target i = c then w i else 0
  obtain ⟨a,ha,best⟩ := exists_max_image B score ne
  have pos : 0 ≤ score a := by
    apply sum_nonneg
    intro i hi
    split
    · exact positive _ hi
    exact le_rfl
  refine ⟨a,ha,?_⟩
  calc
    _ = ∑ c ∈ B, mu c*score c := by
      simp only [score,mul_sum,mul_ite,mul_zero]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [sum_ite_eq,ite_eq_left (valid _ hi)]
    _ ≤ ∑ c ∈ B, mu c*score a :=
      sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (best c hc) (nonneg c hc)
    _ ≤ score a := by rw [← sum_mul]; exact mul_le_of_le_one_left pos mass

def risk (edges : A → Finset V) (target : A → C) (mu : C → ℚ) (U : Finset V)
    (i : A) : ℚ :=
  (1 - mu (target i)) ^ (U ∩ edges i).card

private lemma advance (edges : A → Finset V) (B : Finset C) (ne : B.Nonempty)
    (target : A → C) (mu : C → ℚ) (I : Finset A) (U : Finset V)
    (x : V) (hx : x ∉ U) (valid : ∀ i ∈ I, target i ∈ B)
    (nonneg : ∀ c ∈ B, 0 ≤ mu c) (bound : ∀ c ∈ B, mu c ≤ 1)
    (mass : ∑ c ∈ B, mu c ≤ 1) :
    ∃ c ∈ B, (∑ i ∈ I with ¬ (x ∈ edges i ∧ target i = c), risk edges target mu U i) ≤
      ∑ i ∈ I, risk edges target mu (insert x U) i := by
  let r := risk edges target mu U
  let w := fun i => if x ∈ edges i then r i else 0
  have positive (i) (hi : i ∈ I) : 0 ≤ w i := by
    unfold w
    split
    · exact pow_nonneg (sub_nonneg.mpr (bound _ (valid _ hi))) _
    exact le_rfl
  obtain ⟨c,hc,improve⟩ := best_colour I B ne target mu w valid nonneg mass positive
  have full : (∑ i ∈ I, risk edges target mu (insert x U) i) =
      (∑ i ∈ I, r i) - ∑ i ∈ I, mu (target i)*w i := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hit : x ∈ edges i
    · have inter : insert x U ∩ edges i = insert x (U ∩ edges i) := by
        ext y
        by_cases eq : y = x
        · subst y; simp [hit]
        simp [eq]
      have miss : x ∉ U ∩ edges i := fun h => hx (mem_inter.mp h).1
      unfold w r risk
      rw [inter,card_insert_of_notMem miss,pow_succ,ite_eq_left hit]
      ring
    · have inter : insert x U ∩ edges i = U ∩ edges i := by
        ext y
        by_cases eq : y = x
        · subst y; simp [hit]
        simp [eq]
      simp only [w,r,risk,hit,inter,ite_false,mul_zero,sub_zero]
  refine ⟨c,hc,?_⟩
  rw [full]
  apply le_trans _ (sub_le_sub_left improve (∑ i ∈ I, r i))
  rw [sum_filter,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  by_cases a : x ∈ edges i <;> by_cases b : target i = c <;> simp [a,b,w,r]

theorem assign (edges : A → Finset V) (target : A → C) (mu : C → ℚ)
    (B : Finset C) (ne : B.Nonempty)
    (nonneg : ∀ c ∈ B, 0 ≤ mu c) (bound : ∀ c ∈ B, mu c ≤ 1)
    (mass : ∑ c ∈ B, mu c ≤ 1)
    (U : Finset V) (I : Finset A) (valid : ∀ i ∈ I, target i ∈ B)
    (small : ∑ i ∈ I, risk edges target mu U i < 1) :
    ∃ f : V → C, ∀ i ∈ I, ∃ v ∈ U ∩ edges i, f v = target i := by
  classical
  induction U using Finset.induction_on generalizing I with
  | empty =>
    obtain ⟨c,_⟩ := ne
    refine ⟨fun _ => c,fun i hi => ?_⟩
    have p : (1 : ℚ) ≤ I.card := by exact_mod_cast card_pos.mpr (show I.Nonempty from ⟨i,hi⟩)
    simp only [risk,empty_inter,card_empty,pow_zero,sum_const,nsmul_eq_mul,mul_one] at small
    exact (not_lt_of_ge p small).elim
  | @insert x U hx ih =>
    obtain ⟨c,_,decrease⟩ := advance edges B ne target mu I U x hx valid nonneg bound mass
    obtain ⟨f,hf⟩ := ih _ (fun i hi => valid i (mem_filter.mp hi).1)
      (lt_of_le_of_lt decrease small)
    refine ⟨fun y => if y = x then c else f y,fun i hi => ?_⟩
    by_cases hit : x ∈ edges i ∧ target i = c
    · exact ⟨x,mem_inter.mpr ⟨mem_insert_self _ _,hit.1⟩,by simp [hit.2]⟩
    obtain ⟨y,hy,eq⟩ := hf i (mem_filter.mpr ⟨hi,hit⟩)
    obtain ⟨inU,e⟩ := mem_inter.mp hy
    have neq : y ≠ x := fun h => hx (h ▸ inU)
    exact ⟨y,mem_inter.mpr ⟨mem_insert_of_mem inU,e⟩,by simpa only [ite_eq_right neq] using eq⟩

end SignaturePool
end

section
namespace SignaturePool
open Finset

def part (t : ℕ) : ℚ := 1 / ((t+1:ℕ)*(t+2:ℕ) : ℕ)

lemma part_pos (t : ℕ) : 0 < part t := by
  unfold part
  positivity

lemma part_sum (n : ℕ) : ∑ i ∈ range n, part i < 1 := by
  let u := fun j : ℕ => -(1 / ((j:ℚ)+1))
  have eq (i : ℕ) : part i = u (i+1)-u i := by
    unfold u part
    push_cast
    rw [show (i:ℚ)+1+1=i+2 by ring]
    field_simp
    ring
  simp_rw [eq]
  rw [sum_range_sub]
  simp only [u,Nat.cast_zero,zero_add,div_one,sub_neg_eq_add]
  have h : 0 < (1:ℚ)/(n+1) := by positivity
  linarith

abbrev Ticket (H : Type*) := Σ _ : ℕ, H

variable {H : Type*} (M : ℕ → Finset H)

def denom (t : ℕ) := (t+1)*(t+2)*max 1 (M t).card

def weight (z : Ticket H) : ℚ := 1 / (denom M z.1 : ℚ)

def palette (n : ℕ) : Finset (Ticket H) := (range n).sigma M

lemma denom_pos (t : ℕ) : 0 < denom M t :=
  Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    (lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _))

lemma weight_pos (z : Ticket H) : 0 < weight M z :=
  one_div_pos.mpr (by exact_mod_cast denom_pos M z.1)

lemma weight_le (z : Ticket H) : weight M z ≤ 1 := by
  have h : (1:ℚ) ≤ (denom M z.1 : ℚ) := by
    exact_mod_cast (show 1 ≤ denom M z.1 from denom_pos M z.1)
  exact (one_div_le_one_div_of_le (by decide : (0:ℚ) < 1) h).trans (by norm_num)

lemma weight_sum (n : ℕ) : ∑ z ∈ palette M n, weight M z ≤ 1 := by
  rw [palette,sum_sigma]
  refine le_trans ?_ (part_sum n).le
  apply sum_le_sum
  intro t _
  simp only [weight,denom,part,sum_const,nsmul_eq_mul,Nat.cast_mul]
  have h : ((M t).card : ℚ) ≤ (max 1 (M t).card : ℕ) := by
    exact_mod_cast le_max_right (1 : ℕ) (M t).card
  have p : (0:ℚ) < (max 1 (M t).card : ℕ) :=
    lt_of_lt_of_le (by decide : (0:ℚ) < 1) (by exact_mod_cast le_max_left (1:ℕ) (M t).card)
  field_simp
  exact h

lemma reduce_half {d t a : ℕ} (hd : 0 < d) (bound : d*t ≤ a) :
    (1-1/(d:ℚ))^a ≤ 1/2^t := by
  have pos : (0 : ℚ) < d := by exact_mod_cast hd
  have eq : 1 - 1/(d:ℚ) = (↑(d-1):ℚ)/d := by
    rw [Nat.cast_sub hd,Nat.cast_one]
    field_simp
  rw [eq,div_pow,div_le_div_iff₀ (by positivity) (by positivity),mul_comm,one_mul]
  exact_mod_cast ProperList.miss_times hd bound

lemma local_risk {I V : Type*} [DecidableEq V]
    (edges : I → Finset V) (target : I → Ticket H) (U : Finset V) (s : Finset I)
    (t r : ℕ) (layer : ∀ i ∈ s, (target i).1 = t) (few : s.card ≤ 2^r)
    (space : ∀ i ∈ s, denom M t*(r+2*t+3) ≤ (U ∩ edges i).card) :
    ∑ i ∈ s, risk edges target (weight M) U i ≤ part t := by
  have h (i) (hi : i ∈ s) : risk edges target (weight M) U i ≤
      (1:ℚ)/2^(r+2*t+3) := by
    rw [risk,weight,layer i hi]
    exact reduce_half (denom_pos M _) (space i hi)
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  unfold part
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have ht : t+1 ≤ 2^t := Nat.lt_two_pow_self
  have ht' : t+2 ≤ 2^(t+1) := Nat.lt_two_pow_self
  have z : s.card * ((t+1)*(t+2)) ≤ 2^(r+2*t+3) := by
    apply (Nat.mul_le_mul few (Nat.mul_le_mul ht ht')).trans
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast z

end SignaturePool
end

section
namespace SignaturePool
open Finset
noncomputable section

variable {Y H : Type*} [DecidableEq Y] {D V : Finset Y} {x y : Y} {u t n T p : ℕ}

def choices (u : ℕ) (D : Finset Y) (x y : Y) : Finset (Finset Y) :=
  (((D.erase x).erase y).powersetCard (u-2)).image (fun s => insert x (insert y s))

private lemma avoid {s : Finset Y} (h : s ∈ ((D.erase x).erase y).powersetCard (u-2)) :
    x ∉ s ∧ y ∉ s := by
  have sub := (mem_powersetCard.mp h).1
  exact ⟨fun a => (mem_erase.mp (mem_erase.mp (sub a)).2).1 rfl,
    fun a => (mem_erase.mp (sub a)).1 rfl⟩

lemma choices_size (hx : x ∈ D) (hy : y ∈ D) (ne : x ≠ y) :
    (choices u D x y).card = (D.card-2).choose (u-2) := by
  have undo (s) (hs : s ∈ ((D.erase x).erase y).powersetCard (u-2)) :
      ((insert x (insert y s)).erase x).erase y = s := by
    obtain ⟨a,b⟩ := avoid hs
    rw [erase_insert (by simp [ne,a]),erase_insert b]
  unfold choices
  rw [card_image_of_injOn,card_powersetCard,card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hy⟩),
    card_erase_of_mem hx,Nat.sub_sub]
  intro a ha b hb eq
  exact (undo _ ha).symm.trans ((congrArg (fun s : Finset Y => (s.erase x).erase y) eq).trans
    (undo _ hb))

lemma choice_valid (lo : 2 ≤ u) (hx : x ∈ D) (hy : y ∈ D) (ne : x ≠ y)
    {s : Finset Y} (mem : s ∈ choices u D x y) :
    s ⊆ D ∧ s.card = u ∧ x ∈ s ∧ y ∈ s := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp mem
  obtain ⟨f,g⟩ := avoid ha
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp ha
  refine ⟨insert_subset hx (insert_subset hy
    (sub.trans ((erase_subset _ _).trans (erase_subset _ _)))),?_,mem_insert_self _ _,
    mem_insert_of_mem (mem_insert_self _ _)⟩
  rw [card_insert_of_notMem (by simp [ne,f]),card_insert_of_notMem g]
  omega

abbrev Request (Y H : Type*) := Finset Y × Y × Y × H

def layer (V : Finset Y) (M : ℕ → Finset H) (T t : ℕ) : Finset (Request Y H) := by
  classical
  exact (V.powersetCard t ×ˢ (V ×ˢ (V ×ˢ M t))).filter fun z =>
    T ≤ t ∧ z.2.1 ∈ z.1 ∧ z.2.2.1 ∈ z.1 ∧ z.2.1 ≠ z.2.2.1

lemma in_layer {M : ℕ → Finset H} {h : H} :
    (D,x,y,h) ∈ layer V M T t ↔ D ⊆ V ∧ D.card = t ∧ h ∈ M t ∧
      T ≤ t ∧ x ∈ D ∧ y ∈ D ∧ x ≠ y := by
  classical
  simp only [layer,mem_filter,mem_product,mem_powersetCard]
  exact ⟨fun z => ⟨z.1.1.1,z.1.1.2,z.1.2.2.2,z.2⟩,
    fun z => ⟨⟨⟨z.1,z.2.1⟩,z.1 z.2.2.2.2.1,z.1 z.2.2.2.2.2.1,z.2.2.1⟩,z.2.2.2⟩⟩

def exponent (p t c : ℕ) := p*t+p+p+c

lemma layer_size (hv : V.card ≤ 2^p) (M : ℕ → Finset H) (T t : ℕ) :
    (layer V M T t).card ≤ 2^exponent p t (M t).card := by
  classical
  unfold layer
  apply (card_filter_le _ _).trans
  rw [card_product,card_product,card_product,card_powersetCard]
  have a := (Nat.choose_le_pow V.card t).trans (Nat.pow_le_pow_left hv _)
  apply (Nat.mul_le_mul a (Nat.mul_le_mul hv (Nat.mul_le_mul hv Nat.lt_two_pow_self.le))).trans
  unfold exponent
  rw [pow_add,pow_add,pow_add,pow_mul]
  exact le_of_eq (by ring)

abbrev All (Y H : Type*) := Σ _ : ℕ, Request Y H

def offer (u : ℕ) (i : All Y H) := choices u i.2.1 i.2.2.1 i.2.2.2.1

def desired (i : All Y H) : Ticket H := ⟨i.1,i.2.2.2.2⟩

def enough (M : ℕ → Finset H) (u p t : ℕ) : Prop :=
  denom M t * (exponent p t (M t).card+2*t+3) ≤ (t-2).choose (u-2)

def serves (V : Finset Y) (M : ℕ → Finset H) (u T n : ℕ) (L : Finset Y → H) : Prop :=
  ∀ t, T ≤ t → t < n → ∀ D ⊆ V, D.card = t → ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
    ∀ h ∈ M t, ∃ s ⊆ D, s.card = u ∧ x ∈ s ∧ y ∈ s ∧ L s = h

theorem sheet {M : ℕ → Finset H} (hv : V.card ≤ 2^p) (lo : 2 ≤ u)
    (ne : (palette M n).Nonempty) (capacity : ∀ t, T ≤ t → t < n → enough M u p t) :
    ∃ L, serves V M u T n L := by
  classical
  let I : Finset (All Y H) := (range n).sigma (layer V M T)
  have valid (i : All Y H) (hi : i ∈ I) : desired i ∈ palette M n := by
    rcases i with ⟨t,D,x,y,h⟩
    obtain ⟨ht,mem⟩ := mem_sigma.mp hi
    exact mem_sigma.mpr ⟨ht,(in_layer.mp mem).2.2.1⟩
  have small : (∑ i ∈ I, risk (offer u) desired (weight M) V.powerset i) < 1 := by
    apply lt_of_le_of_lt _ (part_sum n)
    unfold I
    rw [sum_sigma]
    apply sum_le_sum
    intro t ht
    have localOK := local_risk M (offer u) desired V.powerset
      ((layer V M T t).image (fun r => (⟨t,r⟩ : All Y H))) t
      (exponent p t (M t).card)
    rw [← sum_image (g := fun r => (⟨t,r⟩ : All Y H)) (f := risk (offer u) desired
      (weight M) V.powerset) (by intro a _ b _ eq; exact congrArg (fun r : All Y H => r.2) eq)]
    apply localOK
    · intro z hz
      obtain ⟨a,_,rfl⟩ := mem_image.mp hz
      rfl
    · exact card_image_le.trans (layer_size hv M T t)
    · intro z hz
      obtain ⟨⟨D,x,y,h⟩,ha,rfl⟩ := mem_image.mp hz
      obtain ⟨sub,sz,_,le,hx,hy,e⟩ := in_layer.mp ha
      change _ ≤ (V.powerset ∩ choices u D x y).card
      have subV : choices u D x y ⊆ V.powerset := fun _ k =>
        mem_powerset.mpr ((choice_valid lo hx hy e k).1.trans sub)
      rw [inter_eq_right.mpr subV,choices_size hx hy e,sz]
      exact capacity t le (mem_range.mp ht)
  obtain ⟨f,hit⟩ := assign (offer u) desired (weight M) (palette M n) ne
    (fun z _ => (weight_pos M z).le) (fun z _ => weight_le M z) (weight_sum M n)
    V.powerset I valid small
  refine ⟨fun s => (f s).2,fun t lt hi D sub sz x hx y hy diff h ok => ?_⟩
  have mem : (⟨t,D,x,y,h⟩ : All Y H) ∈ I := mem_sigma.mpr
    ⟨mem_range.mpr hi,in_layer.mpr ⟨sub,sz,ok,lt,hx,hy,diff⟩⟩
  obtain ⟨s,a,eq⟩ := hit _ mem
  obtain ⟨ss,cs,xs,ys⟩ := choice_valid lo hx hy diff (mem_inter.mp a).2
  exact ⟨s,ss,cs,xs,ys,congrArg (fun b : Ticket H => b.2) eq⟩

end
end SignaturePool
end

section
namespace SignaturePool
open Finset
noncomputable section

variable {X Y H : Type*}

theorem transversal [DecidableEq Y] {S : Finset X} {V : Finset Y} {f : X → Y}
    (sub : V ⊆ S.image f) :
    ∃ T ⊆ S, T.image f = V ∧ T.card = V.card := by
  classical
  have ex (v : ↥V) : ∃ x ∈ S, f x = v.val := mem_image.mp (sub v.property)
  choose g hg eq using ex
  let T := V.attach.image g
  have ss : T ⊆ S := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact hg _
  have all : T.image f = V := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,ht,rfl⟩ := mem_image.mp hy
      obtain ⟨v,_,rfl⟩ := mem_image.mp ht
      rw [eq]
      exact v.property
    · intro hy
      let v : ↥V := ⟨y,hy⟩
      exact mem_image.mpr ⟨g v,mem_image_of_mem _ (mem_attach _ v),eq v⟩
  exact ⟨T,ss,all,le_antisymm (card_image_le.trans card_attach.le)
    (all ▸ (card_image_le : (T.image f).card ≤ T.card))⟩

structure Pools (X H : Type*) where
  ok : H → X → Bool
  menu : ℕ → Finset H

namespace Pools

variable [DecidableEq H] (D : Pools X H)
  {S U R : Finset X} {T t j i n : ℕ} {x y : X} {h : H}

def fits (S : Finset X) (h : H) := ∀ x ∈ S, D.ok h x = true

def covers : Prop :=
  ∀ t, 0 < t → ∀ S : Finset X, S.card ≤ t → (∃ h, D.fits S h) →
    ∃ h ∈ D.menu t, D.fits S h

def bag (i : ℕ) := (range (i+1)).biUnion D.menu

def word (i : ℕ) (x : X) := (D.bag i).filter (fun h => D.ok h x = true)

def words (S : Finset X) (i : ℕ) := S.image (D.word i)

lemma mem_bag (hx : h ∈ D.menu i) : h ∈ D.bag i :=
  mem_biUnion.mpr ⟨i,mem_range.mpr (Nat.lt_succ_self _),hx⟩

lemma bag_up (le : i ≤ j) : D.bag i ⊆ D.bag j := by
  intro a ha
  obtain ⟨b,hb,h⟩ := mem_biUnion.mp ha
  exact mem_biUnion.mpr ⟨b,mem_range.mpr ((mem_range.mp hb).trans_le (Nat.succ_le_succ le)),h⟩

lemma shrink (le : i ≤ j) (x : X) : D.word j x ∩ D.bag i = D.word i x := by
  ext a
  simp only [word,mem_inter,mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨D.bag_up le h.1,h.2⟩,h.1⟩⟩

lemma word_down (le : i ≤ j) (he : D.word j x = D.word j y) : D.word i x = D.word i y := by
  rw [← D.shrink le x,← D.shrink le y,he]

lemma count_up (S : Finset X) (le : i ≤ j) : (D.words S i).card ≤ (D.words S j).card := by
  have eq : (D.words S j).image (fun v => v ∩ D.bag i) = D.words S i := by
    simp only [words,image_image,Function.comp_def,D.shrink le]
  rw [← eq]
  exact card_image_le

lemma word_alphabet (S : Finset X) (i : ℕ) : D.words S i ⊆ (D.bag i).powerset := by
  intro z hz
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  exact mem_powerset.mpr (filter_subset _ _)

lemma word_transfer (keys : D.words S i ⊆ D.words U i)
    (mem : h ∈ D.menu i) (good : D.fits U h) : D.fits S h := by
  intro x hx
  obtain ⟨y,hy,eq⟩ := mem_image.mp (keys (mem_image_of_mem _ hx))
  have w : h ∈ D.word i x := eq ▸ (show h ∈ D.word i y from
    mem_filter.mpr ⟨D.mem_bag mem,good y hy⟩)
  exact (mem_filter.mp w).2

theorem cross (ht : (D.words S T).card > T) :
    ∃ t, T < t ∧ t ≤ S.card ∧ (D.words S t).card = t := by
  have ex : ∃ t, T ≤ t ∧ (D.words S t).card ≤ t :=
    ⟨S.card,le_trans (le_of_lt ht) card_image_le,card_image_le⟩
  let t := Nat.find ex
  obtain ⟨lo,hi⟩ := Nat.find_spec ex
  have lt : T < t := by
    change T ≤ t at lo
    change (D.words S t).card ≤ t at hi
    exact lt_of_le_of_ne lo fun eq => (not_lt_of_ge (eq.symm ▸ hi)) ht
  have prev : t-1 < (D.words S (t-1)).card :=
    lt_of_not_ge fun bad => Nat.find_min ex (show t-1 < t by omega) ⟨by omega,bad⟩
  have cnt := D.count_up S (Nat.sub_le t 1)
  exact ⟨t,lt,Nat.find_min' ex ⟨le_trans ht.le card_image_le,card_image_le⟩,
    le_antisymm hi (by omega)⟩

def splits (T : ℕ) (R : Finset X) (i : ℕ) :=
  T ≤ i ∧ Set.InjOn (D.word i) ↑R

def first (T : ℕ) (R : Finset X) : ℕ := by
  classical
  exact if ex : ∃ i, D.splits T R i then Nat.find ex else T

theorem pin (lo : 1 < R.card) (ht : D.splits T R t) :
    ∃ i, T ≤ i ∧ i ≤ t ∧ Set.InjOn (D.word i) ↑R ∧
      ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧
        ∀ U ⊆ R, x ∈ U → y ∈ U → D.first T U = i := by
  classical
  have ex : ∃ i, D.splits T R i := ⟨t,ht⟩
  let i := Nat.find ex
  have h : D.splits T R i := Nat.find_spec ex
  have pair : ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ (T < i → D.word (i-1) x = D.word (i-1) y) := by
    by_cases b : T < i
    · by_contra no
      apply Nat.find_min ex (show i-1 < i by omega)
      refine ⟨by omega,?_⟩
      intro x hx y hy eq
      exact Classical.byContradiction fun ne => no ⟨x,hx,y,hy,ne,fun _ => eq⟩
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp lo
    exact ⟨x,hx,y,hy,ne,fun a => (b a).elim⟩
  obtain ⟨x,hx,y,hy,ne,belong⟩ := pair
  refine ⟨i,h.1,Nat.find_min' ex ht,h.2,x,hx,y,hy,ne,fun U sub ux uy => ?_⟩
  have small : D.splits T U i := ⟨h.1,h.2.mono fun _ hm => sub hm⟩
  have witness : ∃ j, D.splits T U j := ⟨i,small⟩
  rw [first,dite_eq_left witness]
  apply le_antisymm (Nat.find_min' witness small)
  by_contra! bad
  have found := Nat.find_spec witness
  exact ne (found.2 ux uy (D.word_down (show Nat.find witness ≤ i-1 by omega)
    (belong (found.1.trans_lt bad))))

end Pools
end
end SignaturePool
end

section
namespace SignaturePool.Pools
open Finset
noncomputable section
variable {X H : Type*} (D : Pools X H) {u T i t : ℕ} {S R U : Finset X}

structure Picks (u T : ℕ) (L : Finset X → H) : Prop where
  consistent : ∀ S, (∃ h, D.fits S h) → D.fits S (L S)
  long : ∀ S, (∃ h, D.fits S h) → T < S.card →
    ∃ U ⊆ S, (U.card = u ∨ U.card = T) ∧ D.fits S (L U)

theorem Picks.compress {L : Finset X → H} (pick : D.Picks u T L)
    (le : u ≤ T) (feas : ∃ h, D.fits S h) :
    ∃ U ⊆ S, U.card ≤ T ∧ D.fits S (L U) := by
  rcases le_or_gt S.card T with short|big
  · exact ⟨S,Subset.rfl,short,pick.consistent S feas⟩
  obtain ⟨U,sub,sz,ok⟩ := pick.long S feas big
  exact ⟨U,sub,sz.elim (fun e => e.trans_le le) Eq.le,ok⟩

lemma on_subset (feas : ∃ h, D.fits S h) (sub : U ⊆ S) : ∃ h, D.fits U h := by
  obtain ⟨h,fit⟩ := feas
  exact ⟨h,fun x hx => fit x (sub hx)⟩

variable [DecidableEq H]

def book (u T : ℕ) (F : ℕ → Finset (Finset H) → H) :=
  ∀ i, serves (D.bag i).powerset D.menu u (max T i) (2^(D.bag i).card+2) (F i)

def readAt (T : ℕ) (F : ℕ → Finset (Finset H) → H) (U : Finset X) :=
  F (D.first T U) (D.words U (D.first T U))

theorem bind [Nonempty H] (cv : D.covers) (lo : 2 ≤ u)
    (cap : ∀ i t, i ≤ t → T ≤ t → enough D.menu u (D.bag i).card t) :
    ∃ F, D.book u T F := by
  obtain ⟨a⟩ := ‹Nonempty H›
  obtain ⟨b,hb,_⟩ := cv 1 (by decide) ∅ (by simp) ⟨a,by simp [fits]⟩
  apply Classical.axiomOfChoice
  intro i
  refine sheet (card_powerset _).le lo ⟨⟨1,b⟩,mem_sigma.mpr ⟨mem_range.mpr (Nat.succ_lt_succ (Nat.succ_pos _)),hb⟩⟩ ?_
  intro t le _
  exact cap i t (le_trans (le_max_right _ _) le) (le_trans (le_max_left _ _) le)

lemma pinned_subset {x : X} (inj : Set.InjOn (D.word i) ↑R) (sub : U ⊆ R)
    (hx : x ∈ R) (mem : D.word i x ∈ D.words U i) : x ∈ U := by
  obtain ⟨z,hz,eq⟩ := mem_image.mp mem
  exact (inj (sub hz) hx eq) ▸ hz

theorem read_large {F : ℕ → Finset (Finset H) → H} (works : D.book u T F)
    (cv : D.covers) (pos : 0 < T) (feas : ∃ h, D.fits S h) (lt : T < (D.words S T).card) :
    ∃ U ⊆ S, U.card = u ∧ D.fits S (D.readAt T F U) := by
  obtain ⟨t,ht,_,eq⟩ := D.cross lt
  obtain ⟨R,sub,same,cnt⟩ := transversal (S := S) (f := D.word t)
    (V := D.words S t) Subset.rfl
  have cs := cnt.trans eq
  have inj : Set.InjOn (D.word t) ↑R := card_image_iff.mp ((congrArg Finset.card same).trans cnt.symm)
  obtain ⟨i,_,it,uniq,x,hx,y,hy,ne,force⟩ :=
    D.pin (R := R) (by omega) (T := T) (t := t) ⟨ht.le,inj⟩
  obtain ⟨h,hm,fit⟩ := cv t (by omega) R cs.le (D.on_subset feas sub)
  have all := D.word_transfer (S := S) (U := R) (i := t) (le_of_eq same.symm)
    hm fit
  have size : (D.words R i).card = t := (card_image_of_injOn uniq).trans cs
  have small := card_le_card (D.word_alphabet R i)
  rw [size,card_powerset] at small
  obtain ⟨s,ss,sc,ax,ay,goal⟩ := works i t (max_le ht.le it) (by omega)
    _ (D.word_alphabet R i) size _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
    (fun he => ne (uniq hx hy he)) h hm
  obtain ⟨U,su,suEq,suC⟩ := transversal (S := R) (f := D.word i) ss
  have we : D.words U i = s := suEq
  have f := force U su (D.pinned_subset uniq su hx (we.symm ▸ ax))
    (D.pinned_subset uniq su hy (we.symm ▸ ay))
  refine ⟨U,su.trans sub,suC.trans sc,?_⟩
  rwa [readAt,f,we,goal]

lemma pad (le : (D.words S T).card ≤ T) (size : T ≤ S.card) :
    ∃ U ⊆ S, U.card = T ∧ D.words S T ⊆ D.words U T := by
  obtain ⟨R,sub,same,cnt⟩ := transversal (S := S) (f := D.word T)
    (V := D.words S T) Subset.rfl
  obtain ⟨U,su,us,sz⟩ := exists_subsuperset_card_eq sub (cnt.trans_le le) size
  exact ⟨U,us,sz,same ▸ (image_mono (D.word T) su)⟩

theorem select [Nonempty H] (cv : D.covers) (lo : 2 ≤ u) (short : u < T)
    (cap : ∀ i t, i ≤ t → T ≤ t → enough D.menu u (D.bag i).card t) :
    ∃ L, D.Picks u T L := by
  classical
  obtain ⟨F,works⟩ := D.bind cv lo cap
  let code := D.readAt T F
  have ex (U : Finset X) : ∃ h, ((∃ a, D.fits U a) → D.fits U h) ∧
      (U.card = u → D.fits U (code U) → h = code U) ∧
      (U.card = T → (∃ a, D.fits U a) → h ∈ D.menu T) := by
    by_cases size : U.card = T
    · by_cases feas : ∃ a, D.fits U a
      · obtain ⟨h,mem,good⟩ := cv T (by omega) U size.le feas
        exact ⟨h,fun _ => good,fun _ => by omega,fun _ _ => mem⟩
      exact ⟨code U,fun f => (feas f).elim,fun _ _ => rfl,fun _ f => (feas f).elim⟩
    by_cases fit : D.fits U (code U)
    · exact ⟨code U,fun _ => fit,fun _ _ => rfl,fun eq => (size eq).elim⟩
    by_cases feas : ∃ a, D.fits U a
    · exact ⟨feas.choose,fun _ => feas.choose_spec,fun _ g => (fit g).elim,
        fun eq => (size eq).elim⟩
    exact ⟨code U,fun f => (feas f).elim,fun _ _ => rfl,fun eq => (size eq).elim⟩
  choose L good big small using ex
  refine ⟨L,good,fun S feas size => ?_⟩
  rcases le_or_gt (D.words S T).card T with le|lt
  · obtain ⟨U,sub,sz,keys⟩ := D.pad le size.le
    have existsU := D.on_subset feas sub
    exact ⟨U,sub,.inr sz,D.word_transfer keys (small U sz existsU) (good U existsU)⟩
  obtain ⟨U,sub,sz,hit⟩ := D.read_large works cv (by omega) feas lt
  refine ⟨U,sub,.inl sz,?_⟩
  rw [big U sz (fun x hx => hit x (sub hx))]
  exact hit

end
end SignaturePool.Pools
end

section
namespace SignaturePool
open Finset

lemma ratio_lower {w n k : ℕ} (hw : 1 ≤ w) (le : w*k ≤ n) : w^k ≤ n.choose k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ] at le
    cases n with
    | zero => omega
    | succ n =>
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
      rw [← Nat.add_one_mul_choose_eq,pow_succ,mul_assoc,mul_comm (w^k)]
      exact Nat.mul_le_mul (by rw [Nat.mul_succ]; exact le) (ih (by omega))

private lemma gap (x m : ℕ) :
    (x+1)^(m+1) ≤ (x+1)*x^m+m*(x+1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = x*(x+1)^(m+1)+(x+1)^(m+1) := by rw [pow_succ _ (m+1)]; ring
      _ ≤ x*((x+1)*x^m+m*(x+1)^m)+(x+1)^(m+1) := by gcongr
      _ = (x+1)*x^(m+1)+(m+1)*(x+1)^(m+1)-m*(x+1)^m := by
        apply Eq.symm
        apply Nat.sub_eq_of_eq_add
        ring
      _ ≤ _ := Nat.sub_le _ _

lemma factor_two (d : ℕ) : (2*d+1)^d ≤ 2*(2*d)^d := by
  have l := gap (2*d) d
  rw [pow_succ] at l
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d)
  change (d+1)*_ ≤ (d+1)*_
  nlinarith only [l,Nat.zero_le ((2*d)^d)]

lemma ratio_upper {d n r : ℕ} (hd : 0 < d) (le : n ≤ d*r) :
    n.choose r ≤ (4*d)^r := by
  refine (Nat.choose_le_choose r le).trans ?_
  have lo : r ≤ d*r := by nlinarith
  have term : (2*d)^(d*r-r)*(d*r).choose r ≤ (1+2*d)^(d*r) := by
    rw [add_pow]
    have h := single_le_sum (s := range (d*r+1))
      (f := fun m => (1:ℕ)^m*(2*d)^(d*r-m)*↑((d*r).choose m))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le lo))
    simpa only [one_pow,one_mul,Nat.cast_id] using h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := d*r-r) (show 0 < 2*d by omega))
  apply term.trans
  rw [add_comm 1,pow_mul]
  apply (Nat.pow_le_pow_left (factor_two d) r).trans
  rw [mul_pow,← pow_mul,show 4*d = 2*(2*d) by ring,mul_pow 2 (2*d) r,
    ← mul_assoc, mul_comm ((2*d)^(d*r-r)) (2^r),mul_assoc,
    ← pow_add,Nat.sub_add_cancel lo]

end SignaturePool
end

section
namespace SignaturePool
open Finset
variable {r k d b i t u w : ℕ} {H X : Type*}

lemma pow_lift {a c : ℕ} (hw : 4 ≤ w) (le : a ≤ 2*(c-1)) (pos : 0 < c) :
    2^a*w ≤ w^c := by
  calc
    _ ≤ 2^(2*(c-1))*w := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)
    _ = 4^(c-1)*w := by rw [pow_mul]; rfl
    _ ≤ w^(c-1)*w := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw _)
    _ = w^c := by rw [← pow_succ,Nat.sub_add_cancel pos]

lemma time_bound (hd : 0 < d) (hw : 4 ≤ w) (size : t ≤ 1024*d*w) :
    t+2 ≤ w^(8*d) := by
  have one : 1 ≤ d*w := Nat.mul_pos hd (by omega)
  calc
    _ ≤ 2048*d*w := by rw [mul_assoc] at size ⊢; omega
    _ ≤ 2048*2^d*w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
    _ = 2^(11+d)*w := by rw [pow_add]; rfl
    _ ≤ _ := pow_lift hw (by omega) (by omega)

lemma base_bound (hb : 0 < b) (hk : k ≤ 2^b) (hw : 4 ≤ w) :
    4*(1+1024*b*w*k) ≤ w^(9*b) := by
  have le := Nat.mul_le_mul (Nat.lt_two_pow_self (n := b)).le hk
  have big := Nat.mul_le_mul_right w le
  have pos : 0 < 2^b*2^b*w := by positivity
  calc
    _ = 4+4096*(b*k*w) := by ring
    _ ≤ 8192*(2^b*2^b*w) := by omega
    _ = 2^(13+2*b)*w := by rw [pow_add,two_mul,pow_add,← mul_assoc 8192]; rfl
    _ ≤ _ := pow_lift hw (by omega) (by omega)

lemma menu_bound (hb : 0 < b) (hk : k ≤ 2^b) (hw : 4 ≤ w)
    (size : t ≤ 1024*(r*b)*w) :
    (r+k*t).choose r ≤ w^(9*(r*b)) := by
  have num : r+k*t ≤ (1+1024*b*w*k)*r := by
    calc
      _ ≤ r+k*(1024*(r*b)*w) := Nat.add_le_add_left (Nat.mul_le_mul_left k size) r
      _ = _ := by ring
  refine (ratio_upper (by omega : 0 < 1+1024*b*w*k) num).trans ?_
  rw [show 9*(r*b)=9*b*r by ring,pow_mul]
  exact Nat.pow_le_pow_left (base_bound hb hk hw) _

lemma capacity {M : ℕ → Finset H} {p : ℕ}
    (hd : 0 < d) (hw : 4 ≤ w) (lo : 64*d ≤ u) (wc : w*u ≤ t)
    (ct : t+2 ≤ w^(8*d)) (cm : (M t).card ≤ w^(9*d)) (cp : p ≤ w^(17*d)) :
    enough M u p t := by
  have pos : 0 < w := by omega
  have ct1 : t+1 ≤ w^(8*d) := by omega
  have ct0 : t ≤ w^(8*d) := by omega
  have den : denom M t ≤ w^(25*d) := by
    unfold denom
    rw [show 25*d=8*d+8*d+9*d by omega,pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul ct1 ct) (max_le (Nat.one_le_pow _ _ pos) cm)
  have pt : p*t ≤ w^(25*d) := by
    rw [show 25*d=17*d+8*d by omega,pow_add]
    exact Nat.mul_le_mul cp ct0
  have p1 : p ≤ w^(25*d) := cp.trans (Nat.pow_le_pow_right pos (by omega))
  have q1 : (M t).card ≤ w^(25*d) := cm.trans (Nat.pow_le_pow_right pos (by omega))
  have t1 : t+2 ≤ w^(25*d) := ct.trans (Nat.pow_le_pow_right pos (by omega))
  have rem : exponent p t (M t).card+2*t+3 ≤ w^(28*d) := by
    have eight : 8 ≤ w^(3*d) := (show 8 ≤ 4^3 by decide).trans
      ((Nat.pow_le_pow_left hw 3).trans (Nat.pow_le_pow_right pos (by omega)))
    rw [show 28*d=3*d+25*d by omega,pow_add]
    exact le_trans (by unfold exponent; omega) (Nat.mul_le_mul_right _ eight)
  have le : w*(u-2) ≤ t-2 := by rw [Nat.mul_sub]; omega
  unfold enough
  apply (Nat.mul_le_mul den rem).trans
  rw [← pow_add]
  exact (Nat.pow_le_pow_right pos (by omega)).trans (ratio_lower pos le)

namespace Pools
variable [DecidableEq H] (D : Pools X H)

lemma sufficient (hr : 0 < r) (hb : 0 < b) (hk : k ≤ 2^b)
    (counts : ∀ j, (D.menu j).card ≤ (r+k*j).choose r)
    (lo : 64*(r*b) ≤ u) (hi : u ≤ 512*(r*b))
    (it : i ≤ t) (sz : 4*u ≤ t) :
    enough D.menu u (D.bag i).card t := by
  let w := t/u
  have hd := Nat.mul_pos hr hb
  have pu : 0 < u := by omega
  have hw : 4 ≤ w := (Nat.le_div_iff_mul_le pu).mpr sz
  have big : t ≤ 1024*(r*b)*w := by
    calc
      _ ≤ u*(w+1) := (Nat.lt_mul_div_succ t pu).le
      _ ≤ 512*(r*b)*(2*w) := Nat.mul_le_mul hi (by omega)
      _ = _ := by ring
  have ct := time_bound hd hw big
  have cm (j) (hj : j ≤ t) : (D.menu j).card ≤ w^(9*(r*b)) :=
    (counts j).trans (menu_bound hb hk hw (hj.trans big))
  refine capacity hd hw lo (Nat.div_mul_le_self t u) ct (cm t le_rfl) ?_
  apply (card_biUnion_le_card_mul _ D.menu _ (fun j hj =>
    cm j (le_trans (Nat.le_of_lt_succ (mem_range.mp hj)) it))).trans
  rw [card_range,show 17*(r*b)=8*(r*b)+9*(r*b) by omega,pow_add]
  exact Nat.mul_le_mul_right _ (by omega)

theorem polynomial [Nonempty H] (cv : D.covers)
    (hr : 0 < r) (hb : 0 < b) (hk : k ≤ 2^b)
    (counts : ∀ j, (D.menu j).card ≤ (r+k*j).choose r)
    (lo : 64*(r*b) ≤ u) (hi : u ≤ 512*(r*b)) :
    ∃ L, D.Picks u (4*u) L := by
  have hd := Nat.mul_pos hr hb
  exact D.select cv (by omega) (by omega) fun _ _ =>
    D.sufficient hr hb hk counts lo hi

end Pools
end SignaturePool
end

theorem Conjectures.SampleCompression.TwoLengthProperPoolSelection :
  (by
  classical
  exact ∀ (X H : Type) [Nonempty H] (ok : H → X → Bool) (menu : ℕ → Finset H)
    (r b k u : ℕ),
    let fits := fun (S : Finset X) h => ∀ x ∈ S, ok h x = true
    (∀ t, 0 < t → ∀ S : Finset X, S.card ≤ t → (∃ h, fits S h) →
      ∃ h ∈ menu t, fits S h) →
    0 < r → 0 < b → k ≤ 2^b → (∀ j, (menu j).card ≤ (r+k*j).choose r) →
    64*(r*b) ≤ u → u ≤ 512*(r*b) →
    ∃ L : Finset X → H, (∀ S, (∃ h, fits S h) → fits S (L S)) ∧
      ∀ S, (∃ h, fits S h) → 4*u < S.card →
        ∃ U ⊆ S, (U.card = u ∨ U.card = 4*u) ∧ fits S (L U)) := by
  classical
  intro X H _ ok menu r b k u fits cv hr hb hk count lo hi
  let D : SignaturePool.Pools X H := ⟨ok,menu⟩
  obtain ⟨L,h⟩ := SignaturePool.Pools.polynomial D cv hr hb hk count lo hi
  exact ⟨L,h.consistent,h.long⟩
