import Mathlib

/- The 5, 89 continuation is due to Lawrence Brenton and Robert R. Bruner,
On recursive solutions of a unit fraction equation, Proposition 8 and its
example (1994). See also Borwein, Borwein, Borwein and Girgensohn,
Giuga's conjecture on primality, Problem 9. Here we establish recurrent
branching, uniform return and separation of distinct maxima. -/

/-! A branching construction for Giuga sequences with prescribed entries.
The maintained Egyptian fraction segment has reciprocal sum 1 - 1/P.
Ordinary steps append P+1. A different three-step extension with
successive defects 5, 89 and 1 is available at recurrent residues. -/

open Finset Function
namespace GiugaTree

def F (x : ℕ) := x * (x+1)
def A (x : ℕ) := x * (x+5)
def B (x : ℕ) := A x * ((A x+89)/5)
def T (x : ℕ) := B x * ((B x+1)/89)

def M : ℕ := 198025
def N : ℕ := 88121125

def ready (x : ℕ) : Bool :=
  x % 2225 == 6 && x % M != 124606

def walk (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % m
  | k+1, x => walk m k (F x % m)

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && allBelow f n

lemma at_lt {f : ℕ → Bool} {m i : ℕ}
    (h : allBelow f m = true) (lt : i < m) : f i = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [allBelow,Bool.and_eq_true] at h
    by_cases hi : i = m
    · exact hi.symm ▸ h.1
    exact ih h.2 (by omega)

def valid (r x : ℕ) : Bool :=
  (A x+89) % 5 == 0 && (B x+1) % 89 == 0 && ready (walk M r (T x))

structure Slot where
  base : ℕ
  shift : ℕ
  first : ℕ
  second : ℕ

def slots : List Slot :=
  [⟨146856,114,4,2⟩, ⟨11131,48,2,2⟩, ⟨91231,24,2,6⟩, ⟨60081,60,6,6⟩,
   ⟨22256,48,6,2⟩, ⟨71206,78,2,4⟩, ⟨133506,78,4,2⟩, ⟨189131,78,2,4⟩]

def Slot.test (s : Slot) (j : ℕ) : Bool :=
  let x := s.base + M*j
  valid s.first x || valid s.second (walk N s.shift x)

def fits (x b : ℕ) := slots.any fun s => s.base == x % M && decide (s.shift ≤ b)

def search : ℕ → ℕ → Bool
  | 0, x => fits x 0
  | k+1, x => fits x (6*(k+1)) || search k (walk M 6 x)

-- The ordinary six-step action on 6 modulo 2225 uses 88 of its 89 lifts.
def accessible (t : ℕ) : Bool :=
  let x := 6+2225*t
  !ready x || (ready (walk M 6 x) && search 31 x)

lemma readyCheck : allBelow accessible 89 = true := by decide +kernel

lemma slotCheck : (slots.all fun s => decide (s.first ≤ 6) && decide (s.second ≤ 6) &&
    allBelow s.test 445) = true := by decide +kernel


lemma mod_eq {m x y : ℕ} (e : x ≡ y [MOD m]) : x % m = y % m := e

lemma iterMod {m x y : ℕ} (e : x ≡ y [MOD m]) (j : ℕ) :
    F^[j] x ≡ F^[j] y [MOD m] := by
  induction j with
  | zero => exact e
  | succ j ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    exact ih.mul (ih.add_right _)

lemma walk_eq (m j x : ℕ) : walk m j x = F^[j] x % m := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [walk,ih,iterate_succ_apply]
    exact iterMod (Nat.mod_modEq _ _) _

lemma ready_eq {x y : ℕ} (e : x ≡ y [MOD M]) : ready x = ready y := by
  have e' := e.of_dvd (show 2225 ∣ M by decide)
  unfold ready
  rw [(mod_eq e),(mod_eq e')]

lemma div_eq {m x y a : ℕ} (h : x ≡ y [MOD a*m]) : x/a ≡ y/a [MOD m] := by
  unfold Nat.ModEq
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self y,(mod_eq h)]

lemma valid_eq {x y : ℕ} (e : x ≡ y [MOD N]) (r : ℕ) :
    valid r x = valid r y := by
  have a : A x ≡ A y [MOD 5*(89*M)] := e.mul (e.add_right 5)
  have b : B x ≡ B y [MOD 89*M] :=
    (a.of_dvd (dvd_mul_left _ _)).mul (div_eq (a.add_right 89))
  have t : T x ≡ T y [MOD M] :=
    (b.of_dvd (dvd_mul_left _ _)).mul (div_eq (b.add_right 1))
  have e₁ := (a.add_right 89).of_dvd (dvd_mul_right _ _)
  have e₂ := (b.add_right 1).of_dvd (dvd_mul_right _ _)
  unfold valid
  rw [(mod_eq e₁),(mod_eq e₂),walk_eq,walk_eq,(mod_eq (iterMod t r))]

lemma residue {x a m n : ℕ} (hx : x % m = a) (hn : 0 < n) :
    ∃ t < n, x ≡ a + m*t [MOD m*n] := by
  refine ⟨x / m % n,Nat.mod_lt _ hn,?_⟩
  have eq : x = a + m * (x/m) := by rw [←hx,Nat.mod_add_div]
  conv_lhs => rw [eq]
  exact ((Nat.mod_modEq (x/m) n).symm.mul_left' m).add_left a

lemma search_eq {x y : ℕ} (e : x ≡ y [MOD M]) (j : ℕ) :
    search j x = search j y := by
  cases j with
  | zero => simp only [search,fits,(mod_eq e)]
  | succ j => simp only [search,fits,(mod_eq e),walk_eq,(mod_eq (iterMod e 6))]

lemma ready_step {x : ℕ} (hx : ready x = true) :
    ready (F^[6] x) = true ∧ search 31 x = true := by
  have h : x % 2225=6 := by
    have u := hx
    simp only [ready,Bool.and_eq_true,beq_iff_eq] at u
    exact u.1
  obtain ⟨t,lt,e⟩ := residue (n := 89) h (by decide)
  have a := at_lt readyCheck lt
  change x ≡ 6 + 2225*t [MOD M] at e
  simp only [accessible,←ready_eq e,hx,Bool.not_true,Bool.false_or,Bool.and_eq_true,
    walk_eq,←(mod_eq (iterMod e 6)),←search_eq e] at a
  rw [←ready_eq (Nat.mod_modEq (F^[6] x) M)]
  exact a

def Available (x k : ℕ) := ∃ j ≤ k, ∃ r ≤ 6, valid r (F^[j] x) = true

lemma at_slot {x k : ℕ} (h : fits x k = true) : Available x k := by
  obtain ⟨s,hs,p⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq,decide_eq_true_eq] at p
  have hcheck := List.all_eq_true.mp slotCheck s hs
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hcheck
  have base : x % M = s.base := p.1.symm
  obtain ⟨j,lt,e⟩ := residue (n := 445) base (by decide)
  change x ≡ s.base + M*j [MOD N] at e
  have ok := at_lt hcheck.2 lt
  rw [Slot.test] at ok
  simp only [Bool.or_eq_true] at ok
  rcases ok with a|b
  · exact ⟨0,Nat.zero_le _,s.first,hcheck.1.1,(valid_eq e _).trans a⟩
  refine ⟨s.shift,p.2,s.second,hcheck.1.2,?_⟩
  rw [walk_eq] at b
  exact (valid_eq ((iterMod e s.shift).trans (Nat.mod_modEq _ _).symm) _).trans b

lemma reach {k x : ℕ} (h : search k x = true) : Available x (6*k) := by
  induction k generalizing x with
  | zero => exact at_slot h
  | succ k ih =>
    rw [search,Bool.or_eq_true] at h
    rcases h with h|h
    · exact at_slot h
    rw [walk_eq,search_eq (Nat.mod_modEq _ _)] at h
    obtain ⟨j,hj,r,hr,h⟩ := ih h
    exact ⟨j+6,by omega,r,hr,by rw [iterate_add_apply];exact h⟩

def Alive (x : ℕ) := ∃ j < 6, ready (F^[j] x) = true

lemma alive_ready {x : ℕ} (h : ready x = true) : Alive x := ⟨0,by decide,h⟩

lemma alive_next {x : ℕ} (h : Alive x) : Alive (F x) := by
  obtain ⟨j,hj,e⟩ := h
  cases j with
  | zero => exact ⟨5,by decide,(ready_step e).1⟩
  | succ j => exact ⟨j,by omega,by rw [← iterate_succ_apply];exact e⟩

lemma alive_steps {x : ℕ} (h : Alive x) (k : ℕ) : Alive (F^[k] x) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [iterate_succ_apply'];exact alive_next ih

lemma available {x : ℕ} (h : Alive x) : Available x 191 := by
  obtain ⟨j,hj,e⟩ := h
  obtain ⟨k,hk,r,hr,z⟩ := reach (ready_step e).2
  exact ⟨k+j,by omega,r,hr,by rw [iterate_add_apply];exact z⟩

/-! The segment invariant includes a gap, so closing with P−1 or extending
with a new denominator never creates a repeat. -/
def Prefix (c k P : ℕ) : Prop :=
  42 ≤ P ∧ ∃ S : Finset ℕ, S.card = k ∧ (∏ x ∈ S, x) = P ∧
    (∀ x ∈ S, 1 < x ∧ c * x + 1 < P) ∧
    (∑ x ∈ S, (x : ℚ)⁻¹) = 1 - (c : ℚ) / P

lemma initial : Prefix 1 3 42 := by
  refine ⟨le_rfl,{2,3,7},by decide,by decide,by decide,?_⟩
  norm_num

lemma extend {c d P k z : ℕ} (h : Prefix c k P)
    (hz : 1 < z) (hd : d < P) (e : c * z = P + d) :
    Prefix d (k+1) (P*z) := by
  obtain ⟨hp,S,hk,prod,gap,sum⟩ := h
  have gt (x : ℕ) (hx : x ∈ S) : x < z := by
    have gx := (gap x hx).2
    by_contra! l
    have := Nat.mul_le_mul_left c l
    omega
  have fresh : z ∉ S := fun iz => lt_irrefl _ (gt _ iz)
  refine ⟨hp.trans (Nat.le_mul_of_pos_right _ (by omega)),insert z S,
    by rw [card_insert_of_notMem fresh,hk],by rw [prod_insert fresh,prod,mul_comm],?_,?_⟩
  · have lim : d * z + 1 < P*z := by
      have := Nat.mul_le_mul_right z hd
      rw [Nat.succ_mul] at this
      omega
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact ⟨hz,lim⟩
    exact ⟨(gap x h).1,by have := Nat.mul_le_mul_left d (gt x h).le;omega⟩
  · rw [sum_insert fresh,sum,Nat.cast_mul]
    have p0 : (P : ℚ) ≠ 0 := by positivity
    have z0 : (z : ℚ) ≠ 0 := by positivity
    have eq : (c : ℚ)*z = P+(d:ℚ) := by exact_mod_cast e
    field_simp
    linarith

lemma ordinary {P k : ℕ} (h : Prefix 1 k P) (t : ℕ) :
    Prefix 1 (k+t) (F^[t] P) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [iterate_succ_apply', Nat.add_succ]
    have := ih.1
    exact extend ih (by omega) (by omega) (one_mul _)

lemma triple {P k r : ℕ} (h : Prefix 1 k P) (hv : valid r P = true) :
    Prefix 1 (k+3) (T P) ∧ Alive (F^[r] (T P)) := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq,walk_eq,ready_eq (Nat.mod_modEq _ _)] at hv
  have hp := h.1
  have ha : Prefix 5 (k+1) (A P) := extend h (by omega) (by omega) (one_mul _)
  have la : 178 ≤ A P := by unfold A;nlinarith
  have hb : Prefix 89 (k+2) (B P) :=
    extend ha (by omega) (by omega) (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hv.1.1))
  have lb : A P ≤ B P := Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨extend hb (by omega) (by omega) (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hv.1.2)),
    alive_ready hv.2⟩

lemma close {P k : ℕ} (h : Prefix 1 k P) :
    ∃ S : Finset ℕ, S.card = k+1 ∧ (∀ x ∈ S, 1 < x ∧ x ≤ P-1) ∧
      (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = 1 ∧ P-1 ∈ S := by
  obtain ⟨hp,S,hk,prod,gap,sum⟩ := h
  simp only [one_mul,Nat.cast_one] at gap sum
  have fresh : P-1 ∉ S := by intro h;have := gap _ h;omega
  refine ⟨insert (P-1) S,by rw [card_insert_of_notMem fresh,hk],?_,?_,mem_insert_self _ _⟩
  · intro x hx
    rcases mem_insert.mp hx with eq|h
    · omega
    have := gap x h
    omega
  · rw [sum_insert fresh,prod_insert fresh,sum,← Nat.cast_prod,prod]
    have p0 : (P : ℚ) ≠ 0 := by positivity
    have z0 : ((P-1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show P-1 ≠ 0 by omega)
    have eq : ((P-1 : ℕ) : ℚ) + 1 = P := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ P)
    field_simp
    linarith

/-! Quantitative separation. We compare products after the same number of
extensions. Even if two distinct parents branch at different times, all
descendants remain separated by a factor of at least eight. -/

lemma F_ge (x : ℕ) : x ≤ F x := Nat.le_mul_of_pos_right _ (by omega)

lemma steps_ge (x k : ℕ) : x ≤ F^[k] x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [iterate_succ_apply'];exact ih.trans (F_ge _)

lemma growth {x : ℕ} (h : 42 ≤ x) (k : ℕ) :
    x^(2^k) ≤ F^[k] x ∧ 2 * F^[k] x ≤ (2*x)^(2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply',pow_succ, pow_mul,pow_mul]
    have hx := h.trans (steps_ge x k)
    constructor
    · have e := Nat.pow_le_pow_left ih.1 2
      unfold F at *
      nlinarith
    · have e := Nat.pow_le_pow_left ih.2 2
      unfold F at *
      nlinarith

lemma triple_size {x : ℕ} (h : 42 ≤ x) :
    x^8 ≤ 4450*T x ∧ 89*T x ≤ 6*x^8 := by
  have a : x^2 ≤ A x := by unfold A;nlinarith
  have a' : A x + 89 ≤ 2*x^2 := by unfold A;nlinarith
  have al : 1764 ≤ A x := by nlinarith
  have b : (A x)^2 ≤ 5 * B x := by
    have l : A x ≤ 5*((A x+89)/5) := by omega
    unfold B
    nlinarith
  have b' : 5 * B x ≤ (2*x^2)^2 := by
    have l : 5*((A x+89)/5) ≤ 2*x^2 := by omega
    rw [sq]
    unfold B
    rw [←mul_assoc,mul_comm 5,mul_assoc]
    exact Nat.mul_le_mul (by omega) l
  have bl : 176 ≤ B x := by nlinarith
  have t : (B x)^2 ≤ 178 * T x := by
    have l : B x ≤ 178*((B x+1)/89) := by omega
    unfold T
    nlinarith
  have t' : 89 * T x ≤ B x * (B x+1) := by
    have l : 89*((B x+1)/89) ≤ B x+1 := by omega
    unfold T
    nlinarith
  constructor
  · have l : x^4 ≤ 5*B x := by
      convert (Nat.pow_le_pow_left a 2).trans b using 1; ring
    have := Nat.pow_le_pow_left l 2
    nlinarith
  · have l : B x ≤ x^4 := by nlinarith
    have := Nat.pow_le_pow_left l 2
    nlinarith

def Apart (x y : ℕ) : Prop := 8*x ≤ y

lemma Apart.steps {x y : ℕ} (h : Apart x y) (k : ℕ) :
    Apart (F^[k] x) (F^[k] y) := by
  unfold Apart at *
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [iterate_succ_apply',iterate_succ_apply',F,F,←mul_assoc]
    exact Nat.mul_le_mul ih (by omega)

lemma faster {x : ℕ} (hx : 42 ≤ x) : Apart (T x) (F^[3] x) := by
  have h : x^8 ≤ F^[3] x := (growth hx 3).1
  have := (triple_size hx).2
  unfold Apart
  omega

lemma slower {x y : ℕ} (hx : 42 ≤ x) (h : Apart x y) :
    Apart (F^[3] x) (T y) := by
  unfold Apart at *
  have u : 2 * F^[3] x ≤ (2*x)^8 := (growth hx 3).2
  have v := (triple_size (by omega : 42 ≤ y)).1
  have p := Nat.pow_le_pow_left h 8
  rw [mul_pow] at p u
  norm_num only [Nat.reducePow] at u p
  omega

def Node (k x : ℕ) : Prop := Prefix 1 k x ∧ Alive x ∧ 2*x ≤ 2^(2^k)

/-- Each product is at most the ordinary child and dominates every child
of a sufficiently smaller parent. -/
def Link (p q : ℕ) : Prop :=
  q ≤ F^[200] p ∧ ∀ x : ℕ, 42 ≤ x → Apart x p → Apart (F^[200] x) q

lemma newNode {k p q : ℕ} (hp : Node k p) (e : Link p q)
    (hq : Prefix 1 (k+200) q) (a : Alive q) : Node (k+200) q := by
  refine ⟨hq,a,?_⟩
  rw [pow_add,pow_mul]
  exact (Nat.mul_le_mul_left 2 e.1).trans
    (((growth hp.1.1 200).2).trans (Nat.pow_le_pow_left hp.2.2 _))

lemma stretch (x j : ℕ) (h : j ≤ 197) :
    F^[200] x = F^[197-j] (F^[3] (F^[j] x)) := by
  rw [←iterate_add_apply,←iterate_add_apply,show 197-j+3+j=200 by omega]

lemma fork {k p : ℕ} (hp : Node k p) :
    ∃ q, Node (k+200) q ∧ Link p q ∧ Apart q (F^[200] p) := by
  obtain ⟨j,hj,r,hr,h⟩ := available hp.2.1
  obtain ⟨b,a⟩ := triple (ordinary hp.1 j) h
  let q := F^[197-j] (T (F^[j] p))
  have hq : Prefix 1 (k+200) q := by
    have := ordinary b (197-j)
    rwa [show k+j+3+(197-j)=k+200 by omega] at this
  have aq : Alive q := by
    have := alive_steps a (197-j-r)
    rwa [←iterate_add_apply,show 197-j-r+r=197-j by omega] at this
  have small : Apart q (F^[200] p) := by
    rw [stretch _ j (by omega)]
    exact (faster (hp.1.1.trans (steps_ge p j))).steps _
  have link : Link p q := by
    refine ⟨by unfold Apart at small;omega,?_⟩
    intro x hx l
    rw [stretch _ j (by omega)]
    exact (slower (hx.trans (steps_ge x j)) (l.steps j)).steps _
  exact ⟨q,newNode hp link hq aq,link,small⟩

lemma usual {k p : ℕ} (hp : Node k p) :
    Node (k+200) (F^[200] p) ∧ Link p (F^[200] p) := by
  have e : Link p (F^[200] p) := ⟨le_rfl,fun _ _ h => h.steps _⟩
  exact ⟨newNode hp e (ordinary hp.1 _) (alive_steps hp.2.1 _),e⟩

lemma link_apart {x y a b : ℕ} (hx : 42 ≤ x) (ha : Link x a) (hb : Link y b)
    (h : Apart x y) : Apart a b := (Nat.mul_le_mul_left 8 ha.1).trans (hb.2 _ hx h)

def Spaced (U : Finset ℕ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Apart x y ∨ Apart y x

lemma pair_spaced {x y : ℕ} (h : Apart x y) : Spaced {x,y} := by
  intro a ha b hb n
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    first | contradiction | exact Or.inl h | exact Or.inr h

lemma children {k p : ℕ} (hp : Node k p) :
    ∃ V : Finset ℕ, V.card = 2 ∧ Spaced V ∧ ∀ q ∈ V, Node (k+200) q ∧ Link p q := by
  obtain ⟨q,hq,e,a⟩ := fork hp
  have ne : q ≠ F^[200] p := by have := hq.1.1;unfold Apart at a;omega
  refine ⟨{q,F^[200] p},card_pair ne,pair_spaced a,?_⟩
  intro x hx
  rcases mem_insert.mp hx with h|h
  · rw [h]
    exact ⟨hq,e⟩
  · rw [mem_singleton.mp h]
    exact usual hp

lemma expand {k : ℕ} {U : Finset ℕ} (sp : Spaced U) (good : ∀ p ∈ U, Node k p) :
    ∃ W : Finset ℕ, W.card = U.card * 2 ∧ Spaced W ∧ ∀ q ∈ W, Node (k+200) q := by
  classical
  choose! V size space step using fun p h => children (good p h)
  have diff {x y a b : ℕ} (hx : x ∈ U) (hy : y ∈ U) (n : x ≠ y)
      (ha : a ∈ V x) (hb : b ∈ V y) : Apart a b ∨ Apart b a :=
    (sp _ hx _ hy n).imp
      (link_apart (good _ hx).1.1 (step _ hx _ ha).2 (step _ hy _ hb).2)
      (link_apart (good _ hy).1.1 (step _ hy _ hb).2 (step _ hx _ ha).2)
  have disj : (U : Set ℕ).PairwiseDisjoint V := by
    intro x hx y hy n
    apply disjoint_left.mpr
    intro z hz hz'
    have := diff hx hy n hz hz'
    have lo := (step _ hx _ hz).1.1.1
    unfold Apart at this
    omega
  refine ⟨U.biUnion V,?_,?_,?_⟩
  · rw [card_biUnion disj,sum_congr rfl size,sum_const,smul_eq_mul]
  · intro a ha b hb h
    obtain ⟨x,hx,ha⟩ := mem_biUnion.mp ha
    obtain ⟨y,hy,hb⟩ := mem_biUnion.mp hb
    by_cases e : x = y
    · subst y
      exact space x hx _ ha _ hb h
    exact diff hx hy e ha hb
  · intro a ha
    obtain ⟨x,hx,ha⟩ := mem_biUnion.mp ha
    exact (step _ hx _ ha).1

lemma levels (s r : ℕ) :
    ∃ U : Finset ℕ, U.card = 2^r ∧ Spaced U ∧ ∀ x ∈ U, Node (s+200*r+3) x := by
  induction r with
  | zero =>
    have base : Alive 42 := by
      refine ⟨5,by decide,?_⟩
      rw [←ready_eq (Nat.mod_modEq _ _),← walk_eq]
      decide
    refine ⟨{F^[s] 42},by simp,by simp [Spaced],?_⟩
    intro p hp
    rw [mem_singleton.mp hp,show s+200*0+3=3+s by omega]
    refine ⟨ordinary initial s,alive_steps base s,?_⟩
    rw [pow_add,pow_mul]
    exact (growth (le_refl 42) s).2.trans
      (Nat.pow_le_pow_left (by decide : 2*42 ≤ 2^2^3) _)
  | succ r ih =>
    obtain ⟨U,card,sp,good⟩ := ih
    obtain ⟨V,hv,sv,gv⟩ := expand sp good
    rw [show s+200*r.succ+3=s+200*r+3+200 by omega,pow_succ]
    exact ⟨V,by rw [hv,card],sv,gv⟩

end GiugaTree

open GiugaTree in
/-- At every length at least four, exponentially many different integers
are realized as the largest term of a value-one Giuga sequence of that
exact length, with a uniform height bound. -/
theorem Conjectures.PaperProblems.GiugaDistinctMaxima : (by
  classical
  exact
    ∀ k : ℕ, ∃ U : Finset ℕ, U.card = 2^(k/200) ∧
      ∀ x ∈ U, 2 ≤ x ∧ x ≤ 2^(2^(k+3)) ∧ ∃ S : Finset ℕ, S.card = k+4 ∧
        (∀ y ∈ S, 1 < y ∧ y ≤ x) ∧
        (∑ y ∈ S, (y : ℚ)⁻¹) - (∏ y ∈ S, (y : ℚ))⁻¹ = 1 ∧ x ∈ S) := by
  intro k
  obtain ⟨V,hv,_,g⟩ := levels (k % 200) (k/200)
  rw [Nat.mod_add_div] at g
  refine ⟨V.image (·-1),?_,?_⟩
  · rw [←hv,card_image_iff]
    intro a ha b hb h
    have ea := (g _ ha).1.1
    have eb := (g _ hb).1.1
    change a-1=b-1 at h
    omega
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨node,_,bound⟩ := g _ hp
    have := node.1
    exact ⟨by omega,by omega,close node⟩
