import Mathlib
import Conjectures.Oeis.A085044.Layers

/- SPDX-License-Identifier: Apache-2.0 -/

/- KnobPool -/

namespace Winter.Knob
open Finset

abbrev Setpoint := Layer → ℕ

def legal (u : Setpoint) : Prop :=
  (∀ i j : Layer, i ≠ j → u i = 0 ∨ u j = 0) ∧
  ∀ i : Layer, fac i (1+u i) ∣ bank i

def mid (u : Setpoint) : ℚ := ratio 0 (u 0) * 3
def edge (d : Bool) (u : Setpoint) : ℚ :=
  (ratio (left d) (u (left d)) * ratio (right d) (u (right d))) * 2^2

def Pool (n : ℕ) (x : ℚ) (y : Bool → ℚ) : Prop :=
  ∃ u : Fin n → Setpoint, (∀ a, legal (u a)) ∧
    (∏ a, mid (u a)) = x ∧ ∀ d, (∏ a, edge d (u a)) = y d

theorem from_pool {A : Type} [Fintype A] {n : ℕ} {x : ℚ} {y : Bool → ℚ}
    (h : Fintype.card A = n) (u : A → Setpoint)
    (valid : ∀ a, legal (u a)) (cx : (∏ a, mid (u a)) = x)
    (ex : ∀ d, (∏ a, edge d (u a)) = y d) : Pool n x y := by
  let e : Fin n ≃ A := Fintype.equivOfCardEq ((Fintype.card_fin n).trans h.symm)
  refine ⟨fun a => u (e a),fun a => valid (e a),?_,fun d => ?_⟩
  · exact (e.prod_comp (fun b => mid (u b))).trans cx
  · exact (e.prod_comp (fun b => edge d (u b))).trans (ex d)

variable {n m : ℕ} {x w : ℚ} {y v : Bool → ℚ}

theorem single (u : Setpoint) (hu : legal u) (cx : mid u = x)
    (ex : ∀ d, edge d u = y d) : Pool 1 x y := by
  refine ⟨fun _ => u,fun _ => hu,?_,fun d => ?_⟩
  · simpa using cx
  · simpa using ex d

theorem Pool.join (a : Pool n x y) (b : Pool m w v) :
    Pool (n+m) (x*w) (fun d => y d*v d) := by
  obtain ⟨u,hu,c,e⟩ := a
  obtain ⟨t,ht,f,g⟩ := b
  apply from_pool (A := Fin n ⊕ Fin m) (by simp) (Sum.elim u t)
  · rintro (i|j)
    · exact hu i
    · exact ht j
  · rw [Fintype.prod_sum_type]
    exact congrArg₂ (· * ·) c f
  · intro d
    rw [Fintype.prod_sum_type]
    exact congrArg₂ (· * ·) (e d) (g d)

theorem Pool.copies (a : Pool n x y) (k : ℕ) :
    Pool (k*n) (x^k) (fun d => (y d)^k) := by
  obtain ⟨u,hu,c,e⟩ := a
  apply from_pool (A := Fin k × Fin n) (by simp) (fun p => u p.2)
  · exact fun p => hu p.2
  · rw [Fintype.prod_prod_type]
    simp only [c,prod_const,card_univ,Fintype.card_fin]
  · intro d
    rw [Fintype.prod_prod_type]
    simp only [e,prod_const,card_univ,Fintype.card_fin]

theorem Pool.empty : Pool 0 1 (fun _ => 1) := by
  exact ⟨fun _ _ => 0,fun i => Fin.elim0 i,by simp,fun _ => by simp⟩

theorem over_set {A : Type} (s : Finset A) (v : A → Bool → ℚ)
    (h : ∀ i, Pool n 1 (v i)) :
    Pool (s.card*n) 1 (fun d => ∏ i ∈ s, v i d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Pool.empty
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha,add_mul,one_mul,add_comm (s.card*n)]
    simpa only [prod_insert ha, one_mul] using (h a).join ih

end Winter.Knob

/- KnobAtoms -/

namespace Winter.Knob
open Finset FiveLayers

def central (a : ℕ) : Setpoint := fun j => if j = 0 then a else 0
def outer (d : Bool) (a : ℕ) : Setpoint := fun j => if j = right d then a else 0
def spot (d : Bool) (x : ℚ) (s : Bool) : ℚ := if s = d then x else 1

theorem central_ok (a : ℕ) (ha : a ∈ ({0,4,13,14,15} : Finset ℕ)) : legal (central a) := by
  unfold legal
  simp at ha
  rcases ha with h|h|h|h|h <;> subst a <;> decide

theorem outer_ok (d : Bool) (a : ℕ) (ha : a ∈ ({0,3,6,15,33} : Finset ℕ)) :
    legal (outer d a) := by
  unfold legal
  simp at ha
  rcases ha with h|h|h|h|h <;> subst a <;> cases d <;> decide

theorem central_atom (a : ℕ) (ha : a ∈ ({0,4,13,14,15} : Finset ℕ)) :
    Pool 1 (center a) (fun _ => 1) := by
  apply single (central a) (central_ok a ha)
  · simp [mid,central,ratio,fac,center]
    ring
  · intro d
    cases d <;> norm_num [edge,central,left,right,ratio,fac]

theorem outer_atom (d : Bool) (a : ℕ) (ha : a ∈ ({0,3,6,15,33} : Finset ℕ)) :
    Pool 1 1 (spot d (side a)) := by
  apply single (outer d a) (outer_ok d a ha)
  · cases d <;> norm_num [mid,outer,right,ratio,fac]
  · intro s
    cases d <;> cases s <;> norm_num [edge,outer,left,right,ratio,fac,spot,side] <;> ring

theorem spots {x y : ℚ} {n m : ℕ} {d : Bool}
    (u : Pool n 1 (spot d x)) (v : Pool m 1 (spot d y)) :
    Pool (n+m) 1 (spot d (x*y)) := by
  have f : (fun s => spot d x s * spot d y s) = spot d (x*y) := by
    ext s
    by_cases h : s = d <;> simp [spot,h]
  rw [← f]
  simpa only [one_mul] using u.join v

theorem center3 : Pool 3 (27/11) (fun _ => 1) ∧ Pool 3 (9*(27/11)) (fun _ => 1) := by
  obtain ⟨_,_,h0,h1,_,_⟩ := knobs
  constructor
  · rw [← h0]
    simpa only [one_mul] using
      ((central_atom 0 (by decide)).join (central_atom 0 (by decide))).join
        (central_atom 4 (by decide))
  · rw [← h1]
    simpa only [one_mul] using
      ((central_atom 13 (by decide)).join (central_atom 14 (by decide))).join
        (central_atom 15 (by decide))

theorem sides3 (d : Bool) : Pool 3 1 (spot d (8/5)) ∧ Pool 3 1 (spot d (4*(8/5))) := by
  obtain ⟨_,_,_,_,h0,h1⟩ := knobs
  constructor
  · rw [← h0]
    exact spots (spots (outer_atom d 0 (by decide)) (outer_atom d 0 (by decide)))
      (outer_atom d 3 (by decide))
  · rw [← h1]
    exact spots (spots (outer_atom d 6 (by decide)) (outer_atom d 15 (by decide)))
      (outer_atom d 33 (by decide))

def adjustPair (b : ℕ) := side (if 5 ∣ b then 3 else 0)*side (if b=7 then 0 else 6)
theorem pair2 (d : Bool) (b : ℕ) : Pool 2 1 (spot d (adjustPair b)) := by
  unfold adjustPair
  exact spots (outer_atom d (if 5 ∣ b then 3 else 0) (by split <;> decide))
    (outer_atom d (if b=7 then 0 else 6) (by split <;> decide))

end Winter.Knob

/- KnobRows -/

namespace Winter.Knob
open Finset FiveLayers FiveBox Concrete

theorem gain (x g : ℚ) (u n : ℕ) (hu : u ≤ n) :
    (g*x)^u*x^(n-u) = x^n*g^u := by
  rw [mul_pow,mul_assoc,← pow_add,Nat.add_sub_of_le hu,mul_comm]

theorem lengths (u n : ℕ) (hu : u ≤ n) : u*3+(n-u)*3 = n*3 := by omega

theorem centers (n u : ℕ) (hu : u ≤ n) :
    Pool (n*3) ((27/11)^n*3^(2*u)) (fun _ => 1) := by
  have p := (center3.2.copies u).join (center3.1.copies (n-u))
  rw [lengths u n hu,gain _ _ u n hu] at p
  rw [pow_mul]
  simpa only [one_pow, one_mul, show (3:ℚ)^2=9 by norm_num] using p

theorem sides (d : Bool) (n u : ℕ) (hu : u ≤ n) :
    Pool (n*3) 1 (spot d ((8/5)^n*2^(2*u))) := by
  have p := (((sides3 d).2.copies u).join ((sides3 d).1.copies (n-u)))
  rw [lengths u n hu,one_pow,one_pow,one_mul] at p
  convert p using 1
  funext s
  by_cases h : s = d
  · simp only [spot,h,ite_true,gain _ _ u n hu,pow_mul, show (2:ℚ)^2=4 by norm_num]
  · simp [spot,h]

theorem atBlocks (g : Word) (d : Bool) :
    Pool (512*2) 1 (spot d (∏ b, adjustPair (qb g b d))) := by
  have p := over_set univ (fun b => spot d (adjustPair (qb g b d)))
    (fun b => pair2 d (qb g b d))
  rw [card_univ,block_card] at p
  convert p using 1
  funext s
  by_cases h : s = d <;> simp [spot,h]

theorem combine_directions {x y : ℚ} {n : ℕ}
    (p : Pool n 1 (spot true x)) (q : Pool n 1 (spot false y)) :
    Pool (n+n) 1 (fun d => if d then x else y) := by
  have r := p.join q
  rw [one_mul] at r
  convert r using 1
  funext d
  cases d <;> simp [spot]

theorem both {y : Bool → ℚ} {n : ℕ} (p : ∀ d, Pool n 1 (spot d (y d))) :
    Pool (n+n) 1 y := by
  have t := combine_directions (p true) (p false)
  convert t using 1
  funext d
  cases d <;> rfl

theorem value_ok (g : Word) (b : Blocks) (d : Bool) :
    qb g b d ∈ ({1,2,4,5,7,8,10} : Finset ℕ) := by
  unfold qb
  split <;> cases d <;> first | exact (list_ok _).2.1 | exact (list_ok _).2.2

theorem corrected (g : Word) (d : Bool) :
    (∏ b, adjustPair (qb g b d)) * (∏ b, (qb g b d:ℚ)) = (7/4:ℚ)^512 * 2^(gap g d) := by
  rw [← prod_mul_distrib]
  calc
    _ = ∏ b : Blocks, (7/4:ℚ)*2^(weight (qb g b d)) := by
      refine prod_congr rfl ?_
      intro b _
      rw [← (adjust_ok (value_ok g b d)).1]
      unfold adjustPair adjust
      ac_rfl
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, block_card,prod_pow_eq_pow_sum,gap]

theorem spares (z : ℕ) : Pool z 1 (fun _ => 1) := by
  have h := (central_atom 0 (by decide)).copies z
  simpa only [mul_one,knobs.1,one_pow] using h

end Winter.Knob

/- KnobPlace -/

namespace Winter.Knob
open Finset

theorem placed {n : ℕ} {x : ℚ} {y : Bool → ℚ} (S : Finset ℕ) (hS : S.card = n)
    (p : Pool n x y) :
    ∃ t : ℕ → Setpoint, (∀ p ∈ S, legal (t p)) ∧
      (∏ p ∈ S, ratio 0 (t p 0))*3^n = x ∧
      ∀ d, (∏ p ∈ S, ratio (left d) (t p (left d)) * ratio (right d) (t p (right d)))*
        2^(2*n) = y d := by
  obtain ⟨u,hu,hc,he⟩ := p
  let e : S ≃ Fin n := Fintype.equivOfCardEq (by rw [Fintype.card_coe,hS,Fintype.card_fin])
  let t : ℕ → Setpoint := fun p => if h : p ∈ S then u (e ⟨p,h⟩) else fun _ => 0
  have eval (p : ℕ) (hp : p ∈ S) : t p = u (e ⟨p,hp⟩) := dite_eq_left hp
  have move (f : Setpoint → ℚ) : (∏ p ∈ S, f (t p)) = ∏ b, f (u b) := by
    rw [← prod_coe_sort S (fun p => f (t p))]
    apply Fintype.prod_equiv e
    intro i
    rw [eval i i.property]
  refine ⟨t,?_,?_,?_⟩
  · intro p hp
    rw [eval p hp]
    exact hu _
  · have h := (move mid).trans hc
    rw [show (∏ p ∈ S, mid (t p)) = (∏ p ∈ S, ratio 0 (t p 0))*3^n by
      unfold mid
      rw [prod_mul_distrib,prod_const,hS]] at h
    exact h
  · intro d
    have h := (move (edge d)).trans (he d)
    unfold edge at h
    rw [prod_mul_distrib,prod_const,hS,← pow_mul] at h
    exact h

end Winter.Knob

/- Knobs -/

namespace Winter.Knob
open Finset FiveBox Concrete Simultaneous

/-- Reserve three places per copy at the centre and each of the two right
    layers. A pair per block on each right layer supplies the sign corrections.
    The unreserved places have all extra exponents zero. -/
theorem allocate (g : Word) (n i : ℕ) (j : Bool → ℕ)
    (hi : i ≤ n) (hj : ∀ d, j d ≤ n) (z : ℕ) :
    Pool (n*3+(n*3+n*3)+(512*2+512*2)+z)
      ((27/11)^n*3^(2*i))
      (fun d => ((8/5)^n * 2^(2*j d)) * ∏ b, adjustPair (qb g b d)) := by
  have a := centers n i hi
  have c := both (y := fun d => (8/5)^n * 2^(2*j d)) (fun d => sides d n (j d) (hj d))
  have e := both (y := fun d => ∏ b, adjustPair (qb g b d)) (fun d => atBlocks g d)
  simpa only [one_mul,mul_one] using ((a.join c).join e).join (spares z)

lemma swap4 (a b c d : ℚ) : a*b*(c*d) = a*c*(d*b) := by
  rw [mul_mul_mul_comm, mul_comm b d]

theorem correction (g : Word) (d : Bool) (n j : ℕ) :
    ((8/5:ℚ)^n * 2^(2*j) * ∏ b, adjustPair (qb g b d)) *
        (∏ b, (qb g b d:ℚ)) =
      (8/5:ℚ)^n * (7/4:ℚ)^512 * 2^(gap g d+2*j) := by
  rw [mul_assoc,corrected,pow_add]
  exact swap4 _ _ _ _

end Winter.Knob

namespace Winter
open Knob

open Finset Concrete FiveBox Simultaneous
theorem knobs_all (g : Word) (label : Triplet) (S : Finset ℕ) (z : ℕ)
    (size : S.card = 113072+z) :
    ∃ t : ℕ → Layer → ℕ,
      (∀ p ∈ S, ∀ i j : Layer, i ≠ j → t p i = 0 ∨ t p j = 0) ∧
      (∀ p ∈ S, ∀ i : Layer, fac i (1+t p i) ∣ bank i) ∧
      (∏ p ∈ S, ratio 0 (t p 0)) * 3^(113072+z) =
        (27/11:ℚ)^12336 * 3^(2*label.1.val) ∧
      ∀ d : Bool, (∏ p ∈ S, ratio (left d) (t p (left d)) * ratio (right d) (t p (right d))) *
          2^(2*(113072+z)) * (∏ b : Blocks, (qb g b d : ℚ)) =
        (8/5:ℚ)^12336 * (7/4:ℚ)^512 * 2^(gap g d+2*atEnd label d) := by
  have hi : label.1.val ≤ 12336 := Nat.le_of_lt_succ label.1.isLt
  have hj (d : Bool) : atEnd label d ≤ 12336 := by
    cases d
    · exact Nat.le_of_lt_succ label.2.2.isLt
    · exact Nat.le_of_lt_succ label.2.1.isLt
  obtain ⟨t,ht,ct,et⟩ := placed S size (allocate g 12336 label.1.val (atEnd label) hi hj z)
  refine ⟨t,fun p hp => (ht p hp).1,fun p hp => (ht p hp).2,ct,fun d => ?_⟩
  rw [et d]
  exact correction g d 12336 (atEnd label d)

end Winter

/- KnobFoldConsts -/

namespace Winter.Knob
open FiveBridge

/-- The centre normalizer is a product of four primes. Separating their
    powers keeps the calculation independent of the size of the labels. -/
theorem middle_constant (s H K C : ℕ) (hK : K ≤ H) (hC : C ≤ H) :
    (3:ℚ)^s * (3*11*29*31:ℚ)^H * 3^C * (27/11:ℚ)^C =
    (u0 s H K C : ℚ)*3^K := by
  have three : (3:ℚ)^(s+H-K+4*C) * 3^K = 3^s*3^H*3^C*27^C := by
    rw [← pow_add,show s+H-K+4*C+K = (s+H)+(C+3*C) by omega,
      pow_add,pow_add,pow_add,pow_mul, show (3:ℚ)^3 = 27 by norm_num]
    ring
  have eleven : (11:ℚ)^(H-C)*11^C = 11^H := by rw [← pow_add,Nat.sub_add_cancel hC]
  rw [div_pow,← mul_div_assoc]
  apply (div_eq_iff (by positivity : (11:ℚ)^C ≠ 0)).mpr
  unfold u0
  push_cast
  calc
    _ = ((3:ℚ)^(s+H-K+4*C)*3^K) * (11^(H-C)*11^C) * (29*31)^H := by
      rw [three,eleven,show (3*11*29*31:ℚ) = 3*11*(29*31) by norm_num,
        mul_pow,mul_pow]
      ring
    _ = _ := by ring

/-- The factors of 4 in the denominator are paid with the reserve of 2s. -/
theorem side_constant (H K C J : ℕ) (hK : K+J ≤ H) (hC : C ≤ H) :
    (2*5*7*17:ℚ)^(2*H) * 2^C * ((8/5:ℚ)^C*(7/4:ℚ)^J) =
    (w0 H K C J : ℚ)*2^(2*K) := by
  have two : (2:ℚ)^(2*H-2*K+4*C-2*J)*2^(2*K)*4^J = 2^(2*H)*2^C*8^C := by
    rw [show (4:ℚ) = 2^2 by norm_num,show (8:ℚ) = 2^3 by norm_num,
      ← pow_mul,← pow_mul]
    repeat rw [← pow_add]
    congr 1
    omega
  have five : (5:ℚ)^(2*H-C)*5^C = 5^(2*H) := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [div_pow,div_pow,div_mul_div_comm,← mul_div_assoc]
  apply (div_eq_iff (by positivity : (5:ℚ)^C*4^J ≠ 0)).mpr
  unfold w0
  push_cast
  calc
    _ = ((2:ℚ)^(2*H-2*K+4*C-2*J)*2^(2*K)*4^J) *
          (5^(2*H-C)*5^C) * 7^(2*H+J) * 17^(2*H) := by
      rw [two,five,pow_add (7:ℚ),mul_pow,mul_pow,mul_pow]
      ring
    _ = _ := by ring

end Winter.Knob

/- KnobFoldGeneral -/

namespace Winter.Knob
open FiveBridge

theorem fold_middle_general (K C s H z i eps x n T : ℕ) (L : ℚ)
    (hK : K ≤ H) (hC : C ≤ H)
    (k : L * 3^(K+z) = (27/11:ℚ)^C * 3^(2*i))
    (h : (T:ℚ) = (n:ℚ)*3^s*3^eps*((3*11*29*31:ℚ)^H*x)*L) :
    T * 3^(C+z) = n*(u0 s H K C*x)*3^(eps+2*i) := by
  apply Nat.cast_injective (R := ℚ)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply mul_right_cancel₀ (by positivity : (3:ℚ)^K ≠ 0)
  calc
    _ = ((n:ℚ)*x*3^eps) * (3^s*(3*11*29*31:ℚ)^H*3^C) * (L*3^(K+z)) := by
      rw [h,pow_add (3:ℚ) C z,pow_add (3:ℚ) K z]
      ring
    _ = ((n:ℚ)*x*3^eps*3^(2*i)) * (3^s*(3*11*29*31:ℚ)^H*3^C*(27/11)^C) := by
      rw [k]
      ring
    _ = _ := by
      rw [middle_constant s H K C hK hC,pow_add (3:ℚ) eps (2*i)]
      ring

theorem fold_sides_general (K C J H z j gap y T : ℕ) (L Q : ℚ)
    (hK : K+J ≤ H) (hC : C ≤ H)
    (k : L * 2^(2*(K+z)) * Q = (8/5:ℚ)^C * (7/4:ℚ)^J * 2^(gap+2*j))
    (h : (T:ℚ) = (2*5*7*17:ℚ)^(2*H)*y*L*Q) :
    T * 2^(C+2*z) = w0 H K C J * y * 2^(gap+2*j) := by
  apply Nat.cast_injective (R := ℚ)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply mul_right_cancel₀ (by positivity : (2:ℚ)^(2*K) ≠ 0)
  calc
    _ = (2*5*7*17:ℚ)^(2*H) * 2^C * y * (L*2^(2*(K+z))*Q) := by
      rw [h,mul_add (2:ℕ) K z,pow_add (2:ℚ) (2*K) (2*z),pow_add (2:ℚ) C (2*z)]
      ring
    _ = (2*5*7*17:ℚ)^(2*H) * 2^C * ((8/5)^C * (7/4)^J) * y * 2^(gap+2*j) := by
      rw [k]
      ring
    _ = _ := by
      rw [side_constant H K C J hK hC]
      ring

end Winter.Knob

/- KnobFold -/

namespace Winter
open Finset Concrete FiveBox Simultaneous FiveBridge
theorem fold_middle (s H z i eps x n T : ℕ) (L : ℚ) (hh : 113072+512 < H)
    (k : L * 3^(113072+z) = (27/11:ℚ)^12336 * 3^(2*i))
    (id : (T:ℚ) = (n:ℚ)*3^s*3^eps*((3*11*29*31:ℚ)^H*x)*L) :
    T * 3^(12336+z) = n*(u0 s H 113072 12336*x)*3^(eps+2*i) := by
  exact Knob.fold_middle_general 113072 12336 s H z i eps x n T L
    (by omega) (by omega) k id

theorem fold_sides (H z j gap y T : ℕ) (L Q : ℚ) (hh : 113072+512 < H)
    (k : L * 2^(2*(113072+z)) * Q =
         (8/5:ℚ)^12336 * (7/4:ℚ)^512 * 2^(gap+2*j))
    (id : (T:ℚ) = (2*5*7*17:ℚ)^(2*H)*y*L*Q) :
    T * 2^(12336+2*z) = w0 H 113072 12336 512 * y * 2^(gap+2*j) := by
  exact Knob.fold_sides_general 113072 12336 512 H z j gap y T L Q
    hh.le (by omega) k id

end Winter
