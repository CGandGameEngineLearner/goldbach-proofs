import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.FrobeniusRoots

/-!
# Integral error for sums of Teichmüller lifts

The residue map initially gives only strict inequality at one. A
Frobenius step contracts the error modulo p. Periodicity improves the
bound to 1/p without imposing a lower bound on the extension degree.
-/

noncomputable section
open scoped Classical BigOperators
open Dwork TgfqtShortProof Finset Polynomial

namespace RootTransfer

variable {p : ℕ} [Fact p.Prime]

theorem at_one_iff {x : ℂ_[p]} : orderBound x 1 ↔ ‖x‖ ≤ (p:ℝ)⁻¹ := by
  rw [orderBound,Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_one]

theorem at_zero_iff {x : ℂ_[p]} : orderBound x 0 ↔ ‖x‖ ≤ 1 := by
  simp [orderBound]

theorem prime_order : orderBound (p : ℂ_[p]) 1 := by
  rw [at_one_iff,norm_p_padicComplex]

theorem order_add_pow {x y : ℂ_[p]} (hx : orderBound x 0) (hy : orderBound y 0) :
    orderBound ((x+y)^p - (x^p + y^p)) 1 := by
  let f := fun b : Bool => if b then x else y
  obtain ⟨T,hT⟩ := frobenius_sum p f
  have hf (b) : orderBound (f b) 0 := by cases b <;> first | exact hx | exact hy
  have he : (x+y)^p - (x^p+y^p) = (p:ℂ_[p]) * ∑ u ∈ T, ∏ a, f (u a) := by
    have h1 : (∑ i, f i) = x+y := by simp [f]
    have h2 : (∑ i, (f i)^p) = x^p+y^p := by simp [f]
    rw [h1,h2] at hT
    rw [hT,add_sub_cancel_left]
  rw [he]
  refine (prime_order.mul (orderBound.sum (u:=0) ?_)).mono (by simp)
  intro u _
  simpa using orderBound.prod (s:=univ) (f:=fun a => f (u a)) (t:=fun _ => 0) (fun i _ => hf _)

def carry (a b : Geom p) := teichLift p a + teichLift p b - teichLift p (a+b)

theorem carry_lt (a b : Geom p) : ‖carry a b‖ < 1 := by
  let L : Geom p → padicValSubring p := fun x => ⟨teichLift p x,norm_teichLift_le_one x⟩
  apply (padicRed_eq_iff p (L a + L b) (L (a+b))).mp
  rw [map_add]
  simp only [L,padicRed_teichLift,map_add]

theorem carry_pow (a b : Geom p) : orderBound (carry (a^p) (b^p) - carry a b ^ p) 1 := by
  have h₁ := order_add_pow (orderBound.at_zero (norm_teichLift_le_one a))
    (orderBound.at_zero (norm_teichLift_le_one b))
  have h₂ := order_add_pow (orderBound.at_zero (norm_teichLift_le_one (a+b)))
    (orderBound.at_zero (carry_lt a b).le)
  rw [show teichLift p (a+b) + carry a b = teichLift p a + teichLift p b by unfold carry; abel] at h₂
  have he : carry (a^p) (b^p) = teichLift p a^p + teichLift p b^p - teichLift p (a+b)^p := by
    rw [carry,← add_pow_char,teichLift_pow,teichLift_pow,teichLift_pow]
  rw [he,sub_sub]
  convert h₂.sub h₁ using 1
  abel

theorem carry_back (a b : Geom p) (h : (p:ℝ)⁻¹ < ‖carry (a^p) (b^p)‖) :
    ‖carry (a^p) (b^p)‖ < ‖carry a b‖ := by
  have hh := at_one_iff.mp (carry_pow a b)
  have he := IsUltrametricDist.norm_add_le_max
    (carry (a^p) (b^p) - carry a b ^ p) (carry a b ^ p)
  rw [sub_add_cancel,norm_pow] at he
  have hl := (le_max_iff.mp he).resolve_left (hh.trans_lt h).not_ge
  have ha : 0 < ‖carry a b‖ := by
    by_contra! hz
    rw [le_antisymm hz (norm_nonneg _),zero_pow (Fact.out : p.Prime).ne_zero] at hl
    exact (h.trans_le hl).not_ge (by positivity)
  exact hl.trans_lt (by simpa using
    pow_lt_pow_right_of_lt_one₀ ha (carry_lt a b) (Fact.out : p.Prime).one_lt)

theorem periodic_factor {K : Type} [CommMonoid K] {x : K} {q : ℕ} (h : x^q = x) (m : ℕ) :
    x^(q^m) = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,pow_mul,ih,h]

theorem carry_order (a b : Geom p) : orderBound (carry a b) 1 := by
  let e (m : ℕ) := ‖carry (a^(p^m)) (b^(p^m))‖
  have he (m) (h : (p:ℝ)⁻¹ < e (m+1)) : e (m+1) < e m := by
    unfold e at *
    rw [pow_succ,pow_mul,pow_mul] at h ⊢
    exact carry_back _ _ h
  have hle (m) (h : (p:ℝ)⁻¹ < e m) : e m ≤ e 0 := by
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (he m h).le.trans (ih (h.trans (he m h)))
  obtain ⟨r,hr,ha⟩ := exists_pow_eq_self_algClosure a
  obtain ⟨s,hs,hb⟩ := exists_pow_eq_self_algClosure b
  have eq : e (r*s) = e 0 := by
    have ha' : a^(p^(r*s)) = a := by rw [pow_mul,periodic_factor ha]
    have hb' : b^(p^(r*s)) = b := by rw [mul_comm r,pow_mul,periodic_factor hb]
    simp [e,ha',hb']
  rw [at_one_iff]
  by_contra! h
  have h0 : (p:ℝ)⁻¹ < e 0 := by simpa [e] using h
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hr hs).ne'
  rw [hk] at eq
  have h1 := he k (eq.symm ▸ h0)
  exact (h1.trans_le (hle k ((eq.symm ▸ h0 : (p:ℝ)⁻¹ < e (k+1)).trans h1))).ne eq

def Lifts (x : ℂ_[p]) (a : Geom p) : Prop := orderBound (x - teichLift p a) 1

namespace Lifts

variable {x y : ℂ_[p]} {a b : Geom p}

theorem teich (a : Geom p) : Lifts (teichLift p a) a := by
  rw [Lifts,sub_self]
  exact orderBound.zero _

theorem zero : Lifts (0:ℂ_[p]) 0 := by simpa using teich (0:Geom p)

theorem one : Lifts (1:ℂ_[p]) 1 := by simpa using teich (1:Geom p)

theorem small (h : Lifts x a) : orderBound x 0 := by
  have ht := (orderBound.mono h (by norm_num : (0:ℝ) ≤ 1)).add
    (orderBound.at_zero (norm_teichLift_le_one a))
  rwa [sub_add_cancel] at ht

theorem add (h : Lifts x a) (g : Lifts y b) : Lifts (x+y) (a+b) := by
  unfold Lifts at *
  convert (h.add g).add (carry_order a b) using 1
  unfold carry
  abel

theorem neg (h : Lifts x a) : Lifts (-x) (-a) := by
  have ht := carry_order a (-a)
  rw [carry,add_neg_cancel,teichLift_zero,sub_zero] at ht
  unfold Lifts at *
  convert h.neg.sub ht using 1
  abel

theorem sub (h : Lifts x a) (g : Lifts y b) : Lifts (x-y) (a-b) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add g.neg

theorem mul (h : Lifts x a) (g : Lifts y b) : Lifts (x*y) (a*b) := by
  have hx := h.small
  unfold Lifts at *
  rw [teichLift_mul]
  have h1 := hx.mul g
  have h2 := h.mul (orderBound.at_zero (norm_teichLift_le_one b))
  rw [zero_add] at h1
  rw [add_zero] at h2
  convert h1.add h2 using 1
  ring

theorem sum {I : Type} {s : Finset I} {f : I → ℂ_[p]} {g : I → Geom p}
    (h : ∀ i ∈ s, Lifts (f i) (g i)) : Lifts (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (p:=p))
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

end Lifts

def LiftsPoly (P : ℂ_[p][X]) (f : (Geom p)[X]) : Prop :=
  ∀ i, Lifts (P.coeff i) (f.coeff i)

namespace LiftsPoly

variable {P Q : ℂ_[p][X]} {f g : (Geom p)[X]}

theorem mul (h : LiftsPoly P f) (he : LiftsPoly Q g) : LiftsPoly (P*Q) (f*g) := by
  intro i
  rw [coeff_mul,coeff_mul]
  exact Lifts.sum fun _ _ => (h _).mul (he _)

theorem one : LiftsPoly (1:ℂ_[p][X]) 1 := by
  intro i
  rw [coeff_one,coeff_one]
  split
  · exact Lifts.one
  · exact Lifts.zero

theorem factor (a : Geom p) : LiftsPoly (X-C (teichLift p a)) (X-C a) := by
  intro i
  rw [coeff_sub,coeff_sub,coeff_X,coeff_X,coeff_C,coeff_C]
  apply Lifts.sub
  · split
    · exact Lifts.one
    · exact Lifts.zero
  · split
    · exact Lifts.teich _
    · exact Lifts.zero

theorem roots {n : ℕ} (v : Fin n → Geom p) :
    LiftsPoly (rootPoly (teichLift p ∘ v)) (rootPoly v) := by
  unfold rootPoly
  generalize (univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; exact one
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (factor _).mul ih

end LiftsPoly

theorem root_lift {n : ℕ} (v : Fin n → Geom p) (b : ℕ) (i : Fin n) :
    Lifts (coeffPoint (raised (teichLift p ∘ v) (p^b)) i)
      ((rootPoly v).coeff i.val ^ (p^b)) := by
  have ht : raised (teichLift p ∘ v) (p^b) = teichLift p ∘ raised v (p^b) := by
    funext j
    simp [raised,teichLift_pow]
  have hr : rootPoly (raised v (p^b)) = (rootPoly v).map (iterateFrobenius _ p b) := by
    simp only [rootPoly,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
      raised,iterateFrobenius_def]
  rw [ht]
  have h := LiftsPoly.roots (raised v (p^b)) i.val
  rw [hr,coeff_map,iterateFrobenius_def] at h
  exact h

end RootTransfer
