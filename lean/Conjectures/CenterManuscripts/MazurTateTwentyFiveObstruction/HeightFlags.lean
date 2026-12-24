import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.HeightVal

/- Both signs of the square root contribute at a prime dividing x + ty. -/

namespace M25.Height

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Real

noncomputable section

def sign {K : Type*} [Neg K] (b : Bool) (u : K) := if b then u else -u

def rate (b : Bool) : ℝ := if b then 29/40 else 2/5

lemma score (b : Bool) : rate b ≤ Shape.score (5/2) (Shape.square.weightLog b) 1 (4/5) := by
  let r := sqrt (5/2) * sqrt ((4/5)*(2*1-4/5))
  have h0 : 0 ≤ r := by unfold r; positivity
  have hs : r^2 = 12/5 := by
    unfold r
    rw [mul_pow,sq_sqrt (by norm_num),sq_sqrt (by norm_num)]
    norm_num
  cases b with
  | true =>
    have hu : 247/160 ≤ r := by
      nlinarith only [h0,hs]
    unfold Shape.score Shape.weightLog rate
    simp only [ite_true,neg_zero,zero_div,exp_zero,one_mul]
    unfold r at hu
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 5/2-1)]
    linarith only [hu]
  | false =>
    have hex : (exp (-(log 2 / 2) / 2))^4 = 1/2 := by
      rw [← exp_nat_mul,show ((4 : ℕ):ℝ)*(-(log 2/2)/2) = -log 2 by push_cast;ring,
        exp_neg,exp_log (by norm_num)]
      ring
    have h4 : (exp (-(log 2 / 2) / 2) * r)^4 = 72/25 := by
      rw [mul_pow,hex,show r^4=(r^2)^2 by ring,hs]
      norm_num
    have hu : 13/10 ≤ exp (-(log 2 / 2) / 2) * r := by
      by_contra! h
      have hh := pow_lt_pow_left₀ h (by positivity) (by decide : 4 ≠ 0)
      linarith only [h4,hh]
    unfold Shape.score Shape.weightLog rate
    simp only [Bool.false_eq_true,ite_false,mul_assoc]
    unfold r at hu
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 5/2-1)]
    linarith only [hu]

variable {p : Nat.Primes}

def Both (p : Nat.Primes) (u v : PadicAlgCl p.val) (g : ℝ) : Prop :=
  ∃ d : Bool → ℝ, (∀ b, Shape.Local .square p (5/2) (sign b u / v) (d b)) ∧
    g ≤ d true + d false

lemma Both.mono {u v : PadicAlgCl p.val} {g e : ℝ}
    (h : Both p u v g) (hge : e ≤ g) : Both p u v e := by
  obtain ⟨d,h1,h2⟩ := h
  exact ⟨d,h1,hge.trans h2⟩

lemma inactive {u v : PadicAlgCl p.val} {g a b D : ℝ}
    (hu : JExact u a (a-D)) (hv : JExact v b (b-D)) (hD : 0 ≤ D)
    (hg : g ≤ -atTwo p.val) (hh : g ≤ -D + |a-b|/2) : Both p u v (2*g) := by
  refine ⟨fun _ => g,?_,by linarith⟩
  intro j
  have hu' : JExact (sign j u) a (a-D) := by
    cases j
    · exact hu.neg
    · exact hu
  apply Shape.Local.inactive (hu'.div_loss hv) hD
  simp only [Shape.vd,Shape.wild,Shape.n,Nat.cast_ofNat,sub_self,zero_sub]
  exact le_min hg hh

lemma active {z : PadicAlgCl p.val} {m : ℝ}
    (hp : p.val ≠ 2) (hm : 5 ≤ m) (b : Bool)
    (hj : JBound (z - Shape.ε b) m (m-1)) :
    Shape.Local .square p (5/2) z (m*rate b) := by
  have hv : Shape.square.vf p.val b = 0 := by
    cases b <;> simp [Shape.vf,Shape.vd,Shape.wild,Shape.n,hp]
  have hd : Shape.square.depth p.val b m = m := by
    simp [Shape.depth,hv,Shape.vd,Shape.wild,Shape.n,hp]
  refine Shape.Local.scaled b m (4/5) (rate b) hj ?_ (by linarith) (by norm_num)
    (by norm_num) hd.ge ?_ (score b) ?_
  · simp [Shape.vd,Shape.wild,Shape.n,hp]
    linarith
  · rw [hd]
    linarith
  · rw [hv,mul_zero,zero_add]

lemma active_pair {u v : PadicAlgCl p.val} {m : ℝ} (hp : p.val ≠ 2) (hm : 5 ≤ m)
    (h : JExact (u^2 - v^2) m (m-1)) (hv : JExact v 0 (0-0)) :
    Both p u v (9/8*m) := by
  have hv2 : JExact (v^2) 0 (0-1) := by
    simpa only [mul_zero] using (hv.mono (by norm_num : (0:ℝ)-1 ≤ 0-0)).pow_loss 2
  have hd := h.div_loss hv2
  rw [sub_div,div_self hv2.val.ne,← div_pow,sub_zero] at hd
  have h2 : VExact p.val (2 : PadicAlgCl p.val) 0 := by
    simpa [hp] using VExact.two (p:=p.val)
  rcases hd.peel_sq_one h2 (by linarith) (by linarith) with h₁|h₂
  · rw [sub_zero] at h₁
    refine ⟨fun b => m*rate b,?_,by norm_num [rate];linarith⟩
    have hpos := active hp hm true (z:=u/v) h₁.1.bound
    have hneg : JBound (-u/v - Shape.ε false) m (m-1) := by
      rw [show -u/v - Shape.ε false = -(u/v - 1) by simp [Shape.ε];ring]
      exact h₁.1.bound.neg
    intro b
    cases b
    · exact active hp hm false hneg
    · exact hpos
  · rw [sub_zero] at h₂
    refine ⟨fun b => m*rate (!b),?_,by norm_num [rate];linarith⟩
    have hneg : JBound (-u/v - Shape.ε true) m (m-1) := by
      rw [show -u/v - Shape.ε true = -(u/v + 1) by simp [Shape.ε];ring]
      exact h₂.1.bound.neg
    have hpos : JBound (u/v - Shape.ε false) m (m-1) := by
      simpa [Shape.ε] using h₂.1.bound
    intro b
    cases b
    · exact active hp hm true hneg
    · exact active hp hm false hpos

lemma loss_ge (p : ℕ) (m : ℝ) : atFive p ≤ loss p m := by
  unfold loss atFive
  split_ifs <;> norm_num

lemma jet_sqrt {l : ℕ} [Fact l.Prime] {m : ℝ} {z : PadicAlgCl l}
    (h : JExact (z^2) m (m-loss l m)) :
    JExact z (m/2) (m/2 - (loss l m + atTwo l)) := by
  have h2 : VExact l ((2:ℕ):PadicAlgCl l) (atTwo l) := VExact.prime Nat.prime_two
  simpa only [Nat.cast_ofNat,sub_add_eq_sub_sub] using h.of_pow h2

variable {x y : ℤ} {l : ℕ} [Fact l.Prime] {t u v : PadicAlgCl l}

lemma roots_jets (hc : IsCoprime x y) (hf : 0 < form x y) (ht : IsPrimitiveRoot t 5)
    (hu : u^2 = (1+t)*atom x y (t^2)) (hv : v^2 = atom x y (t^3)) :
    JExact u (weight x y (t^2)/2)
      (weight x y (t^2)/2 - (loss l (weight x y (t^2)) + atTwo l)) ∧
    JExact v (weight x y (t^3)/2)
      (weight x y (t^3)/2 - (loss l (weight x y (t^3)) + atTwo l)) ∧
    JExact (u^2-v^2) (weight x y t) (weight x y t - loss l (weight x y t)) := by
  have hj (s z : PadicAlgCl l) (hs : IsPrimitiveRoot s 5)
      (hz : JExact z 0 (0-atFive l)) :
      JExact (z*atom x y s) (weight x y s) (weight x y s - loss l (weight x y s)) := by
    simpa only [zero_add] using
      (hz.mono (sub_le_sub_left (loss_ge l (weight x y s)) (0:ℝ))).mul_loss (atom_jet hc hf hs)
  refine ⟨jet_sqrt ?_,jet_sqrt ?_,?_⟩
  · rw [hu]
    exact hj _ _ (ht.pow_of_coprime 2 (by decide)) (plus_jet ht)
  · rw [hv]
    exact atom_jet hc hf (ht.pow_of_coprime 3 (by decide))
  · rw [pair_sq hu hv]
    exact hj _ _ ht (root_jet ht)

end

end M25.Height
