import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U66
import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.R05
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger067 for the common LinnikFiveUnconditional environment.

/- AzaleaBlend -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

open ZMod
variable {N : ℕ} [NeZero N]
variable {w h v : ZMod N → ℂ} {P Q : ZMod N → ZMod N → ℂ}
variable {D₀ : ZMod N → ZMod N → ℂ} {T S : Set (ZMod N)}
variable {U V : ZMod N → ZMod N → ZMod N → ℂ}

theorem Safe.add (hq : Safe S T Q a) (hp : Seal S T P b) : Safe S T (Q+P) (a+b) := by
  have go (n m : ℕ) : Admits S T (Q^m*(Q+P)^n) (a^m*(a+b)^n) := by
    induction n generalizing m with
    | zero =>
      rw [pow_zero,pow_zero,mul_one,mul_one];exact hq.2 _
    | succ n ih =>
      rw [show Q^m*(Q+P)^(n+1) = Q^(m+1)*(Q+P)^n + P*(Q^m*(Q+P)^n) by ring,
        show a^m*(a+b)^(n+1) = a^(m+1)*(a+b)^n + b*(a^m*(a+b)^n) by ring]
      exact Admits.add (ih (m+1))
        (hp.2 (mul_nonneg (pow_nonneg hq.1 m) (pow_nonneg (add_nonneg hq.1 hp.1) n)) (ih m))
  refine ⟨add_nonneg hq.1 hp.1,fun n => ?_⟩
  have gh : Admits S T (Q^0*(Q+P)^n) (a^0*(a+b)^n) := go n 0
  rw [pow_zero,pow_zero,one_mul,one_mul] at gh
  exact @gh

theorem Safe.scale (hq : Safe S T Q a) (c : ℂ) : Safe S T (c • Q) (‖c‖*a) := by
  refine ⟨mul_nonneg (norm_nonneg _) hq.1,fun n => ?_⟩
  rw [smul_pow,mul_pow,←norm_pow]
  exact Admits.scale (hq.2 n) _

theorem Safe.le (hq : Safe S T Q a) (ha : a ≤ b) : Safe S T Q b := by
  refine ⟨hq.1.trans ha,fun n => ?_⟩
  intro I J _ _ f g hf hg h q hr hh
  exact (hq.2 n f g hf hg h q hr hh).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hq.1 ha _) (Nat.cast_nonneg _)) hr)
      (mul_nonneg (field_nn _) (field_nn _)))

def Line (S T : Set (ZMod N)) (Q : ZMod N → ZMod N → ℂ) (r a : ℝ) :=
  0 ≤ a ∧ ∀ t : ℝ, 0 ≤ t → t*a ≤ 1 →
    Safe S T (1 + (t:ℂ) • Q) (1+t*r+t^2*a)

lemma line_of_mark (h : Oar.Mark S T Q r a) : Line S T Q r a :=
  ⟨h.1,fun _ ht hu => seal_safe (h.2 _ ht hu)⟩

lemma Line.add {s : ℝ} (h : Line S T Q r a) (g : Oar.Mark S T P s b) :
    Line S T (Q+P) (r+s) (2*(a+b)) := by
  have ha := h.1
  have hb := g.1
  refine ⟨by positivity,fun t ht hu => ?_⟩
  have h₁ := h.2 (2*t) (by positivity) (by nlinarith)
  have h₂ := g.2 (2*t) (by positivity) (by nlinarith)
  have h₃ := ((h₁.add h₂).scale ((2:ℂ)⁻¹))
  rw [norm_inv,Complex.norm_ofNat] at h₃
  convert h₃ using 1
  · ext x y
    simp only [Pi.add_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul]
    push_cast
    ring
  ring

end
end Linnik2.Finch.Azalea

end

/- AzaleaSand -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

open ZMod
variable {N : ℕ} [NeZero N]
variable {w h v : ZMod N → ℂ} {P Q : ZMod N → ZMod N → ℂ}
variable {D₀ : ZMod N → ZMod N → ℂ} {T S : Set (ZMod N)}
variable {U V : ZMod N → ZMod N → ZMod N → ℂ}

def Sand (D₀ : ZMod N → ZMod N → ℂ) (U : ZMod N → ZMod N → ZMod N → ℂ) :=
  ∀ x, Good (D₀+U x) ∧ Good (D₀-U x)
def Shade (U : ZMod N → ZMod N → ZMod N → ℂ) (a : ℝ) :=
  ∃ D₀, Sand D₀ U ∧ ∀ y, ‖D₀ y y‖ ≤ a

omit [NeZero N] in
lemma Sand.add {D₁ : ZMod N → ZMod N → ℂ} (h : Sand D₀ U) (q : Sand D₁ V) :
    Sand (D₀+D₁) (U+V) := by
  intro x
  rw [Pi.add_apply,add_add_add_comm,add_sub_add_comm]
  exact ⟨(h x).1.add (q x).1,(h x).2.add (q x).2⟩

omit [NeZero N] in
lemma Sand.scale (h : Sand D₀ U) (ha : 0 ≤ a) : Sand (a • D₀) (a • U) := by
  intro x
  rw [Pi.smul_apply,←smul_add,←smul_sub]
  exact ⟨(h x).1.scale ha,(h x).2.scale ha⟩

omit [NeZero N] in
lemma Sand.one : Sand (1 : ZMod N → ZMod N → ℂ) 1 := by
  intro x
  rw [Pi.one_apply,sub_self]
  exact ⟨Good.one.add .one,.zero⟩

omit [NeZero N] in
lemma Shade.add (h : Shade U a) (q : Shade V b) : Shade (U+V) (a+b) := by
  obtain ⟨D,hd,ha⟩ := h
  obtain ⟨E,he,hb⟩ := q
  refine ⟨_,hd.add he,fun y => ?_⟩
  rw [Pi.add_apply,Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (ha y) (hb y))

omit [NeZero N] in
lemma Shade.scale (h : Shade U a) (hb : 0 ≤ b) : Shade (b • U) (b*a) := by
  obtain ⟨D,hd,ha⟩ := h
  refine ⟨_,hd.scale hb,fun y => ?_⟩
  rw [Pi.smul_apply,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left (ha y) hb

omit [NeZero N] in
lemma Shade.one : Shade (1 : ZMod N → ZMod N → ZMod N → ℂ) 1 :=
  ⟨_,Sand.one,fun _ => by simp⟩

omit [NeZero N] in
lemma Shade.mono (h : Shade U a) (ha : a ≤ b) : Shade U b := by
  obtain ⟨D,hd,he⟩ := h
  exact ⟨D,hd,fun y => (he y).trans ha⟩

end
end Linnik2.Finch.Azalea

end

/- AzaleaSlope -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

open ZMod
variable {N : ℕ} [NeZero N]
variable {w h v : ZMod N → ℂ} {P Q : ZMod N → ZMod N → ℂ}
variable {D₀ : ZMod N → ZMod N → ℂ} {T S : Set (ZMod N)}
variable {U V : ZMod N → ZMod N → ZMod N → ℂ}

def lead (Q : ZMod N → ZMod N → ℂ) (x y t : ZMod N) := conj (Q x y)+Q x t

def Slope (Q : ZMod N → ZMod N → ℂ) (r : ℝ) :=
  ∃ M : ZMod N → ZMod N → ZMod N → ℂ, (∀ x, Good (M x)) ∧
    Shade (turn (lead Q + M)) (2*r)

omit [NeZero N] in
lemma expansion (Q : ZMod N → ZMod N → ℂ) (U : ZMod N → ZMod N → ZMod N → ℂ)
    (a : ℝ) :
    turn (site (1+(a:ℂ) • Q) + a • U) =
      1 + a • turn (lead Q + U) + a^2 • turn (site Q) := by
  funext x y t
  simp only [turn,site,shell,lead,Pi.smul_apply,Pi.add_apply,Pi.one_apply,smul_eq_mul,
    Complex.real_smul,map_add,map_mul,map_one,Complex.conj_ofReal,Complex.ofReal_pow]
  ring

theorem Slope.line (h : Slope Q r) (hQ : Shade (turn (site Q)) b)
    (hr : 0 ≤ r) (hb : 0 ≤ b) (S T : Set (ZMod N)) : Line S T Q r b := by
  obtain ⟨M,hm,hs⟩ := h
  refine ⟨hb,fun a ha _ => ?_⟩
  let G := site (1 + (a:ℂ) • Q) + a • M
  have hh : Shade (turn G) (1+a*(2*r)+a^2*b) := by
    unfold G
    rw [expansion]
    exact (Shade.one.add (hs.scale ha)).add (hQ.scale (sq_nonneg _))
  obtain ⟨D,hd,hk⟩ := hh
  have hp (x : ZMod N) : Good (G x - site (1 + (a:ℂ) • Q) x) := by
    unfold G
    rw [Pi.add_apply,add_sub_cancel_left,Pi.smul_apply]
    exact (hm _).scale ha
  have hv (y : ZMod N) (_ : y ∈ T) : ‖D y y‖ ≤ (1+a*r+a^2*b)^2 := by
    refine (hk _).trans ?_
    linarith only [sq_nonneg (a*r+a^2*b),mul_nonneg (sq_nonneg a) hb]
  have hc : Cert T (1 + (a:ℂ) • Q) G D (1+a*r+a^2*b) :=
    ⟨by positivity,hp,fun x => (hd x).1,fun x => (hd x).2,hv⟩
  exact hc.safe

omit [NeZero N] in
lemma Slope.add (h : Slope P a) (q : Slope Q b) : Slope (P+Q) (a+b) := by
  obtain ⟨F,hF,hP⟩ := h
  obtain ⟨G,hG,hQ⟩ := q
  refine ⟨F+G,fun x => (hF x).add (hG x),?_⟩
  rw [mul_add]
  convert hP.add hQ using 1
  funext x y t
  simp only [turn,lead,Pi.add_apply,map_add]
  ring

end
end Linnik2.Finch.Azalea

end

/- AzaleaPivot -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

open ZMod
variable {N : ℕ} [NeZero N]
variable {w h v : ZMod N → ℂ} {P Q : ZMod N → ZMod N → ℂ}
variable {D₀ : ZMod N → ZMod N → ℂ} {T S : Set (ZMod N)}
variable {U V : ZMod N → ZMod N → ZMod N → ℂ}

omit [Fintype I] in
lemma Good.twice (h : Good K) : Good ((2:ℝ) • K) := h.scale (by norm_num)

omit [NeZero N] in
lemma linear_site (a : ℝ) (P : ZMod N → ZMod N → ℂ) (x : ZMod N) :
    site (1-(a:ℂ) • P) x =
      1 - a • lead P x + a^2 • site P x := by
  funext y t
  simp only [site,shell,lead,Pi.sub_apply,Pi.add_apply,Pi.one_apply,Pi.smul_apply,
    smul_eq_mul,Complex.real_smul,map_sub,map_mul,map_one,Complex.conj_ofReal,Complex.ofReal_pow]
  ring

omit [NeZero N] in
lemma pivot_plus {D₁ : ZMod N → ZMod N → ℂ} {x : ZMod N}
    (h₁ : Good (D₀+U x+(2:ℝ) • lead P x)) (h₂ : Good (D₁+V x-(2:ℝ) • site P x))
    (ha : 0 ≤ a) :
    Good (1+a • D₀+a^2 • D₁ + (1+a • U x +a^2 • V x)) := by
  have hh : Good (site (1-(a:ℂ) • P) x) := Good.shell _
  have h := (hh.twice.add (h₁.scale ha)).add (h₂.scale (sq_nonneg a))
  rw [linear_site] at h
  convert h using 1
  rw [show (1 : ZMod N → ZMod N → ℂ) = (1:ℝ) • (1 : ZMod N → ZMod N → ℂ)
    from (one_smul ℝ _).symm]
  module

omit [NeZero N] in
lemma pivot_minus {D₁ : ZMod N → ZMod N → ℂ} {x : ZMod N}
    (h₁ : Good (D₀-U x)) (h₂ : Good (D₁-V x)) (ha : 0 ≤ a) :
    Good (1+a • D₀+a^2 • D₁ - (1+a • U x +a^2 • V x)) := by
  convert (h₁.scale ha).add (h₂.scale (sq_nonneg a)) using 1
  rw [smul_sub,smul_sub]
  abel

end
end Linnik2.Finch.Azalea

end

/- AzaleaTrial -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

open ZMod
variable {N : ℕ} [NeZero N]
variable {w h v : ZMod N → ℂ} {P Q : ZMod N → ZMod N → ℂ}
variable {D₀ : ZMod N → ZMod N → ℂ} {T S : Set (ZMod N)}
variable {U V : ZMod N → ZMod N → ZMod N → ℂ}

def Bid (T : Set (ZMod N)) (Q : ZMod N → ZMod N → ℂ) (r a : ℝ) :=
  0 ≤ a ∧ ∀ t : ℝ, 0 ≤ t → ∃ U D, Cert T (1 + (t:ℂ) • Q) U D (1+t*r+t^2*a)

lemma Bid.line (h : Bid T Q r a) (S : Set (ZMod N)) : Line S T Q r a := by
  refine ⟨h.1,fun _ ht _ => ?_⟩
  obtain ⟨_,_,hc⟩ := h.2 _ ht
  exact hc.safe

structure Trial (P Q : ZMod N → ZMod N → ℂ)
    (U : ZMod N → ZMod N → ZMod N → ℂ) (D : ZMod N → ZMod N → ℂ) (r : ℝ) : Prop where
  price : 0 ≤ r
  start : ∀ x, Good (U x)
  plus : ∀ x, Good (D + turn (lead Q+U) x + (2:ℝ) • lead P x)
  minus : ∀ x, Good (D - turn (lead Q+U) x)
  diag : ∀ y, ‖D y y‖ ≤ 2*r

omit [NeZero N] in
lemma norm_budget {D₁ : ZMod N → ZMod N → ℂ} {y : ZMod N}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h₁ : ‖D₀ y y‖ ≤ 2*r) (h₂ : ‖D₁ y y‖ ≤ b) :
    ‖(1+a • D₀+a^2 • D₁) y y‖ ≤ (1+a*r+a^2*b)^2 := by
  simp only [Pi.add_apply,Pi.one_apply,Pi.smul_apply]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (le_refl _)).trans ?_)
  rw [norm_one,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ha,abs_of_nonneg (sq_nonneg _)]
  linarith only [sq_nonneg (a*r+a^2*b),mul_le_mul_of_nonneg_left h₁ ha,
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg a),mul_nonneg (sq_nonneg a) hb]

omit [NeZero N] in
theorem Trial.bid {D₁ : ZMod N → ZMod N → ℂ} (h : Trial P Q U D₀ r)
    (hb : 0 ≤ b) (h₁ : ∀ x, Good (D₁ + turn (site Q) x - (2:ℝ) • site P x))
    (h₂ : ∀ x, Good (D₁ - turn (site Q) x))
    (h₃ : ∀ y, ‖D₁ y y‖ ≤ b) (T : Set (ZMod N)) : Bid T Q r b := by
  have hr := h.price
  refine ⟨hb,fun t ht => ⟨site (1 + (t:ℂ) • Q) + t • U,1+t • D₀+t^2 • D₁,?_⟩⟩
  refine ⟨by positivity,fun x => ?_,fun x => ?_,fun x => ?_,
    fun y _ => norm_budget ht hb (h.diag y) (h₃ y)⟩
  · rw [Pi.add_apply,add_sub_cancel_left,Pi.smul_apply]
    exact (h.start _).scale ht
  · rw [expansion,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,Pi.one_apply]
    exact pivot_plus (h.plus x) (h₁ x) ht
  rw [expansion,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,Pi.one_apply]
  exact pivot_minus (h.minus x) (h₂ x) ht

end
end Linnik2.Finch.Azalea

end

/- AzaleaEnd -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

open ZMod
variable {N : ℕ} [NeZero N]
variable {w h v : ZMod N → ℂ} {P Q : ZMod N → ZMod N → ℂ}
variable {D₀ : ZMod N → ZMod N → ℂ} {T S : Set (ZMod N)}
variable {U V : ZMod N → ZMod N → ZMod N → ℂ}

omit [NeZero N] in
lemma Trial.close (h : Trial P Q U D₀ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hP : Shade (site P) a) (hQ : Shade (turn (site Q)) b)
    (T : Set (ZMod N)) : Bid T Q r (2*a+b) := by
  obtain ⟨D,hd,hu⟩ := hP
  obtain ⟨E,he,hv⟩ := hQ
  refine h.bid (D₁:=(2:ℝ) • D+E) (by positivity) (fun x => ?_) (fun x => ?_) (fun y => ?_) _
  · have q := ((hd x).2.scale (show (0:ℝ) ≤ 2 by norm_num)).add (he x).1
    rw [smul_sub] at q
    convert q using 1
    abel
  · have q := ((Good.mid (hd x).1 (hd x).2).twice).add (he x).2
    rwa [add_sub_assoc]
  rw [Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hv y))
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (hu y) (by norm_num)

variable {M B C W J₁ : ZMod N → ZMod N → ZMod N → ℂ}

structure Board (P Q : ZMod N → ZMod N → ℂ) (M B C W J₁ : ZMod N → ZMod N → ZMod N → ℂ)
    (D : ZMod N → ZMod N → ℂ) : Prop where
  mGood : ∀ x, Good (M x)
  bGood : ∀ x, Good (B x)
  cGood : ∀ x, Good (C x)
  first : ∀ x, B x + C x = D + lead P x + W x
  second : ∀ x, turn (M + lead Q) x + B x - C x + lead P x = turn J₁ x
  diag : ∀ y, D y y = 0

omit [NeZero N] in
theorem Board.trial (h : Board P Q M B C W J₁ D₀)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : Shade W a) (hj : Shade (turn J₁) b) :
    ∃ D, Trial P Q M D ((a+b)/2) := by
  obtain ⟨A,he,hu⟩ := hw
  obtain ⟨E,hh,hv⟩ := hj
  refine ⟨D₀+A+E,by positivity,h.mGood,fun x => ?_,fun x => ?_,fun y => ?_⟩
  · have q := ((h.cGood x).twice.add (he x).2).add (hh x).1
    convert q using 1
    rw [add_comm (lead Q),←h.second x,two_smul,two_smul]
    linear_combination -(h.first x)
  · have q := ((h.bGood x).twice.add (he x).2).add (hh x).2
    convert q using 1
    rw [add_comm (lead Q),←h.second x,two_smul]
    linear_combination -(h.first x)
  simp only [Pi.add_apply,h.diag,zero_add]
  exact (norm_add_le _ _).trans ((add_le_add (hu y) (hv y)).trans_eq (by ring))

end
end Linnik2.Finch.Azalea

end

/- AzaleaKey -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ash Lilt ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → ℂ} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

/-- The fifth P slot stores the coefficient of the second input variable. -/
def slot (u : Tag) (f : ℤ) : Tag :=
  {u with p := {u.p with e := f}}

def strip (u : Tag) : Tag := slot u 0

def pairTag (u v : Tag) := slot (v.minus u) (v.y-v.z)

def rotate (u : Tag) := slot {u with z := -u.z} (u.p.e+u.z)

def edge (u : Tag) : Prop := u.p.e = 0 ∨ u.y-u.z-u.p.e = 0
instance (u : Tag) : Decidable (edge u) := by unfold edge; infer_instance

def siteKey (j : ℕ) (x y t : ZMod N) (u : Tag) :=
  (y*(u.y : ZMod N) + (x-y)*(u.z : ZMod N) + (t-y)*(u.p.e:ZMod N)) * (2:ZMod N)^(j+1)

def ray (p q : ℕ → ℂ) (j : ℕ) (x y t : ZMod N) (u : Tag) :=
  tag p q j (strip u) * stdAddChar (siteKey j x y t u)

def arc (p q : ℕ → ℂ) (j : ℕ) (x y t : ZMod N) (u : Tag) : ℝ :=
  ((ray p q j x y t u).re + (ray p q j x t y u).re) / 2

lemma ray_rotate (p q : ℕ → ℂ) (j : ℕ) (x y t : ZMod N) (u : Tag) :
    ray p q j x y t (rotate u) = ray p q j (y+t-x) y t u := by
  have he : siteKey j x y t (rotate u) = siteKey j (y+t-x) y t u := by
    simp only [siteKey,rotate,slot,Int.cast_neg,Int.cast_add]
    ring
  rw [ray,he]
  rfl

lemma arc_rotate (p q : ℕ → ℂ) (j : ℕ) (x y t : ZMod N) (u : Tag) :
    arc p q j x y t (rotate u) = arc p q j (y+t-x) y t u := by
  simp only [arc,ray_rotate,add_comm t y]

lemma ray_pair (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1)
    (j : ℕ) (x y t : ZMod N) (u v : Tag) :
    ray p q j x y t (pairTag u v) =
      conj (tune p q j x y (strip u)) * tune p q j x t (strip v) := by
  have he : siteKey j x y t (pairTag u v) =
      key j x t (strip v) + -key j x y (strip u) := by
    simp only [siteKey,key,pairTag,strip,slot,Tag.minus,Int.cast_sub]
    ring
  have hs : strip (pairTag u v) = (strip v).minus (strip u) := by
    simp [strip,slot,pairTag,Tag.minus,Chord.minus]
  rw [ray,he,hs,AddChar.map_add_eq_mul,Spectral.char_neg]
  simp only [tune,tag,Tag.minus,play_minus hp,play_minus hq,map_mul]
  ring

end
end Linnik2.Finch.Azalea

end

/- AzaleaTile -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ash Lilt ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → ℂ} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

def sheet (A : Panel) : Poly :=
  A.flatMap fun a => A.map fun b => (pairTag b.1 a.1,dot a.2 b.2)

def stone (p q : ℕ → ℂ) (j : ℕ) (l : Poly) (x y t : ZMod N) :=
  (cash (arc p q j x y t) l : ℂ)

def beam (p q : ℕ → ℂ) (j : ℕ) (A : Panel) (n : ℕ) (x y : ZMod N) :=
  vector n (fun u => tune p q j x y (strip u)) A

lemma arc_pair (p q : ℕ → ℂ) (j : ℕ) (x y t : ZMod N) (A : Panel) :
    cash (arc p q j x y t) (sheet A) =
      (cash (fun u => (ray p q j x y t u).re) (sheet A) +
       cash (fun u => (ray p q j x t y u).re) (sheet A)) / 2 := by
  unfold cash
  unfold arc
  have he (l : Poly) :
      (l.map fun u => (u.2:ℝ) *
        (((ray p q j x y t u.1).re+(ray p q j x t y u.1).re)/2)).sum =
      ((l.map fun u => (u.2:ℝ)*(ray p q j x y t u.1).re).sum +
      (l.map fun u => (u.2:ℝ)*(ray p q j x t y u.1).re).sum)/2 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      ring
  exact he _

lemma cash_sheet (F : Tag → ℝ) (A : Panel) :
    cash F (sheet A) = ∑ i : Fin A.length, ∑ l : Fin A.length,
      (dot (A.get i).2 (A.get l).2:ℝ)*F (pairTag (A.get l).1 (A.get i).1) := by
  rw [sheet,cash_flat]
  refine sum_congr rfl fun i _ => ?_
  rw [cash,List.map_map,sum_list]
  rfl

lemma beam_eval (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1)
    (j : ℕ) (x y t : ZMod N) {A : Panel} (ha : Wide A n) :
    cash (fun u => (ray p q j x y t u).re) (sheet A) =
      (∑ i, beam p q j A n x t i * conj (beam p q j A n x y i)).re := by
  rw [cash_sheet]
  simp only [beam,vector,map_sum,map_mul,sum_mul]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  simp only [Complex.re_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [ray_pair hp hq,← Complex.re_ofReal_mul,←Complex.re_sum]
  congr 1
  rw [Complex.ofReal_intCast,dot_entry _ _ (ha _ (List.get_mem A r)),sum_mul]
  refine sum_congr rfl fun i _ => ?_
  ring

end
end Linnik2.Finch.Azalea

end

/- AzaleaGram -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ash Lilt ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → ℂ} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

omit [Fintype I] in
lemma Good.block (v : I → ℂ) : Good (fun i j => ((v j * conj (v i)).re : ℂ)) := by
  have h := ((Good.shell v).add (Good.shell fun i => conj (v i))).scale
    (show (0:ℝ) ≤ 1/2 by norm_num)
  convert h using 1
  funext i j
  simp only [Azalea.shell,Pi.smul_apply,Pi.add_apply,Complex.real_smul,starRingEnd_self_apply]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

lemma stone_good (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1)
    (j : ℕ) (A : Panel) (x : ZMod N) : Good (stone p q j (sheet A) x) := by
  obtain ⟨n,hn⟩ := panel_cap A
  let V := fun i y => beam p q j A n x y i
  have he : stone p q j (sheet A) x =
      ∑ i, fun y t => ((V i t * conj (V i y)).re : ℂ) := by
    funext y t
    unfold stone
    rw [arc_pair,beam_eval hp hq _ _ _ _ hn,beam_eval hp hq _ _ _ _ hn]
    have hx : (∑ i, V i y * conj (V i t)).re = (∑ i, V i t * conj (V i y)).re := by
      rw [Complex.re_sum,Complex.re_sum]
      refine sum_congr rfl fun i _ => ?_
      simp [Complex.mul_re];ring
    change (↑(((∑ i, V i t * conj (V i y)).re+(∑ i, V i y * conj (V i t)).re)/2) : ℂ) = _
    rw [hx,add_self_div_two,Complex.re_sum,Complex.ofReal_sum]
    simp only [Finset.sum_apply]
  rw [he]
  exact Good.sum _ _ fun i _ => Good.block (V i)

def tiles (As : List Panel) := As.flatMap sheet

lemma stone_add (p q : ℕ → ℂ) (j : ℕ) (l d : Poly) :
    stone (N:=N) p q j (l++d) = stone p q j l + stone p q j d := by
  funext x y t
  simp only [stone,cash_append,Complex.ofReal_add,Pi.add_apply]

lemma tiles_good (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1)
    (j : ℕ) (A : List Panel) (x : ZMod N) : Good (stone p q j (tiles A) x) := by
  induction A with
  | nil =>
    have h : stone p q j (tiles []) x = 0 := by ext; simp [stone,tiles,cash]
    rw [h]
    exact .zero
  | cons a A ih =>
    rw [show tiles (a::A)=sheet a ++ tiles A by rfl,stone_add,Pi.add_apply]
    exact (stone_good hp hq j a x).add ih

end
end Linnik2.Finch.Azalea

end

/- AzaleaDye -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

open ZMod
variable {N : ℕ} [NeZero N]
variable {w h v : ZMod N → ℂ} {P Q : ZMod N → ZMod N → ℂ}
variable {D₀ : ZMod N → ZMod N → ℂ} {T S : Set (ZMod N)}
variable {U V : ZMod N → ZMod N → ZMod N → ℂ}

omit [NeZero N] in
lemma Shade.zero : Shade (0 : ZMod N → ZMod N → ZMod N → ℂ) 0 := by
  refine ⟨0,fun x => ?_,fun y => by simp⟩
  simp only [Pi.zero_apply,add_zero,sub_zero]
  exact ⟨Good.zero,Good.zero⟩

omit [NeZero N] in
lemma Shade.neg (h : Shade U a) : Shade (-U) a := by
  obtain ⟨D,hd,he⟩ := h
  refine ⟨D,fun x => ?_,he⟩
  rw [Pi.neg_apply,←sub_eq_add_neg,sub_neg_eq_add]
  exact (hd x).symm

omit [NeZero N] in
lemma Shade.signed (h : Shade U a) (b : ℝ) : Shade (b • U) (|b| * a) := by
  rcases le_total 0 b with hb|hb
  · rw [abs_of_nonneg hb];exact h.scale hb
  rw [abs_of_nonpos hb]
  simpa only [neg_smul,smul_neg,neg_neg] using h.neg.scale (neg_nonneg.mpr hb)

def realOuter (f : I → ℂ) (i j : I) := ((f j * conj (f i)).re : ℂ)

def duo (c : ℂ) (f g : I → ℂ) (i j : I) :=
  (((c*f i*g j).re+(c*f j*g i).re : ℝ) : ℂ)

omit [Fintype I] in
lemma duo_good {c : ℂ} (hc : ‖c‖ = 1) (f g : I → ℂ) :
    Good (realOuter f + realOuter g + duo c f g) := by
  have he : c * conj c = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hc]
    norm_num
  convert Good.block (fun i => conj (f i) + c*g i) using 1
  funext i j
  simp only [realOuter,duo,Pi.add_apply,← Complex.ofReal_add,map_add,
    map_mul,starRingEnd_self_apply]
  have hx : (conj (f j)+c*g j)*(f i+conj c*conj (g i)) =
      f i * conj (f j)+g j*conj (g i)+c*f i*g j+conj (c*f j*g i) := by
    simp only [map_mul]
    linear_combination g j * conj (g i) * he
  rw [hx]
  congr 1
  simp [Complex.add_re,Complex.mul_re]
  ring

end
end Linnik2.Finch.Azalea

end

/- AzaleaDuo -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ash Lilt ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → ℂ} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

omit [NeZero N] in
lemma realOuter_diag (f : ZMod N → ℂ) (h : ∀ x, ‖f x‖ = 1) (i : ZMod N) :
    realOuter f i i = 1 := by
  rw [realOuter,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,h]
  norm_num

omit [NeZero N] in
lemma duo_shade (c f g : ZMod N → ℂ) (hc : ∀ x, ‖c x‖ = 1)
    (hf : ∀ x, ‖f x‖ = 1) (hg : ∀ x, ‖g x‖ = 1) :
    Shade (fun x => duo (c x) f g) 2 := by
  refine ⟨realOuter f + realOuter g,fun x => ⟨duo_good (hc x) _ _,?_⟩,fun y => ?_⟩
  · have he : duo (-(c x)) f g = -duo (c x) f g := by
      funext y t
      simp only [duo,Pi.neg_apply,neg_mul,Complex.neg_re,← neg_add,Complex.ofReal_neg]
    rw [sub_eq_add_neg,←he]
    exact duo_good (by rw [norm_neg,hc]) _ _
  rw [Pi.add_apply,Pi.add_apply,realOuter_diag _ hf,realOuter_diag _ hg,one_add_one_eq_two]
  norm_num

def crystal (p q : ℕ → ℂ) (j : ℕ) (u : Tag) (x y t : ZMod N) :=
  (arc p q j x y t u : ℂ)

lemma crystal_shade (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1)
    (j : ℕ) (u : Tag) : Shade (crystal (N:=N) p q j u) 1 := by
  let z := (2:ZMod N)^(j+1)
  let c (x : ZMod N) := tag p q j (strip u) * stdAddChar (x*(u.z:ZMod N)*z)
  let f (y : ZMod N) := stdAddChar (y*((u.y:ZMod N)-(u.z:ZMod N)-(u.p.e:ZMod N))*z)
  let g (t : ZMod N) := stdAddChar (t*(u.p.e:ZMod N)*z)
  have he (x y t : ZMod N) : ray p q j x y t u = c x*f y*g t := by
    unfold ray c f g z
    have hh : siteKey j x y t u =
        (x*(u.z:ZMod N))*(2:ZMod N)^(j+1) + (y*((u.y:ZMod N)-(u.z:ZMod N)-(u.p.e:ZMod N)))*(2:ZMod N)^(j+1) +
          (t*(u.p.e:ZMod N))*(2:ZMod N)^(j+1) := by
      simp only [siteKey];ring
    rw [hh,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]
    simp only [mul_assoc]
  have hc := duo_shade c f g (by intro x;simp [c,tag_unit hp hq,stdAddChar_apply])
    (by intro y;simp [f,stdAddChar_apply]) (by intro t;simp [g,stdAddChar_apply])
  have hs := hc.scale (by norm_num : (0:ℝ) ≤ 1/2)
  norm_num only [one_div,inv_mul_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)] at hs
  convert hs using 1
  funext x y t
  simp only [crystal,arc,he,duo,Pi.smul_apply,Complex.real_smul]
  push_cast
  ring

end
end Linnik2.Finch.Azalea

end

/- AzaleaCollect -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ash Lilt ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → ℂ} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

def merge (l : Poly) := blend (natural (l.map fun u => (u.1.face,u.2)))

def size : Poly → ℤ
  | [] => 0
  | u::d => |u.2| + size d

def count (l : Poly) := size (merge l)

lemma size_nonneg (l : Poly) : 0 ≤ size l := by
  induction l with
  | nil => exact le_rfl
  | cons v l ih => rw [size];exact add_nonneg (abs_nonneg _) ih

lemma ray_neg (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1)
    (j : ℕ) (x y t : ZMod N) (u : Tag) :
    ray p q j x y t u.neg = conj (ray p q j x y t u) := by
  have he : siteKey j x y t u.neg = -siteKey j x y t u := by
    simp only [siteKey,Tag.neg,Chord.neg,Int.cast_neg]
    ring
  have hr : strip u.neg = (strip u).neg := by simp [strip,slot,Tag.neg,Chord.neg]
  rw [ray,he,hr,Spectral.char_neg]
  simp only [ray,tag,Tag.neg,play_neg hp,play_neg hq,map_mul]

lemma stone_merge (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1) (j : ℕ) (l : Poly) :
    stone (N:=N) p q j (merge l) = stone p q j l := by
  funext x y t
  simp only [stone,merge,cash_blend,natural,cash_chain]
  have he (d : Poly) : (d.map fun v => [v]).flatten = d := by induction d <;> simp_all
  rw [he]
  have hv (v : Tag) : arc p q j x y t v.face = arc p q j x y t v := by
    rw [Tag.face]
    split
    · simp only [arc,ray_neg hp hq,Complex.conj_re]
    rfl
  clear he
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,cash_cons,hv,Complex.ofReal_add,ih]

lemma stone_cons (p q : ℕ → ℂ) (j : ℕ) (u : Tag × ℤ) (l : Poly) :
    stone (N:=N) p q j (u::l) = (u.2:ℝ) • crystal p q j u.1 + stone p q j l := by
  funext x y t
  simp only [stone,cash_cons,crystal,Pi.add_apply,Pi.smul_apply,Complex.real_smul,
    Complex.ofReal_add,Complex.ofReal_mul]

lemma stone_cover (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1) (j : ℕ) (l : Poly) :
    Shade (stone (N:=N) p q j l) (size l) := by
  induction l with
  | nil =>
    have he : stone (N:=N) p q j [] = 0 := by ext;simp [stone,cash]
    rw [he,size,Int.cast_zero]
    exact Shade.zero
  | cons u l ih =>
    rw [stone_cons,size,Int.cast_add,Int.cast_abs]
    exact (by simpa only [mul_one] using (crystal_shade (N:=N) hp hq j u.1).signed u.2 :
      Shade ((u.2:ℝ) • crystal (N:=N) p q j u.1) |(u.2:ℝ)|).add ih

lemma stone_count (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1) (j : ℕ) (l : Poly) :
    Shade (stone (N:=N) p q j l) (count l) := by
  rw [←stone_merge hp hq j l,count]
  exact stone_cover hp hq _ _

end
end Linnik2.Finch.Azalea

end

/- AzaleaStrip -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ash Lilt ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → ℂ} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

def swing (l : Poly) := l.map fun w => (rotate w.1,w.2)
def reverse (l : Poly) := l.map fun w => (w.1,-w.2)
def deck (l : Poly) := l.map fun w => (strip w.1,w.2)
def rim (l : Poly) := l.filter fun w => edge w.1
def core (l : Poly) := l.filter fun w => ¬ edge w.1
def still (l : Poly) := l.filter fun w => w.1.z = 0
def drift (l : Poly) := l.filter fun w => w.1.z ≠ 0

def face (p q : ℕ → ℂ) (j : ℕ) (l : Poly) :=
  (1/2:ℝ) • pay (N:=N) (meter (tune p q j)) (deck l)

lemma stone_swing (p q : ℕ → ℂ) (j : ℕ) (l : Poly) :
    stone (N:=N) p q j (swing l) = turn (stone p q j l) := by
  funext x y t
  simp only [turn,stone,swing]
  induction l with
  | nil => simp [cash]
  | cons a l ih => simp only [List.map_cons,cash_cons,arc_rotate,Complex.ofReal_add,ih]

lemma stone_reverse (p q : ℕ → ℂ) (j : ℕ) (l : Poly) :
    stone (N:=N) p q j (reverse l) = -stone p q j l := by
  funext x y t
  simp only [stone,reverse,Pi.neg_apply]
  induction l with
  | nil => simp [cash]
  | cons a l ih =>
    simp only [List.map_cons,cash_cons,Complex.ofReal_add,Int.cast_neg,neg_mul,Complex.ofReal_neg,ih]
    ring

lemma split_rim (p q : ℕ → ℂ) (j : ℕ) (l : Poly) :
    stone (N:=N) p q j l = stone p q j (rim l)+stone p q j (core l) := by
  induction l with
  | nil =>
    have he : stone (N:=N) p q j [] = 0 := by ext;simp [stone,cash]
    simp [rim,core,he]
  | cons a l ih =>
    by_cases h : edge a.1
    · simp only [rim,core] at *
      simp [h,stone_cons,ih,add_assoc]
    simp only [rim,core] at *
    simp [h,stone_cons,ih,add_left_comm]

lemma split_still (p q : ℕ → ℂ) (j : ℕ) (l : Poly) :
    stone (N:=N) p q j l = stone p q j (still l)+stone p q j (drift l) := by
  induction l with
  | nil =>
    have he : stone (N:=N) p q j [] = 0 := by ext;simp [stone,cash]
    simp [still,drift,he]
  | cons a l ih =>
    by_cases h : a.1.z = 0
    · simp only [still,drift] at *
      simp [h,stone_cons,ih,add_assoc]
    simp only [still,drift] at *
    simp [h,stone_cons,ih,add_left_comm]

end
end Linnik2.Finch.Azalea

end

/- AzaleaRim -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ash Lilt ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → ℂ} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

lemma arc_diag (p q : ℕ → ℂ) (j : ℕ) (u : Tag) (x y : ZMod N) :
    arc p q j x y y u = (tune p q j x y (strip u)).re := by
  rw [arc,add_self_div_two]
  simp [ray,tune,key,siteKey,strip,slot]

lemma arc_edge (p q : ℕ → ℂ) (j : ℕ) (hu : edge u) (x y t : ZMod N) :
    arc p q j x y t u =
      ((tune p q j x y (strip u)).re + (tune p q j x t (strip u)).re)/2 := by
  rcases hu with hh|hh
  · have he (v w : ZMod N) : ray p q j x v w u = tune p q j x v (strip u) := by
      simp [ray,tune,key,siteKey,hh,strip,slot]
    simp only [arc,he]
  have he (v w : ZMod N) : ray p q j x v w u = tune p q j x w (strip u) := by
    have hj : u.p.e = u.y-u.z := by omega
    have hk : siteKey j x v w u = key j x w (strip u) := by
      simp only [siteKey,key,hj,strip,slot,Int.cast_sub]
      ring
    rw [ray,tune,hk]
  rw [arc,he,he,add_comm]

lemma arc_still (p q : ℕ → ℂ) (j : ℕ) (hu : u.z = 0) (x y t : ZMod N) :
    arc p q j x y t u = arc p q j 0 y t u := by simp [arc,ray,siteKey,hu]

lemma face_entry (p q : ℕ → ℂ) (j : ℕ) (l : Poly) (x y t : ZMod N) :
    lead (face p q j l) x y t =
    ↑(cash (fun u => ((tune p q j x y (strip u)).re +
      (tune p q j x t (strip u)).re)/2) l) := by
  simp only [lead,face,deck,pay,meter,Pi.smul_apply,Complex.real_smul,map_mul,
    Complex.conj_ofReal]
  induction l with
  | nil => simp [cash]
  | cons a l ih =>
    simp only [List.map_cons,cash_cons,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at *
    linear_combination ih

lemma rim_lead (p q : ℕ → ℂ) (j : ℕ) (l : Poly) :
    lead (face (N:=N) p q j (rim l)) = stone p q j (rim l) := by
  funext x y t
  rw [face_entry,stone]
  apply congrArg Complex.ofReal
  unfold cash
  apply congrArg List.sum
  exact List.map_congr_left fun a ha => by rw [arc_edge p q j (of_decide_eq_true
    (List.mem_filter.mp ha).2)]

end
end Linnik2.Finch.Azalea

end

/- AzaleaStill -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ash Lilt ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → ℂ} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

lemma face_lead_diag (p q : ℕ → ℂ) (j : ℕ) (l : Poly) (x y : ZMod N) :
    lead (face p q j l) x y y = stone p q j l x y y := by
  rw [face_entry,stone]
  simp only [add_self_div_two]
  have he : arc p q j x y y = fun u => (tune p q j x y (strip u)).re :=
    funext fun u => arc_diag p q j u x y
  rw [he]

lemma stone_still (p q : ℕ → ℂ) (j : ℕ) (l : Poly) (x : ZMod N) :
    stone p q j (still l) x = stone p q j (still l) 0 := by
  funext y t
  unfold stone cash
  apply congrArg Complex.ofReal
  apply congrArg List.sum
  exact List.map_congr_left fun a ha => by rw [arc_still p q j (of_decide_eq_true
    (List.mem_filter.mp ha).2)]

lemma lead_still (p q : ℕ → ℂ) (j : ℕ) (l : Poly) (x : ZMod N) :
    lead (face p q j (still l)) x = lead (face p q j (still l)) 0 := by
  have hv (x y t : ZMod N) :
      lead (face p q j (still l)) x y t =
      (stone p q j (still l) x y y + stone p q j (still l) x t t) / 2 := by
    rw [←face_lead_diag,←face_lead_diag]
    simp only [lead,face,pay,Pi.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal]
    ring
  funext y t
  rw [hv,hv,stone_still p q j l x]

lemma turn_still (p q : ℕ → ℂ) (j : ℕ) (l : Poly) :
    turn (lead (face (N:=N) p q j (still l))) = lead (face p q j (still l)) := by
  funext x y t
  rw [turn,lead_still p q j l (y+t-x),lead_still p q j l x]

lemma face_add (p q : ℕ → ℂ) (j : ℕ) (l d : Poly) :
    face (N:=N) p q j (l++d) = face p q j l + face p q j d := by
  rw [face,deck,List.map_append,pay_add,smul_add]
  rfl

omit [NeZero N] in
lemma lead_add (P Q : ZMod N → ZMod N → ℂ) : lead (P+Q) = lead P + lead Q := by
  funext x y t
  simp only [lead,Pi.add_apply,map_add]
  ring

omit [NeZero N] in
lemma lead_neg (P : ZMod N → ZMod N → ℂ) : lead (-P) = -lead P := by
  funext x y t
  simp only [lead,Pi.neg_apply,map_neg,neg_add]

end
end Linnik2.Finch.Azalea

end

/- AzaleaChalk -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ash Lilt ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → ℂ} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

omit [NeZero N] in
lemma turn_add (U V : ZMod N → ZMod N → ZMod N → ℂ) : turn (U+V) = turn U + turn V := rfl

omit [NeZero N] in
lemma turn_neg (U : ZMod N → ZMod N → ZMod N → ℂ) : turn (-U) = -turn U := rfl

omit [NeZero N] in
lemma turn_twice (U : ZMod N → ZMod N → ZMod N → ℂ) : turn (turn U) = U := by
  funext x y t
  rw [turn,turn,sub_sub_cancel]

structure Chalk where
  m : List Panel
  b : List Panel
  c : List Panel

namespace Chalk

def W (d : Chalk) := tiles d.b ++ tiles d.c
def packet (d : Chalk) := tiles d.m ++ swing (tiles d.b ++ reverse (tiles d.c) ++ rim (drift d.W))
def X (d : Chalk) := still d.W ++ rim (drift d.W)
def Y (d : Chalk) := still d.W ++ rim d.packet
def Z (d : Chalk) := core (drift d.W)
def price (d : Chalk) := count d.Z + count (swing (core d.packet))

def aux (p q : ℕ → ℂ) (j : ℕ) (d : Chalk) :=
  stone (N:=N) p q j (still d.W) 0 - lead (face p q j (still d.W)) 0

lemma account (p q : ℕ → ℂ) (j : ℕ) (d : Chalk) (x : ZMod N) :
    stone p q j (tiles d.b) x + stone p q j (tiles d.c) x =
      aux p q j d + lead (face p q j d.X) x + stone p q j d.Z x := by
  rw [X,Z,face_add,lead_add,Pi.add_apply,rim_lead,aux]
  have he := split_still (N:=N) p q j d.W
  rw [split_rim p q j (drift d.W),show d.W = tiles d.b ++ tiles d.c from rfl,
    stone_add p q j (tiles d.b) (tiles d.c)] at he
  have ht := congrFun he x
  simp only [Pi.add_apply] at ht
  rw [ht,stone_still _ _ _ _ x,lead_still _ _ _ _ x]
  abel

lemma counter (p q : ℕ → ℂ) (j : ℕ) (d : Chalk) (x : ZMod N) :
    turn (stone p q j (tiles d.m) + lead (-face p q j d.Y)) x + stone p q j (tiles d.b) x -
      stone p q j (tiles d.c) x + lead (face p q j d.X) x = turn (stone p q j (core d.packet)) x := by
  have he := congrArg turn (split_rim (N:=N) p q j d.packet)
  rw [turn_add,←rim_lead] at he
  have hj : turn (stone (N:=N) p q j d.packet) =
      turn (stone p q j (tiles d.m)) +
      (stone p q j (tiles d.b) + -stone p q j (tiles d.c) + stone p q j (rim (drift d.W))) := by
    rw [packet,stone_add,stone_swing,turn_add,turn_twice,stone_add,stone_add,stone_reverse]
  rw [hj] at he
  rw [Y,X,face_add,face_add,lead_neg,lead_add,lead_add,turn_add,turn_neg,turn_add,
    turn_still,rim_lead p q j (drift d.W)]
  have ht := congrFun he x
  simp only [Pi.add_apply,Pi.neg_apply] at ht ⊢
  linear_combination (norm:=abel) ht

end Chalk

end
end Linnik2.Finch.Azalea

end

/- AzaleaPrice -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ash Lilt ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → ℂ} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

lemma count_nn (l : Poly) : 0 ≤ count l := size_nonneg _

namespace Chalk

lemma price_nn (d : Chalk) : 0 ≤ d.price := add_nonneg (count_nn _) (count_nn _)

lemma board (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1) (j : ℕ) (d : Chalk) :
    Board (face p q j d.X) (-face p q j d.Y) (stone p q j (tiles d.m))
      (stone p q j (tiles d.b)) (stone p q j (tiles d.c))
      (stone p q j d.Z) (stone p q j (core d.packet)) (aux (N:=N) p q j d) := by
  refine ⟨tiles_good hp hq _ _,tiles_good hp hq _ _,tiles_good hp hq _ _,
    account p q j d,counter p q j d,fun y => ?_⟩
  rw [aux,Pi.sub_apply,Pi.sub_apply,face_lead_diag,sub_self]

theorem enter (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1) (j : ℕ) (d : Chalk) :
    ∃ D, Trial (face p q j d.X) (-face p q j d.Y) (stone (N:=N) p q j (tiles d.m)) D
      ((d.price:ℝ)/2) := by
  rw [price,Int.cast_add]
  have hs := stone_count (N:=N) hp hq j (swing (core d.packet))
  rw [stone_swing] at hs
  have hn (l : Poly) : 0 ≤ (count l:ℝ) := by exact_mod_cast count_nn l
  exact (board hp hq _ d).trial (hn _) (hn _) (stone_count hp hq _ _) hs

def totalBill (d : Chalk) (k : ℤ) :=
  d.price + total (target k ++ deck d.Y)

end Chalk

end
end Linnik2.Finch.Azalea

end

/- AzaleaMirror -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ash Lilt ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → ℂ} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

def mirror (l : Poly) : Panel :=
  l.flatMap fun w => [(w.1,[w.2]),(w.1.neg,[w.2])]

lemma wide_mirror (l : Poly) : Wide (mirror l) 1 := by
  intro v hv
  obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl <;> simp

lemma beam_mirror (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1)
    (j : ℕ) (x y : ZMod N) (l : Poly) (i : Fin 1) :
    beam p q j (mirror l) 1 x y i = 4 * face p q j l x y := by
  have hi : i = 0 := Subsingleton.elim ..
  rw [hi,beam,vector,←sum_list (mirror l) (fun a => Ash.entry a.2 (0:Fin 1) * tune p q j x y (strip a.1))]
  simp only [face,pay,meter,deck,Pi.smul_apply,Complex.real_smul,mirror]
  induction l with
  | nil => simp [cash]
  | cons a l ih =>
    have h : strip a.1.neg = (strip a.1).neg := by simp [strip,slot,Tag.neg,Chord.neg]
    have hx (z : ℂ) : z + conj z = 2 * (z.re:ℂ) := by
      apply Complex.ext <;> simp
      ring
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,
      List.sum_cons,cash_cons,h,tune_neg hp hq] at *
    have hc : Ash.entry [a.2] (0:Fin 1) = (a.2:ℂ) := rfl
    rw [hc]
    push_cast at *
    linear_combination ih + (a.2:ℂ) * hx (tune p q j x y (strip a.1))

lemma face_real (p q : ℕ → ℂ) (j : ℕ) (x y : ZMod N) (l : Poly) :
    conj (face p q j l x y) = face p q j l x y := by
  simp only [face,pay,Pi.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal]

end
end Linnik2.Finch.Azalea

end

/- AzaleaEnvelope -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ash Lilt ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → ℂ} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

lemma mirror_site (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1) (j : ℕ) (l : Poly) :
    site (face (N:=N) p q j l) = (1/16:ℝ) • stone p q j (sheet (mirror l)) := by
  funext x y t
  rw [site,shell,face_real,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Complex.real_smul,
    stone,arc_pair,beam_eval hp hq _ _ _ _ (wide_mirror l),
    beam_eval hp hq _ _ _ _ (wide_mirror l)]
  simp only [Fin.sum_univ_one,beam_mirror hp hq,map_mul,map_ofNat,face_real]
  unfold face pay
  simp only [Pi.smul_apply,Complex.real_smul]
  simp only [←Complex.ofReal_mul,show (4:ℂ) = ((4:ℝ):ℂ) by norm_num,Complex.ofReal_re]
  push_cast
  ring

def weight (l : Poly) : ℝ := (1/16:ℝ) * size (sheet (mirror l))
def cost (l : Poly) : ℝ := (1/16:ℝ) * size (swing (sheet (mirror l)))

lemma weight_nn (l : Poly) : 0 ≤ weight l :=
  mul_nonneg (by norm_num) (by exact_mod_cast size_nonneg _)
lemma cost_nn (l : Poly) : 0 ≤ cost l :=
  mul_nonneg (by norm_num) (by exact_mod_cast size_nonneg _)

lemma weight_paid (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1) (j : ℕ) (l : Poly) :
    Shade (site (face (N:=N) p q j l)) (weight l) := by
  rw [mirror_site hp hq,weight]
  exact (stone_cover hp hq _ _).scale (by norm_num)

lemma cost_paid (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1) (j : ℕ) (l : Poly) :
    Shade (turn (site (-face (N:=N) p q j l))) (cost l) := by
  have he : site (-face (N:=N) p q j l) = site (face p q j l) := by
    funext x y t;simp [site,shell]
  rw [he,mirror_site hp hq,cost]
  have hh := (stone_cover (N:=N) hp hq j (swing (sheet (mirror l)))).scale
    (by norm_num : (0:ℝ) ≤ 1/16)
  rw [stone_swing] at hh
  exact hh

theorem Chalk.bid (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1)
    (j : ℕ) (d : Chalk) (T : Set (ZMod N)) :
    Bid T (-face p q j d.Y) ((d.price:ℝ)/2) (2*weight d.X+cost d.Y) := by
  obtain ⟨_,hc⟩ := Chalk.enter (N:=N) hp hq j d
  exact hc.close (weight_nn _) (cost_nn _) (weight_paid hp hq _ _) (cost_paid hp hq _ _) _

end
end Linnik2.Finch.Azalea

end

/- AzaleaCenter -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

omit [Fintype I] in
lemma Good.mean {A : J → I → I → ℂ} (h : ∀ j, Good (A j)) :
    Good (fun i k => 𝔼 j, A j i k) := by
  have ht := (Good.sum univ A (fun j _ => h j)).scale
    (show (0:ℝ) ≤ (Fintype.card J:ℝ)⁻¹ by positivity)
  convert ht using 1
  funext i k
  simp only [Pi.smul_apply,Finset.sum_apply,Complex.real_smul,expect_eq_sum_div_card,
    Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_inv_mul,card_univ]

omit [Fintype I] in
lemma shell_mean {v : J → I → ℂ} [Nonempty J] (i k : I) :
    (𝔼 j, shell (v j) i k) - shell (fun i => 𝔼 j, v j i) i k =
    𝔼 j, shell (fun i => v j i-𝔼 t, v t i) i k := by
  have hc (f : J → ℂ) : (𝔼 j, conj (f j)) = conj (𝔼 j, f j) := by
    simp only [expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]
  simp only [shell,map_sub,sub_mul,mul_sub,expect_sub_distrib,←expect_mul,←mul_expect,
    expect_const univ_nonempty,hc]
  ring

omit [Fintype I] in
lemma Good.jensen {v : J → I → ℂ} {A : J → I → I → ℂ} [Nonempty J]
    (h : ∀ j, Good (A j - Azalea.shell (v j))) :
    Good ((fun i k => 𝔼 j, A j i k) - Azalea.shell (fun i => 𝔼 j, v j i)) := by
  have hm := Good.mean (fun j => (h j).add (Good.shell (fun i => v j i-𝔼 t, v t i)))
  convert hm using 1
  funext i k
  simp only [Pi.add_apply,Pi.sub_apply,expect_add_distrib,expect_sub_distrib]
  have he := shell_mean (v:=v) i k
  linear_combination he

end
end Linnik2.Finch.Azalea

end

/- AzaleaMean -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

open ZMod
variable {N : ℕ} [NeZero N]
variable {w h v : ZMod N → ℂ} {P Q : ZMod N → ZMod N → ℂ}
variable {D₀ : ZMod N → ZMod N → ℂ} {T S : Set (ZMod N)}
variable {U V : ZMod N → ZMod N → ZMod N → ℂ}

variable [Nonempty I]
variable {F : I → ZMod N → ZMod N → ℂ}
variable {H : I → ZMod N → ZMod N → ZMod N → ℂ} {G₁ : I → ZMod N → ZMod N → ℂ}

omit [NeZero N] in
theorem Cert.mean (h : ∀ i, Cert T (F i) (H i) (G₁ i) r) :
    Cert T (fun x y => 𝔼 i, F i x y) (fun x y z => 𝔼 i, H i x y z)
      (fun y z => 𝔼 i, G₁ i y z) r := by
  refine ⟨(h (Classical.arbitrary I)).cost,fun x => ?_,fun x => ?_,fun x => ?_,fun y hy => ?_⟩
  · exact Good.jensen (v:=fun i => F i x) (A:=fun i => H i x) (fun i => (h i).first x)
  · have hh := Good.mean (fun i => (h i).plus x)
    convert hh using 1
    funext y z
    simp only [turn,Pi.add_apply,expect_add_distrib]
  · have hh := Good.mean (fun i => (h i).minus x)
    convert hh using 1
    funext y z
    simp only [turn,Pi.sub_apply,expect_sub_distrib]
  exact (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty fun i _ => (h i).diag y hy)

omit [NeZero N] in
theorem Bid.mean (h : ∀ i, Bid T (F i) r a) :
    Bid T (fun x y => 𝔼 i, F i x y) r a := by
  refine ⟨(h (Classical.arbitrary I)).1,fun t ht => ?_⟩
  choose U D hd using fun i => (h i).2 t ht
  have hh := Cert.mean hd
  refine ⟨fun x y z => 𝔼 i, U i x y z,fun y z => 𝔼 i, D i y z,?_⟩
  convert hh using 1
  funext x y
  simp only [Pi.add_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul,
    expect_add_distrib,expect_const univ_nonempty,←mul_expect]

end
end Linnik2.Finch.Azalea

end

/- AzaleaRates -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

open ZMod
variable {N : ℕ} [NeZero N]
variable {w h v : ZMod N → ℂ} {P Q : ZMod N → ZMod N → ℂ}
variable {D₀ : ZMod N → ZMod N → ℂ} {T S : Set (ZMod N)}
variable {U V : ZMod N → ZMod N → ZMod N → ℂ}

lemma Line.relax {s : ℝ} (h : Line S T Q r a) (hrs : r ≤ s) (hab : a ≤ b) :
    Line S T Q s b := by
  refine ⟨h.1.trans hab,fun t ht hu => (h.2 t ht ?_).le ?_⟩
  · exact (mul_le_mul_of_nonneg_left hab ht).trans hu
  gcongr

lemma Line.scale (h : Line S T Q r a) (hc : 0 ≤ b) :
    Line S T ((b:ℂ) • Q) (b*r) ((b+b^2)*a) := by
  have ha := h.1
  refine ⟨by positivity,fun t ht hu => ?_⟩
  have hl : t*b*a ≤ 1 := by
    refine le_trans ?_ hu
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (sq_nonneg _)) ha) ht
  have hh := h.2 (t*b) (by positivity) hl
  rw [Complex.ofReal_mul,←smul_smul] at hh
  apply hh.le
  nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg t) hc) ha]

open Ash Lilt
def series (P R : I → ℕ → ℂ) (j : I → ℕ) : Measure N :=
  Ash.mix (fun i => meter (tune (P i) (R i) (j i)))

def loss (d : Chalk) := 6 * (2*weight d.X+cost d.Y)

theorem Chalk.rate [Nonempty I] {P R : I → ℕ → ℂ}
    (hp : ∀ i j, ‖P i j‖ = 1) (hr : ∀ i j, ‖R i j‖ = 1)
    (j : I → ℕ) (d : Chalk) (S T : Set (ZMod N)) :
    Line S T (-pay (series P R j) (deck d.Y)) d.price (loss d) := by
  have h := Bid.mean (fun i => d.bid (hp i) (hr i) (j i) T)
  have he := (h.line S).scale (by norm_num : (0:ℝ) ≤ 2)
  convert he using 1
  · funext x y
    simp only [series,pay_mix,face,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,
      expect_neg_distrib,Complex.real_smul,←mul_expect]
    push_cast
    ring
  · ring
  unfold loss
  ring

end
end Linnik2.Finch.Azalea

end

/- AzaleaCoupled -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}

open ZMod
variable {N : ℕ} [NeZero N]
variable {w h v : ZMod N → ℂ} {P Q : ZMod N → ZMod N → ℂ}
variable {D₀ : ZMod N → ZMod N → ℂ} {T S : Set (ZMod N)}
variable {U V : ZMod N → ZMod N → ZMod N → ℂ}

lemma Bid.curve (h : Bid T Q r a) (S : Set (ZMod N)) : Curve S T Q r a := by
  refine ⟨h.1,fun _ ht _ => ?_⟩
  obtain ⟨_,_,hc⟩ := h.2 _ ht
  exact hc.strong

open Ash Lilt
theorem Chalk.tender [Nonempty I] {P R : I → ℕ → ℂ}
    (hp : ∀ i j, ‖P i j‖ = 1) (hr : ∀ i j, ‖R i j‖ = 1)
    (j : I → ℕ) (d : Chalk) (S T : Set (ZMod N)) :
    Curve S T (-pay (series P R j) (deck d.Y)) d.price (loss d) := by
  have h := Bid.mean (fun i => d.bid (hp i) (hr i) (j i) T)
  have he := (h.curve S).scale (by norm_num : (0:ℝ) ≤ 2)
  convert he using 1
  · funext x y
    simp only [series,pay_mix,face,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,
      expect_neg_distrib,Complex.real_smul,←mul_expect]
    push_cast
    ring
  · ring
  unfold loss
  ring

open Ash Lilt
def UnitRates (r : ℝ) :=
  ∃ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ a : ℝ, ∀ {I : Type} [Fintype I] [Nonempty I]
    {N : ℕ} [NeZero N] (S T : Set (ZMod N)) (P R : I → ℕ → ℂ) (j : I → ℕ),
    (∀ i l, ‖P i l‖ = 1) → (∀ i l, ‖R i l‖ = 1) →
    Gate S T (series P R j) m δ → Curve S T (offer (series P R j)) r a

theorem Chalk.book (d : Chalk) {k : ℤ} (hk : 0 < (k:ℝ))
    (h : (d.totalBill k:ℝ) < k*r) : UnitRates r := by
  let l := target k ++ deck d.Y
  obtain ⟨δ,hδ,hg⟩ := allowance (budget l) h
  let w := (k:ℝ)⁻¹
  refine ⟨need l,δ,hδ,(w+w^2)*(2*(loss d+2*(tolls (canon l)+0))),?_⟩
  intro I _ _ N _ S T P R j hp hr hG
  have hm := (d.tender hp hr j S T).add (upgrade (hG.price l le_rfl))
  unfold l at hm
  rw [pay_add,add_comm (pay _ (target _)),neg_add_cancel_left] at hm
  have hu := hm.scale (inv_nonneg.mpr hk.le)
  rw [offer_eq _ hk] at hu
  refine hu.relax ?_ le_rfl
  rw [inv_mul_le_iff₀ hk]
  rw [totalBill,Int.cast_add,add_assoc] at hg
  exact hg

open Skew.Band.Mean Inlet Model Cubes.Full.Half Spectral
def Joint (r : ℝ) :=
  ∃ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ a : ℝ,
    ∀ {D N : ℕ} [NeZero D] [NeZero N] [NeZero (span D N)]
    (S T : Set (ZMod N)) (p q' : Fin D → ℂ), (∀ i, ‖p i‖ = 1) → (∀ i, ‖q' i‖ = 1) →
    2/((span D N*D:ℕ):ℝ) ≤ δ → (∀ x ∈ S, Quiet D (m*2^D) δ x) →
    Curve S T (duet p q') r a

theorem UnitRates.finish (h : UnitRates r) : Joint r := by
  obtain ⟨m,δ,hδ,a,ha⟩ := h
  refine ⟨m,δ,hδ,a,?_⟩
  intro D N _ _ _ S T p q' hp hq hm hs
  have he : duet (N:=N) p q' = offer (Lilt.field N p q') := by
    funext x y
    rw [duet,offer,field_py hp,field_qz _ hq]
  rw [he]
  exact ha S T (fun _ => repeatAt p) (fun _ => repeatAt q') (fun i : Fin (span D N*D) => i.val)
    (fun _ => repeat_unit hp) (fun _ => repeat_unit hq) (field_gate hp hq hδ.le hm hs)

end
end Linnik2.Finch.Azalea

end

/- MeliaKey -/
section
namespace Linnik2.Finch.Melia
open Function Finset Real Cairn
open Azalea (Good Shade Board Trial Bid lead turn site shell duo realOuter realOuter_diag)
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ore Metre ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → Note} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

def siteKey (j : ℕ) (x y t : ZMod N) (u : Tag) :=
  (y*(u.y : ZMod N) + (x-y)*(u.z : ZMod N) + (t-y)*(u.p.e:ZMod N)) * (2:ZMod N)^(j+1)

def ray (p q : ℕ → Note) (j : ℕ) (x y t : ZMod N) (u : Tag) :=
  tag p q j (strip u) * stdAddChar (siteKey j x y t u)

def arc (p q : ℕ → Note) (j : ℕ) (x y t : ZMod N) (u : Tag) : ℝ :=
  ((ray p q j x y t u).re + (ray p q j x t y u).re) / 2

lemma ray_rotate (p q : ℕ → Note) (j : ℕ) (x y t : ZMod N) (u : Tag) :
    ray p q j x y t (rotate u) = ray p q j (y+t-x) y t u := by
  have he : siteKey j x y t (rotate u) = siteKey j (y+t-x) y t u := by
    simp only [siteKey,rotate,slot,Int.cast_neg,Int.cast_add]
    ring
  rw [ray,he]
  rfl

lemma arc_rotate (p q : ℕ → Note) (j : ℕ) (x y t : ZMod N) (u : Tag) :
    arc p q j x y t (rotate u) = arc p q j (y+t-x) y t u := by
  simp only [arc,ray_rotate,add_comm t y]

lemma ray_pair (hp : ∀ i, OK (p i)) (hq : ∀ i, OK (q i))
    (j : ℕ) (x y t : ZMod N) (u v : Tag) :
    ray p q j x y t (pairTag u v) =
      conj (tune p q j x y (strip u)) * tune p q j x t (strip v) := by
  have he : siteKey j x y t (pairTag u v) =
      key j x t (strip v) + -key j x y (strip u) := by
    simp only [siteKey,key,pairTag,strip,slot,Tag.minus,Int.cast_sub]
    ring
  have hs : strip (pairTag u v) = (strip v).minus (strip u) := by
    simp [strip,slot,pairTag,Tag.minus,Chord.minus]
  rw [ray,he,hs,AddChar.map_add_eq_mul,Spectral.char_neg]
  simp only [tune,tag,Tag.minus,play_minus hp,play_minus hq,map_mul,level_add,Complex.ofReal_mul,Complex.conj_ofReal]
  ring

end
end Linnik2.Finch.Melia

end

/- MeliaTile -/
section
namespace Linnik2.Finch.Melia
open Function Finset Real Cairn
open Azalea (Good Shade Board Trial Bid lead turn site shell duo realOuter realOuter_diag)
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ore Metre ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → Note} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

def stone (p q : ℕ → Note) (j : ℕ) (l : Poly) (x y t : ZMod N) :=
  (cash (arc p q j x y t) l : ℂ)

def beam (p q : ℕ → Note) (j : ℕ) (A : Panel) (n : ℕ) (x y : ZMod N) :=
  vector n (fun u => tune p q j x y (strip u)) A

lemma arc_pair (p q : ℕ → Note) (j : ℕ) (x y t : ZMod N) (A : Panel) :
    cash (arc p q j x y t) (sheet A) =
      (cash (fun u => (ray p q j x y t u).re) (sheet A) +
       cash (fun u => (ray p q j x t y u).re) (sheet A)) / 2 := by
  unfold cash
  unfold arc
  have he (l : Poly) :
      (l.map fun u => (u.2:ℝ) *
        (((ray p q j x y t u.1).re+(ray p q j x t y u.1).re)/2)).sum =
      ((l.map fun u => (u.2:ℝ)*(ray p q j x y t u.1).re).sum +
      (l.map fun u => (u.2:ℝ)*(ray p q j x t y u.1).re).sum)/2 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      ring
  exact he _

lemma cash_sheet (F : Tag → ℝ) (A : Panel) :
    cash F (sheet A) = ∑ i : Fin A.length, ∑ l : Fin A.length,
      (dot (A.get i).2 (A.get l).2:ℝ)*F (pairTag (A.get l).1 (A.get i).1) := by
  rw [sheet,cash_flat]
  refine sum_congr rfl fun i _ => ?_
  rw [cash,List.map_map,sum_list]
  rfl

lemma beam_eval (hp : ∀ i, OK (p i)) (hq : ∀ i, OK (q i))
    (j : ℕ) (x y t : ZMod N) {A : Panel} (ha : Wide A n) :
    cash (fun u => (ray p q j x y t u).re) (sheet A) =
      (∑ i, beam p q j A n x t i * conj (beam p q j A n x y i)).re := by
  rw [cash_sheet]
  simp only [beam,vector,map_sum,map_mul,sum_mul]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  simp only [Complex.re_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [ray_pair hp hq,← Complex.re_ofReal_mul,←Complex.re_sum]
  congr 1
  rw [Complex.ofReal_intCast,dot_entry _ _ (ha _ (List.get_mem A r)),sum_mul]
  refine sum_congr rfl fun i _ => ?_
  ring

end
end Linnik2.Finch.Melia

end

/- MeliaGram -/
section
namespace Linnik2.Finch.Melia
open Function Finset Real Cairn
open Azalea (Good Shade Board Trial Bid lead turn site shell duo realOuter realOuter_diag)
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ore Metre ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → Note} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

omit [Fintype I] in
lemma stone_good (hp : ∀ i, OK (p i)) (hq : ∀ i, OK (q i))
    (j : ℕ) (A : Panel) (x : ZMod N) : Good (stone p q j (sheet A) x) := by
  obtain ⟨n,hn⟩ := panel_cap A
  let V := fun i y => beam p q j A n x y i
  have he : stone p q j (sheet A) x =
      ∑ i, fun y t => ((V i t * conj (V i y)).re : ℂ) := by
    funext y t
    unfold stone
    rw [arc_pair,beam_eval hp hq _ _ _ _ hn,beam_eval hp hq _ _ _ _ hn]
    have hx : (∑ i, V i y * conj (V i t)).re = (∑ i, V i t * conj (V i y)).re := by
      rw [Complex.re_sum,Complex.re_sum]
      refine sum_congr rfl fun i _ => ?_
      simp [Complex.mul_re];ring
    change (↑(((∑ i, V i t * conj (V i y)).re+(∑ i, V i y * conj (V i t)).re)/2) : ℂ) = _
    rw [hx,add_self_div_two,Complex.re_sum,Complex.ofReal_sum]
    simp only [Finset.sum_apply]
  rw [he]
  exact Good.sum _ _ fun i _ => Good.block (V i)

lemma stone_add (p q : ℕ → Note) (j : ℕ) (l d : Poly) :
    stone (N:=N) p q j (l++d) = stone p q j l + stone p q j d := by
  funext x y t
  simp only [stone,cash_append,Complex.ofReal_add,Pi.add_apply]

lemma tiles_good (hp : ∀ i, OK (p i)) (hq : ∀ i, OK (q i))
    (j : ℕ) (A : List Panel) (x : ZMod N) : Good (stone p q j (tiles A) x) := by
  induction A with
  | nil =>
    have h : stone p q j (tiles []) x = 0 := by ext; simp [stone,tiles,cash]
    rw [h]
    exact .zero
  | cons a A ih =>
    rw [show tiles (a::A)=sheet a ++ tiles A by rfl,stone_add,Pi.add_apply]
    exact (stone_good hp hq j a x).add ih

end
end Linnik2.Finch.Melia

end

/- MeliaDuo -/
section
namespace Linnik2.Finch.Melia
open Function Finset Real Cairn
open Azalea (Good Shade Board Trial Bid lead turn site shell duo realOuter realOuter_diag)
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ore Metre ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → Note} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

def crystal (p q : ℕ → Note) (j : ℕ) (u : Tag) (x y t : ZMod N) :=
  (arc p q j x y t u : ℂ)

lemma crystal_shade (hp : ∀ i, OK (p i)) (hq : ∀ i, OK (q i))
    (j : ℕ) (u : Tag) : Shade (crystal (N:=N) p q j u) 1 := by
  let z := (2:ZMod N)^(j+1)
  let c (x : ZMod N) := tag p q j (strip u) * stdAddChar (x*(u.z:ZMod N)*z)
  let f (y : ZMod N) := stdAddChar (y*((u.y:ZMod N)-(u.z:ZMod N)-(u.p.e:ZMod N))*z)
  let g (t : ZMod N) := stdAddChar (t*(u.p.e:ZMod N)*z)
  have he (x y t : ZMod N) : ray p q j x y t u = c x*f y*g t := by
    unfold ray c f g z
    have hh : siteKey j x y t u =
        (x*(u.z:ZMod N))*(2:ZMod N)^(j+1) + (y*((u.y:ZMod N)-(u.z:ZMod N)-(u.p.e:ZMod N)))*(2:ZMod N)^(j+1) +
          (t*(u.p.e:ZMod N))*(2:ZMod N)^(j+1) := by
      simp only [siteKey];ring
    rw [hh,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]
    simp only [mul_assoc]
  obtain ⟨w,hw,hz⟩ : ∃ w : ℂ, ‖w‖ = 1 ∧ tag p q j (strip u) = ‖tag p q j (strip u)‖ * w := by
    generalize tag p q j (strip u) = a
    by_cases h : a = 0
    · exact ⟨1,norm_one,by simp [h]⟩
    refine ⟨a / ‖a‖,?_,?_⟩
    · simp [div_self (norm_ne_zero_iff.mpr h)]
    · exact (mul_div_cancel₀ a (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))).symm
  let C (x : ZMod N) := w * stdAddChar (x*(u.z:ZMod N)*z)
  have hc := Azalea.duo_shade C f g (by intro x;simp [C,hw,stdAddChar_apply])
    (by intro y;simp [f,stdAddChar_apply]) (by intro t;simp [g,stdAddChar_apply])
  have hl := (hc.scale (norm_nonneg (tag p q j (strip u)))).mono
    (show ‖tag p q j (strip u)‖ * 2 ≤ 2 by linarith only [tag_unit hp hq j (strip u)])
  have hs := hl.scale (by norm_num : (0:ℝ) ≤ 1/2)
  norm_num only [one_div,inv_mul_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)] at hs
  convert hs using 1
  funext x y t
  have hm : c x = ↑‖tag p q j (strip u)‖ * C x := by
    unfold c C
    rw [← mul_assoc,← hz]
  simp only [crystal,arc,he,hm,duo,Pi.smul_apply,Complex.real_smul,
    mul_assoc,Complex.re_ofReal_mul]
  push_cast
  ring

end
end Linnik2.Finch.Melia

end

/- MeliaCollect -/
section
namespace Linnik2.Finch.Melia
open Function Finset Real Cairn
open Azalea (Good Shade Board Trial Bid lead turn site shell duo realOuter realOuter_diag)
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ore Metre ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → Note} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

lemma size_nonneg (l : Poly) : 0 ≤ size l := by
  induction l with
  | nil => exact le_rfl
  | cons v l ih => rw [size];exact add_nonneg (abs_nonneg _) ih

lemma ray_neg (hp : ∀ i, OK (p i)) (hq : ∀ i, OK (q i))
    (j : ℕ) (x y t : ZMod N) (u : Tag) :
    ray p q j x y t u.neg = conj (ray p q j x y t u) := by
  have he : siteKey j x y t u.neg = -siteKey j x y t u := by
    simp only [siteKey,Tag.neg,Chord.neg,Int.cast_neg]
    ring
  have hr : strip u.neg = (strip u).neg := by simp [strip,slot,Tag.neg,Chord.neg]
  rw [ray,he,hr,Spectral.char_neg]
  simp only [ray,tag,Tag.neg,play_neg hp,play_neg hq,map_mul,Complex.conj_ofReal]

lemma stone_merge (hp : ∀ i, OK (p i)) (hq : ∀ i, OK (q i)) (j : ℕ) (l : Poly) :
    stone (N:=N) p q j (merge l) = stone p q j l := by
  funext x y t
  simp only [stone,merge,cash_blend,natural,cash_chain]
  have he (d : Poly) : (d.map fun v => [v]).flatten = d := by induction d <;> simp_all
  rw [he]
  have hv (v : Tag) : arc p q j x y t v.face = arc p q j x y t v := by
    rw [Tag.face]
    split
    · simp only [arc,ray_neg hp hq,Complex.conj_re]
    rfl
  clear he
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,cash_cons,hv,Complex.ofReal_add,ih]

lemma stone_cons (p q : ℕ → Note) (j : ℕ) (u : Tag × ℤ) (l : Poly) :
    stone (N:=N) p q j (u::l) = (u.2:ℝ) • crystal p q j u.1 + stone p q j l := by
  funext x y t
  simp only [stone,cash_cons,crystal,Pi.add_apply,Pi.smul_apply,Complex.real_smul,
    Complex.ofReal_add,Complex.ofReal_mul]

lemma stone_cover (hp : ∀ i, OK (p i)) (hq : ∀ i, OK (q i)) (j : ℕ) (l : Poly) :
    Shade (stone (N:=N) p q j l) (size l) := by
  induction l with
  | nil =>
    have he : stone (N:=N) p q j [] = 0 := by ext;simp [stone,cash]
    rw [he,size,Int.cast_zero]
    exact Shade.zero
  | cons u l ih =>
    rw [stone_cons,size,Int.cast_add,Int.cast_abs]
    exact (by simpa only [mul_one] using (crystal_shade (N:=N) hp hq j u.1).signed u.2 :
      Shade ((u.2:ℝ) • crystal (N:=N) p q j u.1) |(u.2:ℝ)|).add ih

lemma stone_count (hp : ∀ i, OK (p i)) (hq : ∀ i, OK (q i)) (j : ℕ) (l : Poly) :
    Shade (stone (N:=N) p q j l) (count l) := by
  rw [←stone_merge hp hq j l,count]
  exact stone_cover hp hq _ _

end
end Linnik2.Finch.Melia

end

/- MeliaStrip -/
section
namespace Linnik2.Finch.Melia
open Function Finset Real Cairn
open Azalea (Good Shade Board Trial Bid lead turn site shell duo realOuter realOuter_diag)
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ore Metre ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → Note} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

def face (p q : ℕ → Note) (j : ℕ) (l : Poly) :=
  (1/2:ℝ) • pay (N:=N) (meter (tune p q j)) (deck l)

lemma stone_swing (p q : ℕ → Note) (j : ℕ) (l : Poly) :
    stone (N:=N) p q j (swing l) = turn (stone p q j l) := by
  funext x y t
  simp only [Azalea.turn,stone,swing]
  induction l with
  | nil => simp [cash]
  | cons a l ih => simp only [List.map_cons,cash_cons,arc_rotate,Complex.ofReal_add,ih]

lemma stone_reverse (p q : ℕ → Note) (j : ℕ) (l : Poly) :
    stone (N:=N) p q j (reverse l) = -stone p q j l := by
  funext x y t
  simp only [stone,reverse,Pi.neg_apply]
  induction l with
  | nil => simp [cash]
  | cons a l ih =>
    simp only [List.map_cons,cash_cons,Complex.ofReal_add,Int.cast_neg,neg_mul,Complex.ofReal_neg,ih]
    ring

lemma split_rim (p q : ℕ → Note) (j : ℕ) (l : Poly) :
    stone (N:=N) p q j l = stone p q j (rim l)+stone p q j (core l) := by
  induction l with
  | nil =>
    have he : stone (N:=N) p q j [] = 0 := by ext;simp [stone,cash]
    simp [rim,core,he]
  | cons a l ih =>
    by_cases h : edge a.1
    · simp only [rim,core] at *
      simp [h,stone_cons,ih,add_assoc]
    simp only [rim,core] at *
    simp [h,stone_cons,ih,add_left_comm]

lemma split_still (p q : ℕ → Note) (j : ℕ) (l : Poly) :
    stone (N:=N) p q j l = stone p q j (still l)+stone p q j (drift l) := by
  induction l with
  | nil =>
    have he : stone (N:=N) p q j [] = 0 := by ext;simp [stone,cash]
    simp [still,drift,he]
  | cons a l ih =>
    by_cases h : a.1.z = 0
    · simp only [still,drift] at *
      simp [h,stone_cons,ih,add_assoc]
    simp only [still,drift] at *
    simp [h,stone_cons,ih,add_left_comm]

end
end Linnik2.Finch.Melia

end

/- MeliaRim -/
section
namespace Linnik2.Finch.Melia
open Function Finset Real Cairn
open Azalea (Good Shade Board Trial Bid lead turn site shell duo realOuter realOuter_diag)
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ore Metre ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → Note} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

lemma arc_diag (p q : ℕ → Note) (j : ℕ) (u : Tag) (x y : ZMod N) :
    arc p q j x y y u = (tune p q j x y (strip u)).re := by
  rw [arc,add_self_div_two]
  simp [ray,tune,key,siteKey,strip,slot]

lemma arc_edge (p q : ℕ → Note) (j : ℕ) (hu : edge u) (x y t : ZMod N) :
    arc p q j x y t u =
      ((tune p q j x y (strip u)).re + (tune p q j x t (strip u)).re)/2 := by
  rcases hu with hh|hh
  · have he (v w : ZMod N) : ray p q j x v w u = tune p q j x v (strip u) := by
      simp [ray,tune,key,siteKey,hh,strip,slot]
    simp only [arc,he]
  have he (v w : ZMod N) : ray p q j x v w u = tune p q j x w (strip u) := by
    have hj : u.p.e = u.y-u.z := by omega
    have hk : siteKey j x v w u = key j x w (strip u) := by
      simp only [siteKey,key,hj,strip,slot,Int.cast_sub]
      ring
    rw [ray,tune,hk]
  rw [arc,he,he,add_comm]

lemma arc_still (p q : ℕ → Note) (j : ℕ) (hu : u.z = 0) (x y t : ZMod N) :
    arc p q j x y t u = arc p q j 0 y t u := by simp [arc,ray,siteKey,hu]

lemma face_entry (p q : ℕ → Note) (j : ℕ) (l : Poly) (x y t : ZMod N) :
    lead (face p q j l) x y t =
    ↑(cash (fun u => ((tune p q j x y (strip u)).re +
      (tune p q j x t (strip u)).re)/2) l) := by
  simp only [lead,face,deck,pay,meter,Pi.smul_apply,Complex.real_smul,map_mul,
    Complex.conj_ofReal]
  induction l with
  | nil => simp [cash]
  | cons a l ih =>
    simp only [List.map_cons,cash_cons,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at *
    linear_combination ih

lemma rim_lead (p q : ℕ → Note) (j : ℕ) (l : Poly) :
    lead (face (N:=N) p q j (rim l)) = stone p q j (rim l) := by
  funext x y t
  rw [face_entry,stone]
  apply congrArg Complex.ofReal
  unfold cash
  apply congrArg List.sum
  exact List.map_congr_left fun a ha => by rw [arc_edge p q j (of_decide_eq_true
    (List.mem_filter.mp ha).2)]

end
end Linnik2.Finch.Melia

end

/- MeliaStill -/
section
namespace Linnik2.Finch.Melia
open Function Finset Real Cairn
open Azalea (Good Shade Board Trial Bid lead turn site shell duo realOuter realOuter_diag)
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ore Metre ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → Note} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

lemma face_lead_diag (p q : ℕ → Note) (j : ℕ) (l : Poly) (x y : ZMod N) :
    lead (face p q j l) x y y = stone p q j l x y y := by
  rw [face_entry,stone]
  simp only [add_self_div_two]
  have he : arc p q j x y y = fun u => (tune p q j x y (strip u)).re :=
    funext fun u => arc_diag p q j u x y
  rw [he]

lemma stone_still (p q : ℕ → Note) (j : ℕ) (l : Poly) (x : ZMod N) :
    stone p q j (still l) x = stone p q j (still l) 0 := by
  funext y t
  unfold stone cash
  apply congrArg Complex.ofReal
  apply congrArg List.sum
  exact List.map_congr_left fun a ha => by rw [arc_still p q j (of_decide_eq_true
    (List.mem_filter.mp ha).2)]

lemma lead_still (p q : ℕ → Note) (j : ℕ) (l : Poly) (x : ZMod N) :
    lead (face p q j (still l)) x = lead (face p q j (still l)) 0 := by
  have hv (x y t : ZMod N) :
      lead (face p q j (still l)) x y t =
      (stone p q j (still l) x y y + stone p q j (still l) x t t) / 2 := by
    rw [←face_lead_diag,←face_lead_diag]
    simp only [lead,face,pay,Pi.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal]
    ring
  funext y t
  rw [hv,hv,stone_still p q j l x]

lemma turn_still (p q : ℕ → Note) (j : ℕ) (l : Poly) :
    turn (lead (face (N:=N) p q j (still l))) = lead (face p q j (still l)) := by
  funext x y t
  rw [Azalea.turn,lead_still p q j l (y+t-x),lead_still p q j l x]

lemma face_add (p q : ℕ → Note) (j : ℕ) (l d : Poly) :
    face (N:=N) p q j (l++d) = face p q j l + face p q j d := by
  rw [face,deck,List.map_append,pay_add,smul_add]
  rfl

omit [NeZero N] in
lemma lead_add (P Q : ZMod N → ZMod N → ℂ) : lead (P+Q) = lead P + lead Q := by
  funext x y t
  simp only [lead,Pi.add_apply,map_add]
  ring

omit [NeZero N] in
lemma lead_neg (P : ZMod N → ZMod N → ℂ) : lead (-P) = -lead P := by
  funext x y t
  simp only [lead,Pi.neg_apply,map_neg,neg_add]

end
end Linnik2.Finch.Melia

end

/- MeliaChalk -/
section
namespace Linnik2.Finch.Melia
open Function Finset Real Cairn
open Azalea (Good Shade Board Trial Bid lead turn site shell duo realOuter realOuter_diag)
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ore Metre ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → Note} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

omit [NeZero N] in
lemma turn_add (U V : ZMod N → ZMod N → ZMod N → ℂ) : turn (U+V) = turn U + turn V := rfl

omit [NeZero N] in
lemma turn_neg (U : ZMod N → ZMod N → ZMod N → ℂ) : turn (-U) = -turn U := rfl

omit [NeZero N] in
lemma turn_twice (U : ZMod N → ZMod N → ZMod N → ℂ) : turn (turn U) = U := by
  funext x y t
  rw [Azalea.turn,Azalea.turn,sub_sub_cancel]

namespace Chalk

def X (d : Chalk) := still d.W ++ rim (drift d.W)
def price (d : Chalk) := count d.Z + count (swing (core d.packet))

def aux (p q : ℕ → Note) (j : ℕ) (d : Chalk) :=
  stone (N:=N) p q j (still d.W) 0 - lead (face p q j (still d.W)) 0

lemma account (p q : ℕ → Note) (j : ℕ) (d : Chalk) (x : ZMod N) :
    stone p q j (tiles d.b) x + stone p q j (tiles d.c) x =
      aux p q j d + lead (face p q j d.X) x + stone p q j d.Z x := by
  rw [X,Z,face_add,lead_add,Pi.add_apply,rim_lead,aux]
  have he := split_still (N:=N) p q j d.W
  rw [split_rim p q j (drift d.W),show d.W = tiles d.b ++ tiles d.c from rfl,
    stone_add p q j (tiles d.b) (tiles d.c)] at he
  have ht := congrFun he x
  simp only [Pi.add_apply] at ht
  rw [ht,stone_still _ _ _ _ x,lead_still _ _ _ _ x]
  abel

lemma counter (p q : ℕ → Note) (j : ℕ) (d : Chalk) (x : ZMod N) :
    turn (stone p q j (tiles d.m) + lead (-face p q j d.Y)) x + stone p q j (tiles d.b) x -
      stone p q j (tiles d.c) x + lead (face p q j d.X) x = turn (stone p q j (core d.packet)) x := by
  have he := congrArg turn (split_rim (N:=N) p q j d.packet)
  rw [turn_add,←rim_lead] at he
  have hj : turn (stone (N:=N) p q j d.packet) =
      turn (stone p q j (tiles d.m)) +
      (stone p q j (tiles d.b) + -stone p q j (tiles d.c) + stone p q j (rim (drift d.W))) := by
    rw [packet,stone_add,stone_swing,turn_add,turn_twice,stone_add,stone_add,stone_reverse]
  rw [hj] at he
  rw [Y,X,face_add,face_add,lead_neg,lead_add,lead_add,turn_add,turn_neg,turn_add,
    turn_still,rim_lead p q j (drift d.W)]
  have ht := congrFun he x
  simp only [Pi.add_apply,Pi.neg_apply] at ht ⊢
  linear_combination (norm:=abel) ht

end Chalk

end
end Linnik2.Finch.Melia

end

/- MeliaPrice -/
section
namespace Linnik2.Finch.Melia
open Function Finset Real Cairn
open Azalea (Good Shade Board Trial Bid lead turn site shell duo realOuter realOuter_diag)
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ore Metre ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → Note} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

lemma count_nn (l : Poly) : 0 ≤ count l := size_nonneg _

namespace Chalk

lemma price_nn (d : Chalk) : 0 ≤ d.price := add_nonneg (count_nn _) (count_nn _)

lemma board (hp : ∀ i, OK (p i)) (hq : ∀ i, OK (q i)) (j : ℕ) (d : Chalk) :
    Board (face p q j d.X) (-face p q j d.Y) (stone p q j (tiles d.m))
      (stone p q j (tiles d.b)) (stone p q j (tiles d.c))
      (stone p q j d.Z) (stone p q j (core d.packet)) (aux (N:=N) p q j d) := by
  refine ⟨tiles_good hp hq _ _,tiles_good hp hq _ _,tiles_good hp hq _ _,
    account p q j d,counter p q j d,fun y => ?_⟩
  rw [aux,Pi.sub_apply,Pi.sub_apply,face_lead_diag,sub_self]

theorem enter (hp : ∀ i, OK (p i)) (hq : ∀ i, OK (q i)) (j : ℕ) (d : Chalk) :
    ∃ D, Trial (face p q j d.X) (-face p q j d.Y) (stone (N:=N) p q j (tiles d.m)) D
      ((d.price:ℝ)/2) := by
  rw [price,Int.cast_add]
  have hs := stone_count (N:=N) hp hq j (swing (core d.packet))
  rw [stone_swing] at hs
  have hn (l : Poly) : 0 ≤ (count l:ℝ) := by exact_mod_cast count_nn l
  exact (board hp hq _ d).trial (hn _) (hn _) (stone_count hp hq _ _) hs

end Chalk

end
end Linnik2.Finch.Melia

end

/- MeliaMirror -/
section
namespace Linnik2.Finch.Melia
open Function Finset Real Cairn
open Azalea (Good Shade Board Trial Bid lead turn site shell duo realOuter realOuter_diag)
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ore Metre ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → Note} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

def mirror (l : Poly) : Panel :=
  l.flatMap fun w => [(w.1,[w.2]),(w.1.neg,[w.2])]

lemma wide_mirror (l : Poly) : Wide (mirror l) 1 := by
  intro v hv
  obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl <;> simp

lemma beam_mirror (hp : ∀ i, OK (p i)) (hq : ∀ i, OK (q i))
    (j : ℕ) (x y : ZMod N) (l : Poly) (i : Fin 1) :
    beam p q j (mirror l) 1 x y i = 4 * face p q j l x y := by
  have hi : i = 0 := Subsingleton.elim ..
  rw [hi,beam,vector,←sum_list (mirror l) (fun a => Ore.entry a.2 (0:Fin 1) * tune p q j x y (strip a.1))]
  simp only [face,pay,meter,deck,Pi.smul_apply,Complex.real_smul,mirror]
  induction l with
  | nil => simp [cash]
  | cons a l ih =>
    have h : strip a.1.neg = (strip a.1).neg := by simp [strip,slot,Tag.neg,Chord.neg]
    have hx (z : ℂ) : z + conj z = 2 * (z.re:ℂ) := by
      apply Complex.ext <;> simp
      ring
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,
      List.sum_cons,cash_cons,h,tune_neg hp hq] at *
    have hc : Ore.entry [a.2] (0:Fin 1) = (a.2:ℂ) := rfl
    rw [hc]
    push_cast at *
    linear_combination ih + (a.2:ℂ) * hx (tune p q j x y (strip a.1))

lemma face_real (p q : ℕ → Note) (j : ℕ) (x y : ZMod N) (l : Poly) :
    conj (face p q j l x y) = face p q j l x y := by
  simp only [face,pay,Pi.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal]

end
end Linnik2.Finch.Melia

end

/- MeliaEnvelope -/
section
namespace Linnik2.Finch.Melia
open Function Finset Real Cairn
open Azalea (Good Shade Board Trial Bid lead turn site shell duo realOuter realOuter_diag)
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ore Metre ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → Note} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

lemma mirror_site (hp : ∀ i, OK (p i)) (hq : ∀ i, OK (q i)) (j : ℕ) (l : Poly) :
    site (face (N:=N) p q j l) = (1/16:ℝ) • stone p q j (sheet (mirror l)) := by
  funext x y t
  rw [site,shell,face_real,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Complex.real_smul,
    stone,arc_pair,beam_eval hp hq _ _ _ _ (wide_mirror l),
    beam_eval hp hq _ _ _ _ (wide_mirror l)]
  simp only [Fin.sum_univ_one,beam_mirror hp hq,map_mul,map_ofNat,face_real]
  unfold face pay
  simp only [Pi.smul_apply,Complex.real_smul]
  simp only [←Complex.ofReal_mul,show (4:ℂ) = ((4:ℝ):ℂ) by norm_num,Complex.ofReal_re]
  push_cast
  ring

def weight (l : Poly) : ℝ := (1/16:ℝ) * size (sheet (mirror l))
def cost (l : Poly) : ℝ := (1/16:ℝ) * size (swing (sheet (mirror l)))

lemma weight_nn (l : Poly) : 0 ≤ weight l :=
  mul_nonneg (by norm_num) (by exact_mod_cast size_nonneg _)
lemma cost_nn (l : Poly) : 0 ≤ cost l :=
  mul_nonneg (by norm_num) (by exact_mod_cast size_nonneg _)

lemma weight_paid (hp : ∀ i, OK (p i)) (hq : ∀ i, OK (q i)) (j : ℕ) (l : Poly) :
    Shade (site (face (N:=N) p q j l)) (weight l) := by
  rw [mirror_site hp hq,weight]
  exact (stone_cover hp hq _ _).scale (by norm_num)

lemma cost_paid (hp : ∀ i, OK (p i)) (hq : ∀ i, OK (q i)) (j : ℕ) (l : Poly) :
    Shade (turn (site (-face (N:=N) p q j l))) (cost l) := by
  have he : site (-face (N:=N) p q j l) = site (face p q j l) := by
    funext x y t;simp [site,shell]
  rw [he,mirror_site hp hq,cost]
  have hh := (stone_cover (N:=N) hp hq j (swing (sheet (mirror l)))).scale
    (by norm_num : (0:ℝ) ≤ 1/16)
  rw [stone_swing] at hh
  exact hh

theorem Chalk.bid (hp : ∀ i, OK (p i)) (hq : ∀ i, OK (q i))
    (j : ℕ) (d : Chalk) (T : Set (ZMod N)) :
    Bid T (-face p q j d.Y) ((d.price:ℝ)/2) (2*weight d.X+cost d.Y) := by
  obtain ⟨_,hc⟩ := Chalk.enter (N:=N) hp hq j d
  exact hc.close (weight_nn _) (cost_nn _) (weight_paid hp hq _ _) (cost_paid hp hq _ _) _

end
end Linnik2.Finch.Melia

end

/- MeliaFees -/
section
namespace Linnik2.Finch.Melia
open Finset Real ZMod Cairn Ore Metre
open Azalea (Curve Bid upgrade)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I : Type} [Fintype I] {r s t a δ : ℝ} {k l : ℤ}
variable {N : ℕ} [NeZero N] {S T : Set (ZMod N)}
open Skew.Band.Mean Inlet Model Cubes.Full.Half Spectral
open Dahlia (Pattern)
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}

def series (P R : I → ℕ → Note) (j : I → ℕ) : Measure N :=
  Ore.mix (fun i => meter (tune (P i) (R i) (j i)))

def loss (d : Chalk) := 6 * (2*weight d.X+cost d.Y)

theorem Chalk.tender [Nonempty I] {P R : I → ℕ → Note}
    (hp : ∀ i j, OK (P i j)) (hr : ∀ i j, OK (R i j))
    (j : I → ℕ) (d : Chalk) (S T : Set (ZMod N)) :
    Curve S T (-pay (series P R j) (deck d.Y)) d.price (loss d) := by
  have h := Bid.mean (fun i => d.bid (hp i) (hr i) (j i) T)
  have he := (h.curve S).scale (by norm_num : (0:ℝ) ≤ 2)
  convert he using 1
  · funext x y
    simp only [series,pay_mix,face,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,
      expect_neg_distrib,Complex.real_smul,←mul_expect]
    push_cast
    ring
  · ring
  unfold loss
  ring

def Chalk.fee (d : Chalk) (k l : ℤ) := d.price + total (goal k l ++ deck d.Y)

end
end Linnik2.Finch.Melia

end

/- MeliaAlign -/
section
namespace Linnik2.Finch.Melia
open Finset Real ZMod Cairn Ore Metre
open Azalea (Curve Bid upgrade)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I : Type} [Fintype I] {r s t a δ : ℝ} {k l : ℤ}
variable {N : ℕ} [NeZero N] {S T : Set (ZMod N)}
open Skew.Band.Mean Inlet Model Cubes.Full.Half Spectral
open Dahlia (Pattern)
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}

lemma spread_score (ht : t ∈ Set.Icc (0:ℝ) 1) (p : Fin D → Note) (x : ZMod N) :
    (Pattern.spread ht).test p x =
    t*(𝔼 i, tip (p i) (pulse N D x i))+(1-t)*
     ((𝔼 i, (p i).2 * tip (p i) (pulse N D x i)) + (1-(𝔼 i, (p i).2^2))/2) := by
  rw [Pattern.test,Pattern.spread_value]
  simp only [Jewel.vote,Jewel.tip,Jewel.pulse,tip,pulse,←expect_div,add_mul,mul_sub,mul_one,
    mul_assoc,expect_add_distrib,expect_sub_distrib,←mul_expect,expect_const univ_nonempty]
  ring

lemma align [NeZero (span D N)] (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : t = (k:ℝ)/(k+2*l)) (hk : 0 < (k:ℝ)+2*l)
    (hp : ∀ i, OK (p i)) (hq : ∀ i, OK (q' i)) :
    (Pattern.spread ht).dual (N:=N) p q' =
      (((k:ℝ)+2*l)⁻¹:ℝ) • (pay (Metre.field N p q') (goal k l) + ((2*(l:ℝ):ℝ):ℂ) • 1) := by
  funext x y
  rw [Pattern.dual,spread_score,spread_score]
  simp only [pay,goal,cash_cons,cash_nil,field_py hp,field_qz _ hq,field_py1 hp,field_qz1 _ hq,
    field_py2,field_qz2,Pi.smul_apply,Pi.one_apply,Pi.add_apply,Complex.real_smul,smul_eq_mul,mul_one,
    ←Complex.ofReal_add,←Complex.ofReal_mul,Int.cast_neg,Int.cast_mul,Int.cast_ofNat]
  congr 1
  rw [h]
  field_simp
  ring

end
end Linnik2.Finch.Melia

end

/- MeliaBook -/
section
namespace Linnik2.Finch.Melia
open Finset Real ZMod Cairn Ore Metre
open Azalea (Curve Bid upgrade)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I : Type} [Fintype I] {r s t a δ : ℝ} {k l : ℤ}
variable {N : ℕ} [NeZero N] {S T : Set (ZMod N)}
open Skew.Band.Mean Inlet Model Cubes.Full.Half Spectral
open Dahlia (Pattern)
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}

open Oar
theorem Chalk.book (d : Chalk) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : t = (k:ℝ)/(k+2*l)) (hk : 0 < (k:ℝ)+2*l) (hl : 0 ≤ (l:ℝ))
    (hb : (d.fee k l:ℝ) < (k+2*(l:ℝ))*r-2*l) :
    (Pattern.spread ht).Permit r := by
  let a := goal k l ++ deck d.Y
  obtain ⟨δ,hδ,hg⟩ := allowance (budget a) hb
  let w := ((k:ℝ)+2*l)⁻¹
  refine ⟨need a,δ,hδ,(w+w^2)*(2*(2*(loss d+2*(tolls (canon a)+0))+
    ((2*(l:ℝ))+(2*(l:ℝ))^2)*0)),?_⟩
  intro D N _ _ _ S T p q' hp hq hm hs
  have hg' := field_gate (T:=T) hp hq hδ.le hm hs
  have ht' := d.tender (fun _ => repeat_unit hp) (fun _ => repeat_unit hq)
    (fun i : Fin (span D N*D) => i.val) S T
  change Curve S T (-pay (Metre.field N p q') (deck d.Y)) d.price (loss d) at ht'
  have hm' := ht'.add (upgrade (hg'.price a le_rfl))
  unfold a at hm'
  rw [pay_add,add_comm (pay _ (goal _ _)),neg_add_cancel_left] at hm'
  have h₁ := upgrade ((Mark.base (Finch.unit S T)).scale
    (show (0:ℝ) ≤ 2*l by positivity))
  have hu := (hm'.add h₁).scale (inv_nonneg.mpr hk.le)
  rw [align ht h hk hp hq]
  refine hu.relax ?_ le_rfl
  rw [inv_mul_le_iff₀ hk]
  rw [fee,Int.cast_add] at hg
  linarith only [hg]

end
end Linnik2.Finch.Melia

end

/- BlueMelia -/
section
namespace Linnik2.Blue
open Finch.Melia
open scoped Classical
noncomputable section
variable {t c : ℝ} {k l : ℤ}

def radial (t : ℝ) : Program := fun d v =>
  t*plain d v+(1-t)*((1+squared d v)/2)

theorem radial_cost (d : Chalk) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : t = (k:ℝ)/(k+2*l)) (hk : 0 < (k:ℝ)+2*l) (hl : 0 ≤ (l:ℝ))
    (hc : 1 ≤ c) (hb : (d.fee k l:ℝ) < (k+2*(l:ℝ))*c-2*l) :
    Qualified (radial t) c := by
  refine ⟨hc,_,d.book ht h hk hl hb,?_⟩
  intro n _ v
  exact (profile_spread ht v).symm

theorem radial_joint : radial (5/9) = joint := by
  funext n v
  rw [radial,joint]
  ring

theorem radial_strong : radial (1/5) = strong := by
  funext n v
  rw [radial,strong]
  ring

end
end Linnik2.Blue

end

/- MeliaRebill -/
section
namespace Linnik2.Finch.Melia
open Finset Real ZMod Cairn Ore Metre
open Azalea (Curve Bid upgrade)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I : Type} [Fintype I] {r s t a δ : ℝ} {k l : ℤ}
variable {N : ℕ} [NeZero N] {S T : Set (ZMod N)}
open Skew.Band.Mean Inlet Model Cubes.Full.Half Spectral
open Dahlia (Pattern)
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}

open Oar

def Chalk.rebill (d : Chalk) (k l : ℤ) := d.price + second (goal k l ++ deck d.Y)

lemma revised {m : ℕ} {F : Measure N} (h : Gate S T F m δ) (u : Poly) (hu : need u ≤ m) :
    Mark S T (pay F u) ((second u:ℝ)+budget u*(4*δ)) (2*(tolls (again u)+0)) := by
  have he : pay F (again u) = pay F (u.map fixed) := by
    have hr (r : Poly) : (r.map fun x => [x]).flatten = r := by induction r <;> simp_all
    funext x y
    simp only [pay,again,cash_blend,natural,cash_chain,hr,cash_canon]
  have h₀ := good (again u) h.bound h.one
  rw [he] at h₀
  have hs := h₀.add (Mark.base (h.errors u hu))
  rw [add_sub_cancel] at hs
  exact hs

theorem Chalk.reprice (d : Chalk) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : t = (k:ℝ)/(k+2*l)) (hk : 0 < (k:ℝ)+2*l) (hl : 0 ≤ (l:ℝ))
    (hb : (d.rebill k l:ℝ) < (k+2*(l:ℝ))*r-2*l) :
    (Pattern.spread ht).Permit r := by
  let a := goal k l ++ deck d.Y
  obtain ⟨δ,hδ,hg⟩ := allowance (budget a) hb
  let w := ((k:ℝ)+2*l)⁻¹
  refine ⟨need a,δ,hδ,(w+w^2)*(2*(2*(loss d+2*(tolls (again a)+0))+
    ((2*(l:ℝ))+(2*(l:ℝ))^2)*0)),?_⟩
  intro D N _ _ _ S T p q' hp hq hm hs
  have hg' := field_gate (T:=T) hp hq hδ.le hm hs
  have ht' := d.tender (fun _ => repeat_unit hp) (fun _ => repeat_unit hq)
    (fun i : Fin (span D N*D) => i.val) S T
  change Curve S T (-pay (Metre.field N p q') (deck d.Y)) d.price (loss d) at ht'
  have hm' := ht'.add (upgrade (revised hg' a le_rfl))
  unfold a at hm'
  rw [pay_add,add_comm (pay _ (goal _ _)),neg_add_cancel_left] at hm'
  have h₁ := upgrade ((Mark.base (Finch.unit S T)).scale
    (show (0:ℝ) ≤ 2*l by positivity))
  have hu := (hm'.add h₁).scale (inv_nonneg.mpr hk.le)
  rw [align ht h hk hp hq]
  refine hu.relax ?_ le_rfl
  rw [inv_mul_le_iff₀ hk]
  rw [rebill,Int.cast_add] at hg
  linarith only [hg]

end
end Linnik2.Finch.Melia

end

/- MeliaCoral -/
section
namespace Linnik2.Finch.Melia.Coral
open Ore
noncomputable section

theorem bill : entry.rebill 10000000000000000 20000000000000000 = 31988094176265449 := by
  rw [Chalk.rebill,Chalk.price,lost,shift,raw]
  norm_num

end
end Linnik2.Finch.Melia.Coral

end

/- BlueCoral -/
section
namespace Linnik2.Blue
open Finch.Melia
open scoped Classical
noncomputable section

theorem radial_extended {t c : ℝ} {k l : ℤ} (d : Chalk) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : t = (k:ℝ)/(k+2*l)) (hk : 0 < (k:ℝ)+2*l) (hl : 0 ≤ (l:ℝ))
    (hc : 1 ≤ c) (hb : (d.rebill k l:ℝ) < (k+2*(l:ℝ))*c-2*l) :
    Qualified (radial t) c := by
  refine ⟨hc,_,d.reprice ht h hk hl hb,?_⟩
  intro n _ v
  exact (profile_spread ht v).symm

theorem coral_qualified : Qualified strong 1.439762 := by
  rw [← radial_strong]
  apply radial_extended Coral.entry (k:=10000000000000000) (l:=20000000000000000)
    (by constructor <;> norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Coral.bill]
  norm_num

theorem coral_weighted (ρ : Finch.Pine.Law) : WeightedCost ρ strong 1.439762 :=
  coral_qualified.weighted ρ

end
end Linnik2.Blue

end

/- MacawBound -/
section
namespace Linnik2.Macaw
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {a b c t P S M R z w e : ℝ}
variable {r s u m : J → ℝ} {v f : J → I → ℝ}

theorem convex (hp : 0 ≤ P) (hs : 0 ≤ S) (hr : 0 ≤ R) (he : 0 ≤ e)
    (hz : 0 ≤ z) (hv : w ≤ z) (hu : w ≤ P+e)
    (hh : z^2 ≤ S*w) (ho : S*P ≤ R^2) :
    z^2 ≤ P*z + R*(z-w) + (S+R)*e := by
  rcases le_total z P with h|h
  · linarith only [mul_le_mul_of_nonneg_right h hz,
      mul_nonneg hr (sub_nonneg.mpr hv), mul_nonneg (add_nonneg hs hr) he]
  have hl : (z-P)*(z-R) ≤ S*e := by
    rcases le_total z R with h'|h'
    · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h)
        (sub_nonpos.mpr h')).trans (mul_nonneg hs he)
    have ht : 0 ≤ z+R-(z-P) := by linarith
    linarith only [mul_nonneg ht (sub_nonneg.mpr h'),hh,
      mul_le_mul_of_nonneg_left hu hs,ho]
  linarith only [hl,mul_le_mul_of_nonneg_left hu hr]

lemma triple (hc : c ≤ a*b) : 4*c^3 ≤ (a*b)^3 + 3*(a*b)^2*c := by
  linarith only [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg (a*b+2*c))]

end
end Linnik2.Macaw

end

/- MacawTensor -/
section
namespace Linnik2.Macaw
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {a b c t P S M R z w e : ℝ}
variable {r s u m : J → ℝ} {v f : J → I → ℝ}

open Briar

def mass (r : J → ℝ) := ∑ j, r j
def combine (r : J → ℝ) (f : J → I → ℝ) (i : I) := ∑ j, r j * f j i
def cube (f : I → ℝ) (i : (I × I) × I) := f i.1.1 * f i.1.2 * f i.2

lemma pair_cube (f g : I → ℝ) : pairK (cube f) (cube g) = (pairK f g)^3 := by
  unfold pairK cube
  simp only [←univ_product_univ,expect_product]
  have h : ∀ i j k, f i*f j*f k*(g i*g j*g k) = (f i*g i)*(f j*g j)*(f k*g k) := by
    intros; ring
  simp only [h,←mul_expect,←expect_mul]
  ring

lemma combined (r u : J → ℝ) (f v : J → I → ℝ) :
    pairK (combine r f) (combine u v) =
      ∑ i, ∑ j, r i*u j*pairK (f i) (v j) := by
  simp only [pairK,combine,sum_mul,mul_sum,expect_sum_comm,mul_expect]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => expect_congr rfl fun x _ => ?_
  ring

omit [Fintype J] in
lemma prodBound (hs : ∀ j, 0 ≤ s j)
    (hv : ∀ j, pairK (v j) (v j) ≤ s j^2) (i j : J) :
    pairK (v i) (v j) ≤ s i*s j := by
  have h : (pairK (v i) (v j))^2 ≤ pairK (v i) (v i)*pairK (v j) (v j) := by
    simpa only [pairK,pow_two] using expect_mul_sq_le_sq_mul_sq univ (v i) (v j)
  have he : 0 ≤ pairK (v j) (v j) := expect_nonneg fun x _ => mul_self_nonneg _
  have ht := h.trans (mul_le_mul (hv i) (hv j) he (sq_nonneg _))
  rw [←mul_pow] at ht
  exact le_of_sq_le_sq ht (mul_nonneg (hs i) (hs j))

end
end Linnik2.Macaw

end

/- MacawAverage -/
section
namespace Linnik2.Macaw
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {a b c t P S M R z w e : ℝ}
variable {r s u m : J → ℝ} {v f : J → I → ℝ}

open Briar

def energy (v : I → ℝ) := pairK v v
def sized (r s : J → ℝ) (j : J) := r j*s j^2

lemma twice (u : J → ℝ) :
    (∑ i, u i)^2 = ∑ i, ∑ j, u i*u j := by
  rw [pow_two,sum_mul]
  exact sum_congr rfl fun i _ => mul_sum ..

theorem cubic (hr : ∀ j, 0 ≤ r j) (hs : ∀ j, 0 ≤ s j)
    (hv : ∀ j, energy (v j) ≤ s j^2) :
    4 * energy (combine r (fun j => cube (v j))) ≤
    (∑ j, r j*s j^3)^2 + 3 * energy (combine (sized r s) v) := by
  simp only [energy,combined,pair_cube,twice,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h := triple (prodBound hs hv i j)
  unfold sized
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (hr i) (hr j))]

lemma convex_sum {g : J → ℝ} (hr : ∀ j, 0 ≤ r j) :
    (∑ i, r i*g i)^2 ≤ mass r * ∑ i, r i*g i^2 := by
  have H := sum_mul_sq_le_sq_mul_sq univ (fun i => √(r i)) (fun i => √(r i)*g i)
  simpa only [←mul_assoc,←sq,mul_pow,Real.sq_sqrt,hr,mass] using H

end
end Linnik2.Macaw

end

/- MacawRoll -/
section
namespace Linnik2.Macaw
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {a b c t P S M R z w e : ℝ}
variable {r s u m : J → ℝ} {v f : J → I → ℝ}

variable [Nonempty I]
def debt (r : J → ℝ) (v : J → I → ℝ) (i : I) := ∑ j, r j*(v j i)^2
def dev (v : J → I → ℝ) (j : J) (i : I) := v j i - (𝔼 k, v j k)
def level (r : J → ℝ) (v : J → I → ℝ) := 𝔼 i, combine r v i
def gap (r : J → ℝ) (v : J → I → ℝ) := level r v - 𝔼 i, debt r v i

omit [Nonempty I] in
lemma dev_mix (r : J → ℝ) (v : J → I → ℝ) (i : I) :
    combine r (dev v) i = combine r v i - level r v := by
  simp only [dev,level,combine,mul_sub,sum_sub_distrib,expect_sum_comm,mul_expect]

lemma variance (r : J → ℝ) (v : J → I → ℝ) :
    energy (combine r (dev v)) = (𝔼 i, (combine r v i)^2) - (level r v)^2 := by
  simp only [energy,Briar.pairK,dev_mix,sub_mul,mul_sub,
    expect_sub_distrib,←expect_mul,←mul_expect,expect_const univ_nonempty,pow_two]
  unfold level
  ring

omit [Nonempty I] [Fintype I] in
lemma convex_i (hr : ∀ j, 0 ≤ r j) (hv : ∀ j i, v j i ∈ Set.Icc (0:ℝ) 1)
    (hp : 0 ≤ P) (ho : mass r * P ≤ R^2) (hR : 0 ≤ R) (i : I)
    (he : 0 ≤ e) (hc : debt r v i ≤ P + e) :
    (combine r v i)^2 ≤ P * combine r v i + R * (combine r v i-debt r v i) +
      (mass r + R)*e := by
  refine convex hp (sum_nonneg fun j _ => hr j) hR he
    (sum_nonneg fun j _ => mul_nonneg (hr j) (hv j i).1) ?_ hc (convex_sum hr) ho
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by have h := hv j i; nlinarith [h.1,h.2]) (hr j)

end
end Linnik2.Macaw

end

/- MacawPrice -/
section
namespace Linnik2.Macaw
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {a b c t P S M R z w e : ℝ}
variable {r s u m : J → ℝ} {v f : J → I → ℝ}

variable [Nonempty I]

def budget (r : J → ℝ) (v : J → I → ℝ) (P R ε : ℝ) :=
  P * level r v + R * gap r v + (mass r + R)*ε - (level r v)^2

theorem average {err : I → ℝ} (hr : ∀ j, 0 ≤ r j)
    (hv : ∀ j i, v j i ∈ Set.Icc (0:ℝ) 1)
    (hp : 0 ≤ P) (ho : mass r * P ≤ R^2) (hR : 0 ≤ R)
    (he : ∀ i, 0 ≤ err i) (hc : ∀ i, debt r v i ≤ P + err i) :
    energy (combine r (dev v)) ≤ budget r v P R (𝔼 i, err i) := by
  rw [variance,budget]
  refine sub_le_sub ?_ le_rfl
  refine (expect_le_expect (s:=univ)
    (fun i _ => convex_i hr hv hp ho hR i (he i) (hc i))).trans_eq ?_
  simp only [gap,level,expect_add_distrib,←mul_expect,expect_sub_distrib]

theorem pay {err : I → ℝ} (hr : ∀ j, 0 ≤ r j) (hs : ∀ j, 0 ≤ s j)
    (hv : ∀ j i, v j i ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ j, energy (dev v j) ≤ s j^2)
    (hp : 0 ≤ P) (ho : mass (sized r s) * P ≤ R^2) (hR : 0 ≤ R)
    (he : ∀ i, 0 ≤ err i) (hc : ∀ i, debt (sized r s) v i ≤ P + err i) :
    4 * energy (combine r (fun j => cube (dev v j))) ≤
      (∑ j, r j*s j^3)^2 + 3 * budget (sized r s) v P R (𝔼 i, err i) := by
  refine (cubic hr hs hg).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  exact average (fun j => mul_nonneg (hr j) (sq_nonneg _)) hv hp ho hR he hc

end
end Linnik2.Macaw

end

/- MacawExcess -/
section
namespace Linnik2.Macaw
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {a b c t P S M R z w e : ℝ}
variable {r s u m : J → ℝ} {v f : J → I → ℝ}

def excess (r : J → ℝ) (v : J → I → ℝ) (P : ℝ) (i : I) :=
  max 0 (debt r v i - P)

def premium (r s : J → ℝ) (c : ℝ) := ∑ j, max 0 (s j-c) * r j

omit [Fintype I] in
lemma decompose (hr : ∀ j, 0 ≤ r j) (hc : 0 ≤ c) (hv : ∀ j i, v j i ∈ Set.Icc (0:ℝ) 1)
    (s : J → ℝ) (P : ℝ) (i : I) :
    debt (fun j => r j*s j) v i ≤ c*P + premium r s c + c*excess r v P i := by
  have h₁ : debt (fun j => r j*s j) v i ≤ c*debt r v i + premium r s c := by
    simp only [debt,premium,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have h₂ : (v j i)^2 ≤ 1 := pow_le_one₀ (hv j i).1 (hv j i).2
    have hu := mul_le_mul (le_max_right 0 (s j-c)) h₂ (sq_nonneg _) (le_max_left ..)
    linarith only [mul_le_mul_of_nonneg_left hu (hr j)]
  have h₂ : debt r v i - P ≤ excess r v P i := le_max_right ..
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hc]

end
end Linnik2.Macaw

end

/- MacawScale -/
section
namespace Linnik2.Macaw
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {a b c t P S M R z w e : ℝ}
variable {r s u m : J → ℝ} {v f : J → I → ℝ}

def toll (r u s : J → ℝ) (P c : ℝ) := c*P + premium r (sized u s) c

omit [Fintype J] in
lemma swap (r u s : J → ℝ) : sized (r*u) s = r * sized u s := by
  funext j
  simp only [sized,Pi.mul_apply,mul_assoc]

variable [Nonempty I]
theorem price (hr : ∀ j, 0 ≤ r j) (hu : ∀ j, 0 ≤ u j) (hs : ∀ j, 0 ≤ s j)
    (hv : ∀ j i, v j i ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ j, energy (dev v j) ≤ s j^2)
    (hp : 0 ≤ P) (hc : 0 ≤ c) (hR : 0 ≤ R)
    (ho : mass (r*sized u s) * toll r u s P c ≤ R^2) :
    4 * energy (combine (r*u) (fun j => cube (dev v j))) ≤
      (∑ j, (r*u) j*s j^3)^2 + 3 * budget (r*sized u s) v (toll r u s P c) R
        (c * 𝔼 i, excess r v P i) := by
  have hn : 0 ≤ toll r u s P c := add_nonneg (mul_nonneg hc hp) (sum_nonneg fun j _ => mul_nonneg (le_max_left ..) (hr j))
  have hb := pay (r:=r*u) (R:=R) (err:=fun i => c * excess r v P i) (fun j => mul_nonneg (hr j) (hu j)) hs hv hg hn
  rw [swap] at hb
  rw [mul_expect]
  exact hb ho hR (fun i => mul_nonneg hc (le_max_left _ _))
    (decompose hr hc hv (sized u s) P)

end
end Linnik2.Macaw

end

/- ParrotList -/
section
namespace Linnik2.Parrot
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing Blue Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X : ℕ} {ε A C R δ ν : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J T : Type} [Fintype I] [Fintype J]
variable {a : J → Fin d → ℝ} {g : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

open Finch.Pine (Law)
open Finch.Pecan (gate gate_nn)
open Skew.Band.Mean (span)
open Mesa (Depth)
open Strong.Origin (raw_eq_weight)

theorem varying {P : T → Program} (hp : Flexible P A)
    [NeBot ℱ] {o : Run 2 (k+1) neutral 0.5}
    (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : Depth k)
    (hk' : 16384 < k+1) (he : 0 < ε)
    {U : ℕ → Type} [∀ n, Fintype (U n)] (t : ∀ n, U n → T) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱, ∀ i : U q.factorial,
      Ticket ε (P (t _ i)) A (envelope q.factorial) (signals (rack q) (L₁ j x)) := by
  filter_upwards [hp.all h hv hk hk' he] with j hj
  filter_upwards [hj] with q hq
  refine eventually_all.mpr fun i => ?_
  filter_upwards [hq (t _ i) (rack q) dvd_rfl] with x hx
  obtain ⟨e,he,h⟩ := hx
  refine ⟨e,he.1,small_error_mean he,fun b => ?_⟩
  specialize h b
  rw [fixedWeight,raw_eq_weight] at h
  change Finch.Pecan.trace (color b * wheelWeight (rack q) x.modulus) _ _ ≤ _ at h
  rw [←cell_eq] at h
  exact h

def ray (j : ℕ) := shot joint 0 1 0.50000005 (atNat j,atNat j)

theorem lower (v : Fin d → ℝ) (i : Fin d) (h : v i ∈ Set.Icc (0:ℝ) 1) :
    v i^2 ≤ ray i.val d v + 0.0000001 := by
  simp only [ray,shot,tilted,couple,shaped,zero_mul,zero_add,sub_zero,one_mul,atNat_select]
  have hm : 0 ≤ 1-v i^2 := by nlinarith [h.1,h.2]
  have hn := mul_nonneg hm (gate_nn 1 ((1+v i^2)/2))
  unfold gate at *
  split_ifs at * <;> linarith

end
end Linnik2.Parrot

end

/- ParrotRate -/
section
namespace Linnik2.Parrot
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing Blue Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X : ℕ} {ε A C R δ ν : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J T : Type} [Fintype I] [Fintype J]
variable {a : J → Fin d → ℝ} {g : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

open Finch.Pine (Law)
open Finch.Pecan (gate gate_nn)
open Skew.Band.Mean (span)
open Mesa (Depth)
open Strong.Origin (raw_eq_weight)

def costAt (a : J → Fin d → ℝ) (g : J → (ZMod w)ˣ → ℝ)
    (b : (ZMod w)ˣ) (i : Fin d) := ∑ j, a j i^2 * g j b^2

def extra (a : J → Fin d → ℝ) (g : J → (ZMod w)ˣ → ℝ)
    (b : (ZMod w)ˣ) := 𝔼 i, max 0 (costAt a g b i - 2.204301)

omit [Fintype I] in
theorem rate {u : (ZMod w)ˣ → ℝ} {i : Fin d}
    (ha : ∀ j k, a j k ∈ Set.Icc (0:ℝ) 1)
    (hn : ∀ j, 0 ≤ g j b) (hp : Account L a g e b)
    (hu : bill (ray i.val) a g b ≤ 2.2043 + u b) :
    costAt a (reduce a g e) b i ≤ 2.204301 + u b := by
  have h₁ := sum_le_sum (s:=univ) (fun j _ =>
    mul_le_mul_of_nonneg_right (lower (a j) i (ha j i)) (sq_nonneg (reduce a g e j b)))
  simp only [add_mul,sum_add_distrib,←mul_sum] at h₁
  have h₂ : bill (ray i.val) a (reduce a g e) b ≤ bill (ray i.val) a g b := by
    refine sum_le_sum fun j _ => ?_
    have hz := reduce_le (a:=a) (y:=j) hp.nn (hn j)
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1 hz.2 2) ?_
    simp only [ray,shot,tilted,atNat_select]
    exact add_nonneg (mul_nonneg (by
      have h := ha j i; nlinarith [h.1,h.2]) (gate_nn ..))
      (mul_nonneg (sq_nonneg _) (gate_nn ..))
  have h₃ := hp.reduce_mass
  unfold costAt
  unfold Blue.bill at hu h₂
  linarith only [h₁,h₂,h₃,hu]

end
end Linnik2.Parrot

end

/- ParrotCollect -/
section
namespace Linnik2.Parrot
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing Blue Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X : ℕ} {ε A C R δ ν : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J T : Type} [Fintype I] [Fintype J]
variable {a : J → Fin d → ℝ} {g : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

open Finch.Pine (Law)
open Finch.Pecan (gate gate_nn)
open Skew.Band.Mean (span)
open Mesa (Depth)
open Strong.Origin (raw_eq_weight)

omit [Fintype I] in
theorem sample [NeZero d] [NeZero w]
    (ha : ∀ j k, a j k ∈ Set.Icc (0:ℝ) 1)
    (hn : ∀ j b, 0 ≤ g j b) (hp : ∀ b, Account L a g e b)
    (hu : ∀ i : Fin d, Ticket ε (ray i.val) 2.2043 a g) :
    (𝔼 b, extra a (reduce a g e) b) ≤ ε := by
  unfold extra
  rw [expect_comm]
  have H (i : Fin d) : (𝔼 b, max 0 (costAt a (reduce a g e) b i - 2.204301)) ≤ ε := by
    obtain ⟨u,hu₀,he,h⟩ := hu i
    refine le_trans (expect_le_expect fun b _ => max_le (hu₀ b) ?_) he
    linarith only [rate (i:=i) (u:=u) ha (fun j => hn j b) (hp b) (h b)]
  exact (expect_le_expect (s:=univ) fun i _ => H i).trans_eq (expect_const univ_nonempty _)

theorem stations [NeBot ℱ] {o : Run 2 (k+1) neutral 0.5}
    (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : Depth k)
    (hk' : 16384 < k+1) (he : 0 < ε) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱, ∀ i : Fin q.factorial,
      Ticket ε (ray i.val) 2.2043 (envelope q.factorial) (signals (rack q) (L₁ j x)) := by
  have H := Aloe.sector (p:=0) (r:=1) (t:=0.50000005) joint_qualified
    (by constructor <;> norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact varying H h hv hk hk' he (U:=Fin) fun _ i => (atNat i.val,atNat i.val)

end
end Linnik2.Parrot

end

/- ParrotBoard -/
section
namespace Linnik2.Parrot
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing Blue Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X : ℕ} {ε A C R δ ν : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J T : Type} [Fintype I] [Fintype J]
variable {a : J → Fin d → ℝ} {g : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

open Finch.Pine (Law)
open Finch.Pecan (gate gate_nn)
open Skew.Band.Mean (span)
open Mesa (Depth)
open Strong.Origin (raw_eq_weight)

def Cost (L : I → Label) (d w : ℕ) [NeZero w] (T ε t : ℝ) :=
  ∀ {J : Type} [Fintype J] {a : J → Fin d → ℝ} {g : J → (ZMod w)ˣ → ℝ},
    Allowed L a g → (𝔼 b, extra a g b) ≤ t → (∑ y, board w (a y) (g y)) ≤ T*board w (1 : Fin d → ℝ) 1 + ε

def Step (T : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ ∃ (I : Type) (_ : Fintype I) (L : I → Label),
    ∀ᶠ q : ℕ in atTop, Cost L q.factorial (rack q) T ε t

variable {f : ZMod X → ℝ}
omit [Fintype I] in
lemma Cost.transfer [NeZero X] [NeZero (span q.factorial X)] {T t : ℝ}
    (hc : Cost L q.factorial (rack q) T ε t)
    (hw : rack q ∣ X)
    (hr : (𝔼 b : (ZMod (rack q))ˣ, rowWeight q.factorial b^4) ≤ C)
    (hs : Slack 24202 C ε δ R ν)
    (hm : (𝔼 b : (ZMod (rack q))ˣ, overflow f b^2) ≤ 1)
    {e : (ZMod (rack q))ˣ → ℝ} (he : (𝔼 b, e b) ≤ ν)
    (hp : ∀ b, Account L (envelope q.factorial) (signals (rack q) f) e b)
    (hu : ∀ i : Fin q.factorial, Ticket t (ray i.val) 2.2043 (envelope q.factorial) (signals (rack q) f)) :
    runCost q.factorial (wheelRaw q X * f) ≤ T*runCost q.factorial (wheelRaw q X) + 2*ε := by
  have ha := hs.removal (a:=envelope q.factorial) (g:=signals (rack q) f) (envelope_mem _) (fun _ _ => norm_nonneg _) hr (mass_budget hm) he hp
  have hb := hc (cleared hp) (sample (envelope_mem _) (fun _ _ => norm_nonneg _) hp hu)
  have hh : wheelRaw q X = wheelWeight (rack q) X := raw_eq_weight q X
  rw [hh,board_base (w:=rack q) (d:=q.factorial) (show rack q ∣ wheel q.factorial from dvd_rfl) hw]
  refine (spectral_board (w:=rack q) (d:=q.factorial) (show rack q ∣ wheel q.factorial from dvd_rfl) hw f).trans (ha.trans ?_)
  linarith only [hb]

end
end Linnik2.Parrot

end

/- ParrotGate -/
section
namespace Linnik2.Parrot
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing Blue Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X : ℕ} {ε A C R δ ν : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J T : Type} [Fintype I] [Fintype J]
variable {a : J → Fin d → ℝ} {g : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

open Finch.Pine (Law)
open Finch.Pecan (gate gate_nn)
open Skew.Band.Mean (span)
open Mesa (Depth)
open Strong.Origin (raw_eq_weight)

open Strong.Origin

theorem Step.core (h : Step A) (hk : Depth k) (hk' : 16384 < k+1) :
    CoreStep A k := by
  intro ι ℱ _ L₁ 𝒱 o hM hv ε he
  obtain ⟨C,hC,hf⟩ := drift_four
  obtain ⟨ν,hν,δ,R,hs⟩ := slack (by norm_num : (0:ℝ) < 24202) hC (half_pos he)
  obtain ⟨t,ht₀,I,hI,L,hL⟩ := h _ (half_pos he)
  filter_upwards [collect hM hv hk hk' L hν,stations hM hv hk hk' ht₀,basin hM hv (Nat.lt_succ_of_lt hk.2.1) zero_lt_one]
    with j hj huq hb
  filter_upwards [hj,huq,hb,hL] with q hq hq' hb' hc
  have hd := Nat.factorial_pos q
  filter_upwards [hq,hq',hb',(o.tends.eventually_ge_atTop q).filter_mono hv,
    (o.span hd).filter_mono hv,(o.space_tends.eventually (hf q q.factorial hd)).filter_mono hv]
    with x hx hx' hm hn hu ht
  obtain ⟨e,he',hp⟩ := hx
  have hw : rack q ∣ x.modulus := (wheel_chain hn).trans (dvd_mul_right _ x.period)
  let : NeZero (span q.factorial x.modulus) := ⟨hu.ne'⟩
  have hr : (𝔼 b : (ZMod (rack q))ˣ, rowWeight q.factorial b^4) ≤ C := by
    have h₀ : wheelRaw q x.modulus = wheelWeight (rack q) x.modulus := raw_eq_weight q _
    have hi : Invariant (rack q) (wheelRaw q x.modulus) := raw_inv hw
    rw [h₀] at hi
    rw [rows_four (show rack q ∣ wheel q.factorial from dvd_rfl) hw hi,←h₀]
    exact ht hw
  have ha := hc.transfer hw hr hs hm he' hp hx'
  rw [mul_div_cancel₀ _ two_ne_zero] at ha
  exact ha

theorem Step.done (h : Step A) (ha : 0 ≤ A) (hA : A < 7/8) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    sides (Nat.log 2 N / 20) (actual N) ≤
      (15/8 : ℝ)*N*sides (Nat.log 2 N / 20) KcDev.SingularWheel.S := by
  obtain ⟨k,hk,hk'⟩ := some_depth
  exact CoreStep.done (h.core hk hk') ha hA hk' (Nat.lt_succ_of_lt hk.2.1)

end
end Linnik2.Parrot

end

/- WeaveMacaw -/
section
namespace Linnik2.Weave
open Finset Real Filter Blue Kiln Arcade Briar
open scoped BigOperators Classical Topology
noncomputable section
variable {Q w d n q : ℕ} [NeZero Q] [NeZero w]
variable {h : Nat.Coprime 3 Q} {S : Finset ℕ} {A ε : ℝ}

variable {I : Type} {L : I → Label} {R t : ℝ}

def Surplus {J : Type} (v : J → Fin n → ℝ) (r : J → ℝ) [Fintype J] :=
  𝔼 i, Macaw.excess r v 2.204301 i

def Estimate (h : Nat.Coprime 3 Q) (n : ℕ) (L : I → Label) (A ε R : ℝ) :=
  ∃ F : (ZMod Q)ˣ → ℝ, (𝔼 b, F b) ≤ A*(𝔼 b, Briar.mass n h b)+ε ∧
    ∀ b, ∀ {J : Type} [Fintype J] (v : J → Fin n → ℝ) (r : J → ℝ), At v r L →
      (∑ y, yield4 n h b (v y) * r y) ≤ F b + R * Surplus v r

omit [NeZero w] in
lemma at_column {J : Type} [Fintype J] (v : J → Fin d → ℝ) (g : J → (ZMod w)ˣ → ℝ)
    (b : (ZMod w)ˣ) :
    Surplus v (fun y => g y b^2) = Parrot.extra v g b := by
  simp only [Surplus,Macaw.excess,Macaw.debt,Parrot.extra,Parrot.costAt,mul_comm]

theorem Estimate.board (s : Shell w Q) (hr : 0 ≤ R) (hc : Estimate s.coprime n L A ε R) :
    Parrot.Cost L n w A (ε+R*t) t := by
  obtain ⟨F,hF,hc⟩ := hc
  intro J _ v g hg hz
  refine (transfer s v g (fun y i => (hg.box y i).1)).trans ?_
  have he := expect_le_expect (s:=univ) (fun b _ =>
    hc (spot s b) v _ (at_spot hg b))
  simp only [at_column,expect_add_distrib,spot_mean,←mul_expect] at he
  rw [row_total s]
  linarith only [he,hF,mul_le_mul_of_nonneg_left hz hr]

end
end Linnik2.Weave

end

/- WeaveRate -/
section
namespace Linnik2.Weave
open Finset Real Filter Blue Kiln Arcade Briar
open scoped BigOperators Classical Topology
noncomputable section
variable {Q w d n q : ℕ} [NeZero Q] [NeZero w]
variable {h : Nat.Coprime 3 Q} {S : Finset ℕ} {A ε : ℝ}

def Rates (A : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧ ∃ (I : Type) (_ : Fintype I) (L : I → Label),
  ∀ᶠ q : ℕ in atTop, ∃ (Q : ℕ) (_ : NeZero Q) (s : Shell (rack q) Q),
    Estimate s.coprime q.factorial L A ε R

theorem Rates.step (hc : Rates A) : Parrot.Step A := by
  intro ε hε
  obtain ⟨R,hR,I,hI,L,hu⟩ := hc _ (half_pos hε)
  let t := ε/2/(R+1)
  have ht : 0 < t := by unfold t; positivity
  have h₁ : ε/2 + R*t ≤ ε := by
    have h₂ : (R+1)*t = ε/2 := by unfold t; field_simp
    linarith only [ht,h₂]
  refine ⟨t,ht,I,hI,L,?_⟩
  filter_upwards [hu] with q hq
  obtain ⟨Q,_,s,hf⟩ := hq
  intro J _ v g ha hz
  exact (hf.board s hR ha hz).trans (add_le_add le_rfl h₁)

theorem Rates.frozen (h : Rates A) (ha : 0 ≤ A) (hA : A < 7/8) :
(
by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0
    let R := fun N h : ℕ => ∑ p ∈ Finset.Icc 1 (N-h), w p * w (p+h)
    let twin := fun p : ℕ =>
      if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
    let singular := fun h : ℕ => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    let h := fun d : ℕ × ℕ => (d.1-d.2)+(d.2-d.1)
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Nat.log 2 N / 20
      let D := ((Finset.Icc 1 L).powersetCard 2).image (fun J => ∑ j ∈ J, (2 : ℕ)^j)
      let H := (D.product D).filter (fun d => d.1 ≠ d.2 ∧ h d % 3 ≠ 0)
      (∑ d ∈ H, R N (h d)) ≤ (15/8 : ℝ)*(N : ℝ)*(∑ d ∈ H, singular (h d))
) := by
  classical
  obtain ⟨N₀,hN,h⟩ := h.step.done ha hA
  refine ⟨N₀,hN,fun N hn he => ?_⟩
  have hh := h N hn he
  have hp (l : ℕ) : panel l =
      ((shifts l).product (shifts l)).filter
        (fun p => p.1 ≠ p.2 ∧ Blue.change p.1 p.2 % 3 ≠ 0) := by
    ext
    rw [panel,Finset.mem_filter,Finset.mem_filter]
    rfl
  rw [sides,sides,hp] at hh
  exact hh

end
end Linnik2.Weave

end

/- AzaleaDeep -/
section
namespace Linnik2.Finch.Azalea
open Function Finset Real Cairn
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {K D H G : I → I → ℂ} {u f g : I → ℂ} {a b r : ℝ} {m n : ℕ}
open Ash Lilt ZMod
variable {N : ℕ} [NeZero N]
variable {p q : ℕ → ℂ} {j : ℕ} {x y t : ZMod N}
variable {l d : Poly} {k : ℤ} {u : Tag}

def deeper (l : Poly) := (chain 15 (l.map fun x => [x])).flatten

def largeMerge (l : Poly) := blend (deeper (l.map fun u => (u.1.face,u.2)))
def largeCount (l : Poly) := size (largeMerge l)

lemma stone_largeMerge (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1) (j : ℕ) (l : Poly) :
    stone (N:=N) p q j (largeMerge l) = stone p q j l := by
  funext x y t
  simp only [stone,largeMerge,cash_blend,deeper,cash_chain]
  have he (d : Poly) : (d.map fun v => [v]).flatten = d := by induction d <;> simp_all
  rw [he]
  have hv (v : Tag) : arc p q j x y t v.face = arc p q j x y t v := by
    rw [Tag.face]
    split
    · simp only [arc,ray_neg hp hq,Complex.conj_re]
    rfl
  clear he
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,cash_cons,hv,Complex.ofReal_add,ih]

lemma stone_largeCount (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1) (j : ℕ) (l : Poly) :
    Shade (stone (N:=N) p q j l) (largeCount l) := by
  rw [←stone_largeMerge hp hq j l,largeCount]
  exact stone_cover hp hq _ _

lemma largeCount_nn (l : Poly) : 0 ≤ largeCount l := size_nonneg _

namespace Chalk

def largePrice (d : Chalk) := largeCount d.Z + largeCount (swing (core d.packet))

theorem largeEnter (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1) (j : ℕ) (d : Chalk) :
    ∃ D, Trial (face p q j d.X) (-face p q j d.Y) (stone (N:=N) p q j (tiles d.m)) D
      ((d.largePrice:ℝ)/2) := by
  rw [largePrice,Int.cast_add]
  have hs := stone_largeCount (N:=N) hp hq j (swing (core d.packet))
  rw [stone_swing] at hs
  have hn (l : Poly) : 0 ≤ (largeCount l:ℝ) := by exact_mod_cast largeCount_nn l
  exact (board hp hq _ d).trial (hn _) (hn _) (stone_largeCount hp hq _ _) hs

def largeBill (d : Chalk) (k : ℤ) :=
  d.largePrice + total (target k ++ deck d.Y)

end Chalk

theorem Chalk.largeBid (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1)
    (j : ℕ) (d : Chalk) (T : Set (ZMod N)) :
    Bid T (-face p q j d.Y) ((d.largePrice:ℝ)/2) (2*weight d.X+cost d.Y) := by
  obtain ⟨_,hc⟩ := Chalk.largeEnter (N:=N) hp hq j d
  exact hc.close (weight_nn _) (cost_nn _) (weight_paid hp hq _ _) (cost_paid hp hq _ _) _

theorem Chalk.largeTender [Nonempty I] {P R : I → ℕ → ℂ}
    (hp : ∀ i j, ‖P i j‖ = 1) (hr : ∀ i j, ‖R i j‖ = 1)
    (j : I → ℕ) (d : Chalk) (S T : Set (ZMod N)) :
    Curve S T (-pay (series P R j) (deck d.Y)) d.largePrice (loss d) := by
  have h := Bid.mean (fun i => d.largeBid (hp i) (hr i) (j i) T)
  have he := (h.curve S).scale (by norm_num : (0:ℝ) ≤ 2)
  convert he using 1
  · funext x y
    simp only [series,pay_mix,face,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,
      expect_neg_distrib,Complex.real_smul,←mul_expect]
    push_cast
    ring
  · ring
  unfold loss
  ring

theorem Chalk.largeBook (d : Chalk) {k : ℤ} (hk : 0 < (k:ℝ))
    (h : (d.largeBill k:ℝ) < k*r) : UnitRates r := by
  let l := target k ++ deck d.Y
  obtain ⟨δ,hδ,hg⟩ := allowance (budget l) h
  let w := (k:ℝ)⁻¹
  refine ⟨need l,δ,hδ,(w+w^2)*(2*(loss d+2*(tolls (canon l)+0))),?_⟩
  intro I _ _ N _ S T P R j hp hr hG
  have hm := (d.largeTender hp hr j S T).add (upgrade (hG.price l le_rfl))
  unfold l at hm
  rw [pay_add,add_comm (pay _ (target _)),neg_add_cancel_left] at hm
  have hu := hm.scale (inv_nonneg.mpr hk.le)
  rw [offer_eq _ hk] at hu
  refine hu.relax ?_ le_rfl
  rw [inv_mul_le_iff₀ hk]
  rw [largeBill,Int.cast_add,add_assoc] at hg
  exact hg

end
end Linnik2.Finch.Azalea

end

/- BlueAzalea -/
section
namespace Linnik2.Blue
open Finset Real Filter
open scoped BigOperators Topology Classical
noncomputable section
open Finch.Azalea (Joint)
open Finch.Dahlia (Pattern)
open Finch.Dahlia.Pattern (linear linear_dual)
variable {a : ℝ}

theorem certified_plain (h : Joint a) (ha : 1 ≤ a) : Qualified plain a := by
  obtain ⟨m,δ,hδ,A,hA⟩ := h
  have hi : linear.Permit a := by
    refine ⟨m,δ,hδ,A,?_⟩
    intro D N _ _ _ S T p q' hp hq hm hs
    rw [linear_dual]
    exact hA S T (fun i => (p i).1) (fun i => (q' i).1)
      (fun i => (hp i).1) (fun i => (hq i).1) hm hs
  refine ⟨ha,linear,hi,?_⟩
  intro d _ v
  simp [profile,plain,linear]

theorem certified_weighted (h : Joint a) (ha : 1 ≤ a) (ρ : Finch.Pine.Law) :
    WeightedCost ρ plain a := (certified_plain h ha).weighted ρ

end
end Linnik2.Blue

end

/- GannetTangent -/
section
namespace Linnik2.Finch.Gannet
open Function Finset Real Filter ZMod Cairn
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t a b c x y δ ε μ : ℝ}

def curl (x : ℝ) := 1 - √(1-x^2)
def ratio (x : ℝ) := x / (1 + √(1-x^2))

lemma ratio_mem (hx : x ∈ Set.Icc (0:ℝ) 1) : ratio x ∈ Set.Icc (0:ℝ) 1 := by
  have hp := sqrt_nonneg (1-x^2)
  rw [ratio]
  exact ⟨div_nonneg hx.1 (by positivity), (div_le_iff₀ (by positivity : 0 < 1+√(1-x^2))).2
    (by linarith only [hx.2,hp])⟩

lemma curl_mul (hx : x ∈ Set.Icc (0:ℝ) 1) : curl x = x * ratio x := by
  have hv := Real.sq_sqrt (show 0 ≤ 1-x^2 by nlinarith [hx.1,hx.2])
  rw [curl,ratio,←mul_div_assoc,eq_div_iff (by positivity : 1 + √(1-x^2) ≠ 0)]
  linarith only [hv]

lemma curl_le (hx : x ∈ Set.Icc (0:ℝ) 1) : curl x ∈ Set.Icc (0:ℝ) x := by
  rw [curl_mul hx]
  exact ⟨mul_nonneg hx.1 (ratio_mem hx).1,mul_le_of_le_one_right hx.1 (ratio_mem hx).2⟩

lemma identity (hx : x ∈ Set.Icc (0:ℝ) 1) : x*(1+(ratio x)^2) = 2 * ratio x := by
  rw [mul_add,mul_one,sq,←mul_assoc,←curl_mul hx,curl]
  have h : (1+√(1-x^2))*ratio x = x := by
    rw [ratio,mul_div_cancel₀ _ (by positivity)]
  linarith only [h]

lemma support (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (1+t^2)^2*x^2 ≤ 4*t^3*x + 2*(1-t^2)*curl x := by
  have he := identity hx
  have hn := (ratio_mem hx).1
  have ht' : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
  rw [curl_mul hx]
  apply le_of_mul_le_mul_left _ (show 0 < 1+(ratio x)^2 by positivity)
  have hh := mul_nonneg (show 0 ≤ 2*x*(t-ratio x)^2 from
    mul_nonneg (mul_nonneg (by norm_num) hx.1) (sq_nonneg _))
    (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht.1) (mul_nonneg ht' hn))
  linear_combination hh + (1+t^2)^2*x*he

end
end Linnik2.Finch.Gannet

end

/- GannetBill -/
section
namespace Linnik2.Finch.Gannet
open Function Finset Real Filter ZMod Cairn
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t a b c x y δ ε μ : ℝ}

def weight (v : I → ℝ) := 𝔼 i, curl (v i)

variable {v : I → ℝ}

lemma weight_mem (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) :
    weight v ∈ Set.Icc (0:ℝ) (𝔼 i, v i) :=
  ⟨expect_nonneg fun i _ => (curl_le (hv i)).1,expect_le_expect fun i _ => (curl_le (hv i)).2⟩

lemma mean_support (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1+t^2)^2*(𝔼 i, v i^2) ≤ 4*t^3*(𝔼 i, v i) + 2*(1-t^2)*weight v := by
  rw [weight,mul_expect,mul_expect,mul_expect,←expect_add_distrib]
  exact expect_le_expect fun i _ => support ht (hv i)

lemma divide_form (ha : 0 < a) (hx : x ∈ Set.Icc (0:ℝ) a)
    (he : ∀ t ∈ Set.Icc (0:ℝ) 1, (1+t^2)^2*b ≤ 4*t^3*a + 2*(1-t^2)*x) :
    b*(a^2+x^2) ≤ 2*a^2*x := by
  have hr := he (x/a) ⟨div_nonneg hx.1 ha.le,(div_le_one ha).2 hx.2⟩
  field_simp at hr
  apply le_of_mul_le_mul_left _ (show 0 < a^2+x^2 by positivity)
  linarith only [hr]

lemma compare (ha : 0 < a) (hx : x ∈ Set.Icc (0:ℝ) a) (hb : b ≤ a)
    (h₁ : b*(a^2+x^2) ≤ 2*a^2*x)
    (hs : s ≤ a) (h₂ : 2*a^2*s ≤ b*(a^2+s^2)) : s ≤ x := by
  by_contra! h
  have hz : 0 < s+x := by linarith only [hx.1,h]
  have hp : 0 < (s-x)*(2*a^2-b*(s+x)) := by
    apply mul_pos (sub_pos.mpr h)
    apply sub_pos.mpr
    have hi : s+x < 2*a := by linarith only [hs,h]
    exact (mul_le_mul_of_nonneg_right hb hz.le).trans_lt
      ((mul_lt_mul_of_pos_left hi ha).trans_eq (by ring))
  linarith only [h₁,h₂,hp]

theorem enough (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1)
    (hs : s ≤ 𝔼 i, v i) (hb : 2*(𝔼 i, v i)^2*s ≤ (𝔼 i, v i^2)*((𝔼 i, v i)^2+s^2)) :
    s ≤ weight v := by
  by_cases h : s ≤ 0
  · exact h.trans (weight_mem hv).1
  have hm := lt_of_not_ge h |>.trans_le hs
  refine compare hm (weight_mem hv) ?_ (divide_form hm (weight_mem hv) (fun _ => mean_support hv)) hs hb
  exact expect_le_expect fun i _ => by nlinarith [(hv i).1,(hv i).2]

end
end Linnik2.Finch.Gannet

end
