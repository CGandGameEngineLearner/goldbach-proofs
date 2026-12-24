import Mathlib
import Conjectures.Erdos.Oai14Beal.CyclicPart01
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.HeightField

/- Local valuations and approximate derivatives of the four conjugates. -/

namespace M25.Height

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

noncomputable section

variable {p : ℕ} [Fact p.Prime] {x y : ℤ} {t : PadicAlgCl p}

def atFive (p : ℕ) : ℝ := if p = 5 then 1 else 0

def atTwo (p : ℕ) : ℝ := if p = 2 then 1 else 0

def mass (p : ℕ) (x y : ℤ) : ℝ := padicValInt p (form x y)

def weight (x y : ℤ) (t : PadicAlgCl p) : ℝ := padVal (atom x y t)

def loss (p : ℕ) (m : ℝ) : ℝ := if p = 5 then 2 else if m = 0 then 0 else 1

lemma atFive_nonneg (p : ℕ) : 0 ≤ atFive p := by unfold atFive;split <;> norm_num

lemma atFive_le_one (p : ℕ) : atFive p ≤ 1 := by unfold atFive;split <;> norm_num

lemma v5 : VExact p (5 : PadicAlgCl p) (atFive p) := by
  simpa [atFive] using VExact.prime (p:=p) (show Nat.Prime 5 by decide)

lemma root_jet (ht : IsPrimitiveRoot t 5) : JExact t 0 (0-atFive p) := by
  have h : JExact (t^5) 0 (0-0) := by rw [ht.pow_eq_one,sub_zero];exact JExact.one
  simpa only [atFive,zero_div,sub_zero,Nat.cast_ofNat] using
    h.of_pow (VExact.prime (p:=p) (show Nat.Prime 5 by decide))

private lemma vunit {a b : PadicAlgCl p} (ha : VBound p a 0)
    (hb : VBound p b 0) (he : VExact p (a*b) 0) : VExact p a 0 := by
  have han : a ≠ 0 := left_ne_zero_of_mul he.ne
  have hbn : b ≠ 0 := right_ne_zero_of_mul he.ne
  obtain ⟨i,hi⟩ := VExact.exists (p:=p) han
  obtain ⟨j,hj⟩ := VExact.exists (p:=p) hbn
  have h0 : i = 0 := by
    linarith only [(hi.mul hj).unique he,hi.bound_iff.mp ha,hj.bound_iff.mp hb]
  rwa [h0] at hi

lemma plus_jet (ht : IsPrimitiveRoot t 5) : JExact (1+t) 0 (0-atFive p) := by
  have hj := root_jet ht
  have hk := (JExact.one.mono (sub_le_self (0:ℝ) (atFive_nonneg p))).bound.add hj.bound
  apply hk.exact
  have h3 : VBound p (t^3) 0 := by simpa using hj.val.bound.pow 3
  apply vunit hk.val (hj.val.bound.add h3).neg
  rw [show (1+t)*-(t+t^3) = 1 by linear_combination -cycl ht]
  exact VExact.one

lemma atom_bound (x y : ℤ) (ht : IsPrimitiveRoot t 5) :
    JBound (atom x y t) 0 (0-atFive p) := by
  have hl : 0 - atFive p ≤ 0 := sub_le_self _ (atFive_nonneg _)
  have h0 (z : ℤ) := (JBound.intCast (p:=p) z).mono le_rfl hl
  have h1 := (h0 y).mul_loss (root_jet ht).bound
  rw [add_zero] at h1
  exact (h0 x).add h1

lemma atom_val (hf : 0 < form x y) (ht : IsPrimitiveRoot t 5) :
    VExact p (atom x y t) (weight x y t) := vExact_padVal (atom_ne hf ht)

lemma weight_nonneg (hf : 0 < form x y) (ht : IsPrimitiveRoot t 5) :
    0 ≤ weight x y t := (atom_val hf ht).bound_iff.mp (atom_bound x y ht).val

lemma weight_total (hf : 0 < form x y) (ht : IsPrimitiveRoot t 5) :
    weight x y t + weight x y (t^2) + weight x y (t^3) + weight x y (t^4) =
      mass p x y := by
  have h1 := atom_val hf ht
  have h2 := atom_val hf (ht.pow_of_coprime 2 (by decide))
  have h3 := atom_val hf (ht.pow_of_coprime 3 (by decide))
  have h4 := atom_val hf (ht.pow_of_coprime 4 (by decide))
  have h := ((h1.mul h2).mul h3).mul h4
  rw [prod ht] at h
  exact h.unique (VExact.intCast hf.ne')

lemma weight_le (hf : 0 < form x y) (ht : IsPrimitiveRoot t 5) :
    weight x y t ≤ mass p x y := by
  rw [← weight_total hf ht]
  linarith only [
    weight_nonneg hf (ht.pow_of_coprime 2 (by decide)),
    weight_nonneg hf (ht.pow_of_coprime 3 (by decide)),
    weight_nonneg hf (ht.pow_of_coprime 4 (by decide))]

private lemma one_minus (hp : p ≠ 5) (ht : IsPrimitiveRoot t 5) :
    VExact p (1-t) 0 := by
  have ht0 := (root_jet ht).val.bound
  have hv (k : ℕ) : VBound p (t^k) 0 := by simpa using ht0.pow k
  have hs : VBound p (t^3 + 2*t^2 + 3*t + 4) 0 := by
    have h2 : VBound p (2*t^2) 0 := by
      simpa using (VBound.natCast (p:=p) (K:=PadicAlgCl p) 2).mul (hv 2)
    have h3 : VBound p (3*t) 0 := by
      simpa using (VBound.natCast (p:=p) (K:=PadicAlgCl p) 3).mul ht0
    exact (((hv 3).add h2).add h3).add (by simpa using VBound.natCast (p:=p) (K:=PadicAlgCl p) 4)
  apply vunit (VExact.one.bound.sub ht0) hs
  rw [show (1-t)*(t^3+2*t^2+3*t+4) = 5 by linear_combination -cycl ht]
  simpa [atFive,hp] using v5 (p:=p)

private lemma unit_y (hc : IsCoprime x y) (hf : 0 < form x y) (ht : IsPrimitiveRoot t 5)
    (hw : 0 < weight x y t) : VExact p (y : PadicAlgCl p) 0 := by
  obtain ⟨a,b,hab⟩ := hc
  have he : (a:PadicAlgCl p)*x + (b:PadicAlgCl p)*y = 1 := by exact_mod_cast hab
  have h0 : VBound p ((a:PadicAlgCl p)*t) 0 := by
    simpa using (JBound.intCast a).val.mul (root_jet ht).val.bound
  apply vunit (JBound.intCast y).val ((JBound.intCast b).val.sub h0)
  have h := VExact.one.sub_of_lt ((JBound.intCast a).val.mul (atom_val hf ht).bound)
    (by simpa using hw)
  rw [show (y:PadicAlgCl p)*((b:PadicAlgCl p)-a*t) = 1-a*atom x y t by
    unfold atom
    linear_combination he]
  exact h

private lemma unit_other (hp : p ≠ 5) (hc : IsCoprime x y) (hf : 0 < form x y)
    (ht : IsPrimitiveRoot t 5) (hw : 0 < weight x y t)
    (i : ℕ) (hi : i.Coprime 5) :
    VExact p (atom x y (t^(i+1))) 0 := by
  have hy := unit_y hc hf ht hw
  have hd := (hy.mul (root_jet ht).val).mul (one_minus hp (ht.pow_of_coprime i hi))
  rw [add_zero,add_zero] at hd
  have he := (hd.sub_of_lt (atom_val hf ht).bound hw).neg
  have hid : atom x y (t^(i+1)) = -((y:PadicAlgCl p)*t*(1-t^i)-atom x y t) := by
    unfold atom
    rw [pow_succ]
    ring
  rwa [hid]

private lemma jet_positive (hp : p ≠ 5) (hc : IsCoprime x y) (hf : 0 < form x y)
    (ht : IsPrimitiveRoot t 5) (hw : 0 < weight x y t) :
    JExact (atom x y t) (mass p x y) (mass p x y-1) := by
  have h (i : ℕ) (hi : i.Coprime 5) (hj : (i+1).Coprime 5) :
      JExact (atom x y (t^(i+1))) 0 (0-1) :=
    ((atom_bound x y (ht.pow_of_coprime _ hj)).exact (unit_other hp hc hf ht hw i hi)).mono
      (by linarith only [atFive_le_one p])
  have hB := ((h 1 (by decide) (by decide)).mul_loss (h 2 (by decide) (by decide))).mul_loss
    (h 3 (by decide) (by decide))
  rw [add_zero,add_zero] at hB
  have he := (JExact.intCast (p:=p) hf.ne').div_loss hB
  rw [← prod ht,show atom x y t * atom x y (t^2) * atom x y (t^3) * atom x y (t^4) =
      atom x y t * (atom x y (t^2) * atom x y (t^3) * atom x y (t^4)) by ring,
    mul_div_cancel_right₀ _ hB.val.ne,sub_zero] at he
  exact he

lemma weight_gap (hp : p ≠ 5) (hc : IsCoprime x y) (hf : 0 < form x y)
    (ht : IsPrimitiveRoot t 5) : weight x y t = 0 ∨ weight x y t = mass p x y := by
  rcases (weight_nonneg hf ht).eq_or_lt with h|h
  · exact Or.inl h.symm
  exact Or.inr ((atom_val hf ht).unique (jet_positive hp hc hf ht h).val)

lemma atom_jet (hc : IsCoprime x y) (hf : 0 < form x y) (ht : IsPrimitiveRoot t 5) :
    JExact (atom x y t) (weight x y t) (weight x y t - loss p (weight x y t)) := by
  have h := (atom_bound x y ht).exact (atom_val hf ht)
  by_cases hp : p = 5
  · apply h.mono
    have hv : mass p x y ≤ 1 := by
      unfold mass
      rw [hp]
      exact_mod_cast vfive hc
    rw [loss,ite_eq_left hp]
    linarith only [hv,weight_le hf ht,atFive_le_one p]
  rw [loss,ite_eq_right hp]
  rcases (weight_nonneg hf ht).eq_or_lt with h0|h0
  · apply h.mono
    simp [← h0,atFive,hp]
  rw [ite_eq_right h0.ne', (atom_val hf ht).unique (jet_positive hp hc hf ht h0).val]
  exact jet_positive hp hc hf ht h0

end

end M25.Height
