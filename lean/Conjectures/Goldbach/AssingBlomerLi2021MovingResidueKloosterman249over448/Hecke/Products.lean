import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Hecke.Uniformity
-- SPDX-License-Identifier: Apache-2.0

/-! ### FiniteFamilyStep -/

/-! The local dilation bound applies to a whole family without losing uniformity. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


variable {σ : ℤ}

lemma Family.due_le (hf : Family K σ Q M X G) (hg : 0 ≤ G)
    (he : l.σ = σ) (hk : l.k = K.val) (hm : l.M ≤ M) (hc : A.val.Coprime l.A)
    (hq : 0 < Y) (hQ : Y ≤ Q) (h : 2*U.W ≤ U.P) (hu : U.area ≤ X)
    (x : Twist) (t : Tone) (i : Bool) :
    ∑ u ∈ span Y, due (audio l x t U h i) A K u ≤ 2*feeLine U l x t G := by
  simp only [due,tax,sum_add_distrib,←mul_sum]
  rw [two_mul]
  refine add_le_add (hf l he hk hm Y hq hQ U h hu x t i) ?_
  change (A.val:ℝ) * pot (drop A (audio l x t U h i)) K Y ≤ _
  rcases le_or_gt (A.val:ℝ) l.M with ha|ha
  · rw [cut_pot hc ha]
    have hh := hf (cut l A ha) he hk ((cut_le A ha).trans hm) Y hq hQ _ (shrink_half A h)
      ((shrink_le A U).trans hu) (pitch x A) t i
    exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans (feeLine_cut ha x t hg)
  rw [cut_vanish hc ha,mul_zero]
  exact feeLine_nn _ _ _ _ hg

lemma Family.raise (hf : Family K σ Q M X G) (hg : 0 ≤ G) (hp : Nat.Prime A.val)
    (hj : 0 < j) (hc : A.val.Coprime σ.natAbs) (hα : 0 ≤ α) (hr : Law α) :
    Family K ((A^j).val*σ) Q M ((A^j).val*X) (price (A^j) K α * G) := by
  intro l he hk hm q hq hQ U h hu x t i
  let D := A^j
  have nz : σ ≠ 0 := fun hσ => l.nz (he.trans (by rw [hσ,mul_zero]))
  let f : Line := {l with σ := σ, nz := nz}
  have ht : l = times f D := by
    change l = {l with σ := (D.val:ℤ)*σ, nz := _}
    cases l
    simp only at he
    simp only [he,D]
  have hm' : f.M ≤ M := hm
  have hk' : f.k = K.val := hk
  have hc' : A.val.Coprime f.A := hc
  have hd : (0:ℝ) < D.val := Nat.cast_pos.mpr D.pos
  have hu' : (shrink D U).area ≤ X := by
    rw [area,div_le_iff₀' hd]
    exact hu
  rw [ht,grow_pot]
  have hi := hr A hp f hc' x t _ (shrink_half D h) i
  refine (pot_estimate hp hj hα hi hq (feeLine_nn _ _ _ _ hg)
    (fun y hy hyq => hf.due_le hg (l:=f) rfl hk' hm' hc' hy (hyq.trans hQ) _ hu' x t i)).trans_eq ?_
  rw [feeLine,feeLine,area]
  change (D.val:ℝ) * (price D K α * (U.area / D.val * _ * _)) =
    U.area * (f.M*(price D K α * G)*(1+|x.u|)^2) * (1+|t.w|)^2
  field_simp

end MovingPlane.Hecke
end

/-! ### FinitePrimeInduct -/

/-! Multiplicativity of all local losses and induction over the prime powers. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


variable {σ : ℤ}

lemma multiply_price (K : ℕ+) (h : A.val.Coprime D.val) (α : ℝ) :
    price (A*D) K α = price A K α * price D K α := by
  simp only [price,WattEnergy.tau,factor,PNat.mul_coe,h.card_divisors_mul,h.gcd_mul,
    Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),mul_pow]
  ring

lemma price_id (K : ℕ+) (α : ℝ) : price 1 K α = 1 := by
  simp [price,WattEnergy.tau,factor]

lemma prime_induction (P : ℕ+ → Prop) (one : P 1)
    (h : ∀ a p : ℕ+, ∀ j : ℕ, p.val.Prime → p.val.Coprime a.val → 0 < j →
      P a → P (p^j*a)) (A : ℕ+) : P A := by
  have hi : ∀ a, ∀ ha : 0 < a, P ⟨a,ha⟩ := by
    refine Nat.recOnPrimePow (motive:=fun a => ∀ ha : 0 < a, P ⟨a,ha⟩)
      (fun ha => False.elim (Nat.lt_irrefl _ ha)) (fun _ => one) ?_
    intro a p j hp hd hj ih ha
    have ha' := (Nat.mul_pos_iff_of_pos_left (pow_pos hp.pos j)).mp ha
    exact h ⟨a,ha'⟩ ⟨p,hp.pos⟩ j hp (hp.coprime_iff_not_dvd.mpr hd) hj (ih ha')
  exact hi A.val A.pos

theorem Family.multiply (hf : Family K σ Q M X G) (hg : 0 ≤ G) (hs : σ.natAbs = 1)
    (hα : 0 ≤ α) (hr : Law α) (D : ℕ+) :
    Family K (D.val*σ) Q M (D.val*X) (price D K α * G) := by
  refine prime_induction (fun D => Family K (D.val*σ) Q M (D.val*X) (price D K α * G))
    ?_ ?_ D
  · simpa [price_id] using hf
  intro a p j hp hc hj ih
  have hi : p.val.Coprime ((a.val:ℤ)*σ).natAbs := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast,hs,mul_one] using hc
  have hd : (p^j).val.Coprime a.val := by rw [PNat.pow_coe]; exact hc.pow_left j
  rw [multiply_price K hd,PNat.mul_coe,Int.natCast_mul,Nat.cast_mul,
    mul_assoc,mul_assoc,mul_assoc]
  exact ih.raise (mul_nonneg (zero_le_one.trans (price_one a K hα)) hg) hp hj hi hα hr

end MovingPlane.Hecke
end

/-! ### FiniteRough -/

/-! The direct count for a line, summed over levels. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


lemma q_floor (l : Line) {u : ℕ} (hu : u ∈ span Q) :
    Q ≤ ((l.stage u).q:ℝ) := by
  rw [l.stage_q (span_iff.mp hu).1,Nat.cast_mul]
  exact (span_iff.mp hu).2.1.trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (by exact_mod_cast l.kp))

lemma rough_mass (a : Batch U i) (l : Line) (hq : 0 < Q) {B : ℝ} (hb : U.cover ≤ B) :
    ∑ u ∈ span Q, gram a (l.stage u) B ≤ U.area*a.power*(5760*(Q+U.area)) := by
  have hu := U.area_pos
  have hv := a.nn
  let T := 720*U.area*(1+U.area/Q)*a.power
  have hs (u : ℕ) (hu' : u ∈ span Q) : gram a (l.stage u) B ≤ T := by
    rw [gram,same_corr (L:=l.stage u) rfl 0]
    refine (a.trivial (l.stage u) 0 hb).trans ?_
    unfold T
    gcongr
    exact q_floor l hu'
  refine (sum_le_sum hs).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (span_card hq.le)
    (show 0 ≤ T by unfold T; positivity)).trans_eq ?_
  unfold T
  field_simp
  ring

theorem rough_grade (l : Line) (hq : 0 < Q) (Z : ℝ) :
    l.Grade Q Z (5760*(Q+Z)) := by
  intro e h he x i t B hb
  subst Z
  have hh := rough_mass (t.batch (l.edge x e h) i) l hq hb
  have hp := e.area_pos
  have hm := l.mp
  let G := 5760*(Q+e.area)
  have hg : 0 < G := by unfold G; positivity
  refine hh.trans ?_
  change e.area * _ * G ≤ e.area*(l.M*G*(1+|x.u|)^2)*(1+|t.w|)^2
  rw [←mul_assoc e.area (l.M*G),←mul_assoc e.area l.M]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (l.batch_le x e h t i) hp.le) hg.le).trans
    ((le_mul_of_one_le_right (by positivity) (one_le_pow₀
      (le_add_of_nonneg_right (abs_nonneg x.u)))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀
        (le_add_of_nonneg_right (abs_nonneg t.w)))))

end MovingPlane.Hecke
end

/-! ### FiniteBaseGrade -/

/-! Both geometric estimates on the family with multiplier of absolute value one. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


theorem unit_grade {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Q M Z : ℝ}, 2 ≤ X → Q ≤ X → M ≤ X → Z ≤ X^2 →
      ∀ (l : Line), (l.k:ℝ) ≤ X → l.A = 1 → l.M ≤ M →
      ∀ {q z : ℝ}, 0 < q → q ≤ Q → 0 < z → z ≤ Z →
        l.Grade q z (C*X^ε*l.k^2*(Q + Line.basis M Z)) := by
  obtain ⟨C,hC,h⟩ := Line.uniform hε
  refine ⟨max 5760 C,le_max_of_le_left (by norm_num),?_⟩
  intro X Q M Z hx hQ hm hz l hk ha hM q z hq hq' hu hu'
  have hx' := one_le_two.trans hx
  have hp := zero_lt_one.trans_le hx'
  have hn : 1 ≤ (l.k:ℝ) := by exact_mod_cast l.kp
  have h₁ := Real.one_le_rpow hx' hε.le
  have h₂ := one_le_pow₀ hn (n:=2)
  have h₃ : 5760 ≤ max 5760 C * X^ε * l.k^2 :=
    ((le_max_left _ _).trans (le_mul_of_one_le_right (le_trans
      (by norm_num : (0:ℝ) ≤ 5760) (le_max_left ..)) h₁)).trans
      (le_mul_of_one_le_right (by positivity) h₂)
  rw [Line.basis]
  rcases le_total Z (M+Real.sqrt Z) with hZ|hZ
  · rw [min_eq_left hZ]
    exact (rough_grade l hq z).mono (mul_le_mul h₃ (add_le_add hq' hu') (by positivity)
      (by positivity))
  rw [min_eq_right hZ]
  have he := h l X q z 1 hx hk (by rw [ha,Nat.cast_one];exact hx') (hM.trans hm)
    hq (hq'.trans hQ) hu (hu'.trans hz) le_rfl (by simpa [ha] using l.one)
  rw [one_mul,add_assoc] at he
  refine he.mono ?_
  have := l.mp
  gcongr
  exact le_max_right .. 

end MovingPlane.Hecke
end

/-! ### FiniteStart -/

/-! Equivalent family formulation with the diagonal reserve and the geometric base case. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


variable {σ : ℤ}

lemma pin (hk : l.k = K.val) : l.stage = row K := by
  have he : K = ⟨l.k,l.kp⟩ := PNat.eq hk.symm
  rw [he]
  rfl

lemma grade_pot (hk : l.k = K.val) (hq : 0 < Q)
    (h : 2*U.W ≤ U.P) (hs : l.Grade Q U.area G) (x : Twist) (t : Tone) (i : Bool) :
    pot (audio l x t U h i) K Q ≤ feeLine U l x t (G + 240*Q) := by
  have hh := hs U h rfl x i t U.cover le_rfl
  rw [pin hk] at hh
  have h₁ := U.area_pos
  have h₂ := l.mp
  have hr : (span Q).card * reserve (audio l x t U h i) ≤ U.area*l.M*(240*Q) := by
    rw [reserve]
    refine (mul_le_mul (span_card hq.le) (mul_le_mul_of_nonneg_left
      (l.batch_le x U h t i) (by positivity)) (by
        exact mul_nonneg (by positivity) (Batch.nn _)) (by positivity)).trans_eq ?_
    ring
  have he : feeLine U l x t (G + 240*Q) = feeLine U l x t G + feeLine U l x t (240*Q) := by
    unfold feeLine
    ring
  simp only [pot,total,sum_add_distrib,sum_const,nsmul_eq_mul,he]
  exact add_le_add hh (hr.trans (feeLine_left _ _ _ _ (by positivity)))

lemma Family.grade (hf : Family K l.σ Q l.M X G) (hk : l.k = K.val) (hq : 0 < Q) :
    l.Grade Q X G := by
  intro U h hu x i t B hb
  rw [pin hk]
  exact le_trans (sum_le_sum fun u _ => gram_le (audio l x t U h i) (row K u) hb)
    (hf l rfl hk le_rfl Q hq le_rfl U h hu.le x t i)

theorem base_family {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Q M Z : ℝ}, 2 ≤ X → Q ≤ X → 1 ≤ M → M ≤ X →
      0 < Z → Z ≤ X^2 → ∀ (K : ℕ+), (K.val:ℝ) ≤ X → ∀ σ : ℤ, σ.natAbs=1 →
        Family K σ Q M Z (C*X^ε*K.val^2*(Q+Line.basis M Z)) := by
  obtain ⟨C,hC,h⟩ := unit_grade hε
  refine ⟨C+240,by linarith,?_⟩
  intro X Q M Z hx hQ hm hM hz hZ K hk σ hs l he hl hp q hq hq' U hU hu x t i
  have hg := h hx hQ hM hZ l (by rwa [hl]) (by rwa [Line.A,he]) hp hq hq' U.area_pos hu
  refine (grade_pot hl hq hU hg x t i).trans (feeLine_mono _ _ _ _ ?_)
  rw [hl]
  have h₁ : 1 ≤ (K.val:ℝ) := by exact_mod_cast K.pos
  have h₂ := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (one_le_two.trans hx) hε.le)
    (one_le_pow₀ h₁ (n:=2))
  have h₃ := hq'.trans (le_add_of_nonneg_right (Line.basis_nn (zero_le_one.trans hm) hz.le))
  have h₄ := h₃.trans (le_mul_of_one_le_left (hq.le.trans h₃) h₂)
  linarith only [h₄]

end MovingPlane.Hecke
end

/-! ### FinitePriceBound -/

/-! The common factor is paid only once, and the divisor loss is subpolynomial. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


lemma price_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (D K : ℕ+) (α : ℝ) {X : ℝ}, (D.val:ℝ) ≤ X →
      price D K α ≤ C * X^ε * ((D.val:ℝ)^α * K.val) := by
  obtain ⟨C,hC,h⟩ := BettinChandee.divisor_bound (ε/14) (by positivity)
  refine ⟨max 1 (C^14),le_max_left ..,?_⟩
  intro D K α X hx
  have ha : WattEnergy.tau D.val ≤ C * X^(ε/14) :=
    (h D.val D.pos).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hx (by positivity)) hC.le)
  have hp := (Nat.cast_pos (α:=ℝ)).mpr D.pos
  have hx' := hp.trans_le hx
  have hs : (WattEnergy.tau D.val)^14 ≤ max 1 (C^14)*X^ε := by
    refine (pow_le_pow_left₀ (by unfold WattEnergy.tau; positivity) ha 14).trans ?_
    rw [mul_pow,←Real.rpow_mul_natCast hx'.le,
      show ε/14*((14:ℕ):ℝ)=ε by norm_num]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  have hh : factor K D ≤ K.val := by
    unfold factor
    exact_mod_cast Nat.gcd_le_left D.val K.pos
  have hf := factor_one K D
  unfold price
  gcongr

lemma sign_base (l : Line) : l.σ.sign.natAbs = 1 := by
  rcases lt_or_gt_of_ne l.nz with h|h
  · simp [Int.sign_eq_neg_one_of_neg h]
  simp [Int.sign_eq_one_of_pos h]

lemma Family.shift_grade {σ : ℤ} (hf : Family K σ Q l.M (X/l.A) G)
    (hg : 0 ≤ G) (he : σ=l.σ.sign) (hk : l.k=K.val) (hq : 0 < Q)
    (hα : 0 ≤ α) (hr : Law α) :
    l.Grade Q X (price ⟨l.A,l.ap⟩ K α * G) := by
  subst σ
  have hh := hf.multiply hg (sign_base l) hα hr ⟨l.A,l.ap⟩
  change Family K ((l.A:ℤ)*l.σ.sign) Q l.M (l.A*(X/l.A)) _ at hh
  rw [mul_comm (l.A:ℤ),show l.σ.sign*(l.A:ℤ) = l.σ from Int.sign_mul_natAbs _,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr l.ap.ne')] at hh
  exact hh.grade hk hq

end MovingPlane.Hecke
end

/-! ### FiniteInterval -/

/-! The level average for an arbitrary signed frequency multiplier. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


def Intervals (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℝ, 2 ≤ X →
    ∀ (l : Line) (Q U : ℝ), (l.k:ℝ) ≤ X → (l.A:ℝ) ≤ X → l.M ≤ X →
      0 < Q → Q ≤ X → 0 < U → U ≤ X^2 →
        l.Grade Q U (C*X^ε*l.k^3*Line.shifted α Q l.A l.M U)

theorem intervals_of_law (hα : 0 ≤ α) (hr : Law α) : Intervals α := by
  intro ε he
  obtain ⟨C,hC,h⟩ := base_family (half_pos he)
  obtain ⟨T,hT,h'⟩ := price_bound (half_pos he)
  refine ⟨T*C,one_le_mul_of_one_le_of_one_le hT hC,?_⟩
  intro X hx l Q U hk ha hm hq hQ hu hU
  have hp := one_pos.trans_le (one_le_two.trans hx)
  have hu' := div_pos hu (Nat.cast_pos.mpr l.ap)
  let K : ℕ+ := ⟨l.k,l.kp⟩
  have hf := h hx hQ l.one hm hu' ((div_le_self hu.le l.a_one).trans hU)
    K hk l.σ.sign (sign_base l)
  have h₁ := Line.basis_nn l.mp.le hu'.le
  have hg : 0 ≤ C*X^(ε/2)*K.val^2*(Q+Line.basis l.M (U/l.A)) := by positivity
  have hi := Family.shift_grade (l:=l) hf hg rfl rfl hq hα hr
  refine hi.mono ((mul_le_mul_of_nonneg_right (h' ⟨l.A,l.ap⟩ K α ha) hg).trans_eq ?_)
  have h₂ : X^(ε/2) * X^(ε/2) = X^ε := by
    rw [←Real.rpow_add hp,add_halves]
  rw [Line.shifted,←h₂]
  dsimp only [K]
  ring!

theorem unconditional_intervals : Intervals (1/2) :=
  intervals_of_law (by norm_num) weil_law

end MovingPlane.Hecke
end
