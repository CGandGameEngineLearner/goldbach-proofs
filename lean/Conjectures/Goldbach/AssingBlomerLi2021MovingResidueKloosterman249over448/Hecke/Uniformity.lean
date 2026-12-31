import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Profiles
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Hecke.Ramification
-- SPDX-License-Identifier: Apache-2.0

/-! ### IndexSpan -/

/-! Averaging raised levels over a dyadic interval with all common factors allowed. -/

noncomputable section
namespace WattProduct.Index
open MovingPlane MovingPlane.Average Finset MeasureTheory
open scoped Classical ComplexConjugate

variable {L H : Level} {B D : ℝ} {p v : Motion} {i k : Bool}
  {g : Chart} {f : Chart → ℂ}

open WattEnergy
variable {U : Strip} {A : ℕ+} {s : Finset ℕ} {Q G : ℝ} (K : ℕ+)

def row (u : ℕ) : Level := ⟨K,K,max u 1,K.pos,K.pos,
  Nat.zero_lt_one.trans_le (le_max_right _ _),dvd_refl _⟩

lemma row_mul {u : ℕ} (hu : 0 < u) (e : ℕ+) :
    raise (row K u) e = row K (u*e.val) := by
  simp [raise,row,max_eq_left (show 1 ≤ u from hu),
    max_eq_left (show 1 ≤ u*e.val from Nat.mul_pos hu e.pos)]

lemma span_mul {u e : ℕ} (hu : u ∈ span Q) (he : 0 < e) :
    u*e ∈ span (Q*e) := by
  obtain ⟨hu,hl,hr⟩ := span_iff.mp hu
  rw [span_iff,Nat.cast_mul,←mul_assoc]
  exact ⟨Nat.mul_pos hu he,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)⟩

lemma span_sum {e : ℕ} (he : 0 < e) {f : ℕ → ℝ} (hf : ∀ u, 0 ≤ f u) (Q : ℝ) :
    (∑ u ∈ span Q, f (u*e)) ≤ ∑ v ∈ span (Q*e), f v := by
  have hi : Set.InjOn (fun u : ℕ => u*e) (span Q) :=
    fun _ _ _ _ => Nat.eq_of_mul_eq_mul_right he
  rw [←sum_image hi]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hf _)
  rintro v hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  exact span_mul hu he

lemma weight_extra (L : Level) (hs : s ∈ choices A) :
    weight A s * (extra L (scale s)).val ≤ 1 :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_dvd (scale s).pos
    (extra_dvd L _))) (weight_nn A s)).trans (weight_le hs)

def mass (a : Batch U i) (B Q : ℝ) := ∑ u ∈ span Q, gram a (row K u) B

variable (a : Batch U i)

lemma fixed_extra {e : ℕ} (he : e ∈ A.val.divisors)
    (h : mass K a D (Q*e) ≤ e*G) :
    (∑ u ∈ span Q, gram a (row K (u*e)) D / e) ≤ G := by
  have hp := Nat.pos_of_mem_divisors he
  rw [←sum_div,div_le_iff₀ (Nat.cast_pos.mpr hp),mul_comm G]
  exact (span_sum hp (fun u => gram_nn a (row K u) D) Q).trans h

lemma estimate (hs : s ∈ choices A) (h : ∀ e ∈ A.val.divisors,
    mass K a D (Q*e) ≤ e*G) :
    weight A s * ∑ u ∈ span Q, gram a (stage (row K u) s) D ≤ tau A * G := by
  calc
    _ ≤ ∑ u ∈ span Q, ∑ e ∈ A.val.divisors, gram a (row K (u*e)) D / e := by
      rw [mul_sum]
      refine sum_le_sum fun u hu => ?_
      let d := extra (row K u) (scale s)
      have hd : d.val ∈ A.val.divisors := Nat.mem_divisors.mpr
        ⟨dvd_trans (extra_dvd _ _) (scale_dvd hs),A.pos.ne'⟩
      refine le_trans ?_ (single_le_sum (f:=fun e => gram a (row K (u*e)) D / e)
        (fun e _ => div_nonneg (gram_nn ..) (Nat.cast_nonneg _)) hd)
      rw [le_div_iff₀ (Nat.cast_pos.mpr d.pos),mul_right_comm,stage,
        row_mul K (span_iff.mp hu).1]
      exact mul_le_of_le_one_left (gram_nn ..) (weight_extra _ hs)
    _ ≤ ∑ _e ∈ A.val.divisors, G := by
      rw [sum_comm]
      exact sum_le_sum fun e he => fixed_extra K a he (h _ he)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end WattProduct.Index
end

/-! ### FinitePool -/

/-! Summing the changes of level without any common multiple or prime-density penalty. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {a : Batch U i} {A K : ℕ+} {α Z Q X Y G : ℝ} {j : ℕ}

lemma span_down {d u : ℕ} (hd : 0 < d) (hu : d*u ∈ span Q) :
    u ∈ span (Q/d) := by
  have hh := Nat.cast_pos (α:=ℝ) |>.mpr hd
  obtain ⟨h₁,h₂,h₃⟩ := span_iff.mp hu
  rw [span_iff,Set.mem_Icc,div_le_iff₀ hh,←mul_div_assoc,le_div_iff₀ hh,mul_comm (u:ℝ),←Nat.cast_mul]
  exact ⟨Nat.pos_of_mul_pos_left h₁,h₂,h₃⟩

lemma select_sum (D : Finset ℕ) (f g : ℕ → ℝ) (hg : ∀ u, 0 ≤ g u) (hz : 0 ≤ Z)
    (h : ∀ v ∈ span Q, ∃ d ∈ D, ∃ u ∈ span (Q/d), v=d*u ∧ f v ≤ Z*g u) :
    ∑ v ∈ span Q, f v ≤ Z * ∑ d ∈ D, ∑ u ∈ span (Q/d), g u := by
  let cost := fun v d u : ℕ => if v=d*u then g u else 0
  have hh (v d u : ℕ) : 0 ≤ cost v d u := by unfold cost; split; exact hg _; exact le_rfl
  calc
    _ ≤ ∑ v ∈ span Q, Z * ∑ d ∈ D, ∑ u ∈ span (Q/d), cost v d u := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨d,hd,u,hu,rfl,hf⟩ := h v hv
      refine hf.trans (mul_le_mul_of_nonneg_left ?_ hz)
      refine le_trans ?_ (single_le_sum (f:=fun e : ℕ => ∑ z ∈ span (Q/e), cost (d*u) e z)
        (fun e _ => sum_nonneg (fun _ _ => hh ..)) hd)
      exact (le_of_eq (ite_eq_left rfl).symm).trans
        (single_le_sum (f:=cost (d*u) d) (fun _ _ => hh ..) hu)
    _ ≤ _ := by
      rw [←mul_sum,sum_comm (s:=span Q)]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => ?_) hz
      rw [sum_comm (s:=span Q)]
      refine sum_le_sum fun u _ => ?_
      unfold cost
      rw [sum_ite_eq']
      split
      · exact le_rfl
      exact hg _

lemma station_val (K V : ℕ+) : row K V.val = station K V := by
  simp only [row,station,max_eq_left (show 1 ≤ V.val from V.pos)]

def pot (a : Batch U i) (K : ℕ+) (Q : ℝ) := ∑ u ∈ span Q, total a (row K u)

lemma pot_nn (a : Batch U i) (K : ℕ+) (Q : ℝ) : 0 ≤ pot a K Q :=
  sum_nonneg fun _ _ => total_nn ..

def due (a : Batch U i) (A K : ℕ+) (u : ℕ) :=
  total a (row K u)+tax a (row K u) A

lemma due_nn (a : Batch U i) (A K : ℕ+) (u : ℕ) : 0 ≤ due a A K u := add_nonneg (total_nn ..) (tax_nn ..)

end MovingPlane.Hecke
end

/-! ### FiniteAverage -/

/-! Local price after level averaging, in multiplicative form. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {a : Batch U i} {A K : ℕ+} {α Z Q X Y G : ℝ} {j : ℕ}

lemma pool_estimate (hp : Nat.Prime A.val) (hα : 0 ≤ α) (hg : Input a A α) (K : ℕ+) 
    (j : ℕ) (Q : ℝ) :
    ∑ v ∈ span Q, gain a (row K v) (A^j) ≤
      192*((j:ℝ)+1)^4*(height A α j * factor K (A^j)) *
        ∑ d ∈ (A^j).val.divisors, ∑ u ∈ span (Q/d), due a A K u := by
  have hn := height_one A hα j
  have hh := factor_one K (A^j)
  refine select_sum _ _ _ (due_nn a A K) (by positivity) ?_
  intro v hv
  let V : ℕ+ := ⟨v,(span_iff.mp hv).1⟩
  obtain ⟨F,W,hv',hf,hs⟩ := select_price hp hα hg K V j
  have hfw : v = F.val*W.val := congrArg PNat.val hv'
  have ht : W.val ∈ span (Q/F.val) := span_down F.pos (by rwa [←hfw])
  refine ⟨F.val,Nat.mem_divisors.mpr ⟨PNat.dvd_iff.mp hf,(A^j).pos.ne'⟩,
    W.val,ht,hfw,?_⟩
  rw [due,station_val,show v=V.val from rfl,station_val]
  exact hs

def price (A K : ℕ+) (α : ℝ) :=
  (WattEnergy.tau A.val)^14 * ((A.val:ℝ)^α * factor K A)

lemma price_one (A K : ℕ+) (hα : 0 ≤ α) : 1 ≤ price A K α := 
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (tau_one A))
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by exact_mod_cast A.pos) hα)
      (factor_one ..))

lemma leave_room (hp : Nat.Prime A.val) (hj : 0 < j) :
    192*((j:ℝ)+1)^4 * (WattEnergy.tau (A^j).val * 2) ≤ (WattEnergy.tau (A^j).val)^14 := by
  simp only [WattEnergy.tau,PNat.pow_coe,Nat.divisors_prime_pow hp,
    card_map,card_range,Nat.cast_add,Nat.cast_one]
  have hh : (2:ℝ) ≤ (j:ℝ)+1 := by
    have : 1 ≤ (j:ℝ) := by exact_mod_cast hj
    linarith
  have hn := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hh 9
  exact (le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right ((by norm_num : (384:ℝ) ≤ 2^9).trans hn) 
      (by positivity : 0 ≤ ((j:ℝ)+1)^5))).trans_eq (by ring)

theorem pot_estimate (hp : Nat.Prime A.val) (hj : 0 < j) (hα : 0 ≤ α)
    (hg : Input a A α) (hq : 0 < Q) (hz : 0 ≤ Z)
    (hs : ∀ q : ℝ, 0 < q → q ≤ Q → ∑ u ∈ span q, due a A K u ≤ 2*Z) :
    pot (grow (A^j) a) K Q ≤ (A^j).val*(price (A^j) K α * Z) := by
  have hi := pool_estimate hp hα hg K j Q
  have hu : ∑ d ∈ (A^j).val.divisors, ∑ u ∈ span (Q/d), due a A K u ≤
      WattEnergy.tau (A^j).val * (2*Z) := by
    refine (sum_le_sum (g:=fun _ => 2*Z) fun d hd => hs _ ?_ ?_).trans_eq ?_
    · exact div_pos hq (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd))
    · exact div_le_self hq.le (by exact_mod_cast Nat.pos_of_mem_divisors hd)
    rw [sum_const,nsmul_eq_mul]
  have hn := height_one A hα j
  have hh := factor_one K (A^j)
  rw [pot]
  simp_rw [gain_def (A^j)]
  rw [←mul_sum]
  refine mul_le_mul_of_nonneg_left (hi.trans ?_) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  have he := mul_le_mul_of_nonneg_right (leave_room hp hj)
    (by positivity : 0 ≤ height A α j * factor K (A^j) * Z)
  unfold price
  change _ ≤ _ * (height A α j * factor K (A^j)) * Z
  linarith only [he]

end MovingPlane.Hecke
end

/-! ### ShiftProfile -/

/-! Passing a general averaged interval estimate down to all divisor levels. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open WattEnergy
namespace Line
variable {l : Line}


/-- A function of the level, absolute multiplier, coefficient length and area. -/
abbrev Tariff := ℝ → ℝ → ℝ → ℝ → ℝ

def AtScale (F : Tariff) (X G : ℝ) : Prop :=
  ∀ (l : Line) (Q U : ℝ), (l.k:ℝ) ≤ X → (l.A:ℝ) ≤ X → l.M ≤ X →
    0 < Q → Q ≤ X → 0 < U → U ≤ X^2 →
    l.Grade Q U (G*l.k^3 * F Q l.A l.M U)

def Provides (F : Tariff) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ J : ℝ, 1 ≤ J ∧ ∀ X, 2 ≤ X → AtScale F X (J*X^ε)

structure Allows (F : Tariff) (Q A M U P : ℝ) : Prop where
  pos : 0 < P
  cost : ∀ {q a m u Z : ℝ}, 0 < q → q ≤ Q → 1 ≤ a → a ≤ A →
    1 ≤ m → 1 ≤ Z → m ≤ Z*M → 0 < u → u ≤ U → u/a ≤ U/A → F q a m u ≤ Z*P

def capCost (k : ℕ) (G L : ℝ) := (k:ℝ)*(2*fadeCost^2*(G*k^3*L))

lemma cap_nn (k : ℕ) {G L : ℝ} (hg : 0 < G) (hl : 0 < L) :
    0 ≤ capCost k G L := by unfold capCost; positivity

variable {F : Tariff} {X G Q U A M Y P Z : ℝ}

theorem AtScale.broad (h : AtScale F X G) (hg : 0 < G)
    (hk : (l.k:ℝ) ≤ X) (ha : (l.A:ℝ) ≤ X) (hm : l.M ≤ X)
    (hq : 0 < Q) (hQ : Q ≤ X) (hu : 0 < U) (hU : U ≤ X^2) (e : ℕ)
    (hp : Allows F Q A M Y P)
    (ha' : (l.A:ℝ) ≤ A) (hz : 1 ≤ Z) (hm' : l.M ≤ Z*M)
    (hu' : U ≤ Y) (hya : U/l.A ≤ Y/A) :
    ∃ z, l.Broad Q (anchor hu) (anchor_half hu) e z
      (e.divisors.card * capCost l.k G (Z*P)) := by
  refine Line.broad fun g hmem => ?_
  have he : (1:ℝ) ≤ g := by exact_mod_cast Nat.pos_of_mem_divisors hmem
  have hv := div_le_self hq.le he
  have hgp : 0 < Q/(g:ℝ) := by positivity
  have hh := h l (Q/g) U hk ha hm hgp (hv.trans hQ) hu hU
  have hr := hp.cost hgp hv l.a_one ha' l.one hz hm' hu hu' hya
  have h₁ := hp.pos
  have h₂ := l.kp
  have hh' : l.Grade (Q/g) (anchor hu).area (G*l.k^3*(Z*P)) := by
    rw [anchor_area]
    exact hh.mono (mul_le_mul_of_nonneg_left hr (by positivity))
  exact hh'.pool (by positivity) (anchor_half hu)

end Line
end MovingPlane.Average
end

/-! ### ShiftSaving -/

/-! A spectral multiplier exponent with the natural rescaled strip area. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open WattEnergy
namespace Line
variable {l : Line}


def basis (M X : ℝ) := min X (M+Real.sqrt X)
def shifted (α : ℝ) : Tariff := fun Q A M U => A^α*(Q+basis M (U/A))

variable {α Q A M U P X Y Z : ℝ}

lemma basis_nn (hm : 0 ≤ M) (hx : 0 ≤ X) : 0 ≤ basis M X :=
  le_min hx (by positivity)

lemma shifted_pos (α : ℝ) (hq : 0 < Q) (ha : 0 < A) (hm : 0 < M) (hu : 0 < U) :
    0 < shifted α Q A M U :=
  mul_pos (Real.rpow_pos_of_pos ha α) (add_pos_of_pos_of_nonneg hq
    (basis_nn hm.le (div_pos hu ha).le))

lemma basis_le (_hm : 0 < M) (hx : 0 < X) (h : X ≤ Y) (hz : 1 ≤ Z)
    {L : ℝ} (hl : M ≤ Z*L) : basis M X ≤ Z*basis L Y := by
  have hp := hx.trans_le h
  have h₀ := one_pos.trans_le hz
  rw [basis,basis,mul_min_of_nonneg _ _ h₀.le,mul_add]
  exact min_le_min (h.trans (le_mul_of_one_le_left hp.le hz)) (add_le_add hl
    ((Real.sqrt_le_sqrt h).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hz)))

lemma shifted_allows (hα : 0 ≤ α) (hq : 0 < Q) (ha : 0 < A) (hm : 0 < M) (hu : 0 < U) :
    Allows (shifted α) Q A M U (shifted α Q A M U) := by
  refine ⟨shifted_pos α hq ha hm hu,?_⟩
  intro q a m u Z hq' hQ ha' hA hm' hz hM hu' _ hx
  have hh := one_pos.trans_le ha'
  have hr := one_pos.trans_le hm'
  rw [shifted,shifted,mul_left_comm Z,mul_add Z]
  exact mul_le_mul (Real.rpow_le_rpow hh.le hA hα)
    (add_le_add (hQ.trans (le_mul_of_one_le_left hq.le hz))
      (basis_le hr (div_pos hu' hh) hx hz hM))
    (add_nonneg hq'.le (basis_nn hr.le (by positivity))) (by positivity)

lemma basis_high (M X : ℝ) : basis M X ≤ X := min_le_left ..
lemma basis_low (M X : ℝ) : basis M X ≤ M+Real.sqrt X := min_le_right ..

lemma basis_self (_hm : 0 < M) (_hx : 0 < X) (hx' : X ≤ M) : basis M X = X :=
  min_eq_left (hx'.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))

end Line
end MovingPlane.Average
end

/-! ### FiniteTone -/

/-! Rescaling a chart preserves the shape and the full tone of a line of coefficients. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


def audio (l : Line) (x : Twist) (t : Tone) (U : Strip) (h : 2*U.W ≤ U.P) (i : Bool) :
    Batch U i := t.batch (l.edge x U h) i

lemma audio_sparse (l : Line) (x : Twist) (t : Tone) (h : 2*U.W ≤ U.P) (i : Bool) :
    (audio l x t U h i).Sparse l.A l.M :=
  (l.edge x U h).sparse i (t.meas _ _) zero_le_one

lemma audio_power (l : Line) (x : Twist) (t : Tone) (h : 2*U.W ≤ U.P) (i : Bool) :
    (audio l x t U h i).power = (block l.M).card := by
  simp [audio,Tone.batch,Edge.batch_power,Edge.energy,Line.edge,Line.coeff_norm]

lemma shrink_half (A : ℕ+) (h : 2*U.W ≤ U.P) : 2*(shrink A U).W ≤ (shrink A U).P := by
  simp only [shrink,←mul_div_assoc]
  exact div_le_div_of_nonneg_right h (root_pos A).le

lemma face_iff (A : ℕ+) (y : Row) : y ∈ (shrink A U).face i ↔ root A • y ∈ U.face i := by
  have hp := root_pos A
  simp only [Strip.face,Set.mem_preimage,Set.mem_prod,Set.mem_Icc,orient,shrink,
    lead_smul,side_smul,←mul_div_assoc,div_le_iff₀ hp,le_div_iff₀ hp,
    mul_nonneg_iff_of_pos_right hp,mul_comm (root A)]

lemma voice (A : ℕ+) (l l' : Line) (x x' : Twist) (t : Tone) (h : 2*U.W ≤ U.P) 
    (i : Bool) (y : Row) (z : ℝ) :
    l'.twistRow x' (shrink_half A h) t i y z = l.twistRow x h t i (root A • y) z := by
  simp only [Line.twistRow,Tone.base,wide,thin,Line.edge,shrink,lead_smul,side_smul,
    div_div_eq_mul_div,mul_comm (root A)]

lemma audio_reduce (A : ℕ+) (l l' : Line) (x x' : Twist) (t : Tone)
    (h : 2*U.W ≤ U.P) (i : Bool) (m n : ℕ)
    (he : l.coeff (x.facing t i) m = l'.coeff (x'.facing t i) n) :
    reduce A ((audio l x t U h i).F m) =
      (audio l' x' t (shrink A U) (shrink_half A h) i).F n := by
  funext y z
  unfold reduce audio
  by_cases hy : y ∈ (shrink A U).face i
  · rw [l.amp x h t i m _ _ ((face_iff A y).mp hy),
      l'.amp x' _ t i n _ _ hy,voice A l l' x x' t h,he]
  rw [l.outside x h t i m _ _ (mt (face_iff A y).mpr hy),l'.outside x' _ t i n _ _ hy]

end MovingPlane.Hecke
end

/-! ### FiniteGrowLine -/

/-! Dilation of a line, including the normalization of the Gram form. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


def times (l : Line) (D : ℕ+) : Line :=
  {l with σ := D.val*l.σ, nz := mul_ne_zero (Int.natCast_ne_zero.mpr D.pos.ne') l.nz}

lemma times_abs (l : Line) (D : ℕ+) : (times l D).A = D.val*l.A := by
  simp [times,Line.A,Int.natAbs_mul]

lemma grow_audio (D : ℕ+) (l : Line) (x : Twist) (t : Tone) (h : 2*U.W ≤ U.P)
    (i : Bool) (m : ℕ) :
    lengthen D ((audio l x t (shrink D U) (shrink_half D h) i).F m) =
      (audio (times l D) x t U h i).F m := by
  rw [←audio_reduce D (times l D) l x x t h i m m rfl]
  funext y z
  simp only [lengthen,reduce,smul_inv_smul₀ (root_pos D).ne']

lemma grow_pot (D K : ℕ+) (l : Line) (x : Twist) (t : Tone)
    (h : 2*U.W ≤ U.P) (i : Bool) (Q : ℝ) :
    pot (audio (times l D) x t U h i) K Q =
      pot (grow D (audio l x t (shrink D U) (shrink_half D h) i)) K Q := by
  refine sum_congr rfl (fun _ _ => total_congr _ _ ?_ ?_)
  · funext g
    rw [Batch.signal,Batch.signal]
    refine sum_congr rfl fun m _ => ?_
    rw [show (grow D (audio l x t (shrink D U) (shrink_half D h) i)).F m =
      (audio (times l D) x t U h i).F m from grow_audio D l x t h i m]
    change mode i ((D.val*l.σ)*(m:ℤ)) _ g = mode i (D.val*(l.σ*(m:ℤ))) _ g
    rw [mul_assoc]
  rw [reserve,reserve,size,area,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr D.pos.ne'),
    grow_power,audio_power,audio_power]
  rfl

end MovingPlane.Hecke
end

/-! ### FiniteDropLine -/

/-! The downwards correction is another line with shorter interval and multiplied residue. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


def cut (l : Line) (A : ℕ+) (ha : (A.val:ℝ) ≤ l.M) : Line :=
  {l with M := l.M/A.val, one := (one_le_div (Nat.cast_pos.mpr A.pos)).mpr ha}

def pitch (x : Twist) (A : ℕ+) : Twist := ⟨A.val*x.r,x.u⟩

lemma divisible (hc : A.val.Coprime l.A) (x : Twist) (t : Tone) 
    (h : 2*U.W ≤ U.P) (i : Bool) (m : ℕ) :
    (A.val:ℤ) ∣ (audio l x t U h i).ν m ↔ A.val ∣ m := by
  change (A.val:ℤ) ∣ l.σ*m ↔ _
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast]
  exact ⟨hc.dvd_of_dvd_mul_left,fun hd => dvd_mul_of_dvd_right hd _⟩

lemma cut_coeff (ha : (A.val:ℝ) ≤ l.M) (x : Twist) (t : Tone) (i : Bool) (m : ℕ) :
    l.coeff (x.facing t i) (A.val*m) =
      (cut l A ha).coeff ((pitch x A).facing t i) m := by
  have hf : (pitch x A).facing t i = pitch (x.facing t i) A := by
    cases i <;> simp [Twist.facing,Twist.bump,Twist.reverse,pitch]
  rw [hf,Line.coeff,Line.coeff]
  congr 1
  simp only [Line.tilt,cut,pitch,div_div_eq_mul_div,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
  ring

lemma cut_indices (hc : A.val.Coprime l.A) (x : Twist) (t : Tone) 
    (h : 2*U.W ≤ U.P) (i : Bool) :
    (drop A (audio l x t U h i)).S = (block l.M).filter (fun m => A.val ∣ m) := by
  ext m
  simp only [drop,mem_filter,divisible hc]
  rfl

lemma cut_signal (hc : A.val.Coprime l.A) (ha : (A.val:ℝ) ≤ l.M)
    (x : Twist) (t : Tone) (h : 2*U.W ≤ U.P) (i : Bool) :
    (drop A (audio l x t U h i)).signal =
      (audio (cut l A ha) (pitch x A) t (shrink A U) (shrink_half A h) i).signal := by
  funext g
  rw [Batch.signal,Batch.signal,cut_indices hc,filter_sum]
  refine sum_congr rfl fun m _ => ?_
  change mode i ((l.σ*((A.val*m:ℕ):ℤ))/A.val) (reduce A ((audio l x t U h i).F (A.val*m))) g =
    mode i (l.σ*m) _ _
  rw [Int.natCast_mul,mul_left_comm l.σ,Int.mul_ediv_cancel_left _ 
    (Int.natCast_ne_zero.mpr A.pos.ne'),
    audio_reduce A l (cut l A ha) x (pitch x A) t h i _ _ (cut_coeff ha x t i m)]

end MovingPlane.Hecke
end

/-! ### FiniteCutLine -/

/-! Exact Gram norm of the correction, including intervals shorter than the prime. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


lemma cut_power (hc : A.val.Coprime l.A) (x : Twist) (t : Tone)
    (h : 2*U.W ≤ U.P) (i : Bool) :
    (drop A (audio l x t U h i)).power = (block (l.M/A.val)).card := by
  have hf := filter_sum A l.M (fun _ => (1:ℂ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hf
  have he : ((block l.M).filter (fun m => A.val ∣ m)).card = (block (l.M/A.val)).card := by
    exact_mod_cast hf
  rw [Batch.power,cut_indices hc]
  have hk (m : ℕ) : (drop A (audio l x t U h i)).K m = 1 :=
    (mul_one ‖l.coeff x m‖).trans (l.coeff_norm x m)
  simp only [hk,one_pow,sum_const,nsmul_eq_mul,mul_one,he]

lemma cut_pot (hc : A.val.Coprime l.A) (ha : (A.val:ℝ) ≤ l.M)
    (x : Twist) (t : Tone) (h : 2*U.W ≤ U.P) (i : Bool) (K : ℕ+) (Q : ℝ) :
    pot (drop A (audio l x t U h i)) K Q =
      pot (audio (cut l A ha) (pitch x A) t (shrink A U) (shrink_half A h) i) K Q := by
  refine sum_congr rfl (fun _ _ => total_congr _ _ (cut_signal hc ha x t h i) ?_)
  rw [reserve,reserve,cut_power hc,audio_power]
  rfl

lemma pot_vanish {a : Batch U i} (h : a.S = ∅) (K : ℕ+) (Q : ℝ) :
    pot a K Q = 0 := by
  simp [pot,total,gram,Room.corr,Batch.signal,reserve,Batch.power,h]

lemma cut_vanish (hc : A.val.Coprime l.A) (ha : l.M < (A.val:ℝ))
    (x : Twist) (t : Tone) (h : 2*U.W ≤ U.P) (i : Bool) (K : ℕ+) (Q : ℝ) :
    pot (drop A (audio l x t U h i)) K Q = 0 := by
  apply pot_vanish
  rw [cut_indices hc]
  apply eq_empty_iff_forall_notMem.mpr
  intro m hm
  obtain ⟨hm,hd⟩ := mem_filter.mp hm
  obtain ⟨hp,hh⟩ := mem_block.mp hm
  exact ha.not_ge ((Nat.cast_le.mpr (Nat.le_of_dvd hp hd)).trans hh)

end MovingPlane.Hecke
end

/-! ### FiniteFamily -/

/-! A family of interval estimates and the local asymptotic growth hypothesis. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {l : Line} {A D K : ℕ+} {α Z Q X Y G M : ℝ} {j : ℕ}


def feeLine (U : Strip) (l : Line) (x : Twist) (t : Tone) (G : ℝ) :=
  U.area * (l.M*G*(1+|x.u|)^2) * (1+|t.w|)^2

lemma feeLine_nn (U : Strip) (l : Line) (x : Twist) (t : Tone) (hg : 0 ≤ G) :
    0 ≤ feeLine U l x t G := by
  have := U.area_pos
  have := l.mp
  unfold feeLine
  positivity

lemma feeLine_mono (U : Strip) (l : Line) (x : Twist) (t : Tone) (he : G ≤ Y) :
    feeLine U l x t G ≤ feeLine U l x t Y := by
  have := U.area_pos
  have := l.mp
  unfold feeLine
  gcongr

lemma feeLine_left (U : Strip) (l : Line) (x : Twist) (t : Tone) (hg : 0 ≤ G) :
    U.area*l.M*G ≤ feeLine U l x t G := by
  have := U.area_pos
  have := l.mp
  rw [feeLine,←mul_assoc,←mul_assoc]
  exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀
    (le_add_of_nonneg_right (abs_nonneg x.u)))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀
      (le_add_of_nonneg_right (abs_nonneg t.w))))

def Family (K : ℕ+) (σ : ℤ) (Q M X G : ℝ) :=
  ∀ (l : Line), l.σ = σ → l.k = K.val → l.M ≤ M →
    ∀ q, 0 < q → q ≤ Q → ∀ (U : Strip) (h : 2*U.W ≤ U.P), U.area ≤ X →
      ∀ (x : Twist) (t : Tone) (i : Bool), pot (audio l x t U h i) K q ≤ feeLine U l x t G

def Law (α : ℝ) :=
  ∀ (A : ℕ+), A.val.Prime → ∀ (l : Line), A.val.Coprime l.A →
    ∀ (x : Twist) (t : Tone) (U : Strip) (h : 2*U.W ≤ U.P) (i : Bool),
      Input (audio l x t U h i) A α

theorem weil_law : Law (1/2) :=
  fun A _ l _ x t _ h i L _ =>
    sparse_growth A (audio_sparse l x t h i) l.ap l.mp.le L

lemma cut_le (A : ℕ+) (h : (A.val:ℝ) ≤ l.M) : (cut l A h).M ≤ l.M :=
  div_le_self l.mp.le (by exact_mod_cast A.pos)

lemma shrink_le (A : ℕ+) (U : Strip) : (shrink A U).area ≤ U.area := by
  rw [area]
  exact div_le_self U.area_pos.le (by exact_mod_cast A.pos)

lemma feeLine_cut (ha : (A.val:ℝ) ≤ l.M) (x : Twist) (t : Tone) (hg : 0 ≤ G) :
    (A.val:ℝ) * feeLine (shrink A U) (cut l A ha) (pitch x A) t G ≤ feeLine U l x t G := by
  rw [feeLine,feeLine,←mul_assoc,←mul_assoc,area,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr A.pos.ne')]
  have := U.area_pos
  rw [show (pitch x A).u = x.u from rfl]
  gcongr
  exact cut_le A ha

end MovingPlane.Hecke
end
