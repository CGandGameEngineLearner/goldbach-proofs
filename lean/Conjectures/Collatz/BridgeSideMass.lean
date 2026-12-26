import Mathlib
import Conjectures.Collatz.BandLogRounding

noncomputable section
namespace BridgeRates
open scoped Classical

def T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2

def X : ℕ → ℕ → ℕ := fun x i => T^[i] x

def L : ℕ → ℕ := fun h => Nat.log 2 h + 1

def Arc : ℕ → ℕ → ℕ → Prop := fun h x n =>
  h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X x n = h ∧ (∀ i < n, h < X x i)

def R : ℕ → ℕ → Finset (ℕ × ℕ) := fun h t =>
  ((Finset.Ioo h (2 * h)).product (Finset.Icc 1 t)).filter (fun z => Arc h z.1 z.2)

def O : ℕ × ℕ → Finset ℕ := fun z =>
  (Finset.range (z.2 + 1)).filter (fun i => X z.1 i % 2 = 1)

def Z : ℕ → (ℕ → ℕ) → ℕ × ℕ → ℝ := fun h a z =>
  let s := h ^ 20
  let q := ∑ i ∈ O z, s / (3 * X z.1 i)
  (h : ℝ) * (((O z).card : ℝ) * Real.log 3 + (q : ℝ) / (s : ℝ) -
    (a z.1 : ℝ) * Real.log 2)

def M : ℕ → ℕ → (ℕ → ℕ) → ℝ := fun h t a =>
  ∑ z ∈ R h t, 1 / (1 + 16 * ((L h : ℝ) * Z h a z) ^ 2)

def Van : (ℕ → ℕ → (ℕ → ℕ) → ℝ) → Prop := fun f =>
  ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, ∀ h : ℕ, H ≤ h → 3 ≤ h → h % 4 = 3 →
    ∀ (t : ℕ) (a : ℕ → ℕ), f h t a ≤ ε

def exactLog (z : ℕ × ℕ) : ℝ :=
  ((O z).card : ℝ) * Real.log 3 +
    ∑ i ∈ O z, Real.log (1 + 1 / (3 * (X z.1 i : ℝ)))

def J : ℕ → ℕ → ℝ := fun h x => (3 * (h : ℝ) + 1 - 2 * (x : ℝ)) / 4

def C : ℕ → ℕ → (ℕ → ℕ) → ℕ := fun h t a =>
  ((R h t).filter (fun z => a z.1 = z.2 + 1 ∧ J h z.1 = 0)).card

def D : ℕ → ℕ → (ℕ → ℕ) → ℝ := fun h t a =>
  ∑ z ∈ (R h t).filter (fun z => a z.1 = z.2 + 1 ∧ J h z.1 ≠ 0),
    1 / (J h z.1) ^ 2

def K (h : ℕ) (z : ℕ × ℕ) : ℤ := 3 * (h:ℤ) + 1 - 2 * (z.1:ℤ)

def w (h : ℕ) (a : ℕ → ℕ) (z : ℕ × ℕ) : ℝ :=
  1 / (1 + 16 * ((L h:ℝ) * Z h a z)^2)

def cost (h : ℕ) (a : ℕ → ℕ) (z : ℕ × ℕ) : ℝ :=
  (L h:ℝ)^2 * (w h a z - (if a z.1 = z.2 + 1 ∧ K h z = 0 then 1 else 0)) -
    (if a z.1 = z.2 + 1 ∧ K h z ≠ 0 then (9/16:ℝ) / (K h z:ℝ)^2 else 0)

def exactZ (h : ℕ) (a : ℕ → ℕ) (z : ℕ × ℕ) : ℝ :=
  (h:ℝ) * ((((z.2:ℝ)+1) - (a z.1:ℝ))*Real.log 2 +
    Real.log ((3*(h:ℝ)+1)/(2*(z.1:ℝ))))

open scoped Classical

namespace Log

lemma nextValue (x i : ℕ) : X x (i + 1) = T (X x i) :=
  Function.iterate_succ_apply' T i x

lemma step (u : ℕ) (hu : 0 < u) :
    (if u % 2 = 1 then Real.log 3 + Real.log (1 + 1 / (3 * (u : ℝ))) else 0) =
      Real.log 2 + (Real.log (T u : ℝ) - Real.log (u : ℝ)) := by
  have up : 0 < (u : ℝ) := by positivity
  by_cases odd : u % 2 = 1
  · rw [ite_eq_left odd]
    have eq : 2 * T u = 3 * u + 1 := by
      unfold T
      rw [ite_eq_right (by omega)]
      omega
    have er : 2 * (T u : ℝ) = 3 * (u : ℝ) + 1 := by exact_mod_cast eq
    have tp : 0 < (T u : ℝ) := by linarith
    have ratio : 3 * (1 + 1 / (3 * (u : ℝ))) = (2 * (T u : ℝ)) / (u : ℝ) := by
      rw [er]
      field_simp
    rw [← Real.log_mul (by norm_num) (by positivity), ratio,
      Real.log_div (by positivity) up.ne', Real.log_mul (by norm_num) tp.ne']
    ring
  · rw [ite_eq_right odd]
    have eq : 2 * T u = u := by
      unfold T
      rw [ite_eq_left (by omega)]
      omega
    have er : 2 * (T u : ℝ) = (u : ℝ) := by exact_mod_cast eq
    have tp : 0 < (T u : ℝ) := by linarith
    have logs := congrArg Real.log er
    rw [Real.log_mul (by norm_num) tp.ne'] at logs
    linarith

/-- A repeated state before the first hit would give an earlier hit. -/
lemma noRepeat {h x n i j : ℕ} (last : X x n = h) (above : ∀ k < n, h < X x k)
    (hij : i < j) (hj : j ≤ n) (eq : X x i = X x j) : False := by
  have high := above (n - j + i) (by omega)
  have add (k l : ℕ) : X x (k + l) = T^[k] (X x l) :=
    Function.iterate_add_apply T k l x
  rw [add, eq, ← add, Nat.sub_add_cancel hj, last] at high
  exact (lt_irrefl h) high

end Log

theorem telescope {h t : ℕ} {z : ℕ × ℕ} (hh : 3 ≤ h) (ho : h % 4 = 3)
    (hz : z ∈ R h t) :
    exactLog z = ((z.2 : ℝ) + 1) * Real.log 2 + Real.log ((T h : ℝ) / (z.1 : ℝ)) := by
  unfold R at hz
  obtain ⟨start, _, _, _, last, above⟩ := (Finset.mem_filter.mp hz).2
  have firstPos : 0 < z.1 := by omega
  have lastPos : 0 < T h := by
    unfold T
    rw [ite_eq_right (by omega)]
    omega
  have pos (i : ℕ) (hi : i ≤ z.2) : 0 < X z.1 i := by
    rcases hi.eq_or_lt with e | lt
    · rw [e, last]
      omega
    · exact lt_trans (by omega) (above i lt)
  calc
    exactLog z = ∑ i ∈ O z, (Real.log 3 + Real.log (1 + 1 / (3 * (X z.1 i : ℝ)))) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      rfl
    _ = ∑ i ∈ Finset.range (z.2 + 1), (Real.log 2 +
        (Real.log (X z.1 (i + 1) : ℝ) - Real.log (X z.1 i : ℝ))) := by
      unfold O
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Log.nextValue]
      exact Log.step _ (pos i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    _ = ((z.2 : ℝ) + 1) * Real.log 2 + Real.log ((T h : ℝ) / (z.1 : ℝ)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one, Finset.sum_range_sub (fun i => Real.log (X z.1 i : ℝ)),
        Log.nextValue, last, Real.log_div (by positivity) (by positivity)]
      rfl

lemma simple {h t : ℕ} {z : ℕ × ℕ} (hz : z ∈ R h t) :
    Set.InjOn (X z.1) (Set.Iic z.2) := by
  unfold R at hz
  obtain ⟨_, _, _, _, last, above⟩ := (Finset.mem_filter.mp hz).2
  intro i hi j hj eq
  rcases lt_trichotomy i j with lt | e | gt
  · exact (Log.noRepeat last above lt hj eq).elim
  · exact e
  · exact (Log.noRepeat last above gt hi eq.symm).elim

open Finset Real


lemma fine (δ : ℝ) (hδ : 0 < δ) : ∃ H : ℕ, ∀ h t : ℕ, H ≤ h → 3 ≤ h → h % 4 = 3 → ∀ z ∈ R h t, ∀ a : ℕ → ℕ,
    (L h:ℝ)^2 * |Z h a z - exactZ h a z| ≤ δ := by
  obtain ⟨H,w⟩ := Conjectures.Collatz.BandLogRounding 2 δ hδ
  refine ⟨H,fun h t he hh ho z hz a => ?_⟩
  obtain ⟨hx,_,_,_,ret,pre⟩ := (mem_filter.mp hz).2
  have hi : ∀ i ∈ O z, i ≤ z.2 ∧ h ≤ X z.1 i := by
    intro i hi
    have b := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
    exact ⟨b,b.eq_or_lt.elim (fun e => by rw [e,ret]) fun e => (pre _ e).le⟩
  have p := w h z.1 z.2 he (by omega) (by omega) (simple hz) (O z) hi
  let y : ℝ := (∑ i ∈ O z, Real.log (1 + 1 / (3 * (X z.1 i:ℝ)))) -
    (↑(∑ i ∈ O z, h ^ 20 / (3 * X z.1 i) : ℕ) : ℝ) / (h:ℝ)^20
  change (L h:ℝ)^2 * (h:ℝ) * |y| ≤ δ at p
  have q : Z h a z - (h:ℝ)*(exactLog z - (a z.1:ℝ)*log 2) = -(h*y) := by
    dsimp only [Z,exactLog,y]
    rw [Nat.cast_pow]
    ring
  have th : 2 * T h = 3*h+1 := by unfold T; split <;> omega
  have th' : 2 * (T h:ℝ) = 3*h+1 := by exact_mod_cast th
  have e : exactZ h a z = (h:ℝ)*(exactLog z - (a z.1:ℝ)*log 2) := by
    unfold exactZ
    rw [telescope hh ho hz, ← th',mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
    ring
  rw [e,q,abs_neg,abs_mul,Nat.abs_cast,← mul_assoc]
  exact p


lemma inj (h t : ℕ) : Set.InjOn (K h) (R h t) := by
  rintro ⟨x,n⟩ ha ⟨y,m⟩ hb ek
  have e : x = y := by unfold K at ek; dsimp at ek; omega
  subst y
  have a : Arc h x n := (mem_filter.mp ha).2
  have b : Arc h x m := (mem_filter.mp hb).2
  obtain ⟨_,_,_,_,a₁,a₂⟩ := a
  obtain ⟨_,_,_,_,b₁,b₂⟩ := b
  rcases lt_trichotomy n m with q|q|q
  · exact ((b₂ n q).ne a₁.symm).elim
  · rw [q]
  · exact ((a₂ m q).ne b₁.symm).elim

lemma total (h t : ℕ) (a : ℕ → ℕ) :
    (L h:ℝ)^2 * (M h t a - C h t a) - (9/256)*D h t a = ∑ z ∈ R h t, cost h a z := by
  have j (z : ℕ × ℕ) : J h z.1 = (K h z:ℝ)/4 := by
    unfold K J
    push_cast
    ring
  have eq (z : ℕ × ℕ) : J h z.1 = 0 ↔ K h z = 0 := by rw [j z]; simp
  have main : (C h t a:ℝ) = ∑ z ∈ R h t,
      if a z.1 = z.2 + 1 ∧ K h z = 0 then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    simp only [C,eq]
  have side : (9/256)*D h t a = ∑ z ∈ R h t,
      if a z.1 = z.2 + 1 ∧ K h z ≠ 0 then (9/16:ℝ)/(K h z : ℝ)^2 else 0 := by
    unfold D
    simp only [Ne,eq]
    rw [mul_sum,← sum_filter]
    refine sum_congr rfl fun z _ => ?_
    rw [j z]
    ring
  rw [main,side]
  simp only [cost,sum_sub_distrib,← mul_sum]
  rfl

lemma center {h : ℕ} {a : ℕ → ℕ} {z : ℕ × ℕ} (hh : 3 ≤ h)
    (hm : a z.1 = z.2 + 1) (hk : K h z = 0) :
    |cost h a z| ≤ 16 * ((L h:ℝ)^2 * |Z h a z - exactZ h a z|)^2 := by
  have he : 3*(h:ℝ)+1 = 2*(z.1:ℝ) := by
    exact_mod_cast (show 3*h+1 = 2*z.1 by unfold K at hk; omega)
  have hp : 0 < z.1 := by unfold K at hk; omega
  have ez : exactZ h a z = 0 := by
    simp only [exactZ,he,hm,Nat.cast_add,Nat.cast_one]
    rw [div_self (by positivity),log_one]
    ring
  have idw : w h a z - 1 =
      -(16 * ((L h:ℝ) * Z h a z)^2 / (1 + 16 * ((L h:ℝ) * Z h a z)^2)) := by
    unfold w
    field_simp
    ring
  simp only [cost,hm,hk,not_true_eq_false,and_self,ite_true,ne_eq,and_false,ite_false,
    sub_zero,ez,idw,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (L h:ℝ))]
  rw [abs_of_nonneg (by positivity)]
  simp only [mul_pow,sq_abs]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [show 0 ≤ ((L h:ℝ)^6 * (Z h a z)^4) by positivity]

lemma small_error {h : ℕ} {x : ℝ} {δ : ℝ}
    (b : (L h:ℝ)^2 * |x| ≤ δ) : |x| ≤ δ := by
  have hl : 1 ≤ (L h:ℝ) := by exact_mod_cast (Nat.succ_pos (Nat.log 2 h))
  exact (le_mul_of_one_le_left (abs_nonneg _) (by nlinarith : (1:ℝ) ≤ (L h:ℝ)^2)).trans b

end BridgeRates

namespace BridgeRates

namespace Combining

def cost (j : ℤ) : ℝ := 100 / (j : ℝ) ^ 2

lemma smallTail {δ : ℝ} (hd : 0 < δ) :
    ∃ C : Finset ℤ, 0 ∈ C ∧ ∀ u : Finset ℤ, Disjoint u C → ∑ j ∈ u, cost j ≤ δ := by
  have sm : Summable cost := by
    unfold cost
    simpa only [mul_one_div] using
      ((Real.summable_one_div_int_pow (p := 2)).mpr (by decide)).mul_left (100 : ℝ)
  obtain ⟨w, hw⟩ := summable_iff_vanishing_norm.mp sm δ hd
  refine ⟨insert 0 w, Finset.mem_insert_self _ _, ?_⟩
  intro u hu
  have b := hw u (hu.mono_right (Finset.subset_insert _ _))
  rw [Real.norm_eq_abs] at b
  exact (le_abs_self _).trans b.le

end Combining

theorem combine (ok : ℕ → ℕ → (ℕ → ℕ) → Prop) (s : ℕ → ℕ → Finset (ℕ × ℕ))
    (k : ℕ → (ℕ × ℕ) → ℤ) (f : ℕ → (ℕ → ℕ) → (ℕ × ℕ) → ℝ)
    (inj : ∀ h t, Set.InjOn (k h) (s h t))
    (tail : ∃ H : ℕ, ∀ h t a, H ≤ h → ok h t a →
      ∀ z ∈ s h t, k h z ≠ 0 → |f h a z| ≤ 100 / (k h z : ℝ)^2)
    (localBound : ∀ j : ℤ, ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, ∀ h t a, H ≤ h → ok h t a →
      ∀ z ∈ s h t, k h z = j → |f h a z| ≤ ε)
    (ε : ℝ) (he : 0 < ε) :
    ∃ H : ℕ, ∀ h t a, H ≤ h → ok h t a → |∑ z ∈ s h t, f h a z| ≤ ε := by
  obtain ⟨C, zero, small⟩ := Combining.smallTail (half_pos he)
  have hc : 0 < (C.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (show C.Nonempty from ⟨0, zero⟩)
  let δ : ℝ := (ε / 2) / C.card
  have hd : 0 < δ := div_pos (half_pos he) hc
  choose b hb using fun j => localBound j δ hd
  obtain ⟨H, out⟩ := tail
  refine ⟨max H (C.sup b), ?_⟩
  intro h t a hh ha
  obtain ⟨hH, hC⟩ := max_le_iff.mp hh
  let u := (s h t).filter (fun z => k h z ∈ C)
  let v := (s h t).filter (fun z => k h z ∉ C)
  have inside : ∑ z ∈ u, |f h a z| ≤ ε / 2 := by
    have size : u.card ≤ C.card := Finset.card_le_card_of_injOn (k h)
      (fun _ hz => (Finset.mem_filter.mp hz).2)
      ((inj h t).mono (fun _ hz => (Finset.mem_filter.mp hz).1))
    calc
      _ ≤ ∑ _z ∈ u, δ := by
        apply Finset.sum_le_sum
        intro z hz
        obtain ⟨hs, hk⟩ := Finset.mem_filter.mp hz
        exact hb (k h z) h t a ((Finset.le_sup (f := b) hk).trans hC) ha z hs rfl
      _ = (u.card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C.card : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) hd.le
      _ = ε / 2 := mul_div_cancel₀ _ hc.ne'
  have outside : ∑ z ∈ v, |f h a z| ≤ ε / 2 := by
    have iv : Set.InjOn (k h) v :=
      (inj h t).mono (fun _ hz => (Finset.mem_filter.mp hz).1)
    have dis : Disjoint (v.image (k h)) C := by
      apply Finset.disjoint_left.mpr
      intro j hj
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
      exact (Finset.mem_filter.mp hz).2
    calc
      _ ≤ ∑ z ∈ v, Combining.cost (k h z) := by
        apply Finset.sum_le_sum
        intro z hz
        obtain ⟨hs, hk⟩ := Finset.mem_filter.mp hz
        exact out h t a hH ha z hs (fun e => hk (e.symm ▸ zero))
      _ = ∑ j ∈ v.image (k h), Combining.cost j := (Finset.sum_image iv).symm
      _ ≤ ε / 2 := small _ dis
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [← Finset.sum_filter_add_sum_filter_not (s h t) (fun z => k h z ∈ C)]
  exact (add_le_add inside outside).trans_eq (add_halves ε)

end BridgeRates

namespace BridgeRates

open Filter
open scoped Topology Classical

namespace Fixed

def model (k : ℝ) (h : ℕ) : ℝ :=
  (h : ℝ) * Real.log ((3 * (h : ℝ) + 1) / (3 * (h : ℝ) + (1 - k)))

lemma exact_eq {k : ℤ} {h : ℕ} {a : ℕ → ℕ} {z : ℕ × ℕ}
    (hoff : K h z = k) (ha : a z.1 = z.2 + 1) :
    exactZ h a z = model (k : ℝ) h := by
  unfold K at hoff
  have eq := congrArg (fun x : ℤ => (x : ℝ)) hoff
  push_cast at eq
  have hd : 2 * (z.1 : ℝ) = 3 * (h : ℝ) + (1 - (k : ℝ)) := by linarith
  simp only [exactZ, model, hd, ha, Nat.cast_add, Nat.cast_one, sub_self, zero_mul, zero_add]

lemma rational (k c : ℝ) :
    Tendsto (fun h : ℕ => (h : ℝ) * k / (3 * (h : ℝ) + c)) atTop (𝓝 (k / 3)) := by
  have hc : Tendsto (fun h : ℕ => c / (h : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have t := (tendsto_const_nhds (x := k)).div
    ((tendsto_const_nhds (x := (3 : ℝ))).add hc) (by norm_num)
  rw [add_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with h hh
  change k / (3 + c / (h : ℝ)) = _
  have hd : 3 + c / (h : ℝ) = (3 * (h : ℝ) + c) / h := by field_simp
  rw [hd, div_div_eq_mul_div, mul_comm k]

/-- The two logarithm bounds use different denominators but work for either sign of k. -/
lemma model_limit (k : ℝ) : Tendsto (model k) atTop (𝓝 (k / 3)) := by
  have pos : ∀ᶠ h : ℕ in atTop, 0 < 3 * (h : ℝ) + (1 - k) := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop k)] with h hh
    linarith [Nat.cast_nonneg (α := ℝ) h]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (rational k 1) (rational k (1 - k)) ?_ ?_
  · filter_upwards [pos] with h hh
    unfold model
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
    rw [inv_div]
    field_simp
    linarith
  · filter_upwards [pos] with h hh
    unfold model
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (Real.log_le_sub_one_of_pos (by positivity))
    field_simp
    linarith

lemma scale_limit : Tendsto (fun h : ℕ => 1 / (L h : ℝ)^2) atTop (𝓝 0) := by
  have hl : Tendsto L atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (2^b : ℕ)] with h hh
    exact (Nat.le_log_of_pow_le (by decide : 1 < 2) hh).trans (Nat.le_succ _)
  have ht : Tendsto (fun h => (L h : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hl
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht)

lemma scale_pos (h : ℕ) : 0 < (L h : ℝ) := by
  unfold L
  positivity

lemma cost_eq {k : ℤ} (hk : k ≠ 0) {h : ℕ} {a : ℕ → ℕ} {z : ℕ × ℕ}
    (hoff : K h z = k) (ha : a z.1 = z.2 + 1) :
    cost h a z = 1 / (1 / (L h : ℝ)^2 + 16 * (Z h a z)^2) -
      (9/16 : ℝ) / (k : ℝ)^2 := by
  have hp := scale_pos h
  have eq : 1 / (L h : ℝ)^2 + 16 * (Z h a z)^2 =
      (1 + 16 * ((L h : ℝ) * Z h a z)^2) / (L h : ℝ)^2 := by
    field_simp
  simp only [cost, w, hoff, ha, hk, ne_eq, not_false_eq_true, and_self,
    and_false, ite_false, ite_true, sub_zero]
  rw [eq, div_div_eq_mul_div]
  ring

lemma rate_limit {k : ℤ} (hk : k ≠ 0) {b : ℕ → ℕ} (hb : Tendsto b atTop atTop)
    (u : ℕ → ℝ) (hu : ∀ i, (L (b i) : ℝ)^2 * |u i - model (k : ℝ) (b i)| ≤ 1) :
    Tendsto (fun i => 1 / (1 / (L (b i) : ℝ)^2 + 16 * (u i)^2))
      atTop (𝓝 ((9/16 : ℝ) / (k : ℝ)^2)) := by
  have hs : Tendsto (fun i => 1 / (L (b i) : ℝ)^2) atTop (𝓝 0) :=
    scale_limit.comp hb
  have hd : Tendsto (fun i => u i - model (k : ℝ) (b i)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero (fun _ => abs_nonneg _) _ hs
    intro i
    exact (le_div_iff₀' (pow_pos (scale_pos (b i)) 2)).mpr (hu i)
  have hz : Tendsto u atTop (𝓝 ((k : ℝ) / 3)) := by
    have t := hd.add ((model_limit (k : ℝ)).comp hb)
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using t
  have kn : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hden : (0 : ℝ) + 16 * ((k : ℝ) / 3)^2 ≠ 0 := by positivity
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).div (hs.add ((hz.pow 2).const_mul 16)) hden
  have heq : (1 : ℝ) / (0 + 16 * ((k : ℝ) / 3)^2) = (9/16 : ℝ) / (k : ℝ)^2 := by
    field_simp
    ring
  rw [heq] at hl
  exact hl

end Fixed

theorem fixed (k : ℤ) (hk : k ≠ 0) (ε : ℝ) (he : 0 < ε) :
    ∃ H : ℕ, ∀ (h : ℕ) (a : ℕ → ℕ) (z : ℕ × ℕ), H ≤ h → K h z = k →
      a z.1 = z.2 + 1 → (L h : ℝ)^2 * |Z h a z - exactZ h a z| ≤ 1 →
      |cost h a z| ≤ ε := by
  by_contra! bad
  choose b a z hbad using bad
  have hb : Tendsto b atTop atTop :=
    tendsto_atTop_mono (f := fun i : ℕ => i) (fun i => (hbad i).1) tendsto_id
  have hl := Fixed.rate_limit hk hb (fun i => Z (b i) (a i) (z i)) (by
    intro i
    obtain ⟨_, hoff, ha, hclose, _⟩ := hbad i
    rw [Fixed.exact_eq hoff ha] at hclose
    exact hclose)
  obtain ⟨i, hi⟩ := (hl.eventually (Metric.ball_mem_nhds _ he)).exists
  rw [Real.dist_eq] at hi
  obtain ⟨_, hoff, ha, _, hcost⟩ := hbad i
  rw [Fixed.cost_eq hk hoff ha] at hcost
  exact (not_lt_of_ge hi.le) hcost

end BridgeRates

namespace BridgeRates
open scoped Classical

namespace Tail

/-- The log difference pays for the distance between two positive
arguments, at the cost of a common upper bound on them. -/
lemma logDistance {u v H : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hu4 : u ≤ 4 * H) (hv4 : v ≤ 4 * H) :
    |u - v| ≤ 4 * |H * Real.log (u / v)| := by
  have hp : 0 ≤ H := by linarith
  have lo := Real.one_sub_inv_le_log_of_pos (div_pos hu hv)
  rw [inv_div] at lo
  have left := (le_div_iff₀ hu).mp
    (show 1 - Real.log (u / v) ≤ v / u by linarith only [lo])
  have right := (le_div_iff₀ hv).mp (show Real.log (u / v) + 1 ≤ u / v by
    linarith only [Real.log_le_sub_one_of_pos (div_pos hu hv)])
  rw [abs_mul, abs_of_nonneg hp]
  apply abs_le.mpr
  constructor
  · linarith only [right, mul_le_mul_of_nonneg_left (neg_le_abs (Real.log (u/v))) hv.le,
      mul_le_mul_of_nonneg_right hv4 (abs_nonneg (Real.log (u/v)))]
  · linarith only [left, mul_le_mul_of_nonneg_left (le_abs_self (Real.log (u/v))) hu.le,
      mul_le_mul_of_nonneg_right hu4 (abs_nonneg (Real.log (u/v)))]

/-- In the interval [3/4, 3/2], a nonzero integer shift by log 2
keeps the logarithm a fixed distance from zero. -/
lemma shifted {u v : ℝ} {n m : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hl : 3 * v ≤ 4 * u) (hr : 2 * u ≤ 3 * v) (ne : m ≠ n + 1) :
    (1 : ℝ) / 6 ≤ |(((n : ℝ) + 1) - (m : ℝ)) * Real.log 2 + Real.log (u / v)| := by
  have lo := Real.one_sub_inv_le_log_of_pos (div_pos hu hv)
  rw [inv_div] at lo
  have il : v / u ≤ 4 / 3 := (div_le_iff₀ hu).mpr (by linarith only [hl])
  have ir : u / v ≤ 3 / 2 := (div_le_iff₀ hv).mpr (by linarith only [hr])
  have hi := Real.log_le_sub_one_of_pos (div_pos hu hv)
  have l2 : (2 : ℝ) / 3 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have lp : 0 ≤ Real.log 2 := by linarith only [l2]
  rcases lt_or_gt_of_ne ne with less | more
  · have bound : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
    apply le_trans _ (le_abs_self _)
    linarith only [lo, il, l2, mul_le_mul_of_nonneg_right bound lp]
  · have bound : (n : ℝ) + 2 ≤ m := by exact_mod_cast (show n + 2 ≤ m by omega)
    apply le_trans _ (neg_le_abs _)
    linarith only [hi, ir, l2, mul_le_mul_of_nonneg_right bound lp]

lemma off {h t : ℕ} {a : ℕ → ℕ} {z : ℕ × ℕ} (hh : 10 ≤ h)
    (hz : z ∈ R h t) (ne : a z.1 ≠ z.2 + 1) : (h : ℝ) / 6 ≤ |exactZ h a z| := by
  unfold R at hz
  obtain ⟨hl, hr, _⟩ := (Finset.mem_filter.mp hz).2
  have hp : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have vl : (h : ℝ) + 1 ≤ z.1 := by exact_mod_cast (show h + 1 ≤ z.1 by omega)
  have vr : (z.1 : ℝ) < 2 * h := by exact_mod_cast hr
  have bound := shifted (u := 3 * (h : ℝ) + 1) (v := 2 * (z.1 : ℝ))
    (by linarith) (by linarith) (by linarith) (by linarith) ne
  unfold exactZ
  rw [abs_mul, abs_of_nonneg hp.le]
  linarith only [mul_le_mul_of_nonneg_left bound hp.le]

lemma scaled {h : ℕ} {a : ℕ → ℕ} {z : ℕ × ℕ} {b : ℝ}
    (hb : 1 ≤ b) (hex : b / 6 ≤ |exactZ h a z|)
    (herr : |Z h a z - exactZ h a z| ≤ 1/100) :
    0 ≤ (L h : ℝ)^2 * w h a z ∧ (L h : ℝ)^2 * w h a z ≤ 4 / b^2 := by
  have bp : 0 < b := by linarith
  have gap := abs_sub_le (exactZ h a z) (Z h a z) 0
  rw [sub_zero, sub_zero, abs_sub_comm (exactZ h a z) (Z h a z)] at gap
  have lower : b / 8 ≤ |Z h a z| := by linarith only [hb, hex, gap, herr]
  have sq := pow_le_pow_left₀ (by positivity) lower 2
  rw [sq_abs] at sq
  have comp : b^2 ≤ 64 * (Z h a z)^2 := by linarith only [sq]
  unfold w
  constructor
  · positivity
  rw [← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left comp (sq_nonneg (L h : ℝ))]

end Tail

theorem apart (h t : ℕ) (a : ℕ → ℕ) (z : ℕ × ℕ) (hh : 10 ≤ h) (hz : z ∈ R h t)
    (ne : a z.1 ≠ z.2 + 1) (herr : |Z h a z - exactZ h a z| ≤ 1/100) :
    |cost h a z| ≤ 100 / (h : ℝ)^2 := by
  have hb : 1 ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
  obtain ⟨lo, hi⟩ := Tail.scaled hb (Tail.off hh hz ne) herr
  rw [cost, ite_eq_right (fun e => ne e.1), ite_eq_right (fun e => ne e.1),
    sub_zero, sub_zero, abs_of_nonneg lo]
  exact hi.trans (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))

theorem tail (k : ℤ) (hk : k ≠ 0) (h t : ℕ) (a : ℕ → ℕ) (z : ℕ × ℕ)
    (hh : 10 ≤ h) (hz : z ∈ R h t) (he : K h z = k)
    (herr : |Z h a z - exactZ h a z| ≤ 1/100) :
    |cost h a z| ≤ 100 / (k : ℝ)^2 := by
  have hk1 : 1 ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have kval : (k : ℝ) = 3 * (h : ℝ) + 1 - 2 * (z.1 : ℝ) := by
    rw [← he]
    norm_num [K]
  have arc : Arc h z.1 z.2 := by
    unfold R at hz
    exact (Finset.mem_filter.mp hz).2
  have hp : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have vl : (h : ℝ) + 1 ≤ z.1 := by exact_mod_cast (Nat.succ_le_of_lt arc.1)
  have vr : (z.1 : ℝ) < 2 * h := by exact_mod_cast arc.2.1
  have hex : |(k : ℝ)| / 6 ≤ |exactZ h a z| := by
    by_cases e : a z.1 = z.2 + 1
    · have bound := Tail.logDistance (u := 3 * (h : ℝ) + 1) (v := 2 * (z.1 : ℝ))
        (H := (h : ℝ)) (by linarith) (by linarith)
        (by have : 10 ≤ (h : ℝ) := by exact_mod_cast hh
            linarith) (by linarith)
      rw [kval, exactZ, e, Nat.cast_add, Nat.cast_one, sub_self, zero_mul, zero_add]
      linarith only [bound, abs_nonneg (3 * (h : ℝ) + 1 - 2 * (z.1 : ℝ))]
    · have small : |(k : ℝ)| ≤ h := by
        rw [kval, abs_le]
        constructor <;> linarith
      linarith only [small, Tail.off hh hz e]
  obtain ⟨lo, hi⟩ := Tail.scaled hk1 hex herr
  rw [sq_abs] at hi
  have top : (L h : ℝ)^2 * w h a z ≤ 100 / (k : ℝ)^2 :=
    hi.trans (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
  have sub : (9 / 16 : ℝ) / (k : ℝ)^2 ≤ 100 / (k : ℝ)^2 :=
    div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  have nz : 0 ≤ (9 / 16 : ℝ) / (k : ℝ)^2 := by positivity
  rw [cost, he, ite_eq_right (fun e => hk e.2), sub_zero]
  split
  · exact abs_le.mpr ⟨by linarith only [lo, sub], by linarith only [top, nz]⟩
  · rw [sub_zero, abs_of_nonneg lo]
    exact top

end BridgeRates

namespace BridgeRates

theorem uniform (ε : ℝ) (he : 0 < ε) :
    ∃ H : ℕ, ∀ h t (a : ℕ → ℕ), H ≤ h → (3 ≤ h ∧ h % 4 = 3) →
        |∑ z ∈ R h t, cost h a z| ≤ ε := by
  refine combine (fun h _ _ => 3 ≤ h ∧ h % 4 = 3) R K cost inj ?_ ?_ ε he
  · obtain ⟨H,u⟩ := fine (1/100) (by norm_num)
    refine ⟨max 10 H, ?_⟩
    rintro h t a b ⟨hh,ho⟩ z hz hk
    exact tail _ hk h t a z (by omega) hz rfl
      (small_error (u h t (by omega) hh ho z hz a))
  · intro j δ hd
    obtain ⟨N,b⟩ : ∃ N : ℕ, ∀ (h : ℕ) (a : ℕ → ℕ) (z : ℕ × ℕ), N ≤ h → K h z = j → a z.1 = z.2 + 1 →
        (L h:ℝ)^2 * |Z h a z - exactZ h a z| ≤ 1 → j ≠ 0 → |cost h a z| ≤ δ := by
      by_cases k : j = 0
      · exact ⟨0,fun _ _ _ _ _ _ _ ne => (ne k).elim⟩
      obtain ⟨N,f⟩ := fixed j k δ hd
      exact ⟨N,fun h a z n e m d _ => f h a z n e m d⟩
    obtain ⟨H,u⟩ := fine (min (1/100) (δ/16)) (by positivity)
    obtain ⟨B,big⟩ := exists_nat_gt (100/δ)
    refine ⟨max (max 10 H) (max N B), ?_⟩
    rintro h t a hH ⟨hh,ho⟩ z hz heq
    obtain ⟨e₁,e₂⟩ := le_min_iff.mp (u h t (by omega) hh ho z hz a)
    by_cases m : a z.1 = z.2 + 1
    · by_cases k : j = 0
      · refine (center hh m (heq.trans k)).trans ?_
        let y := (L h:ℝ)^2 * |Z h a z - exactZ h a z|
        have nonneg : 0 ≤ y := by unfold y; positivity
        change y ≤ _ at e₁ e₂
        change 16 * y^2 ≤ δ
        nlinarith
      exact b h a z (by omega) heq m (by linarith) k
    · refine (apart h t a z (by omega) hz m (small_error e₁)).trans ?_
      have bl : (B:ℝ) ≤ h := by exact_mod_cast (show B ≤ h by omega)
      have one : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
      have bd := (div_lt_iff₀ hd).mp (big.trans_le bl)
      rw [div_le_iff₀ (by positivity : 0 < (h:ℝ)^2)]
      nlinarith [mul_le_mul_of_nonneg_right (show (h:ℝ) ≤ (h:ℝ)^2 by nlinarith) hd.le]

end BridgeRates

theorem Conjectures.Collatz.BridgeSideMass : (by
  classical
  exact (let T : ℕ → ℕ := fun u => if u % 2 = 0 then u / 2 else (3 * u + 1) / 2;
    let X : ℕ → ℕ → ℕ := fun x i => T^[i] x;
    let L : ℕ → ℕ := fun h => Nat.log 2 h + 1;
    let Arc : ℕ → ℕ → ℕ → Prop := fun h x n =>
      h < x ∧ x < 2 * h ∧ x % 2 = 1 ∧ 0 < n ∧ X x n = h ∧ (∀ i < n, h < X x i);
    let R : ℕ → ℕ → Finset (ℕ × ℕ) := fun h t =>
      ((Finset.Ioo h (2 * h)).product (Finset.Icc 1 t)).filter (fun z => Arc h z.1 z.2);
    let O : ℕ × ℕ → Finset ℕ := fun z =>
      (Finset.range (z.2 + 1)).filter (fun i => X z.1 i % 2 = 1);
    let Z : ℕ → (ℕ → ℕ) → ℕ × ℕ → ℝ := fun h a z =>
      let s := h ^ 20
      let q := ∑ i ∈ O z, s / (3 * X z.1 i)
      (h : ℝ) * (((O z).card : ℝ) * Real.log 3 + (q : ℝ) / (s : ℝ) -
        (a z.1 : ℝ) * Real.log 2);
    let M : ℕ → ℕ → (ℕ → ℕ) → ℝ := fun h t a =>
      ∑ z ∈ R h t, 1 / (1 + 16 * ((L h : ℝ) * Z h a z) ^ 2);
    let Van : (ℕ → ℕ → (ℕ → ℕ) → ℝ) → Prop := fun f =>
      ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, ∀ h : ℕ, H ≤ h → 3 ≤ h → h % 4 = 3 →
        ∀ (t : ℕ) (a : ℕ → ℕ), f h t a ≤ ε;
    let J : ℕ → ℕ → ℝ := fun h x => (3 * (h : ℝ) + 1 - 2 * (x : ℝ)) / 4;
    let C : ℕ → ℕ → (ℕ → ℕ) → ℕ := fun h t a =>
      ((R h t).filter (fun z => a z.1 = z.2 + 1 ∧ J h z.1 = 0)).card;
    let D : ℕ → ℕ → (ℕ → ℕ) → ℝ := fun h t a =>
      ∑ z ∈ (R h t).filter (fun z => a z.1 = z.2 + 1 ∧ J h z.1 ≠ 0),
        1 / (J h z.1) ^ 2;
    (Van (fun h t a => |(L h : ℝ) ^ 2 * (M h t a - (C h t a : ℝ)) - (9 / 256) * D h t a|)))) := by
  intro T X L Arc R O Z M Van J C D ε he
  obtain ⟨H,b⟩ := BridgeRates.uniform ε he
  refine ⟨H,fun h hh ha ho t a => ?_⟩
  have e := b h t a hh ⟨ha,ho⟩
  rw [← BridgeRates.total] at e
  classical
  have er : R h t = BridgeRates.R h t := by
    ext z
    simp only [R,BridgeRates.R,Finset.mem_filter]
    rfl
  have ec : C h t a = BridgeRates.C h t a := by
    unfold C BridgeRates.C
    congr 1
    ext z
    simp only [er,Finset.mem_filter]
    rfl
  have ed : D h t a = BridgeRates.D h t a := by
    unfold D BridgeRates.D
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext z
    simp only [er,Finset.mem_filter]
    rfl
  have em : M h t a = BridgeRates.M h t a := by
    unfold M BridgeRates.M
    exact Finset.sum_congr er (fun _ _ => rfl)
  dsimp only
  rw [ec,ed,em]
  exact e
