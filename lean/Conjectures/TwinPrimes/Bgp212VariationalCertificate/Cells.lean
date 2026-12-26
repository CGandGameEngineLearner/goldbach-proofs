import Conjectures.TwinPrimes.Bgp212VariationalCertificate.Symmetric
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.Witness

section
noncomputable section
namespace Bgp212
open MeasureTheory Set
open Bgp212Simplex (cell shift room ceiling shift_integral)
open scoped Pointwise
variable {n : ℕ}

lemma scale_cell (s : FinMask212 n) (c r : ℝ) :
    (5000:ℝ) • cell s c r = cell s (5000*c) (5000*r) := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (5000 : ℝ) ≠ 0)]
  change ((∀ i, 0 ≤ ((5000:ℝ)⁻¹ • x) i) ∧ total ((5000:ℝ)⁻¹ • x) ≤ r) ∧
    mass s ((5000:ℝ)⁻¹ • x) ≤ c ↔
    ((∀ i, 0 ≤ x i) ∧ total x ≤ 5000*r) ∧ mass s x ≤ 5000*c
  have h (z : ℝ) : 0 ≤ (5000:ℝ)⁻¹ * z ↔ 0 ≤ z := by constructor <;> intro <;> linarith
  simp only [Pi.smul_apply,smul_eq_mul,h,scale_total,scale_mass,
    inv_mul_le_iff₀ (by norm_num : (0:ℝ)<5000)]
lemma scale_shift (s t : FinMask212 n) (x : V n) :
    (5000:ℝ) • (x + shift s t) = (5000:ℝ) • x + shiftU s t := by
  rw [smul_add]
  congr 1
  ext i
  simp only [Pi.smul_apply,smul_eq_mul,shift,shiftU]
  split <;> norm_num [gap]
lemma scale_ceiling (s : FinMask212 n) : 5000 * ceiling s = H s.card := by
  unfold H L ceiling gap
  ring
lemma scale_roomI (s t : FinMask212 n) : 5000 * room s t top = roomU s t := by
  unfold room roomU top gap
  ring
lemma scale_roomM (s t : FinMask212 n) : 5000 * room s t marginal = roomU s t - 80 := by
  unfold room roomU marginal gap
  ring

lemma scaled_change (s t : FinMask212 n) (c r : ℝ) (F : V n → ℝ) :
    (∫ x in cell s c r, F ((5000:ℝ) • (x + shift s t))) =
      (5000^n : ℝ)⁻¹ * ∫ x in cell s (5000*c) (5000*r), F (x + shiftU s t) := by
  have h := Measure.setIntegral_comp_smul_of_pos volume
    (fun x : V n => F (x + shiftU s t)) (cell s c r) (by norm_num : (0:ℝ) < 5000)
  rw [scale_cell, smul_eq_mul, Module.finrank_pi, Fintype.card_fin] at h
  simp_rw [scale_shift]
  exact h

def unitI (P : V n → ℝ) (s t : FinMask212 n) :=
  ∫ x in cell s (H s.card) (roomU s t), P (x + shiftU s t)^2
def unitM (P : V (n+1) → ℝ) (s t : FinMask212 n) :=
  ∫ x in cell s (H s.card) (roomU s t - 80), qU P s (x + shiftU s t)^2
lemma scaled_I (P : V n → ℝ) (a b : ℕ) :
    cellI P a b = (5000^n : ℝ)⁻¹ * unitI (rescale P) (head n a) (tail n a b) := by
  let s := head n a
  let t := tail n a b
  change (∫ x in strata univ s t, P x ^ 2) = _
  rw [shift_integral (W:=top) (Or.inl ⟨rfl,rfl⟩) s t (head_disj n a b)]
  have h := scaled_change s t (ceiling s) (room s t top) (fun x => rescale P x ^ 2)
  simp only [rescale_eval,scale_ceiling,scale_roomI] at h
  exact h
lemma scaled_M (P : V (n+1) → ℝ) (a b : ℕ) :
    cellM P a b = (5000^(n+2) : ℝ)⁻¹ * unitM (rescale P) (head n a) (tail n a b) := by
  let s := head n a
  let t := tail n a b
  change (∫ x in strata (B n) s t, qS P s x ^ 2) = _
  rw [shift_integral (W:=marginal) (Or.inr ⟨rfl,rfl⟩) s t (head_disj n a b)]
  have h := scaled_change s t (ceiling s) (room s t marginal)
    (fun x => qU (rescale P) s x ^ 2)
  rw [scale_ceiling,scale_roomM] at h
  simp_rw [scale_q, mul_pow]
  rw [integral_const_mul,h,← mul_assoc, inv_pow,← mul_inv, mul_comm (5000 ^ 2 : ℝ),← pow_add]
  rfl
end Bgp212
end
end

section
noncomputable section
namespace Bgp212
open MeasureTheory Set
open Bgp212Simplex (cell compact_cell)
variable {n : ℕ}
def rect (s : FinMask212 n) (a b : ℝ) : Set (V n) :=
  {x | (∀ i, 0 ≤ x i) ∧ mass s x ≤ a ∧ total x - mass s x ≤ b}
def core (s t : FinMask212 n) := cell s (H s.card) (roomU s t - 80)
def band (s t : FinMask212 n) := cell s (H s.card) (roomU s t - 82)
def cut (s t : FinMask212 n) := cell s (H (s.card+1)) (roomU s t - 82)
def strip (s t : FinMask212 n) := rect s (H (s.card+1)) (roomU s t - 82 - H (s.card+1))
def vSlack (s t : FinMask212 n) (x : V n) := roomU s t - total x
def wSlack (s : FinMask212 n) (x : V n) := 82 + H (s.card+1) - mass s x
def zSlack (s t : FinMask212 n) (x : V n) := roomU s t - 82 - H (s.card+1) - (total x - mass s x)
def primitive (P : V (n+1) → ℝ) (s t : FinMask212 n) (x : V n) (h : ℝ) :=
  ∫ y in (0:ℝ)..h, P (append (x + shiftU s t) y)
def pv (P : V (n+1) → ℝ) (s t : FinMask212 n) (x : V n) :=
  primitive P s t x (vSlack s t x)^2
def pg (P : V (n+1) → ℝ) (s t : FinMask212 n) (x : V n) :=
  primitive P s t x 82 ^ 2 - pv P s t x
def pw (P : V (n+1) → ℝ) (s t : FinMask212 n) (x : V n) :=
  primitive P s t x (wSlack s x)^2 - pv P s t x

lemma slack_sum (s t : FinMask212 n) (x : V n) :
    wSlack s x + zSlack s t x = vSlack s t x := by unfold wSlack zSlack vSlack; ring
lemma total_shiftU {s t : FinMask212 n} (hst : Disjoint s t) (x : V n) :
    total (x + shiftU s t) = total x + ((s.card : ℝ)+t.card)*82 := by
  unfold total shiftU
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  rw [Finset.sum_ite_mem _ _ (fun _ => (82:ℝ)),Finset.univ_inter,Finset.sum_const,
    nsmul_eq_mul,Finset.card_union_of_disjoint hst,Nat.cast_add]
lemma mass_shiftU (s t : FinMask212 n) (x : V n) :
    mass s (x + shiftU s t) = mass s x + (s.card : ℝ)*82 := by
  simp only [mass,Pi.add_apply,Finset.sum_add_distrib]
  congr 1
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl (fun i hi => by simp [shiftU,hi])
lemma width_shiftU {s t : FinMask212 n} (hst : Disjoint s t) (x : V n) :
    widthU s (x + shiftU s t) = min (vSlack s t x) (max 82 (wSlack s x)) := by
  rw [widthU,total_shiftU hst,mass_shiftU]
  have hv : 1325 - (total x + ((s.card : ℝ)+t.card)*82) = vSlack s t x := by
    unfold vSlack roomU; ring
  have hw : L (s.card+1) - (mass s x + (s.card : ℝ)*82) = wSlack s x := by
    unfold wSlack H; push_cast; ring
  rw [hv,hw]

lemma rect_meas (s : FinMask212 n) (a b : ℝ) : MeasurableSet (rect s a b) := by
  have hn : MeasurableSet {x : V n | ∀ i, 0 ≤ x i} := by
    rw [show {x : V n | ∀ i, 0 ≤ x i} = Ici (0 : V n) from rfl]
    exact measurableSet_Ici
  exact hn.inter ((measurableSet_le (mass_cont s).measurable measurable_const).inter
    (measurableSet_le (total_cont.sub (mass_cont s)).measurable measurable_const))
lemma H_step {s : FinMask212 n} {x : V n} (hx : mass s x ≤ H (s.card+1)) : mass s x ≤ H s.card := by
  by_cases hz : s.card = 0
  · have hs := Finset.card_eq_zero.mp hz
    simp [hs,mass,H,L,cap]
  · have hh := cap_succ _ hz
    unfold H L at *
    unfold gap at hh
    push_cast at hx
    linarith
lemma cut_sub (s t : FinMask212 n) : cut s t ⊆ band s t :=
  fun _ hx => ⟨hx.1,H_step hx.2⟩
lemma band_sub (s t : FinMask212 n) : band s t ⊆ core s t := by
  intro x hx
  exact ⟨⟨hx.1.1,hx.1.2.trans (by linarith)⟩,hx.2⟩
lemma strip_sub (s t : FinMask212 n) : strip s t ⊆ core s t := by
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := hx
  refine ⟨⟨h₁,?_⟩,H_step h₂⟩
  change total x ≤ _
  linarith

lemma partition_point (P : V (n+1) → ℝ) {s t : FinMask212 n} (hst : Disjoint s t)
    {x : V n} (hx : x ∈ core s t) :
    qU P s (x + shiftU s t)^2 = pv P s t x +
      (band s t \ cut s t).indicator (pg P s t) x +
      (strip s t).indicator (pw P s t) x := by
  classical
  have hg : x ∈ band s t \ cut s t ↔ wSlack s x < 82 ∧ 82 ≤ vSlack s t x := by
    unfold wSlack vSlack
    constructor
    · rintro ⟨h,h'⟩
      have hn : ¬mass s x ≤ H (s.card+1) := fun z => h' ⟨h.1,z⟩
      have hb : total x ≤ roomU s t - 82 := h.1.2
      constructor <;> linarith
    · rintro ⟨h,h'⟩
      have hh : total x ≤ roomU s t - 82 := by linarith
      exact ⟨⟨⟨hx.1.1,hh⟩,hx.2⟩,fun z => by linarith [z.2]⟩
  have hw : x ∈ strip s t ↔ 82 ≤ wSlack s x ∧ wSlack s x ≤ vSlack s t x := by
    unfold wSlack vSlack
    constructor
    · rintro ⟨_,h,h'⟩
      constructor <;> linarith
    · rintro ⟨h,h'⟩
      exact ⟨hx.1.1,by linarith,by linarith⟩
  simp only [indicator_apply,hg,hw,qU,width_shiftU hst]
  change primitive P s t x (min (vSlack s t x) (max 82 (wSlack s x)))^2 = _
  by_cases hg' : wSlack s x < 82
  · simp only [max_eq_left hg'.le, hg',true_and,not_le.mpr hg',false_and,ite_false,add_zero]
    by_cases hb : 82 ≤ vSlack s t x
    · simp only [hb,ite_true,min_eq_right hb,pg]
      ring
    · simp only [hb,ite_false,add_zero,min_eq_left (le_of_not_ge hb),pv]
  · have hw' := le_of_not_gt hg'
    simp only [max_eq_right hw',hg',false_and,ite_false,add_zero,hw',true_and]
    by_cases hb : wSlack s x ≤ vSlack s t x
    · simp only [hb,ite_true,min_eq_right hb,pw]
      ring
    · simp only [hb,ite_false,add_zero,min_eq_left (le_of_not_ge hb),pv]

lemma primitive_cont {P : V (n+1) → ℝ} (hp : Continuous P) (s t : FinMask212 n)
    {f : V n → ℝ} (hf : Continuous f) :
    Continuous (fun x => primitive P s t x (f x)) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun x y => P (append (x + shiftU s t) y))
    (hp.comp (continuous_append (continuous_fst.add continuous_const) continuous_snd)) hf

theorem unitM_partition {P : V (n+1) → ℝ} (hp : Continuous P) {s t : FinMask212 n}
    (hst : Disjoint s t) :
    unitM P s t = (∫ x in core s t, pv P s t x) +
      ((∫ x in band s t, pg P s t x) - ∫ x in cut s t, pg P s t x) +
      (∫ x in strip s t, pw P s t x) := by
  have hm : MeasurableSet (band s t \ cut s t) :=
    (compact_cell _ _ _).measurableSet.diff (compact_cell _ _ _).measurableSet
  have hr : MeasurableSet (strip s t) := rect_meas _ _ _
  have hk : IsCompact (core s t) := compact_cell _ _ _
  have hv : Continuous (pv P s t) := (primitive_cont hp s t
    (show Continuous (vSlack s t) from continuous_const.sub total_cont)).pow 2
  have hg : Continuous (pg P s t) := ((primitive_cont hp s t
    (show Continuous (fun _ => (82 : ℝ)) from continuous_const)).pow 2).sub hv
  have hw : Continuous (pw P s t) := ((primitive_cont hp s t
    (show Continuous (wSlack s) from continuous_const.sub (mass_cont s))).pow 2).sub hv
  have iv : IntegrableOn (pv P s t) (core s t) volume := hv.continuousOn.integrableOn_compact hk
  have ig : IntegrableOn (pg P s t) (core s t) volume := hg.continuousOn.integrableOn_compact hk
  have iw : IntegrableOn (pw P s t) (core s t) volume := hw.continuousOn.integrableOn_compact hk
  calc
    unitM P s t = ∫ x in core s t, pv P s t x +
        (band s t \ cut s t).indicator (pg P s t) x +
        (strip s t).indicator (pw P s t) x :=
      setIntegral_congr_fun hk.measurableSet (fun _ hx => partition_point P hst hx)
    _ = _ := by
      rw [integral_add (f:=fun x => pv P s t x + (band s t \ cut s t).indicator (pg P s t) x) (iv.add (ig.indicator hm)) (iw.indicator hr),
        integral_add iv (ig.indicator hm),setIntegral_indicator hm,setIntegral_indicator hr,
        inter_eq_self_of_subset_right (strip_sub s t),
        inter_eq_self_of_subset_right (Set.sdiff_subset.trans (band_sub s t)),
        setIntegral_sdiff (show MeasurableSet (cut s t) from (compact_cell _ _ _).measurableSet) (ig.mono_set (band_sub s t)) (cut_sub s t)]

end Bgp212
end
end

section
noncomputable section
namespace Bgp212
open MeasureTheory Set
variable {n : ℕ}

def D : ℕ := 232792560
def deg (a : List ℕ) := (a.map Nat.succ).sum
def allowed (t : Term) : Prop := t.pow + deg t.shape ≤ 21
instance (t : Term) : Decidable (allowed t) := inferInstanceAs (Decidable (t.pow + deg t.shape ≤ 21))

lemma deg_member {a : List ℕ} {e : ℕ} (he : e ∈ a) : e+1 ≤ deg a := by
  induction a with
  | nil => simp at he
  | cons j a ih =>
    simp only [List.mem_cons] at he
    rw [deg,List.map_cons,List.sum_cons]
    rcases he with rfl|he
    · exact Nat.le_add_right _ _
    · exact (ih he).trans (Nat.le_add_left _ _)
lemma corpus_all : ∀ t ∈ corpus.flatten, allowed t := by
  let check := fun p : List Term => p.all (fun t => decide (allowed t))
  have h : corpus.all check = true := by decide +kernel
  intro t ht
  obtain ⟨p,hp,ht⟩ := List.mem_flatten.mp ht
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h p hp) t ht)

def betaZ (a r : ℕ) : ℕ := D / ((a+r+1)*fastChoose (a+r) r)
def powZ (e : ℕ) : ℕ := D / (e+1)
lemma beta_dvd {a r : ℕ} (h : a+r ≤ 21) : (a+r+1)*fastChoose (a+r) r ∣ D := by
  have hq : ∀ i j : Fin 22, i.val+j.val ≤ 21 →
      (i.val+j.val+1)*fastChoose (i.val+j.val) j.val ∣ D := by decide +kernel
  exact hq ⟨a,by omega⟩ ⟨r,by omega⟩ h
lemma pow_dvd {e : ℕ} (he : e ≤ 21) : e+1 ∣ D := by
  have hq : ∀ i : Fin 22, i.val+1 ∣ D := by decide +kernel
  exact hq ⟨e,by omega⟩
lemma betaZ_eq {a r : ℕ} (h : a+r ≤ 21) :
    (betaZ a r : ℝ) * ((a+r+1).factorial : ℝ) = (D : ℝ) * a.factorial * r.factorial := by
  have he : betaZ a r * ((a+r+1)*fastChoose (a+r) r) = D :=
    Nat.div_mul_cancel (beta_dvd h)
  have hf : (a+r+1)*fastChoose (a+r) r * a.factorial * r.factorial =
      (a+r+1).factorial := by
    have hq := Nat.choose_mul_factorial_mul_factorial (show r ≤ a+r by omega)
    rw [show a+r-r=a by omega] at hq
    rw [fastChoose,← Nat.choose_eq_descFactorial_div_factorial,Nat.factorial_succ,
      ← hq]
    ring
  have hh : betaZ a r * (a+r+1).factorial = D*a.factorial*r.factorial := by
    rw [← hf, ← mul_assoc, ← mul_assoc,he]
  exact_mod_cast hh
lemma powZ_eq {e : ℕ} (he : e ≤ 21) :
    (powZ e : ℝ) * ((e:ℝ)+1) = (D : ℝ) := by
  exact_mod_cast (Nat.div_mul_cancel (pow_dvd he))

def atom (V W : ℝ) (a r : ℕ) := ∫ y in (0:ℝ)..W, (V-y)^a * y^r
theorem atom_v (v : ℝ) {a r : ℕ} (h : a+r ≤ 21) :
    D * atom v v a r = betaZ a r * v^(a+r+1) := by
  have hz : atom v v a r = (a.factorial : ℝ) * r.factorial * Moments.dp (r+a+1) v := by
    rw [atom,← Moments.beta_dp,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    simp only [Moments.dp]
    have hr : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast r.factorial_pos.ne'
    have ha : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast a.factorial_pos.ne'
    field_simp
  rw [hz,add_comm r a,Moments.dp,← mul_assoc,← mul_assoc,← betaZ_eq h]
  have hp : ((a+r+1).factorial : ℝ) ≠ 0 := by exact_mod_cast (a+r+1).factorial_pos.ne'
  field_simp

theorem atom_g (v : ℝ) {a r : ℕ} (h : a+r ≤ 21) :
    D * atom v 82 a r =
    ∑ i ∈ Finset.range (a+1),
      (a.choose i : ℝ) * (-1)^i * 82^(r+i+1) * powZ (r+i) * v^(a-i) := by
  let f := fun i (y : ℝ) => (a.choose i : ℝ) * (-1)^i * v^(a-i) * y^(r+i)
  have he (y : ℝ) : (v-y)^a * y^r = ∑ i ∈ Finset.range (a+1), f i y := by
    rw [show v-y = -y + v by ring,add_pow,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by dsimp only [f]; rw [neg_pow,pow_add]; ring)
  unfold atom
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (show Continuous (f i) by unfold f; fun_prop).intervalIntegrable _ _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  unfold f
  rw [intervalIntegral.integral_const_mul,integral_pow, zero_pow (by omega : r+i+1 ≠ 0),sub_zero]
  have hh := Finset.mem_range.mp hi
  rw [← powZ_eq (by omega : r+i ≤ 21)]
  have hh' : ((↑(r+i) : ℝ)+1) ≠ 0 := by positivity
  field_simp

theorem atom_w (w z : ℝ) {a r : ℕ} (h : a+r ≤ 21) :
    D * atom (w+z) w a r =
      ∑ i ∈ Finset.range (a+1), (a.choose i : ℝ) * betaZ (a-i) r * w^(a-i+r+1) * z^i := by
  let f := fun i (y : ℝ) => ((a.choose i : ℝ) * z^i) * ((w-y)^(a-i) * y^r)
  have he (y : ℝ) : (w+z-y)^a * y^r = ∑ i ∈ Finset.range (a+1), f i y := by
    rw [show w+z-y = z + (w-y) by ring,add_pow,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by dsimp [f]; ring)
  unfold atom
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (show Continuous (f i) by unfold f; fun_prop).intervalIntegrable _ _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw [intervalIntegral.integral_const_mul,mul_left_comm]
  change _ * (D * atom w w (a-i) r) = _
  rw [atom_v w (by omega)]
  ring




end Bgp212
end
end

section
noncomputable section
namespace Bgp212Simplex
open MeasureTheory Set Bgp212
variable {n : ℕ}

lemma compact_rect (s : FinMask212 n) (c b : ℝ) : IsCompact (Bgp212.rect s c b) := by
  apply (compact_simplex n (c+b)).of_isClosed_subset
  · have h : IsClosed {x : V n | ∀ i, 0 ≤ x i} := by
      rw [ofPred_forall]
      exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    exact h.inter ((isClosed_le (mass_cont s) continuous_const).inter
      (isClosed_le (total_cont.sub (mass_cont s)) continuous_const))
  · rintro x ⟨h,hA,hB⟩
    refine ⟨h,show total x ≤ c + b from ?_⟩
    linarith

theorem merge_rect (s : FinMask212 n) (c b : ℝ) :
    (merge s) ⁻¹' Bgp212.rect s c b = simplex s.card c ×ˢ simplex sᶜ.card b := by
  ext z
  change ((∀ i, 0 ≤ merge s z i) ∧ mass s (merge s z) ≤ c ∧
    total (merge s z) - mass s (merge s z) ≤ b) ↔
    ((∀ i, 0 ≤ z.1 i) ∧ total z.1 ≤ c) ∧ ((∀ i, 0 ≤ z.2 i) ∧ total z.2 ≤ b)
  rw [nonneg_merge, total_merge, mass_merge, add_sub_cancel_left]
  tauto

theorem rect_split (s : FinMask212 n) (c b : ℝ) (f : V n → ℝ)
    (hf : IntegrableOn f (Bgp212.rect s c b)) :
    (∫ x in Bgp212.rect s c b, f x) =
      ∫ y in simplex s.card c, ∫ z in simplex sᶜ.card b, f (merge s (y,z)) := by
  have hp := merge_preserving s
  have hm := (merge s).measurableEmbedding
  have hgi := (hp.integrableOn_comp_preimage hm).2 hf
  rw [← hp.setIntegral_preimage_emb hm, merge_rect]
  rw [merge_rect] at hgi
  exact setIntegral_prod (μ:=volume) (ν:=volume) (f ∘ merge s) hgi

theorem lower_rect (s : FinMask212 n) (c b : ℝ) (k : Fin n → ℕ) (K : ℝ → ℝ → ℝ)
    (hK : Measurable (Function.uncurry K))
    (hi : IntegrableOn (fun x => mon k x * K (mass s x) (total x - mass s x)) (Bgp212.rect s c b)) :
    (∫ x in Bgp212.rect s c b, mon k x * K (mass s x) (total x - mass s x)) =
      block s k c (fun a => block sᶜ k b (K a)) := by
  let F := fun a => ∫ z in simplex sᶜ.card b, mon (k ∘ coord sᶜ) z * K a (total z)
  have hF : Measurable F := by
    have h : Measurable (fun w : ℝ × V sᶜ.card =>
        mon (k ∘ coord sᶜ) w.2 * K w.1 (total w.2)) :=
      ((mon_cont _).measurable.comp measurable_snd).mul
        (hK.comp (measurable_fst.prodMk (total_cont.measurable.comp measurable_snd)))
    exact (h.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (simplex sᶜ.card b))).measurable
  have he : F = (fun a => block sᶜ k b (K a)) := by
    funext a
    exact block_integral _ _ _ _ (hK.comp (measurable_const.prodMk measurable_id))
  rw [← he, ← block_integral s k _ F hF, rect_split s c b _ hi]
  apply integral_congr_ae
  filter_upwards with y
  simp only [mon_merge, total_merge, mass_merge, add_sub_cancel_left, mul_assoc]
  rw [integral_const_mul]

theorem lower_shifted_rect (s : FinMask212 n) (c b : ℝ) (g : V n) (p : Fin n → ℕ)
    (K : ℝ → ℝ → ℝ) (hK : Continuous (Function.uncurry K)) :
    (∫ x in Bgp212.rect s c b, mon p (x+g) * K (mass s x) (total x - mass s x)) =
    ∑ k ∈ powers p, coeff p g k * block s k c (fun a => block sᶜ k b (K a)) := by
  have hc (k : Fin n → ℕ) :
      IntegrableOn (fun x => mon k x * K (mass s x) (total x - mass s x)) (Bgp212.rect s c b) := by
    have h : Continuous (fun x => mon k x * K (mass s x) (total x - mass s x)) :=
      (mon_cont k).mul (hK.comp ((mass_cont s).prodMk (total_cont.sub (mass_cont s))))
    exact h.continuousOn.integrableOn_compact (compact_rect _ _ _)
  conv_lhs => simp only [mon_add, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun k _ => (hc k).const_mul (coeff p g k))]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_const_mul, lower_rect s _ _ k K hK.measurable (hc k)]

lemma block_const_mul (s : FinMask212 n) (k : Fin n → ℕ) (U c : ℝ) (f : ℝ → ℝ) :
    block s k U (fun a => c * f a) = c * block s k U f := by
  by_cases h : s.card = 0
  · simp only [block,h,ite_true]
    split <;> simp
  rw [block_of_pos s (Nat.pos_of_ne_zero h), block_of_pos s (Nat.pos_of_ne_zero h)]
  simp_rw [mul_left_comm _ c, integral_const_mul]

theorem lower_rect_product (s : FinMask212 n) (c b : ℝ) (g : V n) (p : Fin n → ℕ)
    (f h : ℝ → ℝ) (hf : Continuous f) (hh : Continuous h) :
    (∫ x in Bgp212.rect s c b, mon p (x+g) * (f (mass s x) * h (total x - mass s x))) =
      ∑ k ∈ powers p, coeff p g k * (block s k c f * block sᶜ k b h) := by
  rw [lower_shifted_rect s c b g p (fun a y => f a * h y)
    ((hf.comp continuous_fst).mul (hh.comp continuous_snd))]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [block_const_mul sᶜ]
  conv_lhs =>
    arg 2
    arg 4
    ext a
    rw [mul_comm]
  rw [block_const_mul, mul_comm (block sᶜ k b h)]

end Bgp212Simplex
end
end

section
noncomputable section
namespace Bgp212
open MeasureTheory Set
variable {n : ℕ}
inductive Mode where
  | full | fixed | wing
  deriving DecidableEq
structure BiTerm where
  p : ℕ
  q : ℕ
  shape : List ℕ
  coeff : ℤ

def BiTerm.eval (t : BiTerm) (x : V n) (w z : ℝ) :=
  (t.coeff : ℝ)*w^t.p*z^t.q*symm t.shape x
def run (p : List BiTerm) (x : V n) (w z : ℝ) :=
  (p.map (fun t => t.eval x w z)).sum
def slack0 (k : Mode) (w z : ℝ) : ℝ :=
  match k with | .full => w | .fixed => w | .wing => w+z
def stop (k : Mode) (w : ℝ) : ℝ :=
  match k with | .full => w | .fixed => 82 | .wing => w

def atomList (k : Mode) (a r : ℕ) (b : List ℕ) (c : ℤ) : List BiTerm :=
  match k with
  | .full => [⟨a+r+1,0,b,c * betaZ a r⟩]
  | .fixed => (List.range (a+1)).map (fun i =>
    ⟨a-i,0,b,c * fastChoose a i * (-1)^i * 82^(r+i+1) * powZ (r+i)⟩)
  | .wing => (List.range (a+1)).map (fun i =>
    ⟨a-i+r+1,i,b,c * fastChoose a i * betaZ (a-i) r⟩)

def compileTerm (k : Mode) (t : Term) : List BiTerm :=
  atomList k t.pow 0 t.shape t.coeff ++
  t.shape.dedup.flatMap (fun e => atomList k t.pow (e+1) (t.shape.erase e) t.coeff)
def compilePoly (k : Mode) (p : List Term) : List BiTerm := p.flatMap (compileTerm k)

lemma run_append (p q : List BiTerm) (x : V n) (w z : ℝ) :
    run (p++q) x w z = run p x w z + run q x w z := by simp [run]
lemma run_flatMap {α : Type*} (l : List α) (f : α → List BiTerm) (x : V n) (w z : ℝ) :
    run (l.flatMap f) x w z = (l.map (fun i => run (f i) x w z)).sum := by
  induction l with
  | nil => simp [run]
  | cons a l hl => simp only [List.flatMap_cons,run_append,hl,List.map_cons,List.sum_cons]
lemma run_range (a : ℕ) (f : ℕ → BiTerm) (x : V n) (w z : ℝ) :
    run ((List.range a).map f) x w z =
      ∑ i ∈ Finset.range a, (f i).eval x w z := by
  simp only [run,List.map_map,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
    Function.comp_def]

theorem atomList_correct (k : Mode) {a r : ℕ} (h : a+r ≤ 21) (b : List ℕ) (c : ℤ)
    (x : V n) (w z : ℝ) :
    run (atomList k a r b c) x w z =
      (c : ℝ) * (D * atom (slack0 k w z) (stop k w) a r) * symm b x := by
  cases k with
  | full =>
    rw [slack0,stop,atom_v w h]
    simp [run,atomList,BiTerm.eval,mul_assoc]
  | fixed =>
    rw [slack0,stop,atom_g w h,atomList,run_range,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [BiTerm.eval,fastChoose,← Nat.choose_eq_descFactorial_div_factorial]
    push_cast
    ring
  | wing =>
    rw [slack0,stop,atom_w w z h,atomList,run_range,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [BiTerm.eval,fastChoose,← Nat.choose_eq_descFactorial_div_factorial]
    push_cast
    ring

lemma run_compileTerm (k : Mode) (t : Term) (ht : allowed t) (x : V n) (w z : ℝ) :
    run (compileTerm k t) x w z =
      (t.coeff : ℝ) * D * (atom (slack0 k w z) (stop k w) t.pow 0 * symm t.shape x +
        ∑ e ∈ t.shape.toFinset, atom (slack0 k w z) (stop k w) t.pow (e+1) *
          symm (t.shape.erase e) x) := by
  unfold allowed at ht
  rw [compileTerm,run_append,run_flatMap,← List.sum_toFinset _ (List.nodup_dedup _),
    List.toFinset_dedup,atomList_correct k (by omega),mul_add,Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · ring
  · refine Finset.sum_congr rfl (fun e he => ?_)
    have h := deg_member (List.mem_toFinset.mp he)
    rw [atomList_correct k (by omega)]
    ring

lemma evU_primitive (t : Term) (x : V n) (w : ℝ) :
    (∫ y in (0:ℝ)..w, evalU t (append x y)) =
      (t.coeff : ℝ) * (atom (1325-total x) w t.pow 0 * symm t.shape x +
        ∑ e ∈ t.shape.toFinset, atom (1325-total x) w t.pow (e+1) *
          symm (t.shape.erase e) x) := by
  let r := 1325 - total x
  let f := fun e a (y:ℝ) => ((r-y)^t.pow * y^e) * symm a x
  have hf (e a) : Continuous (f e a) := by unfold f; fun_prop
  have he (y : ℝ) : evalU t (append x y) = (t.coeff : ℝ) * (f 0 t.shape y +
      ∑ e ∈ t.shape.toFinset, f (e+1) (t.shape.erase e) y) := by
    rw [evalU,total_append,symm_append,← sub_sub, mul_assoc,mul_add (b:=symm t.shape x),
      Finset.mul_sum]
    unfold f r
    simp only [pow_zero,mul_one,mul_assoc]
  simp_rw [he]
  have hi : Continuous (fun y => ∑ e ∈ t.shape.toFinset, f (e+1) (t.shape.erase e) y) :=
    continuous_finsetSum _ (fun e _ => hf _ _)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hf 0 t.shape).intervalIntegrable _ _) (hi.intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (fun e _ => (hf (e+1) (t.shape.erase e)).intervalIntegrable _ _)]
  simp only [f,intervalIntegral.integral_mul_const,atom,r]

theorem compileTerm_correct (k : Mode) (t : Term) (ht : allowed t) (x : V n)
    (w z : ℝ) (hx : slack0 k w z = 1325 - total x) :
    run (compileTerm k t) x w z =
      D * ∫ y in (0:ℝ)..stop k w, evalU t (append x y) := by
  rw [run_compileTerm k t ht, hx, evU_primitive]
  ring

lemma evalU_cont (t : Term) : Continuous (evalU (n:=n) t) := by
  exact (continuous_const.mul ((continuous_const.sub total_cont).pow _)).mul (symm_cont _)
lemma polyU_cont (p : List Term) : Continuous (polyU (n:=n) p) := by
  induction p with
  | nil => exact continuous_const
  | cons t p ih => exact (evalU_cont t).add ih
lemma polyU_flatten (ps : List (List Term)) (x : V n) :
    polyU ps.flatten x = blocksU ps x := by simp [polyU,blocksU,List.map_flatten,List.sum_flatten,Function.comp_def]

theorem compilePoly_correct (k : Mode) (p : List Term) (hp : ∀ t ∈ p, allowed t)
    (x : V n) (w z : ℝ) (hx : slack0 k w z = 1325 - total x) :
    run (compilePoly k p) x w z =
      D * ∫ y in (0:ℝ)..stop k w, polyU p (append x y) := by
  induction p with
  | nil => simp [run,compilePoly,polyU]
  | cons t p ih =>
    have hcont : Continuous (fun y => append x y) := continuous_append continuous_const continuous_id
    have he (y : ℝ) : polyU (t::p) (append x y) = evalU t (append x y) + polyU p (append x y) :=
      rfl
    have hlist : compilePoly k (t::p) = compileTerm k t ++ compilePoly k p := by
      simp only [compilePoly,List.flatMap_cons]
    simp_rw [he]
    rw [hlist,run_append,compileTerm_correct k t (hp t (by simp)) x w z hx,
      ih (fun j hj => hp j (List.mem_cons_of_mem _ hj)),
      intervalIntegral.integral_add (f:=fun y => evalU t (append x y)) (g:=fun y => polyU p (append x y)) (((evalU_cont t).comp hcont).intervalIntegrable _ _)
        (((polyU_cont p).comp hcont).intervalIntegrable _ _), mul_add]

end Bgp212
end
end

section
noncomputable section
namespace Bgp212Simplex
open MeasureTheory Set Bgp212
variable {n : ℕ}

/-- Exact monomial integral on a block. A negative bound gives an empty
domain, including for a block with no coordinates. -/
def blockValue (s : FinMask212 n) (k : Fin n → ℕ) (U : ℝ) (e : ℕ) : ℝ :=
  let d := s.card + (∑ i ∈ s, k i) + e
  if 0 ≤ U then (∏ i ∈ s, ((k i).factorial : ℝ)) * e.factorial * U^d / d.factorial
  else 0

lemma block_slack (s : FinMask212 n) (k : Fin n → ℕ) (U : ℝ) (e : ℕ) :
    block s k U (fun a => (U-a)^e) = blockValue s k U e := by
  rw [← block_integral s k U _ (by fun_prop)]
  by_cases h : 0 ≤ U
  · unfold total
    rw [simplex_moment _ _ U h]
    simp only [blockValue,h,ite_true,Function.comp_apply,sum_coord s k,
      prod_coord s (fun i => ((k i).factorial : ℝ))]
  · have he : simplex s.card U = ∅ := eq_empty_of_forall_notMem
      (fun x hx => h ((Finset.sum_nonneg fun i _ => hx.1 i).trans hx.2))
    simp [he,blockValue,h]

def offsetValue (s : FinMask212 n) (k : Fin n → ℕ) (U δ : ℝ) (e : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (e+1), ((e.choose i : ℝ) * δ^(e-i)) * blockValue s k U i

lemma block_offset (s : FinMask212 n) (k : Fin n → ℕ) (U δ : ℝ) (e : ℕ) :
    block s k U (fun a => (δ+U-a)^e) = offsetValue s k U δ e := by
  rw [← block_integral s k U _ (by fun_prop)]
  let q := k ∘ coord s
  have he (x : V s.card) :
      mon q x * (δ + U - total x)^e =
      ∑ i ∈ Finset.range (e+1), ((e.choose i : ℝ) * δ^(e-i)) *
        (mon q x * (U-total x)^i) := by
    rw [show δ + U - total x = U - total x + δ by ring, add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hi (i : ℕ) : IntegrableOn (fun x : V s.card => mon q x * (U-total x)^i)
      (simplex s.card U) := by
    have hc : Continuous (fun x : V s.card => mon q x * (U-total x)^i) :=
      (mon_cont q).mul ((continuous_const.sub total_cont).pow i)
    exact hc.continuousOn.integrableOn_compact (compact_simplex _ _)
  change (∫ x in simplex s.card U, mon q x * (δ + U - total x)^e) = _
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul ((e.choose i : ℝ) * δ^(e-i)))]
  unfold offsetValue
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, ← block_slack, ← block_integral s k U _ (by fun_prop)]

/-- Full rectangle correction on the literal SubM strip. -/
theorem lower_strip (s t : FinMask212 n) (p : Fin n → ℕ) (i j : ℕ) :
    (∫ x in Bgp212.strip s t, mon p (x + shiftU s t) *
      (wSlack s x ^ i * zSlack s t x ^ j)) =
    ∑ k ∈ powers p, coeff p (shiftU s t) k *
      (offsetValue s k (H (s.card+1)) 82 i *
        blockValue sᶜ k (roomU s t - 82 - H (s.card+1)) j) := by
  let A := H (s.card+1)
  let B' := roomU s t - 82 - A
  have h := lower_rect_product s A B' (shiftU s t) p
    (fun a => (82 + A - a)^i) (fun b => (B' - b)^j) (by fun_prop) (by fun_prop)
  simp_rw [block_offset,block_slack] at h
  exact h

/-- Common triangular term for unitI and all three triangular parts of unitM.
The upper bound R and the original slack budget roomU are kept separate. -/
theorem lower_unit_cell (s t : FinMask212 n) (C R : ℝ) (p : Fin n → ℕ) (e : ℕ) :
    (∫ x in cell s C R, mon p (x + shiftU s t) * vSlack s t x ^ e) =
    ∑ k ∈ powers p, coeff p (shiftU s t) k *
      block s k (min C R) (fun a => block sᶜ k (R-a)
        (fun b => (roomU s t - a - b)^e)) := by
  have h := lower_shifted_cell s C R (shiftU s t) p
    (fun a b => (roomU s t - a - b)^e) (by unfold Function.uncurry; fun_prop)
  have he (x : V n) : roomU s t - mass s x - (total x - mass s x) = vSlack s t x := by
    unfold vSlack; ring
  simp_rw [he] at h
  exact h

end Bgp212Simplex
end
end

section
/-! Eliminate every integral in the two-group reduction of a shifted monomial.
The complement is nonempty in the 44- and 45-dimensional applications. -/
noncomputable section
namespace Bgp212.Moments
open Set MeasureTheory Bgp212Simplex

def capCoeff (R cut C : ℝ) (p q e : ℕ) : ℝ :=
  wedgeCoeff R cut 0 p q e - wedgeCoeff R cut (max 0 C) p q e

lemma outer_tail (R cut a : ℝ) (p q e : ℕ) :
    (∫ A in Ioc a (R-cut), dp p A * line (R-A) cut q e) = wedgeCoeff R cut a p q e := by
  rw [wedgeCoeff]
  split
  next h => rw [← intervalIntegral.integral_of_le h.le, triangle_line]
  next h => simp [Ioc_eq_empty_of_le (le_of_not_gt h)]

lemma cap_integral (R cut C : ℝ) (p q e : ℕ) :
    (∫ A in Icc 0 (min C (R-cut)), dp p A * line (R-A) cut q e) = capCoeff R cut C p q e := by
  have hd : Ioc (0:ℝ) (min C (R-cut)) = Ioc 0 (R-cut) \ Ioc (max 0 C) (R-cut) := by
    ext x
    simp only [mem_Ioc, mem_sdiff, le_min_iff, max_lt_iff]
    grind
  have hs : Ioc (max 0 C) (R-cut) ⊆ Ioc 0 (R-cut) :=
    fun _ hx => ⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩
  have hc : Continuous (fun A => dp p A * line (R-A) cut q e) :=
    (dp_cont p).mul ((line_cont _ _ _).comp (continuous_const.sub continuous_id))
  rw [integral_Icc_eq_integral_Ioc,hd,
    setIntegral_sdiff measurableSet_Ioc
      ((hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self) hs,
    outer_tail, outer_tail,capCoeff]

variable {n : ℕ}
def deg (s : FinMask212 n) (k : Fin n → ℕ) : ℕ := s.card + (∑ i ∈ s, k i) - 1
def fac (s : FinMask212 n) (k : Fin n → ℕ) : ℝ := ∏ i ∈ s, ((k i).factorial : ℝ)

lemma block_dp (s : FinMask212 n) (hs : 0 < s.card) (k : Fin n → ℕ) (U : ℝ) (f : ℝ → ℝ) :
    block s k U f = fac s k * ∫ a in Icc 0 U, dp (deg s k) a * f a := by
  rw [block_of_pos s hs, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  simp only [groupDensity, dp, deg, fac, div_eq_mul_inv]
  ring

lemma block_line (s : FinMask212 n) (hs : 0 < s.card) (k : Fin n → ℕ) (R cut A : ℝ) (e : ℕ)
    (hA : A ≤ R-cut) :
    block s k (R-cut-A) (fun B => (R-A-B)^e) =
      fac s k * line (R-A) cut (deg s k) e := by
  rw [block_dp _ hs, line, show R-A-cut = R-cut-A by ring,
    intervalIntegral.integral_of_le (sub_nonneg.mpr hA), integral_Icc_eq_integral_Ioc]

def cellCoeff (s : FinMask212 n) (k : Fin n → ℕ) (R cut C : ℝ) (e : ℕ) : ℝ :=
  if s.card = 0 then
    if 0 ≤ min C (R-cut) then fac sᶜ k * atomCoeff R cut (deg sᶜ k) e else 0
  else fac s k * (fac sᶜ k * capCoeff R cut C (deg s k) (deg sᶜ k) e)

theorem block_triangle (s : FinMask212 n) (hu : s.card < n) (k : Fin n → ℕ) (R cut C : ℝ) (e : ℕ) :
    block s k (min C (R-cut)) (fun A => block sᶜ k (R-cut-A) (fun B => (R-A-B)^e)) =
      cellCoeff s k R cut C e := by
  have hc : 0 < sᶜ.card := by rw [Finset.card_compl,Fintype.card_fin]; omega
  by_cases hs : s.card = 0
  · rw [cellCoeff,ite_eq_left hs,block,ite_eq_left hs]
    split
    next h =>
      rw [block_line sᶜ hc k R cut 0 e (le_min_iff.mp h).2, sub_zero,line_eval]
    · rfl
  · rw [cellCoeff,ite_eq_right hs, block_dp s (Nat.pos_of_ne_zero hs), ← cap_integral,
      ← integral_const_mul (fac sᶜ k)]
    apply congrArg (fun t => fac s k * t)
    apply setIntegral_congr_fun measurableSet_Icc
    intro A hA
    dsimp only
    rw [block_line sᶜ hc k R cut A e (le_min_iff.mp hA.2).2, mul_left_comm]

/-- Formula for all translated monomials, including s = empty. -/
theorem shifted_triangle (s : FinMask212 n) (hu : s.card < n) (R cut C : ℝ)
    (g : V n) (p : Fin n → ℕ) (e : ℕ) :
    (∫ x in cell s C (R-cut), mon p (x+g) * (R-total x)^e) =
      ∑ k ∈ powers p, coeff p g k * cellCoeff s k R cut C e := by
  have hh : Continuous (Function.uncurry (fun A B : ℝ => (R-A-B)^e)) := by
    unfold Function.uncurry
    fun_prop
  have h := lower_shifted_cell s C (R-cut) g p (fun A B => (R-A-B)^e) hh
  have he (x : V n) : R - mass s x - (total x - mass s x) = R - total x := by ring
  simp only [he, block_triangle s hu] at h
  exact h

def bigCoeff (s : FinMask212 n) (k : Fin n → ℕ) (a g : ℝ) (m : ℕ) : ℝ :=
  if a < 0 then 0 else if s.card = 0 then (a+g)^m
    else fac s k * rectCoeff a g (deg s k) m

def tinyCoeff (s : FinMask212 n) (k : Fin n → ℕ) (b : ℝ) (j : ℕ) : ℝ :=
  fac s k * (if 0 < b then (j.factorial : ℝ) * dp (deg s k+j+1) b else 0)

lemma block_big (s : FinMask212 n) (k : Fin n → ℕ) (a g : ℝ) (m : ℕ) :
    block s k a (fun A => (a+g-A)^m) = bigCoeff s k a g m := by
  by_cases hs : s.card = 0
  · rw [bigCoeff,ite_eq_left hs,block,ite_eq_left hs]
    by_cases ha : a < 0
    · simp [ha,not_le.mpr ha]
    · simp [ha,le_of_not_gt ha]
  · rw [block_dp s (Nat.pos_of_ne_zero hs),rect_large_set,bigCoeff,ite_eq_right hs]
    split <;> simp

lemma block_tiny (s : FinMask212 n) (hs : 0 < s.card) (k : Fin n → ℕ) (b : ℝ) (j : ℕ) :
    block s k b (fun B => (b-B)^j) = tinyCoeff s k b j := by
  rw [block_dp s hs,rect_small_set,tinyCoeff]

theorem shifted_rectangle (s : FinMask212 n) (hu : s.card < n) (a g b : ℝ)
    (u : V n) (p : Fin n → ℕ) (m j : ℕ) :
    (∫ x in Bgp212.rect s a b, mon p (x+u) *
      ((a+g-mass s x)^m * (b-(total x-mass s x))^j)) =
    ∑ k ∈ powers p, coeff p u k * (bigCoeff s k a g m * tinyCoeff sᶜ k b j) := by
  have hc : 0 < sᶜ.card := by rw [Finset.card_compl,Fintype.card_fin]; omega
  have h := lower_rect_product s a b u p (fun A => (a+g-A)^m) (fun B => (b-B)^j)
    (by fun_prop) (by fun_prop)
  simp only [block_big,block_tiny sᶜ hc] at h
  exact h



end Bgp212.Moments
end
end

section
noncomputable section
namespace Bgp212
variable {n : ℕ}

def asBi (t : Term) : BiTerm := ⟨t.pow,0,t.shape,t.coeff⟩
def pair (a b : BiTerm) : List BiTerm :=
  (mmulSupport a.shape b.shape).toList.map (fun c =>
    ⟨a.p+b.p,a.q+b.q,c,a.coeff*b.coeff*mmulCoeff a.shape b.shape c⟩)
def times (p q : List BiTerm) : List BiTerm :=
  p.flatMap (fun a => q.flatMap (pair a))
def square (p : List BiTerm) := times p p
def minus (p q : List BiTerm) :=
  p ++ q.map (fun a => {a with coeff := -a.coeff})
def two (a : BiTerm) : List BiTerm := (List.range (a.p+1)).map (fun i =>
  ⟨i,a.p-i+a.q,a.shape,a.coeff*fastChoose a.p i⟩)
def splitSlack (p : List BiTerm) : List BiTerm := p.flatMap two

lemma eval_asBi (t : Term) (x : V n) (z : ℝ) :
    (asBi t).eval x (1325-total x) z = evalU t x := by simp [BiTerm.eval,asBi,evalU]
lemma run_asBi (p : List Term) (x : V n) (z : ℝ) :
    run (p.map asBi) x (1325-total x) z = polyU p x := by
  simp [run,polyU,Function.comp_def,eval_asBi]
lemma run_pair (a b : BiTerm) (x : V n) (w z : ℝ) :
    run (pair a b) x w z = a.eval x w z * b.eval x w z := by
  rw [pair,run,List.map_map,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  have he : a.eval x w z * b.eval x w z =
      ((a.coeff : ℝ)*b.coeff*w^(a.p+b.p)*z^(a.q+b.q)) * (symm a.shape x * symm b.shape x) := by
    simp only [BiTerm.eval,pow_add]
    ring
  rw [he, symm_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Function.comp_apply,BiTerm.eval,Int.cast_mul,Int.cast_natCast]
  ring
lemma run_times (p q : List BiTerm) (x : V n) (w z : ℝ) :
    run (times p q) x w z = run p x w z * run q x w z := by
  simp only [times,run_flatMap,run_pair,List.sum_map_mul_left,List.sum_map_mul_right]
  rfl
lemma run_square (p : List BiTerm) (x : V n) (w z : ℝ) :
    run (square p) x w z = run p x w z ^ 2 := by rw [square,run_times,sq]
lemma run_minus (p q : List BiTerm) (x : V n) (w z : ℝ) :
    run (minus p q) x w z = run p x w z - run q x w z := by
  rw [minus,run_append,sub_eq_add_neg]
  congr 1
  induction q with
  | nil => simp [run]
  | cons a q ih =>
    simp only [run,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    simp only [BiTerm.eval,Int.cast_neg,neg_mul,neg_add]
lemma run_two (a : BiTerm) (x : V n) (w z : ℝ) :
    run (two a) x w z = a.eval x (w+z) z := by
  rw [two,run_range,BiTerm.eval,add_pow,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [BiTerm.eval,fastChoose,← Nat.choose_eq_descFactorial_div_factorial,
    Int.cast_mul,Int.cast_natCast,pow_add]
  ring
lemma run_splitSlack (p : List BiTerm) (x : V n) (w z : ℝ) :
    run (splitSlack p) x w z = run p x (w+z) z := by
  simp only [splitSlack,run_flatMap,run_two]
  rfl

def deltaI (p : List Term) := square (p.map asBi)
def deltaV (p : List Term) := square (compilePoly .full p)
def deltaG (p : List Term) := minus (square (compilePoly .fixed p)) (deltaV p)
def deltaW (p : List Term) := minus (square (compilePoly .wing p)) (splitSlack (deltaV p))

def triEval (s t : FinMask212 n) (p : List BiTerm) (x : V n) :=
  run p (x + shiftU s t) (vSlack s t x) 1
def rectEval (s t : FinMask212 n) (p : List BiTerm) (x : V n) :=
  run p (x + shiftU s t) (wSlack s x) (zSlack s t x)

lemma slack_value {s t : FinMask212 n} (h : Disjoint s t) (x : V n) :
    vSlack s t x = 1325 - total (x + shiftU s t) := by
  rw [total_shiftU h,vSlack,roomU]
  ring

lemma deltaI_correct (p : List Term) {s t : FinMask212 n} (h : Disjoint s t) (x : V n) :
    triEval s t (deltaI p) x = polyU p (x + shiftU s t)^2 := by
  rw [triEval,deltaI,run_square,slack_value h,run_asBi]
lemma deltaV_aux (p : List Term) (hp : ∀ a ∈ p, allowed a)
    {s t : FinMask212 n} (h : Disjoint s t) (x : V n) (z : ℝ) :
    run (deltaV p) (x + shiftU s t) (vSlack s t x) z =
      (D:ℝ)^2 * pv (polyU p) s t x := by
  rw [deltaV,run_square,compilePoly_correct .full p hp _ (vSlack s t x) z (slack_value h x),mul_pow]
  rfl
lemma deltaV_correct (p : List Term) (hp : ∀ a ∈ p, allowed a)
    {s t : FinMask212 n} (h : Disjoint s t) (x : V n) :
    triEval s t (deltaV p) x = (D:ℝ)^2 * pv (polyU p) s t x := deltaV_aux p hp h x 1
lemma deltaG_correct (p : List Term) (hp : ∀ a ∈ p, allowed a)
    {s t : FinMask212 n} (h : Disjoint s t) (x : V n) :
    triEval s t (deltaG p) x = (D:ℝ)^2 * pg (polyU p) s t x := by
  rw [triEval,deltaG,run_minus,run_square,deltaV_aux p hp h x,
    compilePoly_correct .fixed p hp _ (vSlack s t x) 1 (slack_value h x),mul_pow,pg,mul_sub]
  rfl
lemma deltaW_correct (p : List Term) (hp : ∀ a ∈ p, allowed a)
    {s t : FinMask212 n} (h : Disjoint s t) (x : V n) :
    rectEval s t (deltaW p) x = (D:ℝ)^2 * pw (polyU p) s t x := by
  have he : slack0 .wing (wSlack s x) (zSlack s t x) = 1325 - total (x + shiftU s t) :=
    (slack_sum s t x).trans (slack_value h x)
  rw [rectEval,deltaW,run_minus,run_square,run_splitSlack,slack_sum,deltaV_aux p hp h x,
    compilePoly_correct .wing p hp _ _ _ he,mul_pow,pw,mul_sub]
  rfl




end Bgp212
end
end

section
noncomputable section
namespace Bgp212Simplex
open MeasureTheory Set Bgp212
variable {n : ℕ}

/-- Shifted symmetric basis in SubM's units. The last two parameters are
the exponent-minus-one shape and the ordinary slack exponent. -/
def triangleBasis (s t : FinMask212 n) (C cut : ℝ) (a : List ℕ) (e : ℕ) : ℝ :=
  ∑ p ∈ MonoSym.words n a, ∑ k ∈ powers p, coeff p (shiftU s t) k *
    Moments.cellCoeff s k (roomU s t) cut C e

/-- The analogous strip term, with independent powers of w and z. -/
def stripBasis (s t : FinMask212 n) (a : List ℕ) (i j : ℕ) : ℝ :=
  ∑ p ∈ MonoSym.words n a, ∑ k ∈ powers p, coeff p (shiftU s t) k *
    (offsetValue s k (H (s.card+1)) 82 i *
      blockValue sᶜ k (roomU s t - 82 - H (s.card+1)) j)

lemma symm_integral {S : Set (V n)} (hS : IsCompact S) (a : List ℕ)
    (g : V n) (f : V n → ℝ) (hf : Continuous f) :
    (∫ x in S, symm a (x+g) * f x) =
      ∑ p ∈ MonoSym.words n a, ∫ x in S, mon p (x+g) * f x := by
  simp only [MonoSym.symm_words,Finset.sum_mul]
  apply integral_finsetSum
  intro p _
  have hc : Continuous (fun x : V n => mon p (x+g) * f x) :=
    ((mon_cont p).comp (continuous_id.add continuous_const)).mul hf
  exact hc.continuousOn.integrableOn_compact hS

theorem symm_cell (s t : FinMask212 n) (hs : s.card < n) (C cut : ℝ) (a : List ℕ) (e : ℕ) :
    (∫ x in cell s C (roomU s t - cut), symm a (x + shiftU s t) * vSlack s t x ^ e) =
      triangleBasis s t C cut a e := by
  rw [symm_integral (compact_cell _ _ _) a _ (fun x => vSlack s t x ^ e)
    ((show Continuous (vSlack s t) from continuous_const.sub total_cont).pow _)]
  apply Finset.sum_congr rfl
  intro p _
  rw [lower_unit_cell]
  simp_rw [Moments.block_triangle s hs]

theorem symm_strip (s t : FinMask212 n) (a : List ℕ) (i j : ℕ) :
    (∫ x in Bgp212.strip s t, symm a (x + shiftU s t) *
      (wSlack s x ^ i * zSlack s t x ^ j)) = stripBasis s t a i j := by
  have hw : Continuous (wSlack s) := continuous_const.sub (mass_cont s)
  have hz : Continuous (zSlack s t) := continuous_const.sub (total_cont.sub (mass_cont s))
  rw [symm_integral (S:=Bgp212.strip s t) (compact_rect _ _ _) a _
    (fun x => wSlack s x ^ i * zSlack s t x ^ j) ((hw.pow i).mul (hz.pow j))]
  exact Finset.sum_congr rfl fun p _ => lower_strip s t p i j

theorem symm_I (s t : FinMask212 n) (hs : s.card < n) (a : List ℕ) (e : ℕ) :
    (∫ x in cell s (H s.card) (roomU s t), symm a (x + shiftU s t) * vSlack s t x ^ e) =
      triangleBasis s t (H s.card) 0 a e := by
  simpa only [sub_zero] using symm_cell s t hs (H s.card) 0 a e

theorem evalU_cell (s t : FinMask212 n) (hs : s.card < n) (hst : Disjoint s t)
    (C cut : ℝ) (u : Term) :
    (∫ x in cell s C (roomU s t - cut), evalU u (x + shiftU s t)) =
      (u.coeff : ℝ) * triangleBasis s t C cut u.shape u.pow := by
  rw [← symm_cell s t hs C cut, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have he : 1325 - total (x + shiftU s t) = vSlack s t x := by
    rw [total_shiftU hst, vSlack, roomU]
    ring
  rw [evalU, he]
  ring

end Bgp212Simplex
end
end

section
/-! End-to-end integer coefficients for translated monomials. The degree
hypothesis applies before expanding the translation. -/
noncomputable section
namespace Bgp212.Moments
open Set MeasureTheory Bgp212Simplex
variable {n : ℕ}

def facZ (s : FinMask212 n) (k : Fin n → ℕ) : ℤ := ∏ i ∈ s, ((k i).factorial : ℤ)
def shiftZ (p : Fin n → ℕ) (u : Fin n → ℤ) (k : Fin n → ℕ) : ℤ :=
  ∏ i, ((p i).choose (k i) : ℤ) * u i ^ (p i - k i)
lemma facZ_cast (s : FinMask212 n) (k : Fin n → ℕ) : (facZ s k : ℝ) = fac s k := by
  simp [facZ,fac]
lemma shiftZ_cast (p : Fin n → ℕ) (u : Fin n → ℤ) (k : Fin n → ℕ) :
    (shiftZ p u k : ℝ) = coeff p (fun i => (u i:ℝ)) k := by simp [shiftZ,coeff]

lemma degrees (s : FinMask212 n) (hu : s.card < n) {k p : Fin n → ℕ} (hk : k ∈ powers p) :
    deg sᶜ k + 1 ≤ n + ∑ i, p i ∧
    (0 < s.card → deg s k + deg sᶜ k + 2 ≤ n + ∑ i, p i) := by
  have hk' : ∀ i, k i ≤ p i := by
    simpa [powers,Fintype.mem_piFinset] using hk
  have hsum : (∑ i ∈ s, k i) + ∑ i ∈ sᶜ, k i ≤ ∑ i, p i := by
    rw [Finset.sum_add_sum_compl]
    exact Finset.sum_le_sum fun i _ => hk' i
  unfold deg
  rw [Finset.card_compl,Fintype.card_fin]
  omega

def blockZ (N : ℕ) (s : FinMask212 n) (k : Fin n → ℕ) (R cut C : ℤ) (e : ℕ) : ℤ :=
  if s.card = 0 then
    if 0 ≤ min C (R-cut) then facZ sᶜ k * atomZ N R cut (deg sᶜ k) e else 0
  else facZ s k * (facZ sᶜ k * (wedgeZ N R cut 0 (deg s k) (deg sᶜ k) e -
    wedgeZ N R cut (max 0 C) (deg s k) (deg sᶜ k) e))

lemma blockZ_cast (s : FinMask212 n) (hu : s.card < n) {k p : Fin n → ℕ} (hk : k ∈ powers p)
    (R cut C : ℤ) {e N : ℕ} (h : n + (∑ i, p i) + e ≤ N) :
    (blockZ N s k R cut C e : ℝ) = (N.factorial : ℝ) * cellCoeff s k R cut C e := by
  obtain ⟨hb,hab⟩ := degrees s hu hk
  by_cases h0 : s.card = 0
  · rw [blockZ,cellCoeff,ite_eq_left h0,ite_eq_left h0]
    have hc : (0:ℝ) ≤ min (C:ℝ) ((R:ℝ)-cut) ↔ 0 ≤ min C (R-cut) := by norm_cast
    simp only [hc]
    split
    · rw [Int.cast_mul,facZ_cast,atomZ_cast _ _ (by omega),mul_left_comm]
    · simp
  · have hd : deg s k + deg sᶜ k + e + 2 ≤ N := by specialize hab (by omega); omega
    rw [blockZ,cellCoeff,ite_eq_right h0,ite_eq_right h0,capCoeff,
      Int.cast_mul, Int.cast_mul, Int.cast_sub,facZ_cast,facZ_cast,
      wedgeZ_eval _ _ _ hd, wedgeZ_eval _ _ _ hd,triangle_set,triangle_set]
    rw [Int.cast_max,Int.cast_zero]
    ring

def triangleSumZ (N : ℕ) (s : FinMask212 n) (R cut C : ℤ) (u : Fin n → ℤ) (p : Fin n → ℕ) (e : ℕ) :=
  ∑ k ∈ powers p, shiftZ p u k * blockZ N s k R cut C e

theorem triangleSumZ_eval (s : FinMask212 n) (hu : s.card < n) (R cut C : ℤ)
    (u : Fin n → ℤ) (p : Fin n → ℕ) {e N : ℕ} (h : n + (∑ i, p i) + e ≤ N) :
    (triangleSumZ N s R cut C u p e : ℝ) = (N.factorial : ℝ) *
      ∫ x in cell s C ((R:ℝ)-cut), mon p (x + fun i => (u i:ℝ)) * ((R:ℝ)-total x)^e := by
  rw [shifted_triangle s hu,triangleSumZ,Int.cast_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Int.cast_mul,shiftZ_cast,blockZ_cast s hu hk R cut C h,mul_left_comm]

def bigZ (N : ℕ) (s : FinMask212 n) (k : Fin n → ℕ) (a g : ℤ) (m : ℕ) : ℤ :=
  if a < 0 then 0 else if s.card = 0 then (N.factorial:ℤ)*(a+g)^m
    else facZ s k * largeZ N a g (deg s k) m
def tinyZ (N : ℕ) (s : FinMask212 n) (k : Fin n → ℕ) (b : ℤ) (j : ℕ) : ℤ :=
  facZ s k * (if 0 < b then smallZ N b (deg s k) j else 0)

lemma bigZ_cast (s : FinMask212 n) (k : Fin n → ℕ) (a g : ℤ) {m N : ℕ}
    (h : 0 < s.card → deg s k + m + 1 ≤ N) :
    (bigZ N s k a g m : ℝ) = (N.factorial : ℝ) * bigCoeff s k a g m := by
  rw [bigZ,bigCoeff]
  simp only [Int.cast_lt_zero]
  split
  · simp
  split
  next => simp
  next h0 =>
    rw [Int.cast_mul,facZ_cast,largeZ_eval a g (h (by omega)),rect_large,mul_left_comm]

lemma tinyZ_cast (s : FinMask212 n) (k : Fin n → ℕ) (b : ℤ) {j N : ℕ}
    (h : deg s k + j + 1 ≤ N) :
    (tinyZ N s k b j : ℝ) = (N.factorial : ℝ) * tinyCoeff s k b j := by
  rw [tinyZ,tinyCoeff,Int.cast_mul,facZ_cast]
  simp only [Int.cast_pos]
  split
  · rw [smallZ_eval _ h,rect_small,mul_left_comm]
  · simp

def rectangleSumZ (N : ℕ) (s : FinMask212 n) (a g b : ℤ) (u : Fin n → ℤ)
    (p : Fin n → ℕ) (m j : ℕ) :=
  ∑ k ∈ powers p, shiftZ p u k * (bigZ N s k a g m * tinyZ N sᶜ k b j)

theorem rectangleSumZ_eval (s : FinMask212 n) (hu : s.card < n) (a g b : ℤ)
    (u : Fin n → ℤ) (p : Fin n → ℕ) {m j N : ℕ} (h : n + (∑ i, p i) + m + j ≤ N) :
    (rectangleSumZ N s a g b u p m j : ℝ) = (N.factorial : ℝ)^2 *
      ∫ x in Bgp212.rect s a b, mon p (x + fun i => (u i:ℝ)) *
        (((a:ℝ)+g-mass s x)^m * ((b:ℝ)-(total x-mass s x))^j) := by
  rw [shifted_rectangle s hu, rectangleSumZ,Int.cast_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hb,hab⟩ := degrees s hu hk
  rw [Int.cast_mul,Int.cast_mul,shiftZ_cast,bigZ_cast (N:=N) _ _ _ _ (by intro hs; specialize hab hs; omega),
    tinyZ_cast (N:=N) _ _ _ (by omega)]
  ring



end Bgp212.Moments
end
end

section
noncomputable section
namespace Bgp212
open MeasureTheory Set
variable {n : ℕ}
def base (n : ℕ) := Bgp212Simplex.simplex n marginal
def ambient (n : ℕ) := Bgp212Simplex.simplex n top
def freeQ (P : V (n+1) → ℝ) (x : V n) :=
  ∫ y in (0:ℝ)..(top-total x), P (append x y)
def Jfree (P : V (n+1) → ℝ) := ∫ x in base n, freeQ P x ^ 2
def Ifree (P : V (n+1) → ℝ) := ∫ x in ambient (n+1), P x ^ 2
def valid (x : V n) := (large x).card < 8 ∧ big x ≤ cap (large x).card
open Classical in
def loss (x : V n) : ℝ :=
  if valid x then (((large x).card:ℝ)+1)*(top-total x-width x) else 1
def Loss (P : V (n+1) → ℝ) := ∫ x in base n, loss x * freeQ P x ^ 2
open Classical in
def badShare (P : V (n+1) → ℝ) (z : V (n+1)) : ℝ :=
  if z ∉ T (n+1) ∧ gap < z (Fin.last n) then P z ^ 2 / (large z).card else 0
def lossDomain (s t : FinMask212 n) := {x | x ∈ base n ∧ s ⊆ large x ∧ t ⊆ large x}
def localLoss (s : FinMask212 n) (x : V n) : ℝ :=
  if s.card < 8 ∧ mass s x ≤ cap s.card then
    ((s.card:ℝ)+1)*(top-total x-wS s x) else 1
def lossCell (P : V (n+1) → ℝ) (s t : FinMask212 n) :=
  ∫ x in lossDomain s t, localLoss s x * freeQ P x ^ 2
end Bgp212
end
end

section
noncomputable section
namespace Bgp212
open MonoSym
variable {n : ℕ}

lemma deg_filter (l : List ℕ) : deg (l.filterMap digit) = l.sum := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    unfold deg at ih ⊢
    cases e <;> simp only [List.filterMap_cons,digit] <;> simp [ih]
lemma deg_word {p : Fin n → ℕ} {a : List ℕ} (hp : bag p = ↑a) :
    ∑ i, p i = deg a := by
  rw [← List.sum_ofFn,← deg_filter]
  exact ((Multiset.coe_eq_coe.mp hp).map Nat.succ).sum_eq
lemma deg_mmul {a b c : List ℕ} (hc : c ∈ mmulSupport a b) : deg c = deg a + deg b := by
  obtain ⟨m,_,hm⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨⟨u,v⟩,huv,rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
  rw [← deg_word (p:=u+v) (Multiset.sort_eq _ _).symm]
  simp only [Pi.add_apply,Finset.sum_add_distrib,deg_word (mem_words.mp hu),deg_word (mem_words.mp hv)]
lemma deg_erase {a : List ℕ} {e : ℕ} (h : e ∈ a) :
    deg a = e+1 + deg (a.erase e) :=
  ((List.perm_cons_erase h).map Nat.succ).sum_eq

def BiTerm.degree (a : BiTerm) := deg a.shape + a.p + a.q
def Small (p : List BiTerm) (d : ℕ) := ∀ a ∈ p, a.degree ≤ d

lemma degree_atomList (k : Mode) (a r : ℕ) (b : List ℕ) (c : ℤ) :
    Small (atomList k a r b c) (deg b + a+r+1) := by
  intro t ht
  cases k with
  | full =>
    rw [atomList,List.mem_singleton] at ht
    subst t
    simp only [BiTerm.degree]
    omega
  | fixed =>
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    simp only [BiTerm.degree]
    omega
  | wing =>
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    have := List.mem_range.mp hi
    simp only [BiTerm.degree]
    omega

lemma degree_compile (k : Mode) {p : List Term} (hp : ∀ a ∈ p, allowed a) :
    Small (compilePoly k p) 22 := by
  intro t ht
  obtain ⟨a,ha,ht⟩ := List.mem_flatMap.mp ht
  have h : a.pow + deg a.shape ≤ 21 := hp a ha
  rcases List.mem_append.mp ht with he | he
  · exact (degree_atomList _ _ _ _ _ t he).trans (by omega)
  · obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp he
    have := deg_erase (List.mem_dedup.mp hi)
    exact (degree_atomList _ _ _ _ _ t he).trans (by omega)

lemma degree_square {p : List BiTerm} {d : ℕ} (h : Small p d) : Small (square p) (d+d) := by
  intro t ht
  obtain ⟨a,ha,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨b,hb,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
  have hq := deg_mmul (Finset.mem_toList.mp hc)
  have ha' := h a ha
  have hb' := h b hb
  simp only [BiTerm.degree] at ha' hb' ⊢
  omega
lemma degree_minus {p q : List BiTerm} {d : ℕ} (hp : Small p d) (hq : Small q d) :
    Small (minus p q) d := by
  intro t ht
  rcases List.mem_append.mp ht with he|he
  · exact hp _ he
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    exact hq v hv
lemma degree_split {p : List BiTerm} {d : ℕ} (h : Small p d) : Small (splitSlack p) d := by
  intro t ht
  obtain ⟨a,ha,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  have hi' := List.mem_range.mp hi
  have ha' := h _ ha
  simp only [BiTerm.degree] at ha' ⊢
  omega
lemma degree_I {p : List Term} (hp : ∀ a ∈ p, allowed a) : Small (deltaI p) 42 := by
  apply degree_square (d:=21)
  intro t ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  simpa [BiTerm.degree,asBi,allowed,add_comm] using hp _ ha
lemma degree_V {p : List Term} (hp : ∀ a ∈ p, allowed a) : Small (deltaV p) 44 :=
  degree_square (degree_compile .full hp)
lemma degree_G {p : List Term} (hp : ∀ a ∈ p, allowed a) : Small (deltaG p) 44 :=
  degree_minus (degree_square (degree_compile .fixed hp)) (degree_V hp)
lemma degree_W {p : List Term} (hp : ∀ a ∈ p, allowed a) : Small (deltaW p) 44 :=
  degree_minus (degree_square (degree_compile .wing hp)) (degree_split (degree_V hp))


end Bgp212
end
end

section
noncomputable section
namespace Bgp212Simplex
open MeasureTheory Set Bgp212
variable {n : ℕ}

/-- Exact real linear forms. The second slack is 1 in the triangular cells. -/
def triangleForm (s t : FinMask212 n) (C cut : ℝ) (P : List BiTerm) : ℝ :=
  (P.map fun u => (u.coeff : ℝ) * triangleBasis s t C cut u.shape u.p).sum

def stripForm (s t : FinMask212 n) (P : List BiTerm) : ℝ :=
  (P.map fun u => (u.coeff : ℝ) * stripBasis s t u.shape u.p u.q).sum

lemma integral_sum_map {α : Type*} {S : Set (V n)} (hS : IsCompact S)
    (P : List α) (f : α → V n → ℝ) (hf : ∀ u, Continuous (f u)) (z : α → ℝ)
    (hz : ∀ u, (∫ x in S, f u x) = z u) :
    (∫ x in S, (P.map fun u => f u x).sum) = (P.map z).sum := by
  have hc (Q : List α) : Continuous (fun x => (Q.map fun u => f u x).sum) := by
    induction Q with
    | nil => exact continuous_const
    | cons u Q ih => exact (hf u).add ih
  induction P with
  | nil => simp
  | cons u P ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [integral_add ((hf u).continuousOn.integrableOn_compact hS)
      ((hc P).continuousOn.integrableOn_compact hS),hz,ih]

lemma continuous_bi (u : BiTerm) (g : V n) {w z : V n → ℝ}
    (hw : Continuous w) (hz : Continuous z) :
    Continuous (fun x => u.eval (x+g) (w x) (z x)) :=
  ((continuous_const.mul (hw.pow u.p)).mul (hz.pow u.q)).mul
    ((symm_cont _).comp (continuous_id.add continuous_const))

theorem triEval_integral (s t : FinMask212 n) (hs : s.card < n) (C cut : ℝ) (P : List BiTerm) :
    (∫ x in cell s C (roomU s t - cut), triEval s t P x) = triangleForm s t C cut P := by
  have hv : Continuous (vSlack s t) := continuous_const.sub total_cont
  refine integral_sum_map (compact_cell _ _ _) P
    (fun u x => u.eval (x+shiftU s t) (vSlack s t x) 1)
    (fun u => continuous_bi u _ hv continuous_const)
    (fun u => (u.coeff : ℝ) * triangleBasis s t C cut u.shape u.p) ?_
  intro u
  rw [← symm_cell s t hs C cut, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [BiTerm.eval,one_pow,mul_one]
  ring

theorem rectEval_integral (s t : FinMask212 n) (P : List BiTerm) :
    (∫ x in Bgp212.strip s t, rectEval s t P x) = stripForm s t P := by
  have hw : Continuous (wSlack s) := continuous_const.sub (mass_cont s)
  have hz : Continuous (zSlack s t) := continuous_const.sub (total_cont.sub (mass_cont s))
  refine integral_sum_map (S := Bgp212.strip s t) (compact_rect _ _ _) P
    (fun u x => u.eval (x+shiftU s t) (wSlack s x) (zSlack s t x))
    (fun u => continuous_bi u _ hw hz)
    (fun u => (u.coeff : ℝ) * stripBasis s t u.shape u.p u.q) ?_
  intro u
  rw [← symm_strip s t, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [BiTerm.eval]
  ring

theorem unitI_form (s t : FinMask212 n) (hs : s.card < n) (hst : Disjoint s t) (P : List Term) :
    unitI (polyU P) s t = triangleForm s t (H s.card) 0 (deltaI P) := by
  rw [← triEval_integral s t hs,sub_zero]
  simp_rw [deltaI_correct P hst]
  rfl

def marginalForm (s t : FinMask212 n) (P : List Term) : ℝ :=
    triangleForm s t (H s.card) 80 (deltaV P) +
    (triangleForm s t (H s.card) 82 (deltaG P) -
      triangleForm s t (H (s.card+1)) 82 (deltaG P)) +
    stripForm s t (deltaW P)

theorem unitM_form (s t : FinMask212 n) (hs : s.card < n) (hst : Disjoint s t)
    (P : List Term) (hp : ∀ a ∈ P, allowed a) :
    (Bgp212.D : ℝ)^2 * unitM (polyU P) s t = marginalForm s t P := by
  rw [unitM_partition (polyU_cont P) hst, marginalForm,
    ← triEval_integral s t hs, ← triEval_integral s t hs, ← triEval_integral s t hs,
    ← rectEval_integral]
  simp_rw [deltaV_correct P hp hst, deltaG_correct P hp hst, deltaW_correct P hp hst,
    integral_const_mul]
  unfold Bgp212.core band cut
  ring

end Bgp212Simplex
end
end

section
/-! Evaluation against SubM's unit coordinates and slack functions.
Triangle offsets are 0, 80 and 82. The cap index is s.card or s.card+1. -/
noncomputable section
namespace Bgp212.Moments
open Set MeasureTheory Bgp212Simplex
variable {n : ℕ}

def roomZ (s t : FinMask212 n) : ℤ := 1325 - ((s.card:ℤ) + t.card)*82
def uZ (s t : FinMask212 n) (i : Fin n) : ℤ := if i ∈ s ∪ t then 82 else 0
def capZ (k : ℕ) : ℤ :=
  if k = 0 then 0 else if k = 1 then 777 else if k = 2 then 794
  else if k = 3 then 875 else if k = 4 then 917 else if k = 5 then 953
  else if k = 6 then 983 else if k = 7 then 1016 else if k = 8 then 1042
  else if k = 9 then 1063 else 1081
def HZ (k : ℕ) : ℤ := capZ k - (k:ℤ)*82

lemma HZ_cast (k : ℕ) : (HZ k : ℝ) = H k := by
  have h : (capZ k : ℝ) = L k := by
    unfold capZ L cap
    split_ifs <;> norm_num
  simp [HZ,h,H]
lemma roomZ_cast (s t : FinMask212 n) : (roomZ s t : ℝ) = roomU s t := by
  simp [roomZ,roomU]
lemma uZ_cast (s t : FinMask212 n) : (fun i => (uZ s t i : ℝ)) = shiftU s t := by
  ext i
  by_cases hi : i ∈ s ∪ t <;> simp only [uZ,shiftU,hi,ite_true,ite_false] <;> norm_num

def unitTriZ (N : ℕ) (s t : FinMask212 n) (c : ℕ) (d : ℤ) (p : Fin n → ℕ) (e : ℕ) : ℤ :=
  triangleSumZ N s (roomZ s t) d (HZ c) (uZ s t) p e
def unitStripZ (N : ℕ) (s t : FinMask212 n) (p : Fin n → ℕ) (m j : ℕ) : ℤ :=
  rectangleSumZ N s (HZ (s.card+1)) 82 (roomZ s t - 82 - HZ (s.card+1)) (uZ s t) p m j

theorem unitTriZ_eval (s t : FinMask212 n) (hu : s.card < n) (c : ℕ) (d : ℤ) (p : Fin n → ℕ)
    {e N : ℕ} (h : n + (∑ i, p i) + e ≤ N) :
    (unitTriZ N s t c d p e : ℝ) = (N.factorial : ℝ) *
      ∫ x in cell s (H c) (roomU s t - d), mon p (x+shiftU s t) * vSlack s t x ^ e := by
  rw [unitTriZ,triangleSumZ_eval _ hu _ _ _ _ _ h,HZ_cast,roomZ_cast,uZ_cast]
  rfl

theorem unitStripZ_eval (s t : FinMask212 n) (hu : s.card < n) (p : Fin n → ℕ)
    {m j N : ℕ} (h : n + (∑ i, p i) + m + j ≤ N) :
    (unitStripZ N s t p m j : ℝ) = (N.factorial : ℝ)^2 *
      ∫ x in strip s t, mon p (x+shiftU s t) * (wSlack s x ^ m * zSlack s t x ^ j) := by
  rw [unitStripZ,rectangleSumZ_eval _ hu _ _ _ _ _ h]
  simp only [Int.cast_sub, Int.cast_ofNat, HZ_cast, roomZ_cast, uZ_cast, wSlack,zSlack,strip, add_comm (H (s.card+1)) 82]

variable {ι : Type*}
lemma eval_sum (D : Set (V n)) (hD : IsCompact D) (w : ℝ) (S : Finset ι)
    (c z : ι → ℤ) (f : ι → V n → ℝ) (hf : ∀ i, Continuous (f i))
    (he : ∀ i ∈ S, (z i:ℝ) = w * ∫ x in D, f i x) :
    ((∑ i ∈ S, c i * z i : ℤ) : ℝ) =
      w * ∫ x in D, ∑ i ∈ S, (c i : ℝ) * f i x := by
  rw [Int.cast_sum, integral_finsetSum S (fun i _ =>
    ((hf i).continuousOn.integrableOn_compact hD).const_mul (c i:ℝ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Int.cast_mul,he i hi,integral_const_mul,mul_left_comm]

theorem sum_unit_triangle (s t : FinMask212 n) (hu : s.card < n) (c : ℕ) (d : ℤ)
    (S : Finset ι) (w : ι → ℤ) (p : ι → Fin n → ℕ) (e : ι → ℕ)
    {N : ℕ} (h : ∀ i ∈ S, n + (∑ j, p i j) + e i ≤ N) :
    ((∑ i ∈ S, w i * unitTriZ N s t c d (p i) (e i) : ℤ) : ℝ) = (N.factorial : ℝ) *
      ∫ x in cell s (H c) (roomU s t - d),
        ∑ i ∈ S, (w i:ℝ) * (mon (p i) (x+shiftU s t) * vSlack s t x ^ e i) := by
  apply eval_sum _ (compact_cell _ _ _) _ S w (fun i => unitTriZ N s t c d (p i) (e i))
    (fun i x => mon (p i) (x+shiftU s t) * vSlack s t x ^ e i)
  · intro i
    exact ((mon_cont _).comp (continuous_id.add continuous_const)).mul
      ((continuous_const.sub total_cont).pow _)
  · exact fun i hi => unitTriZ_eval s t hu c d (p i) (h i hi)

theorem sum_unit_strip (s t : FinMask212 n) (hu : s.card < n) (S : Finset ι) (w : ι → ℤ)
    (p : ι → Fin n → ℕ) (m j : ι → ℕ)
    {N : ℕ} (h : ∀ i ∈ S, n + (∑ l, p i l) + m i + j i ≤ N) :
    ((∑ i ∈ S, w i * unitStripZ N s t (p i) (m i) (j i) : ℤ) : ℝ) = (N.factorial : ℝ)^2 *
      ∫ x in strip s t, ∑ i ∈ S, (w i:ℝ) *
        (mon (p i) (x+shiftU s t) * (wSlack s x ^ m i * zSlack s t x ^ j i)) := by
  apply eval_sum _ (compact_rect _ _ _) _ S w (fun i => unitStripZ N s t (p i) (m i) (j i))
    (fun i x => mon (p i) (x+shiftU s t) * (wSlack s x ^ m i * zSlack s t x ^ j i))
  · intro i
    have hw : Continuous (wSlack s) := continuous_const.sub (mass_cont s)
    have hz : Continuous (zSlack s t) := continuous_const.sub (total_cont.sub (mass_cont s))
    exact ((mon_cont _).comp (continuous_id.add continuous_const)).mul ((hw.pow _).mul (hz.pow _))
  · exact fun i hi => unitStripZ_eval s t hu (p i) (h i hi)





end Bgp212.Moments
end
end

section
noncomputable section
namespace Bgp212Simplex
open MeasureTheory Set Bgp212
variable {n : ℕ}

/-- Turn each B2 row into weighted moments at its stored indices. -/
def rowSum (r : B2.Row) (F : List ℕ → ℕ → ℝ) : ℝ :=
  (r.2.map fun u => (u.2 : ℝ) * F r.1 u.1).sum

def squareKey (u : BiTerm) := (u.shape,u.p,u.coeff)
def wingKey (u : BiTerm) := (u.shape,64 * u.p + u.q,u.coeff)

def rowKeys (r : B2.Row) := r.2.map (fun z => (r.1,z.1,z.2))

lemma rows_perm (P : List BiTerm) (rs : List B2.Row)
    (key : BiTerm → List ℕ × ℕ × ℤ) (F : List ℕ → ℕ → ℝ)
    (h : (P.map key).Perm (rs.flatMap rowKeys)) :
    (P.map fun u => ((key u).2.2:ℝ) * F (key u).1 (key u).2.1).sum =
      (rs.map fun r => rowSum r F).sum := by
  let f := fun z : List ℕ × ℕ × ℤ => (z.2.2:ℝ) * F z.1 z.2.1
  have e := (h.map f).sum_eq
  rw [List.map_map,List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map] at e
  simpa only [Function.comp_def,rowKeys,List.map_map,f,rowSum] using e

theorem tri_rows (s t : FinMask212 n) (hs : s.card < n) (C cut : ℝ) (P : List BiTerm)
    (rs : List B2.Row) (h : (P.map squareKey).Perm (rs.flatMap rowKeys)) :
    (∫ x in cell s C (roomU s t - cut), triEval s t P x) =
    (rs.map fun r => rowSum r (triangleBasis s t C cut)).sum := by
  rw [triEval_integral s t hs]
  exact rows_perm P rs squareKey (triangleBasis s t C cut) h

theorem strip_rows (s t : FinMask212 n) (P : List BiTerm)
    (hq : ∀ u ∈ P, u.q < 64)
    (rs : List B2.Row) (h : (P.map wingKey).Perm (rs.flatMap rowKeys)) :
    (∫ x in Bgp212.strip s t, rectEval s t P x) =
    (rs.map fun r => rowSum r (fun a l => stripBasis s t a (l/64) (l % 64))).sum := by
  rw [rectEval_integral, ← rows_perm P rs wingKey _ h]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro u hu
  have h1 : (64 * u.p + u.q) / 64 = u.p := by have := hq u hu; omega
  have h2 : (64 * u.p + u.q) % 64 = u.q := by have := hq u hu; omega
  simp only [wingKey,h1,h2]

theorem expand_row (s t : FinMask212 n) (hs : s.card < n) (hst : Disjoint s t)
    (C cut : ℝ) (r : B2.Row) :
    (∫ x in cell s C (roomU s t - cut), polyU (B2.expand r) (x + shiftU s t)) =
      rowSum r (triangleBasis s t C cut) := by
  have h := integral_sum_map (compact_cell s C (roomU s t - cut)) (B2.expand r)
    (fun u x => evalU u (x + shiftU s t))
    (fun u => (evalU_cont u).comp (continuous_id.add continuous_const))
    (fun u => (u.coeff:ℝ) * triangleBasis s t C cut u.shape u.pow)
    (evalU_cell s t hs hst C cut)
  simpa only [B2.expand,List.map_map,Function.comp_def,rowSum,polyU] using h

theorem expand_rows (s t : FinMask212 n) (hs : s.card < n) (hst : Disjoint s t)
    (C cut : ℝ) (rs : List B2.Row) :
    (∫ x in cell s C (roomU s t - cut), polyU (rs.flatMap B2.expand) (x + shiftU s t)) =
      (rs.map fun r => rowSum r (triangleBasis s t C cut)).sum := by
  have h := integral_sum_map (compact_cell s C (roomU s t - cut)) rs
    (fun r x => polyU (B2.expand r) (x + shiftU s t))
    (fun r => (polyU_cont _).comp (continuous_id.add continuous_const))
    (fun r => rowSum r (triangleBasis s t C cut)) (expand_row s t hs hst C cut)
  simp only [polyU,List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_map,
    Function.comp_def] at h ⊢
  exact h

end Bgp212Simplex
end
end

section
noncomputable section
namespace Bgp212
open MeasureTheory Set
open Bgp212Simplex (cell compact_cell compact_rect symm_integral)
open MonoSym (words mem_words)
variable {n : ℕ}

def triTermZ (s t : FinMask212 n) (c : ℕ) (d : ℤ) (a : BiTerm) : ℤ :=
  a.coeff * ∑ p ∈ words n a.shape, Moments.unitTriZ 90 s t c d p a.p
def rectTermZ (s t : FinMask212 n) (a : BiTerm) : ℤ :=
  a.coeff * ∑ p ∈ words n a.shape, Moments.unitStripZ 90 s t p a.p a.q
def foldTri (s t : FinMask212 n) (c : ℕ) (d : ℤ) (l : List BiTerm) : ℤ :=
  (l.map (triTermZ s t c d)).sum
def foldRect (s t : FinMask212 n) (l : List BiTerm) : ℤ := (l.map (rectTermZ s t)).sum
def f90 : ℝ := (90 : ℕ).factorial

lemma triTermZ_eval (s t : FinMask212 n) (hs : s.card < n) (c : ℕ) (d : ℤ)
    (a : BiTerm) (ha : n + a.degree ≤ 90) :
    (triTermZ s t c d a : ℝ) = f90 *
      ∫ x in cell s (H c) (roomU s t - d),
         a.eval (x + shiftU s t) (vSlack s t x) 1 := by
  have he (x : V n) : a.eval (x + shiftU s t) (vSlack s t x) 1 =
      (a.coeff : ℝ)*(symm a.shape (x + shiftU s t) * vSlack s t x ^ a.p) := by
    simp only [BiTerm.eval,one_pow]; ring
  simp_rw [he]
  rw [triTermZ,Int.cast_mul,Int.cast_sum,integral_const_mul,
    symm_integral (compact_cell _ _ _) a.shape _ (fun x => vSlack s t x ^ a.p)
      ((show Continuous (vSlack s t) from continuous_const.sub total_cont).pow _),
    mul_left_comm f90]
  apply congrArg ((a.coeff : ℝ) * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := deg_word (mem_words.mp hp)
  unfold BiTerm.degree at ha
  exact Moments.unitTriZ_eval s t hs c d p (N:=90) (e:=a.p) (by omega)

lemma rectTermZ_eval (s t : FinMask212 n) (hs : s.card < n) (a : BiTerm) (ha : n + a.degree ≤ 90) :
    (rectTermZ s t a : ℝ) = f90^2 *
      ∫ x in strip s t, a.eval (x + shiftU s t) (wSlack s x) (zSlack s t x) := by
  have he (x : V n) : a.eval (x + shiftU s t) (wSlack s x) (zSlack s t x) =
      (a.coeff : ℝ)*(symm a.shape (x + shiftU s t) *
         (wSlack s x ^ a.p * zSlack s t x ^ a.q)) := by
    unfold BiTerm.eval; ring
  have hw : Continuous (wSlack s) := continuous_const.sub (mass_cont s)
  have hz : Continuous (zSlack s t) := continuous_const.sub (total_cont.sub (mass_cont s))
  simp_rw [he]
  rw [rectTermZ,Int.cast_mul,Int.cast_sum,integral_const_mul,
    symm_integral (S:=strip s t) (compact_rect _ _ _) a.shape _
      (fun x => wSlack s x ^ a.p * zSlack s t x ^ a.q) ((hw.pow _).mul (hz.pow _)),
    mul_left_comm (f90^2)]
  apply congrArg ((a.coeff : ℝ) * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := deg_word (mem_words.mp hp)
  unfold BiTerm.degree at ha
  exact Moments.unitStripZ_eval s t hs p (N:=90) (m:=a.p) (j:=a.q) (by omega)

lemma BiTerm.eval_cont (a : BiTerm) (g : V n) {w z : V n → ℝ}
    (hw : Continuous w) (hz : Continuous z) :
    Continuous (fun x => a.eval (x+g) (w x) (z x)) :=
  ((continuous_const.mul (hw.pow _)).mul (hz.pow _)).mul
    ((symm_cont _).comp (continuous_id.add continuous_const))
lemma run_cont (l : List BiTerm) (g : V n) {w z : V n → ℝ}
    (hw : Continuous w) (hz : Continuous z) :
    Continuous (fun x => run l (x+g) (w x) (z x)) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact (a.eval_cont g hw hz).add ih

lemma fold_eval {S : Set (V n)} (hk : IsCompact S) (g : V n) {w z : V n → ℝ}
    (hw : Continuous w) (hz : Continuous z) (u : BiTerm → ℤ) (f : ℝ)
    (he : ∀ a : BiTerm, n + a.degree ≤ 90 →
      (u a : ℝ) = f * ∫ x in S, a.eval (x+g) (w x) (z x))
    (l : List BiTerm) {d : ℕ} (hl : Small l d) (hd : n+d ≤ 90) :
    ((l.map u).sum : ℤ) = f * ∫ x in S, run l (x+g) (w x) (z x) := by
  induction l with
  | nil => simp [run]
  | cons a l ih =>
    have ha := hl a (by simp)
    have ht : Small l d := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have he' (x : V n) : run (a::l) (x+g) (w x) (z x) =
      a.eval (x+g) (w x) (z x) + run l (x+g) (w x) (z x) := rfl
    simp_rw [he']
    rw [List.map_cons,List.sum_cons,Int.cast_add,he a (by omega), ih ht,
      integral_add ((a.eval_cont g hw hz).continuousOn.integrableOn_compact hk)
        ((run_cont l g hw hz).continuousOn.integrableOn_compact hk),mul_add]

theorem foldTri_eval (s t : FinMask212 n) (hs : s.card < n) (c : ℕ) (d : ℤ)
    {l : List BiTerm} {k : ℕ} (hl : Small l k) (hk : n+k ≤ 90) :
    (foldTri s t c d l : ℝ) = f90 *
      ∫ x in cell s (H c) (roomU s t - d), triEval s t l x :=
  fold_eval (compact_cell _ _ _) (shiftU s t)
    (show Continuous (vSlack s t) from continuous_const.sub total_cont)
    continuous_const _ _ (triTermZ_eval s t hs c d) _ hl hk

theorem foldRect_eval (s t : FinMask212 n) (hs : s.card < n)
    {l : List BiTerm} {k : ℕ} (hl : Small l k) (hk : n+k ≤ 90) :
    (foldRect s t l : ℝ) = f90^2 * ∫ x in strip s t, rectEval s t l x :=
  fold_eval (S:=strip s t) (compact_rect _ _ _) (shiftU s t)
    (show Continuous (wSlack s) from continuous_const.sub (mass_cont s))
    (show Continuous (zSlack s t) from continuous_const.sub (total_cont.sub (mass_cont s)))
    _ _ (rectTermZ_eval s t hs) _ hl hk



end Bgp212
end
end

section
noncomputable section
namespace Bgp212
open MeasureTheory Set
open Bgp212Simplex (cell)
variable {n : ℕ}

/-- Signed multiplicities are applied by tally after these integer expressions. -/
def integerI (s t : FinMask212 n) (p : List Term) : ℤ :=
  foldTri s t s.card 0 (deltaI p)
def integerM (s t : FinMask212 n) (p : List Term) : ℤ :=
  ((90 : ℕ).factorial : ℤ) * (foldTri s t s.card 80 (deltaV p) +
    (foldTri s t s.card 82 (deltaG p) - foldTri s t (s.card+1) 82 (deltaG p))) +
    foldRect s t (deltaW p)

theorem integerI_eval (hn : n+42 ≤ 90) (s t : FinMask212 n) (hs : s.card < n) (hst : Disjoint s t)
    (p : List Term) (hp : ∀ a ∈ p, allowed a) :
    (integerI s t p : ℝ) = f90 * unitI (polyU p) s t := by
  rw [integerI,foldTri_eval s t hs _ _ (degree_I hp) hn]
  simp only [Int.cast_zero,sub_zero,deltaI_correct p hst,unitI]

theorem integerM_eval (hn : n+44 ≤ 90) (s t : FinMask212 n) (hs : s.card < n) (hst : Disjoint s t)
    (p : List Term) (hp : ∀ a ∈ p, allowed a) :
    (integerM s t p : ℝ) = (f90^2 * (D:ℝ)^2) * unitM (polyU p) s t := by
  rw [integerM,Int.cast_add,Int.cast_mul,Int.cast_add,Int.cast_sub,
      foldTri_eval s t hs _ _ (degree_V hp) hn,
      foldTri_eval s t hs _ _ (degree_G hp) hn,
      foldTri_eval s t hs _ _ (degree_G hp) hn,
      foldRect_eval s t hs (degree_W hp) hn,
      unitM_partition (polyU_cont p) hst]
  simp only [Int.cast_ofNat, Int.cast_natCast, deltaV_correct p hp hst,
    deltaG_correct p hp hst, deltaW_correct p hp hst, integral_const_mul, core,band,cut,f90]
  ring

def ithI (a b : ℕ) : ℤ := integerI (head 45 a) (tail 45 a b) corpus.flatten
def ithM (a b : ℕ) : ℤ := integerM (head 44 a) (tail 44 a b) corpus.flatten

theorem ithI_eval {a : ℕ} (ha : a < 14) (b : ℕ) :
    (ithI a b : ℝ) = f90 * unitI (blocksU corpus) (head 45 a) (tail 45 a b) := by
  have hs : (head 45 a).card < 45 := by rw [head_card (by omega)]; omega
  rw [ithI,integerI_eval (by decide) _ _ hs (head_disj ..) _ corpus_all,
    show polyU (n:=45) corpus.flatten = blocksU corpus from funext (polyU_flatten corpus)]

theorem ithM_eval {a : ℕ} (ha : a < 14) (b : ℕ) :
    (ithM a b : ℝ) = (f90^2 * (D:ℝ)^2) *
      unitM (blocksU corpus) (head 44 a) (tail 44 a b) := by
  have hs : (head 44 a).card < 44 := by rw [head_card (by omega)]; omega
  rw [ithM,integerM_eval (by decide) _ _ hs (head_disj ..) _ corpus_all]
  exact congrArg (fun p : V (44+1) → ℝ => (f90^2 * (D:ℝ)^2) * unitM p (head 44 a) (tail 44 a b))
    (funext (polyU_flatten corpus))
end Bgp212
end
end

section
namespace Bgp212Simplex
open Bgp212
variable {n : ℕ}

/-- Reference grouping of signed coefficients. One row per shape, one entry
per index. A cancellation may leave an entry of weight zero. -/
def addIndex (i : ℕ) (z : ℤ) : B2.Series → B2.Series
  | [] => [(i,z)]
  | u :: us => if i = u.1 then (i,z+u.2) :: us else u :: addIndex i z us

def addRow (a : List ℕ) (i : ℕ) (z : ℤ) : List B2.Row → List B2.Row
  | [] => [(a,[(i,z)])]
  | r :: rs => if a = r.1 then (a,addIndex i z r.2) :: rs else r :: addRow a i z rs

def packRows (key : BiTerm → ℕ) : List BiTerm → List B2.Row
  | [] => []
  | u :: us => addRow u.shape (key u) u.coeff (packRows key us)

def seriesZ (f : ℕ → ℤ) (l : B2.Series) : ℤ := (l.map fun v => v.2 * f v.1).sum
def rowsZ (f : List ℕ → ℕ → ℤ) (l : List B2.Row) : ℤ :=
  (l.map fun v => seriesZ (f v.1) v.2).sum

lemma addIndex_eval (f : ℕ → ℤ) (i : ℕ) (z : ℤ) (l : B2.Series) :
    seriesZ f (addIndex i z l) = z * f i + seriesZ f l := by
  induction l with
  | nil => simp [addIndex,seriesZ]
  | cons v vs ih =>
    rw [addIndex]
    by_cases h : i = v.1
    · simp [h,seriesZ,add_mul,add_assoc]
    · rw [ite_eq_right h]
      change v.2 * f v.1 + seriesZ f (addIndex i z vs) =
        z * f i + (v.2 * f v.1 + seriesZ f vs)
      rw [ih,add_left_comm]

lemma addRow_eval (f : List ℕ → ℕ → ℤ) (a : List ℕ) (i : ℕ) (z : ℤ) (l : List B2.Row) :
    rowsZ f (addRow a i z l) = z * f a i + rowsZ f l := by
  induction l with
  | nil => simp [addRow,rowsZ,seriesZ]
  | cons v vs ih =>
    rw [addRow]
    by_cases h : a = v.1
    · rw [ite_eq_left h,h]
      change seriesZ (f v.1) (addIndex i z v.2) + rowsZ f vs =
        z * f v.1 i + (seriesZ (f v.1) v.2 + rowsZ f vs)
      rw [addIndex_eval,add_assoc]
    · rw [ite_eq_right h]
      change seriesZ (f v.1) v.2 + rowsZ f (addRow a i z vs) =
        z * f a i + (seriesZ (f v.1) v.2 + rowsZ f vs)
      rw [ih,add_left_comm]

theorem packRows_eval (f : List ℕ → ℕ → ℤ) (key : BiTerm → ℕ) (P : List BiTerm) :
    rowsZ f (packRows key P) = (P.map fun u => u.coeff * f u.shape (key u)).sum := by
  induction P with
  | nil => rfl
  | cons u us ih => rw [packRows,addRow_eval,ih,List.map_cons,List.sum_cons]

noncomputable section

def triangleZ (s t : FinMask212 n) (c : ℕ) (d : ℤ) (a : List ℕ) (e : ℕ) : ℤ :=
  ∑ p ∈ MonoSym.words n a, Moments.unitTriZ 90 s t c d p e

def stripZ (s t : FinMask212 n) (a : List ℕ) (l : ℕ) : ℤ :=
  ∑ p ∈ MonoSym.words n a, Moments.unitStripZ 90 s t p (l/64) (l % 64)

theorem tri_packed (s t : FinMask212 n) (c : ℕ) (d : ℤ) (P : List BiTerm) :
    rowsZ (triangleZ s t c d) (packRows BiTerm.p P) = foldTri s t c d P :=
  packRows_eval _ _ _

theorem strip_packed (s t : FinMask212 n) (P : List BiTerm) (hq : ∀ u ∈ P, u.q < 64) :
    rowsZ (stripZ s t) (packRows (fun u => 64*u.p+u.q) P) = foldRect s t P := by
  rw [packRows_eval,foldRect]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro u hu
  have h1 : (64*u.p+u.q)/64 = u.p := by have := hq u hu; omega
  have h2 : (64*u.p+u.q) % 64 = u.q := by have := hq u hu; omega
  simp only [stripZ,h1,h2,rectTermZ]

theorem tri_packed_eval (s t : FinMask212 n) (hs : s.card < n) (c : ℕ) (d : ℤ)
    {P : List BiTerm} {k : ℕ} (hp : Small P k) (hk : n+k ≤ 90) :
    (rowsZ (triangleZ s t c d) (packRows BiTerm.p P) : ℝ) =
      f90 * triangleForm s t (H c) d P := by
  rw [tri_packed,foldTri_eval s t hs c d hp hk,triEval_integral s t hs]

theorem strip_packed_eval (s t : FinMask212 n) (hs : s.card < n)
    {P : List BiTerm} {k : ℕ} (hp : Small P k) (hk : n+k ≤ 90) (h64 : k < 64) :
    (rowsZ (stripZ s t) (packRows (fun u => 64*u.p+u.q) P) : ℝ) =
      f90^2 * stripForm s t P := by
  have hq (u : BiTerm) (hu : u ∈ P) : u.q < 64 := by
    have h := hp u hu
    unfold BiTerm.degree at h
    omega
  rw [strip_packed s t P hq,foldRect_eval s t hs hp hk,rectEval_integral]

end
end Bgp212Simplex
end
