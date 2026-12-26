import Conjectures.TriangleLogSaving.Is2.Z06Discrep
import Conjectures.TriangleLogSaving.Is2.Z05Slide

section PartRadius
noncomputable section
namespace Extend
open Shape Finset PowerSeries
open scoped Classical
variable {r e : ℝ} {K j : ℕ} {P : PS}
def radius (K : ℕ) (r : ℝ) := Real.exp (-r * blockL K)
lemma radius_pos (K : ℕ) (r : ℝ) : 0 < radius K r := Real.exp_pos _
lemma radius_power (K : ℕ) (r : ℝ) (j : ℕ) :
    radius K r ^ j = Real.exp (-r*ledge K j) := by
  rw [radius,←Real.exp_nat_mul,ledge];congr 1;ring

lemma stipend_bound (h : Strong K) (hj : 1 ≤ j) : Real.exp (-chip*ledge K j) ≤ stipend j := by
  have ha : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  have hh : Real.exp (-(chip/2*ledge K j)) ≤ dust/256 := by
    rw [Real.exp_neg,←one_div,div_le_iff₀ (Real.exp_pos _)]
    have hd : (256:ℝ)/dust ≤ chip/2*ledge K j + 1 := by
      unfold chip dust;linarith [h.long hj]
    have hs := hd.trans (Real.add_one_le_exp _)
    have hp := dust_pos
    linarith [(div_le_iff₀ hp).mp hs]
  apply le_trans _ (mul_le_mul hh (pow_le_pow_left₀ (Real.exp_pos _).le ha j)
    (by positivity) (by linarith [dust_pos]))
  rw [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
  have hn := h.narrow j
  unfold dust at hn;unfold chip;linarith [h.large j]

def gentle (K : ℕ) (r : ℝ) (P : PS) :=
  ∀ M t, pn M (radius K r) t P ≤ dust * growth t
lemma gentle_of (h : Strong K) (he : e+chip ≤ r) (hz : constantCoeff P = 0)
    (hp : ∀ j, 1 ≤ j → ∀ t, ‖PowerSeries.coeff j P t‖ ≤ Real.exp (e*ledge K j)*growth t) :
    gentle K r P := by
  intro M t
  have ht := growth_pos t
  have hh := stipend_sum (range (M+1))
  have hu := mul_le_mul_of_nonneg_right (hh.trans (by linarith [dust_pos] : dust/128 ≤ dust)) ht.le
  rw [sum_mul] at hu
  refine le_trans (sum_le_sum ?_) hu
  intro j _
  rcases Nat.eq_zero_or_pos j with hj|hj
  · rw [hj,coeff_zero_eq_constantCoeff,hz,Pi.zero_apply,norm_zero,mul_zero]
    exact mul_nonneg (stipend_pos _).le ht.le
  rw [radius_power]
  apply (mul_le_mul_of_nonneg_left (hp j hj t) (Real.exp_pos _).le).trans
  rw [←mul_assoc,←Real.exp_add]
  exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr (by
    linarith [mul_le_mul_of_nonneg_right he (h.large j)])).trans (stipend_bound h hj)) ht.le

lemma gentle.bound (h : gentle K r P) (hz : constantCoeff P = 0) (n : ℕ) (t : ℝ) :
    ‖PowerSeries.coeff n (ex P) t‖ ≤ 3 * Real.exp (r*ledge K n) * (1+|t|)^dust := by
  have hr := (radius_pos K r).le
  have hh := (pn_coeff hr (ex P) t le_rfl).trans
    ((pn_ex hr n t hz).trans (Real.exp_le_exp.mpr (h n t)))
  rw [radius_power,neg_mul,Real.exp_neg,←div_eq_inv_mul,div_le_iff₀ (Real.exp_pos _)] at hh
  apply hh.trans
  rw [growth,mul_add,mul_one,Real.exp_add,Real.rpow_def_of_pos (by positivity),mul_comm (Real.log _)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right exp_dust
    (by positivity)) (by positivity)).trans_eq (by ring)

lemma residue_gentle (hRH : RiemannHypothesis) (h : Strong K) :
    gentle K (5*chip) (residue K) := by
  refine gentle_of (e:=3*chip) h (by linarith [chip_pos]) (residue_zero _) ?_
  intro j hj t
  rw [residue_coeff _ hj,Pi.neg_apply,norm_neg,Pi.sub_apply]
  exact h.deposit_diff hRH hj t

lemma frame_bound (hRH : RiemannHypothesis) (h : Strong K) (n : ℕ) (t : ℝ) :
    ‖frame K n t‖ ≤ 3 * Real.exp (5*chip*ledge K n) * (1+|t|)^dust :=
  (residue_gentle hRH h).bound (residue_zero _) n t
end Extend
end
end PartRadius

section PartBipart
noncomputable section
namespace Extend
open Shape Finset
open scoped Classical
variable {u v w : List ℕ} {n : ℕ}

lemma valid.perm (hw : valid w) (hp : w.Perm v) : valid v :=
  fun i hi => hw i (hp.mem_iff.mpr hi)
lemma valid_append : valid (u++v) ↔ valid u ∧ valid v := by
  simp [valid,or_imp,forall_and]

lemma cut_prefix (hn : 1 ≤ n) (h : 105*n ≤ 1000*w.sum) (hh : ∀ i ∈ w, 1000*i < 105*n) :
    ∃ u v : List ℕ, w.Perm (u++v) ∧ 105*n ≤ 1000*u.sum ∧ 1000*u.sum ≤ 210*n := by
  induction w with
  | nil => simp at h; omega
  | cons j w ih =>
    rw [List.sum_cons] at h
    by_cases ht : 105*n ≤ 1000*w.sum
    · obtain ⟨u,v,he,hl,hu⟩ := ih ht fun i hi => hh _ (List.mem_cons_of_mem j hi)
      exact ⟨u,j::v,List.perm_cons_append_cons j he,hl,hu⟩
    have hj := hh j (List.mem_cons_self ..)
    exact ⟨j::w,[],by simp,h,by rw [List.sum_cons];omega⟩

lemma split_grades (hn : 1 ≤ n) (hw : w.sum = n) :
    (∃ j v, w.Perm (j::v) ∧ 895*n ≤ 1000*j) ∨
    (∃ u v : List ℕ, w.Perm (u++v) ∧ 105*n ≤ 1000*u.sum ∧ 105*n ≤ 1000*v.sum) := by
  by_cases hb : ∃ i ∈ w, 105*n ≤ 1000*i
  · obtain ⟨i,hi,h⟩ := hb
    have hp := List.perm_cons_erase hi
    by_cases he : 895*n ≤ 1000*i
    · exact Or.inl ⟨_,_,hp,he⟩
    have hs := hp.sum_eq; rw [List.sum_cons,hw] at hs
    exact Or.inr ⟨[i],w.erase i,hp,by simpa using h,by omega⟩
  push Not at hb
  obtain ⟨u,v,he,h₁,h₂⟩ := cut_prefix hn (show 105*n ≤ 1000*w.sum by omega) hb
  have hs := he.sum_eq;rw [List.sum_append,hw] at hs
  exact Or.inr ⟨u,v,he,h₁,by omega⟩
end Extend
end
end PartBipart

section PartScaleWindow
noncomputable section
namespace Extend
open Shape Finset
open scoped Classical
variable {K n j m : ℕ} {Z : ℝ}

def rod (K j : ℕ) := Real.exp (ledge K j / 5000)
def near (K n : ℕ) (Z : ℝ) :=
  Real.exp (1.999*ledge K n) ≤ Z ∧ Z ≤ Real.exp (2.001*ledge K n)

lemma rod_pow (K j a : ℕ) : rod K j ^ a = Real.exp ((a:ℝ) * (ledge K j / 5000)) :=
  (Real.exp_nat_mul ..).symm

lemma window (h : Strong K) (hj : 1 ≤ j) : Endpoint.Window (rod K j) (zone K j) := by
  have hl := h.long hj
  constructor
  · exact (by linarith : 2 ≤ ledge K j/5000+1).trans (Real.add_one_le_exp _)
  · intro i hi j' hj' x ha hb
    exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1.trans ha,hb.trans (mem_Icc.mp hj').2⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := in_zone.mp hx
  rw [rod_pow,rod_pow]
  have hh := h.ceil_small j
  unfold dust at hh
  push_cast
  exact ⟨le_trans (Real.exp_le_exp.mpr (by linarith)) h₁,
    h₂.trans (Real.exp_le_exp.mpr (by linarith))⟩

lemma near.diagram (hz : near K n Z) (h : Strong K) :
    Piv.Diagram (rod K n) Z := by
  have hl := h.large n
  refine ⟨?_,?_⟩
  · rw [rod_pow];apply le_trans _ hz.1;rw [Real.exp_le_exp];push_cast;linarith
  rw [rod_pow];apply hz.2.trans;rw [Real.exp_le_exp];push_cast;linarith

lemma near.peak (hz : near K n Z) (h : Strong K) (hm : m ∈ zone K (n-j))
    (hd : 895*n ≤ 1000*j) (hu : j ≤ n) : Piv.Diagram (rod K j) (Z/m) := by
  have he := ledge_add K (n-j) j
  rw [Nat.sub_add_cancel hu] at he
  have hd' : 895 * ledge K n ≤ 1000 * ledge K j := by
    have hh := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hd) h.toScale.Lpos.le
    push_cast at hh;unfold ledge;linarith
  have hh := h.ceil_small (n-j);unfold dust at hh
  have ha := h.large (n-j)
  have hb := h.large n
  have hp : (0:ℝ) < m := by exact_mod_cast zone_pos hm
  constructor
  · rw [rod_pow,le_div_iff₀ hp]
    apply (mul_le_mul_of_nonneg_left (in_zone.mp hm).2 (by positivity)).trans
    apply le_trans _ hz.1
    rw [←Real.exp_add,Real.exp_le_exp];push_cast;linarith
  rw [rod_pow,div_le_iff₀ hp]
  apply hz.2.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (in_zone.mp hm).1 (by positivity))
  rw [←Real.exp_add,Real.exp_le_exp];push_cast;linarith

lemma large_factor (h : Strong K) (hn : 1 ≤ n) (hj : 105*n ≤ 1000*j) :
    rod K n ^ 500 < Real.exp (ledge K j) := by
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hj) h.toScale.Lpos.le
  push_cast at hh
  rw [rod_pow,Real.exp_lt_exp,Nat.cast_ofNat]
  have hu := h.long hn;unfold ledge at *;linarith
end Extend
end
end PartScaleWindow

section PartBalanced
noncomputable section
namespace Extend
open Shape Finset Endpoint
open scoped Classical
variable {K n i : ℕ} {w u v : List ℕ} {Z X : ℝ} {s : Finset ℕ}

def scaled (K n : ℕ) (w : List ℕ) (x : ℕ) := (line K w x : ℂ) / (cash K n w:ℂ)
lemma scaled_bound (h : Strong K) (hn : 1 ≤ n) (hw : valid w) (he : w.sum ≤ n)
    (x : ℕ) : ‖scaled K n w x‖ ≤ 1 * rod K n := by
  rw [scaled,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (cash_pos _ hn _),one_mul]
  exact (div_le_one_of_le₀ (line_bound h hw he x) (cash_pos K hn w).le).trans (window h hn).one
set_option maxRecDepth 10000 in
lemma scaled_support (h : Strong K) (hn : 1 ≤ n) (hi : 105*n ≤ 1000*w.sum)
    (x : ℕ) (hx : scaled K n w x ≠ 0) : ⌊rod K n ^ 500⌋₊ < x := by
  have hv : line K w x ≠ 0 := by intro ht;exact hx (by simp [scaled,ht])
  have hb := (window h hn).pos
  exact (Nat.floor_lt (by positivity)).mpr ((large_factor (j:=w.sum) h hn hi).trans_le
    (in_zone.mp (line_located K _ _ hv)).1)

lemma scaled_bil (K N : ℕ) (hn : 1 ≤ n) (u v : List ℕ)
    (s : Finset ℕ) (hs : s ⊆ Icc 1 N) (z : ℕ → ℂ) :
    (∑ i ∈ s, (line K (u++v) i:ℂ)*z i) =
      (cash K n (u++v):ℂ) * bil N s (scaled K n u) (scaled K n v) z := by
  rw [line_bil K N u v s hs,cash_append,bil,bil,mul_sum,Complex.ofReal_mul]
  have hu : (cash K n u:ℂ) ≠ 0 := by exact_mod_cast (cash_pos K hn u).ne'
  have hv : (cash K n v:ℂ) ≠ 0 := by exact_mod_cast (cash_pos K hn v).ne'
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  unfold scaled;split
  · field_simp
  · simp

lemma two_mode (h : Strong K) (hn : 1 ≤ n) (hw : valid (u++v)) (hs : (u++v).sum = n)
    (hu : 105*n ≤ 1000*u.sum) (hv : 105*n ≤ 1000*v.sum) (f : Piv.Frequency (rod K n) X) :
    ‖∑ i ∈ zone K n, (line K (u++v) i:ℂ) * phase X i‖ ≤
      cash K n (u++v) * (middleD * rod K n ^ 4901) := by
  have w := window h hn
  rw [List.sum_append] at hs
  obtain ⟨h₁,h₂⟩ := valid_append.mp hw
  rw [scaled_bil K _ hn _ _ _ w.subset,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (cash_pos _ hn _)]
  apply mul_le_mul_of_nonneg_left _ (cash_pos _ hn _).le
  apply (Piv.type_two w f le_rfl _ _
    (fun i _ => scaled_bound h hn h₁ (by omega) i)
    (fun i _ => scaled_bound h hn h₂ (by omega) i)
    (scaled_support h hn hu) (scaled_support h hn hv)).trans
  rw [one_pow,mul_one]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w.one (by decide)) middleD_pos.le

def oscillate (K : ℕ) (w : List ℕ) (Z : ℝ) :=
  ∑ i ∈ zone K w.sum, line K w i * tooth (Z/i)
theorem two_saw : ∃ C : ℝ, 0 < C ∧ ∀ {K n : ℕ} {Z : ℝ} {u v : List ℕ},
    Strong K → 1 ≤ n → valid (u++v) → (u++v).sum = n →
    105*n ≤ 1000*u.sum → 105*n ≤ 1000*v.sum → near K n Z →
    |oscillate K (u++v) Z| ≤ cash K n (u++v) * (C * rod K n ^ 4985) := by
  obtain ⟨C,hC,h⟩ := Piv.saw_scale middleD middleD_pos
  refine ⟨C,hC,?_⟩
  intro K n Z u v hk hn hw he hu hv hz
  rw [oscillate,he]
  exact h (window hk hn) (hz.diagram hk) _ (cash_pos K hn _) (fun i _ => line_bound hk hw he.le i)
    (fun _ f => two_mode hk hn hw he hu hv f)
end Extend
end
end PartBalanced

section PartPeaks
noncomputable section
namespace Extend
open Shape Finset Filter
open scoped Classical
variable {K n j i : ℕ} {Z : ℝ} {u v w : List ℕ}

lemma line_mass (h : Strong K) (hw : valid w) (hs : w.sum ≤ n) :
    ∑ p ∈ zone K w.sum, |line K w p| ≤ Real.exp (ceilL K w.sum)*cash K n w := by
  apply (sum_le_sum (fun p _ => line_bound h hw hs p)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (grade_bound ..) (mul_nonneg (price_pos ..).le (by positivity))

lemma peak_geometry (h : Strong K) (he : j+i=n) (hd : 895*n ≤ 1000*j) :
    Real.exp (ceilL K i) * rod K j ^ 4985 ≤ Real.exp (0.998*ledge K n) := by
  have ht := ledge_add K j i;rw [he] at ht
  have hx := h.ceil_small i;unfold dust at hx
  have hh : 895 * ledge K n ≤ 1000 * ledge K j := by
    have hh' := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hd) h.toScale.Lpos.le
    push_cast at hh';unfold ledge;linarith
  rw [rod_pow,←Real.exp_add,Real.exp_le_exp,Nat.cast_ofNat]
  linarith [h.large j]

theorem peak_saw : ∃ C : ℝ, 0 < C ∧ ∀ {K n j : ℕ} {Z : ℝ} {v : List ℕ},
    Strong K → 1 ≤ n → valid (j::v) → (j::v).sum = n → 895*n ≤ 1000*j → near K n Z →
    |oscillate K (j::v) Z| ≤ cash K n (j::v) * (C * Real.exp (0.998*ledge K n)) := by
  obtain ⟨C,hC,h⟩ := graded_saw
  refine ⟨C,hC,?_⟩
  intro K n j Z v hk hn hw he hd hz
  obtain ⟨hj,hv⟩ := valid_cons.mp hw
  rw [List.sum_cons] at he
  have hh := (window hk hj).pos
  have hp := price_pos K j
  have hu := cash_pos K hn v
  have hi : v.sum ≤ n := by omega
  rw [oscillate,line_real hk]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ (∑ p ∈ zone K v.sum, |line K v p|) * (price K j*(C*rod K j^4985)) := by
      rw [sum_mul]
      refine sum_le_sum fun p hp => ?_
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hm : p ∈ zone K (n-j) := by rwa [show n-j = v.sum by omega]
      refine le_trans (le_of_eq ?_) (h hk hj (window hk hj) (hz.peak hk hm hd (by omega)))
      simp only [Nat.cast_mul,div_div,mul_comm (p:ℝ)]
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right (line_mass hk hv hi) (by positivity)).trans
      have ha : price K j * cash K n v ≤ cash K n (j::v) := by
        rw [cash,cash,List.sum_cons,List.length_cons,price_add,pow_succ,←mul_assoc,←mul_assoc]
        apply le_mul_of_one_le_right (by have := price_pos K v.sum;positivity)
        have : (1:ℝ) ≤ n := by exact_mod_cast hn
        linarith
      refine le_trans (le_of_eq ?_) (mul_le_mul ha
        (mul_le_mul_of_nonneg_left (peak_geometry hk he hd) hC.le) (by positivity) (cash_pos K hn _).le)
      ring

def Critical (K : ℕ) := ∀ {n : ℕ} {Z : ℝ} {w : List ℕ}, 1 ≤ n → valid w → w.sum = n →
    near K n Z → |oscillate K w Z| ≤ cash K n w * Real.exp (0.9981 * ledge K n)
theorem critical_event : ∀ᶠ K in atTop, Critical K := by
  obtain ⟨A,hA,ha⟩ := peak_saw
  obtain ⟨B,hB,hb⟩ := two_saw
  filter_upwards [strong_event,head_event.eventually (eventually_ge_atTop (10000*(A+B)))]
    with K hk hx
  intro n Z w hn hw he hz
  have hp := (cash_pos K hn w).le
  have hu : blockL K ≤ ledge K n := le_mul_of_one_le_left hk.toScale.Lpos.le (by exact_mod_cast hn)
  have h0 : A+B ≤ Real.exp (0.0001*ledge K n) :=
    (by linarith : A+B ≤ 0.0001*ledge K n + 1).trans (Real.add_one_le_exp _)
  have hl := hk.large n
  rcases split_grades hn he with ⟨j,v,hp',hd⟩|⟨u,v,hp',h1,h2⟩
  · have h := ha hk hn (hw.perm hp') (hp'.sum_eq.symm.trans he) hd hz
    rw [oscillate] at h ⊢
    rw [line_perm K hp',hp'.sum_eq,cash_perm K n hp']
    apply h.trans
    refine mul_le_mul_of_nonneg_left ?_ (cash_pos K hn _).le
    apply (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right hB.le).trans h0)
      (Real.exp_pos _).le).trans_eq
    rw [←Real.exp_add];congr 1;ring
  have h := hb hk hn (hw.perm hp') (hp'.sum_eq.symm.trans he) h1 h2 hz
  rw [oscillate] at h ⊢
  rw [line_perm K hp',hp'.sum_eq,cash_perm K n hp']
  apply h.trans
  refine mul_le_mul_of_nonneg_left ?_ (cash_pos K hn _).le
  rw [rod_pow]
  apply (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hA.le).trans h0)
    (Real.exp_pos _).le).trans
  rw [←Real.exp_add,Real.exp_le_exp,Nat.cast_ofNat];linarith
end Extend
end
end PartPeaks

section PartDry
noncomputable section
namespace Extend
open Shape Finset
open scoped Classical
variable {K n : ℕ} {Z : ℝ}

def dryBound (K n : ℕ) := Real.exp ((-1/2 + 5*chip)*ledge K n)
lemma dry_pos (K n : ℕ) : 0 < dryBound K n := Real.exp_pos _

lemma dry_aggregate (h : Strong K) (n : ℕ) {A : ℝ} (ha : 0 ≤ A) (g : List ℕ → ℝ)
    (hg : ∀ w, valid w → w.sum = n → |g w| ≤ cash K n w * A) :
    |∑ k ∈ range (n+1), rsign k * ∑ w ∈ book k n, g w| ≤ dryBound K n * A := by
  have hp := price_pos K n
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ k ∈ range (n+1), (price K n * Real.exp n * A) * ((2*(n:ℝ))^k/k.factorial) := by
      refine sum_le_sum fun k _ => ?_
      have he : |∑ w ∈ book k n, g w| ≤ Real.exp n * (price K n * (2*(n:ℝ))^k * A) := by
        apply (abs_sum_le_sum_abs ..).trans
        refine le_trans (sum_le_sum (g:=fun _ => price K n * (2*(n:ℝ))^k * A) ?_) ?_
        · intro w hw
          obtain ⟨hw',hs,hl⟩ := entry hw
          exact (hg w hw' hs).trans_eq (by rw [cash,hl,hs])
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right ((book_count k n).trans (power_two n)) (by positivity)
      rw [abs_mul]
      apply (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans_eq
      rw [rsign,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_nonneg (by positivity)]
      ring
    _ ≤ _ := by
      rw [←mul_sum]
      apply (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity : (0:ℝ) ≤ 2*n) (n+1))
        (by positivity)).trans
      rw [mul_right_comm _ A,price,dryBound,←Real.exp_add,←Real.exp_add]
      apply mul_le_mul_of_nonneg_right _ ha
      rw [Real.exp_le_exp,limitQ]
      have hh := h.narrow n
      unfold dust at hh;unfold chip;linarith [h.large n]

lemma dry_bound (h : Strong K) (n m : ℕ) : |dry K n m| ≤ dryBound K n := by
  simpa only [dry,mul_one] using dry_aggregate h n zero_le_one (fun w => line K w m)
    (fun _ hw he => by rw [mul_one]; exact line_bound h hw he.le _)

lemma dry_mass (h : Strong K) (n : ℕ) :
    ∑ m ∈ zone K n, |dry K n m| ≤ Real.exp ((1/2+6*chip)*ledge K n) := by
  apply (sum_le_sum fun m _ => dry_bound h n m).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (grade_bound K n) (dry_pos ..).le).trans
  rw [dryBound,←Real.exp_add,Real.exp_le_exp]
  have hh := h.ceil_small n
  unfold dust at hh;unfold chip;linarith [h.large n]

lemma dry_saw (h : Strong K) (hc : Critical K) (hn : 1 ≤ n) (hz : near K n Z) :
    |∑ m ∈ zone K n, dry K n m * tooth (Z/m)| ≤ Real.exp (0.499*ledge K n) := by
  have he : (∑ m ∈ zone K n, dry K n m * tooth (Z/m)) =
      ∑ k ∈ range (n+1), rsign k * ∑ w ∈ book k n, oscillate K w Z := by
    simp only [dry,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    simp only [mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun w hw => by rw [oscillate,(entry hw).2.1,mul_sum]
  rw [he]
  apply (dry_aggregate h n (Real.exp_pos _).le _ (fun _ hw hs => hc hn hw hs hz)).trans
  rw [dryBound,←Real.exp_add,Real.exp_le_exp,chip];linarith [h.large n]
end Extend
end
end PartDry
