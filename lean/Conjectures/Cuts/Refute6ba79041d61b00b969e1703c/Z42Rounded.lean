import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z41UniformTest
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Basic

section PartRounded
noncomputable section
namespace Shape
open Finset Set MeasureTheory
open scoped Classical

variable {x s : ℝ} {m n j M : ℕ} {b : Bool}
def answer (b : Bool) (n : ℕ) := readout b (n:ℝ)
lemma answer_zero (b : Bool) : answer b 0 = 0 := by
  rw [answer,Nat.cast_zero];exact readout_small b zero_lt_one
lemma answer_true {n : ℕ} (hn : 1 ≤ n) : answer true n = 1 := by
  rw [answer,readout,ite_eq_left rfl,prefixTest,ite_eq_left (by exact_mod_cast hn)]
lemma answer_false (n : ℕ) : answer false n = n - 2*(((n/2:ℕ):ℝ)) := by
  simp [answer,readout,digit,Nat.floor_div_ofNat]
lemma screenY_exp (m : ℕ) : Real.exp (screenY m) = (m:ℝ)+1/2 :=
  Real.exp_log (by positivity)
lemma screenY_below (m : ℕ) : screenY m < (m:ℝ) := by
  have hh := Real.log_le_sub_one_of_pos (show (0:ℝ) < m+1/2 by positivity)
  unfold screenY;linarith
lemma screen_floor (m : ℕ) (hs : s ∈ Ioc (0:ℝ) 1) :
    ⌊Real.exp (screenY m - veil (screenS m)*s)⌋₊ = m := by
  have hv := veil_pos (screenS m)
  have hl : Real.exp (screenY m) * veil (screenS m) ≤ 1/2 := by
    rw [veil,screenS,←Real.exp_add,show screenY m + -(screenY m + 2) = -2 by ring,
      Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith [Real.add_one_le_exp (2:ℝ)])
  apply Nat.floor_eq_iff (Real.exp_pos _).le |>.mpr
  constructor
  · rw [sub_eq_add_neg,Real.exp_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le)
    linarith [mul_le_of_le_one_right (mul_nonneg (Real.exp_pos (screenY m)).le hv.le) hs.2,screenY_exp m]
  · refine (Real.exp_le_exp.mpr (sub_le_self _ (mul_nonneg hv.le hs.1.le))).trans_lt ?_
    rw [screenY_exp];linarith

lemma soft_exact (b : Bool) (m : ℕ) (hj : 1 ≤ j) :
    soft b (veil (screenS m)) (screenY m-Real.log j) = answer b (m/j) := by
  unfold soft
  have h (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
      readout b (Real.exp (screenY m - Real.log j - veil (screenS m)*s)) = answer b (m/j) := by
    rw [show screenY m - Real.log j - veil (screenS m)*s =
      screenY m-veil (screenS m)*s - Real.log j by ring,
      readout_floor b _,Real.exp_sub,Real.exp_log (by positivity),
      Nat.floor_div_natCast,screen_floor _ hs,answer]
  rw [setIntegral_congr_fun measurableSet_Ioc (g:=fun _ => answer b (m/j)) h]
  simp

def shifted (b : Bool) (m j : ℕ) := atom (Real.log j) * screen b m
lemma shifted_reads (b : Bool) (hm : 1 ≤ m) (j : ℕ) :
    Reads b (veil (screenS m)) (screenY m-Real.log j) 0 (shifted b m j) :=
  (screen_reads b hm).displace (by rw [zero_add];exact Real.log_natCast_nonneg _)
lemma shifted_act (b : Bool) (hm : 1 ≤ m) (hj : 1 ≤ j) :
    act 1 (shifted b m j) = (answer b (m/j):ℂ) := by
  rw [shifted,←act_assoc,one_mul,(screen_reads b hm).match_at _ (Real.log_natCast_nonneg _),
    soft_exact b m hj]
lemma shifted_mul (b : Bool) (m : ℕ) (hj : 1 ≤ j) (hn : 1 ≤ n) :
    atom (Real.log n)*shifted b m j = shifted b m (j*n) := by
  rw [shifted,shifted,←mul_assoc,mul_comm (atom _),←atom_add,Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)]
end Shape
end
end PartRounded

section PartDiscreteProbe
noncomputable section
namespace Shape
open Finset PowerSeries
open scoped Classical
variable {d M L m j n : ℕ} {P Q : PS} {b : Bool} {S y : ℝ} {ψ : Wave}

lemma probe_sum (h : Covered P) (M : ℕ) (hr : Reads b (veil S) y 0 ψ) :
    probePS M P ψ = ∑ i ∈ range (M+1), act (PowerSeries.coeff i P) ψ :=
  act_sum _ _ (fun i _ => ⟨_,_,h i⟩) hr.int
lemma probe_kill (h : Covered P) (M : ℕ) (hr : Reads b (veil S) y 0 ψ) (hy : y < 0) :
    probePS M P ψ = 0 :=
  hr.kill (veil_pos _).le hy le_rfl (h.clip M)
lemma probe_taper (h : Covered P) (hr : Reads b (veil S) y 0 ψ) (hl : L ≤ M) (hy : y ≤ L) :
    probePS L P ψ = probePS M P ψ := by
  rw [probe_sum h _ hr,probe_sum h _ hr]
  apply sum_subset (range_mono (Nat.succ_le_succ hl))
  intro i _ hi
  rw [mem_range] at hi
  have hu : (L:ℝ) < i := by exact_mod_cast (show L < i by omega)
  exact hr.kill (veil_pos _).le (hy.trans_lt hu) (by positivity) (h i)

def report (P : PS) (M : ℕ) (b : Bool) (m j : ℕ) := probePS M P (shifted b m j)
lemma report_empty (h : Covered P) (hm : 1 ≤ m) (hj : m < j) (M : ℕ) (b : Bool) :
    report P M b m j = 0 := by
  apply probe_kill h M (shifted_reads b hm j)
  rw [sub_neg,screenY]
  have hu : (m:ℝ)+1 ≤ j := by exact_mod_cast hj
  exact Real.log_lt_log (by positivity) (by linarith)

lemma clip_large (P : PS) (f : Wave) (h : M < d) : clip M (mon d f * P) = 0 := by
  rw [clip_mul]
  exact sum_eq_zero fun i hi => by
    rw [read_mon,ite_eq_right (by have := mem_range.mp hi;omega),zero_mul]

lemma report_unit (h : Covered P) (hd : Placed d n) (hm : 1 ≤ m) (hl : m ≤ M)
    (hj : 1 ≤ j) (b : Bool) :
    report (unitMon d n * P) M b m j = report P M b m (j*n) := by
  have hn : 1 ≤ n := by linarith [hd.start]
  have ht : screenY m - Real.log ↑(j*n:ℕ) < (M:ℝ)-d := by
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    have he : (m:ℝ) ≤ M := by exact_mod_cast hl
    linarith [screenY_below m,hd.left,Real.log_natCast_nonneg j]
  rw [report,report,unitMon,probePS]
  by_cases hs : d ≤ M
  · rw [clip_mon_mul hs,mul_comm,act_assoc,shifted_mul _ _ hj hn]
    apply probe_taper h (shifted_reads b hm _) (Nat.sub_le _ _)
    rw [Nat.cast_sub hs];exact ht.le
  rw [clip_large P _ (by omega),probe_kill h M (shifted_reads b hm _) (by
    have hu : (M:ℝ) < d := by exact_mod_cast (show M < d by omega)
    linarith)]
  simp [act]

lemma report_sub (h : Covered P) (g : Covered Q) (hm : 1 ≤ m) (M j : ℕ) (b : Bool) :
    report (P-Q) M b m j = report P M b m j - report Q M b m j := by
  rw [report,probePS,clip_sub];exact act_sub (h.clip _) (g.clip _) (shifted_reads b hm j).int

lemma report_remove (h : Covered P) (hd : Placed d n) (hm : 1 ≤ m) (hl : m ≤ M)
    (hj : 1 ≤ j) (b : Bool) :
    report ((1-unitMon d n) * P) M b m j =
      report P M b m j - report P M b m (j*n) := by
  rw [sub_mul,one_mul,report_sub h (hd.unit.covered.mul h) hm,report_unit h hd hm hl hj]
end Shape
end
end PartDiscreteProbe

section PartArithmetic
noncomputable section
namespace Shape
open Finset BH04
open scoped Classical
abbrev AF := ArithmeticFunction ℝ
variable {m n : ℕ}

lemma anti_switch (m : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ n ∈ Icc 1 m, ∑ t ∈ n.divisorsAntidiagonal, g t.1 t.2) =
      ∑ i ∈ Icc 1 m, ∑ j ∈ Icc 1 (m/i), g i j := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij (fun x _ => ⟨x.2.1,x.2.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨n,i,j⟩ h
    simp only [mem_sigma,mem_Icc,Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨h1,h2⟩,rfl,_⟩ := h
    have hi : 0 < i := by
      by_contra! hz;have : i = 0 := by omega
      simp [this] at h1
    have hj : 0 < j := by
      by_contra! hz;have : j = 0 := by omega
      simp [this] at h1
    exact ⟨⟨hi,(Nat.le_mul_of_pos_right _ hj).trans h2⟩,
      hj,(Nat.le_div_iff_mul_le hi).mpr (by rwa [mul_comm])⟩
  · rintro ⟨n,i,j⟩ h ⟨n',i',j'⟩ h' he
    simp only [mem_sigma,mem_Icc,Nat.mem_divisorsAntidiagonal] at h h'
    have hi : i = i' := congrArg Sigma.fst he
    have hj : j = j' := congrArg (fun u : Σ _ : ℕ, ℕ => u.2) he
    subst i' j'
    have hn := h.2.1.symm.trans h'.2.1
    subst n';rfl
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma,mem_Icc] at h
    refine ⟨⟨i*j,i,j⟩,?_,rfl⟩
    simp only [mem_sigma,mem_Icc,Nat.mem_divisorsAntidiagonal]
    have he := Nat.mul_pos h.1.1 h.2.1
    exact ⟨⟨he,(mul_comm ..).trans_le ((Nat.le_div_iff_mul_le h.1.1).mp h.2.2)⟩,trivial,he.ne'⟩

def scanAF (b : Bool) (f : AF) (m : ℕ) := ∑ n ∈ Icc 1 m, f n * answer b (m/n)
lemma scan_zero (b : Bool) (f : AF) : scanAF b f 0 = 0 := by simp [scanAF]
lemma scan_one (b : Bool) (m : ℕ) : scanAF b 1 m = answer b m := by
  rcases m with _|m
  · rw [scan_zero,answer_zero]
  rw [scanAF,sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,Nat.succ_pos _⟩)]
  · simp
  · intro n _ hn;rw [ArithmeticFunction.one_apply,ite_eq_right hn,zero_mul]

lemma scan_mul (b : Bool) (f g : AF) (m : ℕ) :
    scanAF b (f*g) m = ∑ i ∈ Icc 1 m, f i * scanAF b g (m/i) := by
  simp only [scanAF,ArithmeticFunction.mul_apply,sum_mul,mul_sum,Nat.div_div_eq_div_mul]
  refine Eq.trans ?_ (anti_switch m (fun i j => f i * (g j * answer b (m/(i*j)))))
  exact sum_congr rfl fun n _ => sum_congr rfl fun p hp => by
    rw [mul_assoc,(Nat.mem_divisorsAntidiagonal.mp hp).1]

lemma scan_remove (b : Bool) (hn : 2 ≤ n) (f : AF) (m : ℕ) :
    scanAF b (muAF n * f) m = scanAF b f m - scanAF b f (m/n) := by
  rcases Nat.eq_zero_or_pos m with hm|hm
  · subst m;simp [scan_zero]
  have he (i : ℕ) (hi : i ∈ Icc 1 m) : muAF n i =
      (if i = 1 then (1:ℝ) else 0) - (if i = n then 1 else 0) := by
    rw [muAF_apply _ _ (by have := (mem_Icc.mp hi).1;omega)]
    by_cases h : i = 1
    · subst i;simp [show 1 ≠ n by omega]
    · simp [h];split <;> norm_num
  rw [scan_mul,sum_congr rfl (fun i hi => by rw [he i hi])]
  simp only [sub_mul,ite_mul,zero_mul,one_mul,sum_sub_distrib,sum_ite_eq',
    mem_Icc,le_refl,true_and,ite_eq_left (show 1 ≤ m from hm),Nat.div_one]
  by_cases h : n ≤ m
  · simp [h,show 1 ≤ n by omega]
  simp [h,Nat.div_eq_of_lt (lt_of_not_ge h),scan_zero]
end Shape
end
end PartArithmetic

section PartTracks
noncomputable section
namespace Shape
open Finset BH04
open scoped Classical

structure Tracks (P : PS) (f : AF) : Prop where
  covered : Covered P
  exact_count : ∀ {M m j : ℕ}, 1 ≤ m → m ≤ M → 1 ≤ j → ∀ b,
    report P M b m j = (scanAF b f (m/j):ℂ)

def Realizes (P : PS) (f : AF) := ∀ ⦃Q g⦄, Tracks Q g → Tracks (P*Q) (f*g)
def changeAF (n : ℕ) := if n.Prime then muAF n else geoAF n
variable {P Q : PS} {f g : AF} {d n m M : ℕ}
lemma Tracks.one : Tracks 1 1 where
  covered := Covered.one
  exact_count := by
    intro M m j hm hl hj b;rw [report,probePS,clip_one,shifted_act _ hm hj,scan_one]

lemma Tracks.delete (h : Tracks P f) (hd : Placed d n) :
    Tracks ((1-unitMon d n)*P) (muAF n * f) where
  covered := (Covered.one.sub hd.unit.covered).mul h.covered
  exact_count := by
    intro M m j hm hl hj b
    have hn : 1 ≤ n := by linarith [hd.start]
    rw [report_remove h.covered hd hm hl hj,h.exact_count hm hl hj,h.exact_count hm hl (Nat.mul_pos hj hn),
      scan_remove _ (by linarith [hd.start]),Nat.div_div_eq_div_mul,Complex.ofReal_sub]

lemma Tracks.insert (h : Tracks P f) (hd : Placed d n) :
    Tracks (invP (-unitMon d n)*P) (geoAF n * f) := by
  let R := invP (-unitMon d n)*P
  have hn : 2 ≤ n := by linarith [hd.start]
  have hz : PowerSeries.constantCoeff (-unitMon d n) = 0 := by rw [map_neg,clear_unit hd.nz,neg_zero]
  have hr : Covered R :=
    (hd.unit.neg.inverse hz (by linarith [hd.small])).covered.mul h.covered
  have he : (1-unitMon d n)*R = P := by
    rw [show R = invP (-unitMon d n)*P from rfl,←mul_assoc,sub_eq_add_neg,invP_cancel hz,one_mul]
  refine ⟨hr,?_⟩
  intro M m j hm hl hj b
  suffices ∀ r i : ℕ, 1 ≤ i → m/i ≤ r →
      report R M b m i = (scanAF b (geoAF n * f) (m/i):ℂ) from this _ j hj le_rfl
  intro r
  induction r with
  | zero =>
    intro i hi hi'
    have h0 : m < i := lt_of_not_ge fun hu => not_lt_of_ge hi' (Nat.div_pos hu hi)
    rw [report_empty hr hm h0,Nat.div_eq_of_lt h0,scan_zero,Complex.ofReal_zero]
  | succ r ih =>
    intro i hi hi'
    by_cases h0 : m < i
    · rw [report_empty hr hm h0,Nat.div_eq_of_lt h0,scan_zero,Complex.ofReal_zero]
    have hh : m/(i*n) ≤ r := by
      rw [←Nat.div_div_eq_div_mul]
      exact Nat.le_of_lt_succ ((Nat.div_lt_self (Nat.div_pos (le_of_not_gt h0) hi) hn).trans_le hi')
    have ht := report_remove hr hd hm hl hi b
    rw [he,h.exact_count hm hl hi,ih _ (Nat.mul_pos hi (by omega)) hh] at ht
    have hu := scan_remove b hn (geoAF n * f) (m/i)
    rw [←mul_assoc,muAF_mul_geoAF hn,one_mul,Nat.div_div_eq_div_mul] at hu
    rw [hu,Complex.ofReal_sub] at ht
    exact sub_left_injective ht.symm

lemma Realizes.one : Realizes 1 1 := by
  intro Q g h;rw [one_mul,one_mul];exact h
lemma Realizes.tracks (h : Realizes P f) : Tracks P f := by
  have he := h Tracks.one;rw [mul_one,mul_one] at he;exact he
lemma Realizes.mul (h : Realizes P f) (k : Realizes Q g) : Realizes (P*Q) (f*g) := by
  intro R a ha;rw [mul_assoc,mul_assoc];exact h (k ha)
lemma Realizes.prod {ι : Type} (s : Finset ι) (p : ι → PS) (u : ι → AF)
    (h : ∀ i ∈ s, Realizes (p i) (u i)) :
    Realizes (∏ i ∈ s, p i) (∏ i ∈ s, u i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty];exact Realizes.one
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact Realizes.mul (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))
lemma Placed.realize (h : Placed d n) : Realizes (euler d n) (changeAF n) := by
  rw [euler,changeAF];split
  · intro Q f hp;exact hp.delete h
  · intro Q f hp;exact hp.insert h

lemma Tracks.bound (h : Tracks P f) {C : ℝ} (hc : Checked C M P) (b : Bool) (hm : 1 ≤ m)
    (hl : m ≤ M) : |scanAF b f m| ≤ C*(m:ℝ)^thetaB := by
  have hh := h.exact_count hm hl (le_refl 1) b
  rw [report,shifted,Nat.cast_one,Real.log_one,atom_zero,one_mul,Nat.div_one] at hh
  have ht := hc b m hm
  rw [hh,Complex.norm_real,Real.norm_eq_abs] at ht
  exact ht
end Shape
end
end PartTracks

section PartRealized
noncomputable section
namespace Shape
open Finset Quarter
open scoped Classical
variable {M B p K k : ℕ} {ω : Pick K}

def changes (s : Finset ℕ) := ∏ n ∈ s, changeAF n
lemma realize_selected {ι : Type} [Fintype ι] {d n : ι → ℕ} (ω : ι → Bool)
    (hd : ∀ i, Placed (d i) (n i)) (hi : Set.InjOn n (voted ω)) :
    Realizes (∏ i, takeP (d i) (n i) (ω i)) (changes ((voted ω).image n)) := by
  have he : (∏ i, takeP (d i) (n i) (ω i)) = ∏ i ∈ voted ω, euler (d i) (n i) := by
    rw [voted,prod_filter];rfl
  rw [he,changes,prod_image hi]
  exact Realizes.prod _ _ _ fun i _ => (hd i).realize
lemma Stage.realize (h : Stage k ω) : Realizes (primaryEuler ω) (changes (marks ω)) :=
  realize_selected ω h.placed (blk_basic_bounds h.hK).2.2.injOn

namespace Plan
variable (a : Plan)
lemma realize_stock (B : ℕ) : Realizes (a.trueBase B) (changes (a.stock B)) := by
  rw [trueBase,changes,stock,prod_biUnion (a.stock_disj B)]
  exact Realizes.prod _ _ _ fun k _ => (a.block k).h.realize
lemma realize_chosen {ω : (a.batch B M).key → Bool} (h : Draw a p B M ω) :
    Realizes (a.harvest B M ω) (changes (a.chosen B M ω)) := by
  rw [harvest,changes,chosen,prod_union ((a.batch B M).extra_disj h.avoid)]
  exact Realizes.mul (a.realize_stock B)
    (realize_selected ω (a.batch B M).placed ((a.batch B M).inj_voted h.unique))

lemma finite_tests (hRH : RiemannHypothesis) (B : ℕ) (hM : 2 ≤ M)
    (hp : 1 ≤ p) (hc : 1 ≤ (p:ℝ)*chip) :
    ∃ s : Finset ℕ, (∀ n ∈ s, eligible n) ∧ a.stock B ⊆ s ∧ (∑ n ∈ s, shadow n) ≤ 1/50 ∧
      ∀ b : Bool, ∀ m : ℕ, 1 ≤ m → m ≤ M → |scanAF b (changes s) m| ≤ finalCost p*(m:ℝ)^thetaB := by
  obtain ⟨ω,h⟩ := a.draw_exists hRH B hM hp hc
  refine ⟨a.chosen B M ω,fun _ hn => a.chosen_ok hn,a.add_stock,a.chosen_cost h,?_⟩
  exact fun b _ hm hl => (a.realize_chosen h).tracks.bound h.checked b hm hl
end Plan
end Shape
end
end PartRealized
