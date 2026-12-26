import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z20Density

section PartPacket
noncomputable section
namespace Shape
open Quarter Finset Complex
open scoped Classical ArithmeticFunction.vonMangoldt

def primes (H : ℝ) := (Ioc 0 ⌊2*Real.exp H⌋₊).filter Nat.Prime
def pwgt (p : ℕ) := Real.log p / (p:ℝ)
def atPr (H a : ℝ) (b : ℝ → ℝ) : Wave :=
  fun t => ∑ p ∈ primes H, ((pwgt p * b (a+Real.log p) : ℝ):ℂ) * atom (a+Real.log p) t
def slice (L : ℝ) : ℝ → ℝ := fun u => win (u-L)
def pulseWave (L : ℝ) := average MeasureTheory.volume (slice L) id

variable {H L a x t : ℝ}

lemma pwgt_nn (p : ℕ) : 0 ≤ pwgt p := div_nonneg (Real.log_natCast_nonneg p) (by positivity)
lemma cast_cpow (n : ℕ) (hn : 0 < n) (w : ℝ) :
    (n:ℂ)^((w:ℂ)*I) = atom (Real.log n) w := by
  have hx : 0 < (n:ℝ) := by positivity
  rw [←ofReal_natCast,cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
    ←ofReal_log hx.le,atom,osc]
  congr 1;push_cast;ring
lemma act_mang {p : ℕ} (hp : p.Prime) (t L : ℝ) :
    mang (Real.exp L) (1-(t:ℂ)*I) p =
      ((pwgt p * win (Real.log p-L):ℝ):ℂ) * atom (Real.log p) t := by
  have hx : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [mang,ArithmeticFunction.vonMangoldt_apply_prime hp,Real.log_exp,
    neg_sub,cpow_sub _ _ hx,cpow_one,cast_cpow p hp.pos,pwgt];push_cast;ring

lemma prime_from_mang (hH : L ≤ H) (s : ℂ) :
    (∑' p, mang (Real.exp L) s p) = (∑ p ∈ primes H, mang (Real.exp L) s p) +
      ∑ p ∈ (Ioc 0 ⌊2*Real.exp L⌋₊).filter (fun p => ¬ p.Prime), mang (Real.exp L) s p := by
  have hr {p : ℕ} (hp : mang (Real.exp L) s p ≠ 0) :
      p ∈ Ioc 0 ⌊2*Real.exp L⌋₊ := by
    have hu := mang_support (Real.exp_pos L) hp
    exact mem_Ioc.mpr ⟨hu.1,Nat.le_floor hu.2.2.le⟩
  rw [tsum_eq_sum (s:=Ioc 0 ⌊2*Real.exp L⌋₊) (fun p hp => by
    exact Classical.byContradiction fun h => hp (hr h)),←sum_filter_add_sum_filter_not _ Nat.Prime]
  congr 1
  refine sum_subset ?_ (fun p hp hh => Classical.byContradiction fun h =>
    hh (mem_filter.mpr ⟨hr h,(mem_filter.mp hp).2⟩))
  exact filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.floor_mono
    (by gcongr)))

lemma atom_mang (a L t : ℝ) :
    atPr H a (slice L) t = atom a t *
      ∑ p ∈ primes H, mang (Real.exp (L-a)) (1-(t:ℂ)*I) p := by
  rw [atPr,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [act_mang (mem_filter.mp hp).2,atom_add,Pi.mul_apply,slice,show a+Real.log p-L =
    Real.log p-(L-a) by ring]
  ring

lemma pulse_eq (L t : ℝ) :
    pulseWave L t = atom L t * W ((t:ℂ)*I) := by
  unfold pulseWave average slice
  rw [←MeasureTheory.integral_add_right_eq_self _ L,W,transform,
    ←MeasureTheory.integral_const_mul]
  congr 1;ext x : 1
  dsimp only [id_eq]
  rw [add_sub_cancel_right,add_comm x,atom_add,Pi.mul_apply,mul_left_comm]
  congr 2;unfold atom osc;congr 1;push_cast;ring

lemma main_pulse (L a t : ℝ) :
    pulseWave L t = atom a t * V (Real.exp (L-a)) (1-(t:ℂ)*I) 1 := by
  rw [pulse_eq,V,sub_sub_cancel,Real.log_exp,←mul_assoc]
  congr 1
  unfold atom osc
  rw [←Complex.exp_add];congr 1;push_cast;ring

lemma packet_control (hRH : RiemannHypothesis) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {H a L : ℝ}, a ≤ L → L-a ≤ H → ∀ t : ℝ,
      ‖atPr H a (slice L) t - pulseWave L t‖ ≤ C * Real.exp (-(L-a)/2) * growth t := by
  obtain ⟨D,hD,hM⟩ := mang_twist hRH
  obtain ⟨B,hB,hT⟩ := prime_power_bound
  refine ⟨D+B+1,by linarith,?_⟩
  intro H a L hL hH t
  have hh : 1 ≤ Real.exp (L-a) := Real.one_le_exp_iff.mpr (by linarith)
  have hs : 0 ≤ (1-(t:ℂ)*I).re := by simp
  have hm := hM hh hs
  have ht := hT hh hs
  rw [prime_from_mang hH] at hm
  have hr : (Real.exp (L-a))^((1:ℝ)/2-(1-(t:ℂ)*I).re) =
      Real.exp (-(L-a)/2) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    simp;ring_nf
  rw [hr,show (1-(t:ℂ)*I).im = -t by simp,abs_neg,add_sub_right_comm] at hm
  rw [hr] at ht
  rw [atom_mang,main_pulse L a,←mul_sub,norm_mul,atom_norm,one_mul]
  have tri (x y : ℂ) : ‖x‖ ≤ ‖x+y‖ + ‖y‖ := by simpa using norm_sub_le (x+y) y
  refine (tri _ _).trans ((add_le_add hm ht).trans ?_)
  have hpos := Real.exp_pos (-(L-a)/2)
  nlinarith only [mul_le_mul_of_nonneg_left (growth_log t) (mul_pos hD hpos).le,
    mul_le_mul_of_nonneg_left (growth_one t) (mul_pos hB hpos).le,
    mul_pos hpos (growth_pos t)]

def fare : ℝ := if h : RiemannHypothesis then (packet_control h).choose else 1
lemma fare_one : 1 ≤ fare := by
  by_cases h : RiemannHypothesis
  · rw [fare,dite_eq_left h];exact (packet_control h).choose_spec.1
  · simp [fare,h]
lemma fare_pos : 0 < fare := zero_lt_one.trans_le fare_one
lemma packet (hRH : RiemannHypothesis) (hL : a ≤ L) (hH : L-a ≤ H) (t : ℝ) :
    ‖atPr H a (slice L) t - pulseWave L t‖ ≤ fare * Real.exp (-(L-a)/2) * growth t := by
  rw [fare,dite_eq_left hRH];exact (packet_control hRH).choose_spec.2 hL hH t
end Shape
end
end PartPacket

section PartDeck
noncomputable section
namespace Shape
open Quarter Finset
open scoped Classical

def ramp (x : ℝ) := min (1/4) (max 0 x)
def slot (l : ℝ) (i : ℕ) := l-1/4+i/4
def deck (l : ℝ) (n : ℕ) (x : ℝ) := (4*normal) * ∑ i ∈ range (n+1), slice (slot l i) x

lemma ramp_eq (x : ℝ) : normal * win x = ramp x - ramp (x-1/4) := by
  rw [win,mul_div_cancel₀ _ normal_pos.ne']
  unfold ramp tent
  rcases le_total x (1/4) with h|h
  · rw [abs_of_nonpos (by linarith),show 1/4- -(x-1/4) = x by ring,
      max_eq_left (by linarith : x-1/4 ≤ 0),min_eq_right (by norm_num : (0:ℝ) ≤ 1/4),
      min_eq_right (max_le (by norm_num) h),sub_zero]
  · rw [abs_of_nonneg (by linarith),max_eq_right (by linarith : 0 ≤ x),
      max_eq_right (by linarith : 0 ≤ x-1/4),min_eq_left h]
    rcases le_total x (1/2) with hh|hh
    · rw [min_eq_right (by linarith : x-1/4 ≤ 1/4),max_eq_right (by linarith)]
    · rw [min_eq_left (by linarith : 1/4 ≤ x-1/4),max_eq_left (by linarith),sub_self]

lemma deck_eq (l : ℝ) (n : ℕ) (x : ℝ) :
    deck l n x = 4*(ramp (x-l+1/4) - ramp (x-l-n/4)) := by
  unfold deck slice slot
  rw [mul_assoc,Finset.mul_sum]
  simp_rw [ramp_eq]
  congr 1
  induction n with
  | zero => simp;ring_nf
  | succ n ih =>
    rw [sum_range_succ,ih,show x-(l-1/4+(↑(n+1:ℕ))/4) = x-l-n/4 by push_cast;ring,
      show x-l-n/4-1/4 = x-l-↑(n+1:ℕ)/4 by push_cast;ring]
    ring

variable {l x : ℝ} {n : ℕ}
lemma deck_bounds (l : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ deck l n x ∧ deck l n x ≤ 1 := by
  constructor
  · exact mul_nonneg (mul_nonneg (by norm_num) normal_pos.le) (sum_nonneg fun _ _ => (win_bound _).1)
  rw [deck_eq]
  have hz (z : ℝ) : 0 ≤ ramp z := le_min (by norm_num) (le_max_left ..)
  linarith [show ramp (x-l+1/4) ≤ 1/4 from min_le_left ..,hz (x-l-n/4)]

lemma deck_one (hl : l ≤ x) (hh : x ≤ l+n/4) : deck l n x = 1 := by
  rw [deck_eq,ramp,ramp,min_eq_left (le_max_of_le_right (by linarith)),
    max_eq_left (by linarith : x-l-n/4 ≤ 0)]
  norm_num
lemma deck_out (hd : deck l n x ≠ 0) : l-1/4 < x ∧ x < l+n/4+1/4 := by
  have he : (∑ i ∈ range (n+1),slice (slot l i) x) ≠ 0 := fun h => hd (by rw [deck,h,mul_zero])
  obtain ⟨i,hi,hx⟩ := exists_ne_zero_of_sum_ne_zero he
  have hh : (i:ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hi))
  obtain ⟨h1,h2⟩ := win_in hx
  unfold slot at *
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i]
end Shape
end
end PartDeck

section PartConvolve
noncomputable section
namespace Shape
open Quarter Complex MeasureTheory Set
open scoped Classical
variable {H a L l h B : ℝ} {f : Wave}

def tw (f g : Wave) (t : ℝ) := ∫ s, f s * g (t-s)

lemma atom_diff (x t s : ℝ) : atom x (t-s) = atom x t * atom (-x) s := by
  unfold atom osc;rw [←Complex.exp_add];congr 1;push_cast;ring

set_option maxHeartbeats 650000 in
lemma tw_single (hf : Supp l h f) (t x : ℝ) (c : ℂ) :
    ∫ s, f s * (c * atom x (t-s)) =
      (tau:ℂ) * (c * (density f x:ℂ) * atom x t) := by
  have he : (tau:ℂ) * (density f x:ℂ) = act f (atom (-x)) := by
    rw [hf.density_formula,←mul_assoc,←ofReal_mul,mul_inv_cancel₀ tau_pos.ne',ofReal_one,one_mul]
  rw [show (tau:ℂ) * (c * (density f x:ℂ) * atom x t) =
    ((tau:ℂ) * (density f x:ℂ)) * (c * atom x t) by ring,he,act,←integral_mul_const]
  congr 1;ext s : 1;rw [atom_diff];ring

lemma tw_term (hi : Integrable f) (t x : ℝ) (c : ℂ) :
    Integrable (fun s => f s * (c * atom x (t-s))) := by
  have hc : Continuous (fun s => c * atom x (t-s)) :=
    continuous_const.mul ((atom_cont _).comp (continuous_const.sub continuous_id))
  exact hi.mul_bdd (c:=‖c‖) hc.aestronglyMeasurable
    (Filter.Eventually.of_forall (by intro s;simp [atom_norm]))

lemma tw_atPr (hf : Supp l h f) (hi : Integrable f) (H a : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    Integrable (fun s => f s * atPr H a b (t-s)) ∧
    tw f (atPr H a b) t = (tau:ℂ)*atPr H a (fun x => b x * density f x) t := by
  simp only [tw,atPr,Finset.mul_sum]
  refine ⟨integrable_finsetSum _ fun i _ => tw_term hi ..,?_⟩
  rw [integral_finsetSum _ (fun i _ => tw_term hi ..)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tw_single hf];push_cast;ring

lemma slice_int (L : ℝ) : Integrable (slice L) := by
  have hi : Integrable win := by
    apply profile_int.norm.congr
    filter_upwards with x
    simp [profile,abs_of_nonneg (win_bound _).1]
  unfold slice
  simpa [sub_eq_add_neg] using hi.comp_add_right (-L)

lemma tw_av (hf : Supp l h f) (hi : Integrable f) {b : ℝ → ℝ} (hb : Integrable b) (t : ℝ) :
    Integrable (fun s => f s * average volume b id (t-s)) ∧
    tw f (average volume b id) t = (tau:ℂ)*average volume (fun x => b x * density f x) id t := by
  have hc : Continuous (fun z : ℝ × ℝ => atom z.2 (t-z.1)) := by unfold atom osc;fun_prop
  have hv : Integrable (Function.uncurry (fun s x => f s * ((b x:ℂ) * atom x (t-s))))
      (volume.prod volume) := by
    have hu := (hi.mul_prod hb.ofReal).mul_bdd hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => (atom_norm ..).le)
    simp only [mul_assoc] at hu
    exact hu
  unfold tw average
  simp only [id_eq,←integral_const_mul]
  refine ⟨hv.integral_prod_left,?_⟩
  rw [integral_integral_swap hv]
  congr 1;ext x : 1;rw [tw_single hf,ofReal_mul]

lemma tw_packet (hf : Smooth l h B f) (hRH : RiemannHypothesis) (hL : a ≤ L)
    (hH : L-a ≤ H) (t : ℝ) :
    ‖atPr H a (fun x => slice L x * density f x) t -
      average volume (fun x => slice L x * density f x) id t‖ ≤
    fare * Real.exp (-(L-a)/2) * growth t * (B*tax) := by
  obtain ⟨hi,he⟩ := tw_atPr hf.supp hf.int H a (slice L) t
  obtain ⟨hj,hq⟩ := tw_av hf.supp hf.int (slice_int L) t
  have ht : 1 ≤ ‖(tau:ℂ)‖ := by
    rw [norm_real,Real.norm_eq_abs,abs_of_pos tau_pos,tau];linarith [Real.pi_gt_three]
  apply (le_mul_of_one_le_left (norm_nonneg _) ht).trans
  rw [←norm_mul,mul_sub,←he,←hq,tw,tw,←integral_sub hi hj]
  set C := fare * Real.exp (-(L-a)/2) * growth t
  have hc : 0 ≤ C := mul_nonneg (mul_pos fare_pos (Real.exp_pos _)).le (growth_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_left hf.cost hc)
  rw [←integral_const_mul]
  apply norm_integral_le_of_norm_le (hf.weighted.const_mul C)
  filter_upwards with s
  rw [←mul_sub,norm_mul,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left ((packet hRH hL hH (t-s)).trans
    ((mul_le_mul_of_nonneg_left (growth_sub t s)
      (mul_pos fare_pos (Real.exp_pos _)).le).trans_eq (mul_assoc ..).symm)) (norm_nonneg _)

end Shape
end
end PartConvolve

section PartPitch
noncomputable section
namespace Shape
open Quarter Finset Complex MeasureTheory
open scoped Classical

def shapePart (B σ : ℝ) (f : Wave) (x : ℝ) := (B * tax + σ*density f x)/2
def pitch (l : ℝ) (n : ℕ) (B σ : ℝ) (f : Wave) (x : ℝ) :=
  deck l n x * shapePart B σ f x
def draw (b : ℝ → ℝ) := average volume b id

variable {l h B σ H a L : ℝ} {f : Wave} {b : ℝ → ℝ}

lemma Smooth.shapePart_bounds (hf : Smooth l h B f) (hs : |σ| = 1) (x : ℝ) :
    0 ≤ shapePart B σ f x ∧ shapePart B σ f x ≤ B*tax := by
  have hh : |σ*density f x| ≤ B*tax := by rw [abs_mul,hs,one_mul];exact hf.density_bound _
  unfold shapePart
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]

lemma Smooth.pitch_bounds (hf : Smooth l h B f) (hs : |σ| = 1) (n : ℕ) (x : ℝ) :
    0 ≤ pitch l n B σ f x ∧ pitch l n B σ f x ≤ B*tax := by
  have hh := hf.shapePart_bounds hs x
  exact ⟨mul_nonneg (deck_bounds l n x).1 hh.1,
    (mul_le_of_le_one_left hh.1 (deck_bounds l n x).2).trans hh.2⟩

lemma draw_int (hb : Integrable b) (t : ℝ) : Integrable fun x => (b x:ℂ)*atom x t :=
  hb.ofReal.mul_bdd (atom_at_cont id continuous_id t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => (atom_norm ..).le)

lemma draw_add (hb : Integrable b) {c : ℝ → ℝ} (hc : Integrable c) (t : ℝ) :
    draw (fun x => b x + c x) t = draw b t + draw c t := by
  simp only [draw,average,id_eq,ofReal_add,add_mul,integral_add (draw_int hb t) (draw_int hc t)]
lemma draw_mul (a : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    draw (fun x => a*b x) t = (a:ℂ)*draw b t := by
  simp only [draw,average,ofReal_mul,mul_assoc,integral_const_mul]
lemma slice_prod (L : ℝ) (hf : Smooth l h B f) :
    Integrable (fun x => slice L x * density f x) :=
  (slice_int L).mul_bdd (density_cont hf.int).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => (Real.norm_eq_abs _).le.trans (hf.density_bound _))

lemma slice_side (L B σ : ℝ) (f : Wave) :
    (fun x => slice L x * shapePart B σ f x) = fun x => (B*tax/2)*slice L x +
      σ/2*(slice L x*density f x) := by ext x : 1; unfold shapePart;ring

lemma side_int (L σ : ℝ) (hf : Smooth l h B f) :
    Integrable (fun x => slice L x * shapePart B σ f x) := by
  rw [slice_side]
  exact ((slice_int L).const_mul _).add ((slice_prod L hf).const_mul _)

lemma side_delta (hf : Smooth l h B f) (H a L σ t : ℝ) :
    atPr H a (fun x => slice L x * shapePart B σ f x) t -
      draw (fun x => slice L x * shapePart B σ f x) t =
    (↑(B*tax/2):ℂ) * (atPr H a (slice L) t - draw (slice L) t) +
    (↑(σ/2):ℂ) * (atPr H a (fun x => slice L x * density f x) t -
      draw (fun x => slice L x * density f x) t) := by
  rw [slice_side,draw_add ((slice_int L).const_mul _) ((slice_prod L hf).const_mul _),
    draw_mul,draw_mul]
  have he (b c : ℝ → ℝ) (v w : ℝ) : atPr H a (fun x => v*b x+w*c x) t =
      (v:ℂ)*atPr H a b t + (w:ℂ)*atPr H a c t := by
    rw [atPr,atPr,atPr,mul_sum,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun _ _ => ?_
    push_cast;ring
  rw [he];ring

lemma side_bound (hf : Smooth l h B f) (hs : |σ| = 1) (hRH : RiemannHypothesis)
    (hL : a ≤ L) (hH : L-a ≤ H) (t : ℝ) :
    ‖atPr H a (fun x => slice L x * shapePart B σ f x) t -
      draw (fun x => slice L x * shapePart B σ f x) t‖ ≤
      fare * Real.exp (-(L-a)/2) * growth t * (B*tax) := by
  have hb := hf.nn
  have ht := tax_pos
  rw [side_delta hf]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ B*tax/2),abs_div,hs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left (packet hRH hL hH t) (by positivity))
    (mul_le_mul_of_nonneg_left (tw_packet hf hRH hL hH t) (by positivity))).trans_eq (by ring)

end Shape
end
end PartPitch
