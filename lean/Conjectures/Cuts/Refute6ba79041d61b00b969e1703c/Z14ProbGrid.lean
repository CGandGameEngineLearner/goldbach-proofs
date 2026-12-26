import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z13Det

section PartProbGrid
noncomputable section
namespace Shape
open Finset Quarter BH04 Complex
open scoped Classical
variable {K k : ℕ} {L : ℝ}

def noise (K : ℕ) (L : ℝ) := 5*Real.sqrt K*Real.sqrt L

lemma real_noise (h : Raw K k) (hp : 0 < L) (hu : L ≤ K)
    (w : BlkIdx K → ℝ) (hw : ∀ e, |w e| ≤ 1) :
    High (qBlk K k) (2*Real.exp (-(2*L))) (fun ω =>
      |∑ e, w e * etaE (qBlk K k) e ω| ≤ noise K L) := by
  let z := Real.sqrt L / Real.sqrt K
  have hK := (aBox_bounds h.hK).hK_pos
  have hz : 0 < z := by unfold z;positivity
  have he : z ≤ 1 := (div_le_one (by positivity)).mpr (Real.sqrt_le_sqrt hu)
  have hd (e) : |z*w e| ≤ 1 := by
    rw [abs_mul,abs_of_pos hz]
    exact (mul_le_of_le_one_left (abs_nonneg _) he).trans (hw e)
  have hq := h.hq.hq01
  have hh : ∑ e, qBlk K k e * w e ^ 2 ≤ 3*(K:ℝ) := by
    refine le_trans (sum_le_sum ?_) (h.hq.hsum_all.trans
      (mul_le_mul_of_nonneg_left h.hM (by norm_num)))
    intro e _
    apply mul_le_of_le_one_right (hq e).1
    nlinarith [abs_le.mp (hw e)]
  refine high_tail hq ((probE_bernstein_abs hq w hz hd).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  apply (sub_le_sub (mul_le_mul_of_nonneg_left hh (sq_nonneg z)) le_rfl).trans
  have h1 : z^2 * (3*(K:ℝ)) = 3 * L := by
    unfold z
    rw [div_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hK.le];field_simp
  have h2 : z * noise K L = 5*L := by
    unfold z noise
    have hk := Real.sqrt_pos.mpr hK
    field_simp
    <;> nlinarith only [Real.sq_sqrt hp.le]
  linarith

def cpick (K k : ℕ) (w : BlkIdx K → ℂ) (ω : BlkIdx K → Bool) :=
  ∑ e, w e * (etaE (qBlk K k) e ω : ℂ)

lemma complex_noise (h : Raw K k) (hp : 0 < L) (hu : L ≤ K)
    (w : BlkIdx K → ℂ) (hw : ∀ e, ‖w e‖ ≤ 1) :
    High (qBlk K k) (4*Real.exp (-(2*L))) (fun ω =>
      ‖cpick K k w ω‖ ≤ 10*Real.sqrt K*Real.sqrt L) := by
  have hr := real_noise h hp hu (fun e => (w e).re) (fun e => (abs_re_le_norm _).trans (hw e))
  have hi := real_noise h hp hu (fun e => (w e).im) (fun e => (abs_im_le_norm _).trans (hw e))
  refine ((hr.both hi).weaken (le_of_eq (by ring : _ = 4*Real.exp (-(2*L))))).map ?_
  intro ω hω
  apply (norm_le_abs_re_add_abs_im _).trans
  rw [cpick,re_sum,im_sum]
  simp only [mul_re,mul_im,ofReal_re,ofReal_im,mul_zero,sub_zero,zero_add,add_zero]
  exact (add_le_add hω.1 hω.2).trans_eq (by unfold noise;ring)

def budgetL (K n : ℕ) := Real.log (base K) + Real.log ((n:ℝ)+1)
def noiseCost (K : ℕ) := 4 / (base K)^2 * (∑' n, summand n)

lemma noise_cost (hK : minK ≤ (K:ℝ)) (n : ℕ) :
    4*Real.exp (-(2*budgetL K n)) = 4 / (base K)^2 * summand n := by
  have hp : 0 < base K := (aBox_bounds hK).hN_pos
  rw [Real.exp_neg,two_mul,Real.exp_add,budgetL,Real.exp_add,Real.exp_log hp,Real.exp_log (by positivity)]
  unfold summand
  field_simp <;> ring

def OnGrid (K k : ℕ) (w : ℕ → BlkIdx K → ℂ) (ω : BlkIdx K → Bool) :=
  ∀ n, budgetL K n ≤ K → ‖cpick K k (w n) ω‖ ≤ 10*Real.sqrt K*Real.sqrt (budgetL K n)

lemma grid_high (h : Raw K k) (w : ℕ → BlkIdx K → ℂ) (hw : ∀ n e, ‖w n e‖ ≤ 1) :
    High (qBlk K k) (noiseCost K) (OnGrid K k w) := by
  have hs := summand_sum.hasSum.mul_left (4 / (base K)^2)
  refine high_all h.hq.hq01 (P:=fun n ω => budgetL K n ≤ K →
    ‖cpick K k (w n) ω‖ ≤ 10*Real.sqrt K*Real.sqrt (budgetL K n)) hs ?_
  intro n
  rw [←noise_cost h.hK]
  by_cases hh : budgetL K n ≤ K
  · have hp : 0 < budgetL K n := by
      have hn := Real.log_nonneg (by simp : 1 ≤ (n:ℝ)+1)
      unfold budgetL base;linarith [(aBox_bounds h.hK).hlogN]
    exact (complex_noise h hp hh (w n) (hw n)).map fun _ hw _ => hw
  · exact high_true h.hq.hq01 (by positivity) fun _ hi => (hh hi).elim

end Shape
end
end PartProbGrid

section PartSample
noncomputable section
namespace Shape
open Finset Quarter BH04
open scoped Classical

variable {K k m l r : ℕ} {V B R δ : ℝ}
def dev (K l : ℕ) := Real.sqrt (max ((K:ℝ) / l) 1)
lemma dev_ge (K l : ℕ) : 1 ≤ dev K l :=
  Real.one_le_sqrt.mpr (le_max_right ..)
lemma dev_pos (K l : ℕ) : 0 < dev K l := zero_lt_one.trans_le (dev_ge ..)
lemma dev_sq (K l : ℕ) : dev K l ^ 2 = max ((K:ℝ)/l) 1 := by
  exact Real.sq_sqrt (le_trans zero_le_one (le_max_right _ _))

lemma Budget.moment (h : Budget K k m V) (hl : 1 ≤ l) (hB : 0 ≤ B)
    (c : Finset (BlkIdx K) → ℝ) (hc : ∀ J ∈ univ.powersetCard l, |c J| ≤ B) :
    probE (qBlk K k) (fun ω => (chaos (qBlk K k) l c ω) ^ (2*m)) ≤
      (B * (V * dev K l)^l) ^ (2*m) := by
  have hv := h.vpos
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast h.hm
  have hp : (0:ℝ) < m := zero_lt_one.trans_le hm
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  let Q := 3 * ((m:ℝ)*l) * dev K l ^ 2
  have hq : (∑ e, qBlk K k e) ≤ Q := by
    apply h.hq.hsum_all.trans
    rw [show Q = 3*((m:ℝ)*l)*max ((K:ℝ)/l) 1 by rw [←dev_sq]]
    calc
      _ ≤ 3*(1*(l:ℝ))*((K:ℝ)/l) := by rw [one_mul,mul_assoc,mul_div_cancel₀ _ hl'.ne'];gcongr;exact_mod_cast h.hM
      _ ≤ _ := by gcongr;exact le_max_left ..
  have hmQ : (m:ℝ) * l ≤ Q := by
    have hh : 1 ≤ dev K l ^ 2 := one_le_pow₀ (dev_ge ..)
    exact (show (m:ℝ)*l ≤ 3*((m:ℝ)*l) by nlinarith).trans
      (le_mul_of_one_le_right (by positivity) hh)
  apply (raw_moment h.hq.hq01 hq h.hm hl hmQ c hB hc).trans
  rw [mul_pow B]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 : 6 * Real.exp 1 * (Real.exp 1 * (m:ℝ))^2 * Q / ((m:ℝ)*l) ≤ (V * dev K l)^2 := by
    have hb := (Real.sqrt_le_iff.mp h.h2).2
    rw [mul_pow V]
    exact le_trans (le_of_eq (by unfold Q;field_simp))
      (mul_le_mul_of_nonneg_right hb (sq_nonneg (dev K l)))
  refine (pow_le_pow_left₀ (by unfold Q; positivity) h1 (m*l)).trans_eq ?_
  rw [←pow_mul,←pow_mul];congr 1;ring

lemma Budget.full (h : Budget K k m V) (hl : 1 ≤ l) (r : ℕ) (hB : 0 < B)
    (c : Finset (BlkIdx K) → ℝ) (hc : ∀ J ∈ univ.powersetCard l, |c J| ≤ B) :
    High (qBlk K k) (cost K (l+r))
      (fun ω => |chaos (qBlk K k) l c ω| ≤ B * (V * dev K l)^l * V^(l+r)) := by
  have hv := h.vpos
  have hd := dev_pos K l
  refine high_tail h.hq.hq01 ?_
  exact (even_tail h.hq.hq01 (by positivity) m (h.moment hl hB.le c hc)).trans
    (h.buy (by positivity) (by positivity) _ le_rfl)

private lemma scale_q (h : Budget K k m V) (hR : 1 ≤ R) (hu : R ≤ (K:ℝ)) :
    let S := Real.sqrt (72*((k+1:ℕ):ℝ)) * Real.sqrt (K/R)
    1 ≤ S ∧ ∀ e, qBlk K k e ≤ S^2 * (R/(9*base K)) := by
  intro S
  have hp := (aBox_bounds h.hK).hK_pos
  have hr : 0 < R := by linarith
  constructor
  · exact one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr
      (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) k])) (Real.one_le_sqrt.mpr ((one_le_div hr).mpr hu))
  intro e
  apply (h.hq.hpt e).trans_eq
  dsimp only [S,base]
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Nat.cast_pow]
  field_simp
  norm_num

lemma Budget.short (h : Budget K k m V) (hl : 1 ≤ l)
    (hR : 1 ≤ R) (hu : R ≤ (K:ℝ)) (hd : 0 ≤ δ) (he : δ * R^l ≤ 1)
    (c : Finset (BlkIdx K) → ℝ) (hc : Cluster c l δ) (hb : ∀ J ∈ active c l, |c J| ≤ 1) :
    High (qBlk K k) (cost K l)
      (fun ω => |chaos (qBlk K k) l c ω| ≤ (V^2 * Real.sqrt (K/R))^l) := by
  have hv := h.vpos
  have hp := (aBox_bounds h.hK).hK_pos
  have hr : 0 < R := by linarith
  have hN : R ≤ 9 * base K := by
    rw [show base K=(K:ℝ)^2 by rw [base,Nat.cast_pow]]
    nlinarith
  let Z := Real.sqrt (72*((k+1:ℕ):ℝ))
  let D := Real.sqrt (K/R)
  let S := Z * D
  have hs := scale_q h hR hu
  have hz : 0 < Z := by unfold Z; positivity
  have hD : 0 < D := by unfold D; positivity
  have hA : 0 ≤ (2:ℝ)^(2*m*l)*(2*1) := by positivity
  refine high_tail h.hq.hq01 ?_
  apply (sparse_tail (m:=m) h.hq.hq01 (b:=fun _ => R/(9*base K)) (fun _ => by positivity)
    hs.1 hs.2 c hA (expose_cluster h.hK hd hc hR hN he zero_le_one hb)
    (by positivity)).trans
  apply h.buy (by positivity) (by positivity) l
  calc
    S^l * (2^(2*m*l)*(2*1)) * V^l ≤ S^l * (2^(2*m*l)*2^l) * V^l := by
      rw [mul_one]
      have hS : 0 < S := by unfold S;positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) (by omega)) (by positivity))
        (by positivity)) (by positivity)
    _ = (2^(2*m+1)*Z*V*D)^l := by
      rw [pow_mul (2:ℝ) (2*m) l,pow_succ]; unfold S; simp only [mul_pow];ring
    _ ≤ _ := by
      rw [sq]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.h1 hv.le) hD.le) _

end Shape
end
end PartSample

section PartSpikes
noncomputable section
namespace Shape
open Finset Quarter BH04
open scoped Classical

abbrev Pick (K : ℕ) := BlkIdx K → Bool
abbrev layers (K l : ℕ) := (univ : Finset (BlkIdx K)).powersetCard l

variable {K k m l : ℕ} {V R a b : ℝ}
def parity (J : Finset (BlkIdx K)) : ℝ := ∏ e ∈ J, sgnBlk K e
def coeff (k : ℕ) (ω : Pick K) (J : Finset (BlkIdx K)) :=
  ∏ e ∈ J, sgnBlk K e * etaE (qBlk K k) e ω

lemma parity_abs (J : Finset (BlkIdx K)) : |parity J| = 1 := by
  rw [parity,Finset.abs_prod]
  exact prod_eq_one fun e _ => by cases e <;> simp [sgnBlk]
lemma coeff_eq (k : ℕ) (ω : Pick K) (J : Finset (BlkIdx K)) :
    coeff k ω J = parity J * ∏ e ∈ J, etaE (qBlk K k) e ω := prod_mul_distrib

def spike (K : ℕ) (a b : ℕ) (J : Finset (BlkIdx K)) :=
  if a < raw K J ∧ raw K J ≤ b then parity J else 0

lemma spike_le (a b : ℕ) (J : Finset (BlkIdx K)) : |spike K a b J| ≤ 1 := by
  unfold spike;split <;> simp [parity_abs]

def HasSpikes (k l : ℕ) (V R : ℝ) (ω : Pick K) :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b * Real.exp (-(1/R^l)) ≤ a →
    |∑ J ∈ layers K l, if a < (raw K J:ℝ) ∧ (raw K J:ℝ) ≤ b then coeff k ω J else 0|
      ≤ (V^2*Real.sqrt (K/R))^l

lemma spike_range (K l : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    ∃ a' ∈ Icc 0 ((cap K)^l), ∀ i ∈ layers K l, (raw K i:ℝ) ≤ a ↔ raw K i ≤ a' := by
  refine ⟨min ⌊a⌋₊ ((cap K)^l),mem_Icc.mpr ⟨Nat.zero_le _,min_le_right ..⟩,?_⟩
  intro J hJ
  have hh : raw K J ≤ (cap K)^l := by
    have hu := raw_hi J
    rw [(mem_powersetCard.mp hJ).2,←cap_cast] at hu
    exact_mod_cast hu
  rw [le_min_iff, and_iff_left hh,Nat.le_floor_iff ha]

lemma Budget.spikes (h : Budget K k m V) (hl : 1 ≤ l) (hR : 1 ≤ R) (hu : R ≤ (K:ℝ)) :
    High (qBlk K k) ((1/100:ℝ)^l) (HasSpikes (K:=K) k l V R) := by
  let G := Icc 0 ((cap K)^l)
  let s := G ×ˢ G
  let P (ab : ℕ × ℕ) (ω : Pick K) := Cluster (spike K ab.1 ab.2) l (1/R^l) →
    |chaos (qBlk K k) l (spike K ab.1 ab.2) ω| ≤ (V^2*Real.sqrt (K/R))^l
  have hp : 0 < R := by linarith
  have hq := h.hq.hq01
  have hh (ab) (_ : ab ∈ s) : High (qBlk K k) (cost K l) (P ab) := by
    by_cases hc : Cluster (spike K ab.1 ab.2) l (1/R^l)
    · exact (h.short hl hR hu (by positivity) (by field_simp;exact le_rfl) _ hc
        (fun _ _ => spike_le ..)).map fun _ hw _ => hw
    · exact high_true hq (by unfold cost;positivity) fun _ hi => False.elim (hc hi)
  have hG : (s.card:ℝ) ≤ 4*((cap K:ℝ)^4)^l := by
    have h1 : (1:ℝ) ≤ cap K := by linarith [h.big]
    have h : (G.card:ℝ) ≤ 2 * (cap K:ℝ)^l := by
      simp [G];linarith [one_le_pow₀ h1 (n:=l)]
    rw [card_product,Nat.cast_mul]
    calc
      _ ≤ (2 * (cap K:ℝ)^l) * (2 * (cap K:ℝ)^l) := by gcongr
      _ = 4*((cap K:ℝ)^2)^l := by ring
      _ ≤ _ := by gcongr;norm_num
  refine ((high_fin hq s hh).weaken (grid_cost h.hK hl hG)).map ?_
  intro ω hw a b ha hab hb
  obtain ⟨u,hu,heu⟩ := spike_range K l a ha
  obtain ⟨v,hv,hev⟩ := spike_range K l b (ha.trans hab)
  have he (J : Finset (BlkIdx K)) (hJ : J ∈ layers K l) :
      (a < (raw K J:ℝ) ∧ (raw K J:ℝ) ≤ b) ↔ u < raw K J ∧ raw K J ≤ v := by
    rw [←not_le,heu J hJ,hev J hJ,not_le]
  have hm (J) (hJ : J ∈ active (spike K u v) l) :
      a < (raw K J:ℝ) ∧ (raw K J:ℝ) ≤ b := by
    obtain ⟨hi,hj⟩ := mem_filter.mp hJ
    exact (he J hi).mpr (by by_contra hn; exact hj (ite_eq_right hn))
  have hc : Cluster (spike K u v) l (1/R^l) := by
    intro i hi j hj
    have h1 := (hm j hj).1
    have h2 := (hm i hi).2
    have hh := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(1/R^l))).le
    nlinarith only [hh,h1,hb,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(1/R^l)))
      (Nat.cast_nonneg (α:=ℝ) (raw K i))]
  refine le_trans (le_of_eq ?_) (hw (u,v) (mem_product.mpr ⟨hu,hv⟩) hc)
  apply congrArg (fun x : ℝ => |x|)
  exact sum_congr rfl fun i hi => by
    simp only [he i hi,spike,coeff_eq,ite_mul,zero_mul]

lemma Budget.every_spike (h : Budget K k m V) (hR : 1 ≤ R) (hu : R ≤ (K:ℝ)) :
    High (qBlk K k) (1/99) (fun ω => ∀ l : ℕ, 1 ≤ l → HasSpikes k l V R ω) := by
  have hh := high_geom h.hq.hq01 (b:=1/100) (P:=fun i => HasSpikes k (i+1) V R)
    (fun i => by rw [←pow_succ'];exact h.spikes (by omega) hR hu)
  refine (hh.weaken (by norm_num : (1/100:ℝ)*(100/99) ≤ 1/99)).map ?_
  rintro ω hw (_|l) hl
  · omega
  · exact hw l

end Shape
end
end PartSpikes

section PartSampleCount
noncomputable section
namespace Shape
open Finset Quarter BH04 Complex
open scoped Classical
variable {K k : ℕ} {ω : Pick K}

def flag (K : ℕ) (b : Bool) : BlkIdx K → ℝ
  | Sum.inl _ => if b then 1 else 0
  | Sum.inr _ => if b then 0 else 1
lemma flag_le (b : Bool) (e : BlkIdx K) : |flag K b e| ≤ 1 := by
  cases e <;> cases b <;> simp [flag]

def freqW (K : ℕ) (b : Bool) (t : ℝ) (e : BlkIdx K) :=
  (flag K b e:ℂ) * osc t (Real.log (mBlk K e))
lemma freqW_le (b : Bool) (t : ℝ) (e : BlkIdx K) : ‖freqW K b t e‖ ≤ 1 := by
  rw [freqW,norm_mul,osc_norm,mul_one,norm_real,Real.norm_eq_abs];exact flag_le ..

def freqGrid (K : ℕ) (b : Bool) (n : ℕ) := freqW K b (n/(base K)^2)
def GoodGrid (k : ℕ) (ω : Pick K) := ∀ b : Bool, OnGrid K k (freqGrid K b) ω

lemma goodGrid_high (h : Raw K k) : High (qBlk K k) (2*noiseCost K) (GoodGrid (K:=K) k) := by
  have hh := high_fin h.hq.hq01 (univ : Finset Bool)
    (P:=fun b => OnGrid K k (freqGrid K b)) (fun b _ => grid_high h _ (fun n e => freqW_le ..))
  change High _ _ (fun ω => ∀ b, OnGrid K k (freqGrid K b) ω)
  simpa using hh

def hit (ω : Pick K) (e : BlkIdx K) : ℝ := if ω e then 1 else 0
def mass (b : Bool) (ω : Pick K) := ∑ e, flag K b e * hit ω e
def av (K k : ℕ) (b : Bool) := ∑ e, flag K b e * qBlk K k e

lemma hit_total (ω : Pick K) : ∑ e, hit ω e = mass true ω + mass false ω := by
  rw [mass,mass,←sum_add_distrib]
  exact sum_congr rfl fun e _ => by cases e <;> simp [flag]
lemma mass_down (ω : Pick K) : mass false ω =
    ∑ p : ↥(Q1Set K), if ω (Sum.inr p) then (1:ℝ) else 0 := by
  simp [mass,Fintype.sum_sum_type,hit,flag]

lemma log_cube (hK : minK ≤ (K:ℝ)) :
    40000 * (Real.log (base K))^3 ≤ K := by
  have h1 : 40000 ≤ Real.log (base K) := (aBox_bounds hK).hlogN
  have hp := (aBox_bounds hK).hK_pos
  have he : Real.exp (Real.log (base K)/2) = K := by
    rw [base,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num),Real.exp_log hp]
  set L := Real.log (base K)
  have hh := Real.pow_div_factorial_le_exp (L/2) (by linarith) 6
  rw [he] at hh
  norm_num [Nat.factorial] at hh
  have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 40000) h1 3
  nlinarith only [hh,mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ L^3),
    pow_nonneg (by linarith : 0 ≤ L) 3]

lemma noise_small (h : Raw K k) :
    10*Real.sqrt K*Real.sqrt (Real.log (base K)) ≤ (MBlk K k:ℝ)/10 := by
  have h1 : 40000 ≤ Real.log (base K) := (aBox_bounds h.hK).hlogN
  have hp : 0 < Real.log (base K) := by linarith
  have hm := h.hq.hM_lo
  rw [N_half] at hm
  have hh : (K:ℝ)/(2*Real.log (base K)) ≤ MBlk K k := by
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hm
    push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) K,Nat.cast_nonneg (α:=ℝ) k]
  apply le_trans _ (div_le_div_of_nonneg_right hh (by norm_num))
  rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt (Nat.cast_nonneg K)]
  nlinarith only [mul_le_mul_of_nonneg_left (log_cube h.hK) (Nat.cast_nonneg (α:=ℝ) K)]

lemma grid_zero (h : Raw K k) (hg : GoodGrid k ω) (b : Bool) :
    |mass b ω - av K k b| ≤ (MBlk K k:ℝ)/10 := by
  have h0 : budgetL K 0 = Real.log (base K) := by simp [budgetL]
  have hu : budgetL K 0 ≤ K := by
    rw [h0]; unfold base; linarith [logK_small h.hK,(aBox_bounds h.hK).hlogN]
  have he : cpick K k (freqGrid K b 0) ω = ((mass b ω - av K k b:ℝ):ℂ) := by
    rw [cpick,mass,av,←sum_sub_distrib,ofReal_sum]
    exact sum_congr rfl fun e _ => by
      cases hw : ω e <;> simp [freqGrid,freqW,osc,etaE,hit,mul_sub,hw]
  have ht := hg b 0 hu
  rw [he,norm_real,Real.norm_eq_abs,h0] at ht
  exact ht.trans (noise_small h)

structure Counts (k : ℕ) (ω : Pick K) : Prop where
  down : (MBlk K k:ℝ)/4 ≤ mass false ω
  total : ∑ e, hit ω e ≤ 4 * (K:ℝ)
  centered : ∑ e, |etaE (qBlk K k) e ω| ≤ 7 * (K:ℝ)

lemma good_counts (h : Raw K k) (hg : GoodGrid k ω) : Counts k ω := by
  have hu := (abs_le.mp (grid_zero h hg true)).2
  have hd := abs_le.mp (grid_zero h hg false)
  simp only [av,Fintype.sum_sum_type,flag, Bool.false_eq_true,↓reduceIte,zero_mul,one_mul,sum_const_zero,add_zero,zero_add] at hu hd
  have hq := h.hq
  have ht : (∑ e, hit ω e) ≤ 4*(K:ℝ) := by
    rw [hit_total]
    linarith [hd.2,hq.hq0_hi,hq.hq1_hi,h.hM,Nat.cast_nonneg (α:=ℝ) K]
  refine ⟨by linarith [hd.1,hq.hq1_lo,Nat.cast_nonneg (α:=ℝ) (MBlk K k)],ht,?_⟩
  calc
    _ ≤ ∑ e, (hit ω e + qBlk K k e) := by
      refine sum_le_sum fun e _ => ?_
      exact (abs_sub ..).trans_eq (by rw [abs_of_nonneg (hq.hq01 e).1,
        abs_of_nonneg (by split <;> simp)];rfl)
    _ ≤ _ := by rw [sum_add_distrib];linarith [hq.hsum_all,h.hM]

end Shape
end
end PartSampleCount
