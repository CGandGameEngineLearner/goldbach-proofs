import Conjectures.Goldbach.DswStepGammaProgression.GaugeStep

/- Input estimates and leading columns for two consecutive digits. -/
open Finset Filter GammaDwork GammaProg.RH GammaProg.RH.Toric Equiv
open scoped Classical Topology
noncomputable section
namespace GpFruit.Raw.Canonical.Gauge
variable {p t : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]
variable {M : Finset B} {x y z : Index B J} {a b : J → ℕ}

def inflate (p : ℕ) (x : Index B J) : Index B J :=
  (fun l => p*x.1 l,fun j => p*x.2 j)

lemma mass_inflate (p : ℕ) (x : Index B J) :
    mass (inflate p x) = p * mass x := by simp [mass,inflate,mul_sum]

lemma valid_inflate (p : ℕ) [Fact p.Prime] (hx : valid t M x) :
    valid t M (inflate p x) := by
  have hp := (Fact.out : p.Prime).pos
  refine ⟨fun i hi => Nat.mul_pos hp (hx.1 i hi),?_⟩
  have h := Nat.mul_le_mul_left p hx.2
  rw [Nat.mul_add] at h
  rw [mass_inflate,show degX (inflate p x) = p * degX x by simp [degX,inflate,mul_sum]]
  exact (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hp) _).trans h

lemma adv_zero (p : ℕ) (x : Index B J) : advances p 0 (inflate p x) x 0 := by
  simp [advances,inflate]

lemma adv_small {k : Digit B J} (h : advances p a x y k)
    (he : p * mass y ≤ mass x) : k = 0 := by
  have hz : (∑ l, ∑ j, k (l,j)) = 0 := by have := h.mass_eq;omega
  ext ⟨l,j⟩
  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz l (mem_univ _)) j (mem_univ _)

lemma adv_unique (ha : ∀ j, a j < p) (h : advances p a (inflate p x) y 0) :
    y = x ∧ a = 0 := by
  have hp := (Fact.out : p.Prime).pos
  have hc (j) : p*x.2 j = p*y.2 j + a j := by simpa [inflate] using h.2 j
  have hz : a = 0 := by
    funext j
    have hd : p ∣ a j := (Nat.dvd_add_right (dvd_mul_right p (y.2 j))).mp
      ((hc j) ▸ dvd_mul_right p (x.2 j))
    exact Nat.eq_zero_of_dvd_of_lt hd (ha j)
  refine ⟨Prod.ext (funext fun i => ?_) (funext fun j => ?_),hz⟩
  · apply Nat.eq_of_mul_eq_mul_left hp
    simpa [inflate] using (h.1 i).symm
  apply Nat.eq_of_mul_eq_mul_left hp
  simpa [hz] using (hc j).symm

variable (c : B → Option J → Bar p)

lemma entry_adv (h : entry c t M a y x ≠ 0) :
    ∃ k, advances p a x y k := by
  by_contra! he
  apply h
  have hz : raw c a y x = 0 := by
    refine (tsum_congr (g:=fun _ => (0:ℂ_[p])) ?_).trans tsum_zero
    intro k
    exact if_neg (he k)
  simp [entry,hz]

lemma entry_flat (hx : valid t M x) :
    entry c t M 0 x (inflate p x) = normFac p M x (inflate p x) := by
  rw [entry,if_pos ⟨hx,valid_inflate p hx⟩,raw,tsum_eq_single 0]
  · simp [slice,adv_zero,term,thCoeff,artinHasseCoeff_zero]
  intro k hk
  rw [slice,if_neg]
  exact fun h => hk (adv_small h (mass_inflate p x).ge)

def light (t : ℕ) (M : Finset B) (a : J → ℕ) : Op p (Index B J) :=
  (p:ℂ_[p])^Fintype.card B • operator c t M a

lemma light_entry (t : ℕ) (M : Finset B) (a : J → ℕ) (x y : Index B J) :
    light c t M a (basis p x) y =
      (p:ℂ_[p])^Fintype.card B * entry c t M a y x := by
  rw [light,ContinuousLinearMap.smul_apply,WeightedC0.smul_apply,op_basis]

lemma light_advance (h : light c t M a (basis p x) y ≠ 0) :
    ∃ k, advances p a x y k := by
  rw [light_entry] at h
  exact entry_adv c (right_ne_zero_of_mul h)

lemma light_bound (t : ℕ) (M : Finset B) (a : J → ℕ) (x y : Index B J) :
    ‖light c t M a (basis p x) y‖ ≤ rate p ^ mass y := by
  rw [light_entry,norm_mul,norm_pow,norm_p_padicComplex]
  refine (mul_le_mul_of_nonneg_left (entry_bound _ _ _ _ _ _)
    (pow_nonneg (rate_pos p).le _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by unfold height;omega)

def lead (p : ℕ) [Fact p.Prime] (M : Finset B) (x : Index B J) :=
  (p:ℂ_[p])^Fintype.card B * normFac p M x (inflate p x)

lemma lead_norm (p : ℕ) [Fact p.Prime] (hx : valid t ∅ x) :
    ‖lead p ∅ x‖ = rate p ^ mass x := by
  have he := normFac_cancel (adv_zero p x) hx
  simp only [Pi.zero_apply,sum_const_zero,pow_zero,mul_one] at he
  rw [lead,norm_mul,norm_pow,norm_p_padicComplex,he,← pow_add]
  have hm := hx.mass
  rw [height,card_empty,add_zero,add_tsub_cancel_of_le (by simpa using hm),rate]

def head (p : ℕ) [Fact p.Prime] (M : Finset B) (a : J → ℕ) (x : Index B J) :=
  if a = 0 then lead p M x • basis p x else 0

lemma light_equal (ha : ∀ j, a j < p) (hx : valid t M x) (he : mass y ≤ mass x) :
    light c t M a (basis p (inflate p x)) y = head p M a x y := by
  by_cases h : y = x ∧ a = 0
  · obtain ⟨rfl,rfl⟩ := h
    rw [light_entry,entry_flat c hx,head,if_pos rfl,WeightedC0.smul_apply,basis,pt_apply,
      if_pos rfl,mul_one]
    rfl
  have hz : light c t M a (basis p (inflate p x)) y = 0 := by
    by_contra hh
    obtain ⟨k,hk⟩ := light_advance c hh
    have hz := adv_small hk (by rw [mass_inflate]; exact Nat.mul_le_mul_left p he)
    subst k
    exact h (adv_unique ha hk)
  rw [hz,head]
  split
  next ha' =>
    have hn : y ≠ x := fun hy => h ⟨hy,ha'⟩
    simp [basis,pt_apply,hn,Ne.symm hn]
  rfl


lemma light_remainder (ha : ∀ j, a j < p) (hx : valid t M x) (y : Index B J) :
    ‖(light c t M a (basis p (inflate p x)) - head p M a x) y‖ ≤ rate p ^ mass y := by
  rw [WeightedC0.sub_apply]
  by_cases he : mass y ≤ mass x
  · rw [light_equal c ha hx he,sub_self,norm_zero]
    exact pow_nonneg (rate_pos p).le _
  have hn : y ≠ x := fun h => he (congrArg mass h).le
  have hz : head p M a x y = 0 := by
    rw [head]
    split <;> simp [basis,pt_apply,hn,Ne.symm hn]
  rw [hz,sub_zero]
  exact light_bound _ _ _ _ _ _

def twin (t : ℕ) (M : Finset B) (a b : J → ℕ) :=
  light (powerUp c) t M b * light c t M a

lemma twin_factor (t : ℕ) (M : Finset B) (a b : J → ℕ) :
    twin c t M a b =
      ((p:ℂ_[p])^Fintype.card B)^2 •
        (operator (powerUp c) t M b * operator c t M a) := by
  rw [twin,light,light,smul_mul_assoc,mul_smul_comm,smul_smul,sq]

lemma mass_step (h : light c t M a (basis p x) y ≠ 0) : mass x ≤ p * mass y := by
  obtain ⟨k,hk⟩ := light_advance c h
  rw [← hk.mass_eq]
  exact Nat.le_add_left _ _

lemma pair_bound {m n r : ℕ} (h : m ≤ p*n) (h' : n ≤ p*r) :
    rate p ^ n * rate p ^ r ≤ ‖root p‖ ^ m := by
  apply le_of_pow_le_pow_left₀ (pow_ne_zero 2 (Fact.out : p.Prime).ne_zero) (by positivity)
  rw [← pow_add,← pow_mul,← pow_mul,mul_comm m,pow_mul ‖root p‖,root_val,← pow_mul]
  apply pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le
  have h1 := Nat.mul_le_mul_left p h
  have h2 := h.trans (Nat.mul_le_mul_left p h')
  nlinarith

lemma twin_bound (t : ℕ) (M : Finset B) (a b : J → ℕ) (x : Index B J) :
    ‖twin c t M a b (basis p x)‖ ≤ ‖root p‖ ^ mass x := by
  apply (WeightedC0.norm_le_iff (by positivity : 0 ≤ ‖root p‖ ^ mass x)).mpr
  intro z
  rw [PosReal.one_val,mul_one,twin,ContinuousLinearMap.mul_apply]
  apply Rank.Tate.output_bound _ _ _ (by positivity)
  intro y
  change ‖light c t M a (basis p x) y‖ * ‖light (powerUp c) t M b (basis p y) z‖ ≤ _
  by_cases h : light c t M a (basis p x) y = 0
  · rw [h,norm_zero,zero_mul]; positivity
  by_cases h' : light (powerUp c) t M b (basis p y) z = 0
  · rw [h',norm_zero,mul_zero]; positivity
  exact (mul_le_mul (light_bound _ _ _ _ _ _) (light_bound _ _ _ _ _ _) (norm_nonneg _)
    (pow_nonneg (rate_pos p).le _)).trans (pair_bound (mass_step c h) (mass_step (powerUp c) h'))

def column (t : ℕ) (M : Finset B) (a b : J → ℕ) (x : Index B J) :=
  (root p ^ mass x)⁻¹ • twin c t M a b (basis p x)

lemma column_norm (t : ℕ) (M : Finset B) (a b : J → ℕ) (x : Index B J) :
    ‖column c t M a b x‖ ≤ 1 := by
  rw [column,norm_smul,norm_inv,norm_pow,inv_mul_le_iff₀
    (pow_pos (norm_pos_iff.mpr (root_ne p)) _),mul_one]
  exact twin_bound _ _ _ _ _ _

def arrow (t : ℕ) (M : Finset B) (a b : J → ℕ) : Op p (Index B J) :=
  WeightedC0.mkCLM (column c t M a b) 1 zero_le_one
    (fun i => by rw [PosReal.one_val,mul_one];exact column_norm _ _ _ _ _ _)

lemma arrow_norm (t : ℕ) (M : Finset B) (a b : J → ℕ) : ‖arrow c t M a b‖ ≤ 1 :=
  WeightedC0.norm_mkCLM_le _ _ _ _

lemma arrow_basis (t : ℕ) (M : Finset B) (a b : J → ℕ) (x : Index B J) :
    arrow c t M a b (basis p x) = column c t M a b x := mk_points _ _ _ _

lemma arrow_scale (t : ℕ) (M : Finset B) (a b : J → ℕ) :
    arrow c t M a b * scale p B J = twin c t M a b := by
  apply eq_points
  intro x
  rw [ContinuousLinearMap.mul_apply,scale_basis,map_smul,arrow_basis,column,
    smul_inv_smul₀ (pow_ne_zero _ (root_ne p))]


lemma light_single (ha : ∀ j, a j < p) (hx : valid t M x) :
    ‖light c t M a (basis p (inflate p x)) - head p M a x‖ ≤ rate p ^ (mass x+1) := by
  apply (WeightedC0.norm_le_iff (pow_nonneg (rate_pos p).le _)).mpr
  intro y
  rw [PosReal.one_val,mul_one]
  by_cases h : mass y ≤ mass x
  · rw [WeightedC0.sub_apply,light_equal c ha hx h,sub_self,norm_zero]
    exact pow_nonneg (rate_pos p).le _
  exact (light_remainder c ha hx y).trans
    (pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by omega))

def twice (p : ℕ) (x : Index B J) := inflate p (inflate p x)

lemma double_tail (ha : ∀ j, a j < p) (hx : valid t M x) (b : J → ℕ) :
    ‖light (powerUp c) t M b
      (light c t M a (basis p (twice p x)) - head p M a (inflate p x))‖ ≤
      rate p ^ ((p+1)*mass x+1) := by
  apply (WeightedC0.norm_le_iff (pow_nonneg (rate_pos p).le _)).mpr
  intro z
  rw [PosReal.one_val,mul_one]
  apply Rank.Tate.output_bound _ _ _ (pow_nonneg (rate_pos p).le _)
  intro y
  by_cases h : mass y ≤ mass (inflate p x)
  · rw [twice,WeightedC0.sub_apply,light_equal c ha (valid_inflate p hx) h,sub_self,
      norm_zero,zero_mul]
    exact pow_nonneg (rate_pos p).le _
  by_cases h' : light (powerUp c) t M b (basis p y) z = 0
  · change _ * ‖light (powerUp c) t M b (basis p y) z‖ ≤ _
    rw [h',norm_zero,mul_zero]
    exact pow_nonneg (rate_pos p).le _
  refine (mul_le_mul (light_remainder c ha (valid_inflate p hx) y)
    (light_bound (powerUp c) t M b y z) (norm_nonneg _) (pow_nonneg (rate_pos p).le _)).trans ?_
  rw [← pow_add]
  apply pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le
  rw [mass_inflate] at h
  have hv := mass_step _ h'
  have hm : mass x < mass z := by
    by_contra! hn
    exact h (hv.trans (Nat.mul_le_mul_left _ hn))
  rw [Nat.add_mul,one_mul]
  omega

def main (p : ℕ) [Fact p.Prime] (a b : J → ℕ) (x : Index B J) :=
  if a = 0 ∧ b = 0 then
    (lead p ∅ (inflate p x) * lead p ∅ x) • basis p x else 0

lemma double_head (hb : ∀ j, b j < p) (hx : valid t ∅ x) (a : J → ℕ) :
    ‖light (powerUp c) t ∅ b (head p ∅ a (inflate p x)) - main p a b x‖ ≤
    rate p ^ ((p+1)*mass x+1) := by
  by_cases ha : a = 0
  · rw [head,if_pos ha,map_smul]
    have he : main p a b x = lead p ∅ (inflate p x) • head p ∅ b x := by
      by_cases hb' : b = 0 <;> simp [head,main,ha,hb',smul_smul]
    rw [he,← smul_sub,norm_smul,lead_norm p (valid_inflate p hx),mass_inflate]
    refine (mul_le_mul_of_nonneg_left (light_single (powerUp c) hb hx)
      (pow_nonneg (rate_pos p).le _)).trans ?_
    rw [← pow_add,Nat.add_mul,one_mul,add_assoc]
  simp only [head,main,ha,false_and,ite_false,map_zero,sub_self,norm_zero]
  exact pow_nonneg (rate_pos p).le _

lemma twin_gap (ha : ∀ j, a j < p) (hb : ∀ j, b j < p) (hx : valid t ∅ x) :
    ‖twin c t ∅ a b (basis p (twice p x)) - main p a b x‖ ≤
    rate p ^ ((p+1)*mass x+1) := by
  rw [twin,ContinuousLinearMap.mul_apply,
    ← sub_add_sub_cancel _ (light (powerUp c) t ∅ b (head p ∅ a (inflate p x))),← map_sub]
  exact (WeightedC0.norm_add_le_max _ _).trans
    (max_le (double_tail c ha hx b) (double_head c hb hx a))


def bridge (t : ℕ) (M : Finset B) (a b : J → ℕ) :=
  arrow c t M a b * (change c * scale p B J)

lemma norm_scale (p : ℕ) [Fact p.Prime] (B J : Type) [Fintype B] [Fintype J] :
    ‖scale p B J‖ ≤ 1 := by
  apply op_bound_basis _ zero_le_one
  intro x
  rw [scale_basis,norm_smul,norm_pow,basis,pt_norm,PosReal.one_val,mul_one]
  exact pow_le_one₀ (norm_nonneg _) (root_small p).le

lemma bridge_bound (t : ℕ) (M : Finset B) (a b : J → ℕ) :
    ‖bridge c t M a b‖ ≤ 1 := by
  rw [bridge]
  exact (norm_mul_le _ _).trans (mul_le_one₀ (arrow_norm _ _ _ _ _) (norm_nonneg _)
    ((norm_mul_le _ _).trans (mul_le_one₀ (change_norm c) (norm_nonneg _) (norm_scale _ _ _))))

def err (p : ℕ) [Fact p.Prime] := max (ratio p) (rate p)

lemma err_pos (p : ℕ) [Fact p.Prime] : 0 < err p := (ratio_pos p).trans_le (le_max_left _ _)
lemma err_lt (p : ℕ) [Fact p.Prime] : err p < 1 := max_lt (ratio_lt p) (rate_lt_one p)

def pivot (p : ℕ) [Fact p.Prime] (x : Index B J) :=
  lead p ∅ (inflate p x) * lead p ∅ x

lemma pivot_norm (p : ℕ) [Fact p.Prime] (hx : valid t ∅ x) :
    ‖pivot p x‖ = rate p ^ ((p+1)*mass x) := by
  rw [pivot,norm_mul,lead_norm p (valid_inflate p hx),lead_norm p hx,
    mass_inflate,← pow_add,Nat.add_mul,one_mul]

lemma scale_twice (p : ℕ) [Fact p.Prime] (x : Index B J) :
    ‖scale p B J (basis p (twice p x))‖ = rate p ^ ((p+1)*mass x) := by
  rw [scale_basis,norm_smul,norm_pow,basis,pt_norm,PosReal.one_val,mul_one,twice,mass_inflate,
    mass_inflate,← mul_assoc,← sq,pow_mul,root_val,← pow_mul]

lemma compare_twin (t : ℕ) (a b : J → ℕ) (x : Index B J) :
    ‖bridge c t ∅ a b (basis p (twice p x)) - twin c t ∅ a b (basis p (twice p x))‖ ≤
      ratio p * rate p ^ ((p+1)*mass x) := by
  rw [bridge,← arrow_scale,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,← map_sub]
  refine ((arrow c t ∅ a b).le_of_opNorm_le (arrow_norm _ _ _ _ _) _).trans ?_
  rw [one_mul,← scale_twice]
  exact (change c - 1).le_of_opNorm_le (change_err c) _

def pad (p : ℕ) [Fact p.Prime] (x : Index B J) :=
  (pivot p x)⁻¹ • basis p (twice p x)

lemma approximate_point (ha : ∀ j, a j < p) (hb : ∀ j, b j < p) (hx : valid 0 ∅ x) :
    ‖bridge c 0 ∅ a b (pad p x) - (if a = 0 ∧ b = 0 then basis p x else 0)‖ ≤ err p := by
  have hp : 0 < ‖pivot p x‖ := by rw [pivot_norm p hx];exact pow_pos (rate_pos p) _
  have h : (if a = 0 ∧ b = 0 then basis p x else 0) = (pivot p x)⁻¹ • main p a b x := by
    rw [main]
    split
    · exact (inv_smul_smul₀ (norm_pos_iff.mp hp) (basis p x)).symm
    rw [smul_zero]
  rw [pad,map_smul,h,← smul_sub,norm_smul,norm_inv,inv_mul_le_iff₀ hp,pivot_norm p hx,
    mul_comm _ (err p),← sub_add_sub_cancel _ (twin c 0 ∅ a b (basis p (twice p x)))]
  apply (WeightedC0.norm_add_le_max _ _).trans
  refine max_le ((compare_twin c _ _ _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (pow_nonneg (rate_pos p).le _))) ((twin_gap c ha hb hx).trans ?_)
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (rate_pos p).le _)

theorem approximate {v : Space p (Index B J)} (hv : lives 0 ∅ v) (hn : ‖v‖ ≤ 1) :
    ∃ u : Space p (Index B J), lives 0 ∅ u ∧
      ∀ a b : J → ℕ, (∀ j, a j < p) → (∀ j, b j < p) →
        ‖bridge c 0 ∅ a b u - (if a = 0 ∧ b = 0 then v else 0)‖ ≤ err p := by
  obtain ⟨s,hs⟩ := (Metric.tendsto_nhds.mp (hasSum_points v) _ (err_pos p)).exists
  rw [dist_eq_norm] at hs
  refine ⟨∑ x ∈ s, v x • pad p x,?_,?_⟩
  · intro i hi
    rw [WeightedC0.sum_apply]
    apply sum_eq_zero
    intro x _
    by_cases hx : valid 0 ∅ x
    · rw [pad,WeightedC0.smul_apply,WeightedC0.smul_apply,
        show basis p (twice p x) i = 0 from
          Cut.live_basis p (valid_inflate p (valid_inflate p hx)) i hi,mul_zero,mul_zero]
    rw [hv x hx,zero_smul,WeightedC0.zero_apply]
  intro a b ha hb
  let f := fun x : Index B J => if a = 0 ∧ b = 0 then basis p x else 0
  rw [map_sum,← sub_add_sub_cancel _ (∑ x ∈ s, v x • f x)]
  apply (WeightedC0.norm_add_le_max _ _).trans
  refine max_le ?_ ?_
  · rw [← sum_sub_distrib]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (err_pos p).le
    intro x _
    rw [map_smul,← smul_sub,norm_smul]
    by_cases hx : valid 0 ∅ x
    · exact (mul_le_of_le_one_left (norm_nonneg _) ((Rank.Tate.term_norm v _).trans hn)).trans
        (approximate_point c ha hb hx)
    rw [hv x hx,norm_zero,zero_mul]
    exact (err_pos p).le
  by_cases h : a = 0 ∧ b = 0
  · simp only [f,h,ite_true]
    exact hs.le
  simp only [f,h,ite_false,smul_zero,sum_const_zero,sub_self,norm_zero]
  exact (err_pos p).le


variable {v : Space p (Index B J)}

lemma arrow_scaled (t : ℕ) (M : Finset B) (a b : J → ℕ) (x : Space p (Index B J)) :
    arrow c t M a b (scale p B J x) =
    ((p:ℂ_[p])^Fintype.card B)^2 •
      operator (powerUp c) t M b (operator c t M a x) := by
  rw [← ContinuousLinearMap.mul_apply,arrow_scale,twin_factor,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply]

lemma arrow_live (t : ℕ) (M : Finset B) (a b : J → ℕ) (v : Space p (Index B J)) :
    lives t M (arrow c t M a b v) := by
  refine Cut.maps_live (P:=fun _ => True) (Q:=valid t M) (F:=arrow c t M a b) ?_ v (fun _ h => (h trivial).elim)
  intro x _ y hy
  change arrow c t M a b (basis p x) y = 0
  rw [arrow_basis,column,twin_factor,WeightedC0.smul_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,WeightedC0.smul_apply,
    op_lives _ _ _ _ _ _ hy,mul_zero,mul_zero]

lemma bridge_live (t : ℕ) (M : Finset B) (a b : J → ℕ) (v : Space p (Index B J)) :
    lives t M (bridge c t M a b v) := arrow_live c t M a b _

def load (c : B → Option J → Bar p) := change c * scale p B J

lemma load_live (hv : lives t M v) : lives t M (load c v) := change_live c (scale_live hv)

lemma scaled_test (U V : Op p (Index B J))
    (h : ∀ x, lives t M x → U (scale p B J x) = V (scale p B J x))
    (hv : lives t M v) : U v = V v := by
  refine on_lives ?_ v hv
  intro x hx
  have he := h (basis p x) (Cut.live_basis p hx)
  rw [scale_basis,map_smul,map_smul] at he
  exact (smul_right_injective _ (pow_ne_zero _ (root_ne p))) he

lemma packet (ha : ∀ j, a j < p) (hb : ∀ j, b j < p)
    (hta : permits p t a) (htb : permits p t b) :
    Branch c (powerUp (powerUp c)) t 1 (p*p) (fun j => a j + p*b j)
      (fun M => twin c t M a b) := by
  have hh := (step_branch c ha hta).comp (step_branch (powerUp c) hb htb)
  simp only [one_mul,Perm.one_apply] at hh
  refine ⟨?_,?_,?_,?_⟩
  · intro M
    rw [← arrow_scale]
    exact (norm_mul_le _ _).trans
      (mul_le_one₀ (arrow_norm _ _ _ _ _) (norm_nonneg _) (norm_scale _ _ _))
  · intro M v hv
    rw [← arrow_scale]
    rw [ContinuousLinearMap.mul_apply]
    exact arrow_live c t M a b _
  · intro M i hi v hv
    have he := hh.y M i hi v hv
    simp only [ContinuousLinearMap.comp_apply] at he
    simp only [twin_factor,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,he,map_smul]
  intro M j v hv
  have he := hh.x M j v hv
  simp only [ContinuousLinearMap.comp_apply] at he
  simp only [twin_factor,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,he,
    smul_add,map_smul]
  rw [smul_comm _ ((↑(p*p:ℕ)):ℂ_[p]),smul_comm _ ((↑(a j + p*b j:ℕ)):ℂ_[p])]

lemma bridge_y (ha : ∀ j, a j < p) (hb : ∀ j, b j < p)
    (hta : permits p t a) (htb : permits p t b) {i : B} (hi : i ∈ M)
    (hv : lives t M v) :
    bridge c t (M.erase i) a b (Raw.Dy c i v) =
      Dy (powerUp (powerUp c)) i (bridge c t M a b v) := by
  let D := Dy (powerUp (powerUp c)) i
  let L := arrow c t (M.erase i) a b
  let R := arrow c t M a b
  have hw : (L * scaledDy c i) (load c v) = (D * R) (load c v) := by
    refine scaled_test _ _ ?_ (load_live c hv)
    intro x hx
    rw [← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,
      mul_assoc,← scale_Dy,← mul_assoc,mul_assoc D]
    unfold L R
    rw [arrow_scale,arrow_scale]
    exact (packet c ha hb hta htb).y M i hi x hx
  change L ((change c * scale p B J) (Raw.Dy c i v)) = D (R (load c v))
  rw [← ContinuousLinearMap.mul_apply _ (Raw.Dy c i),change_Dy]
  exact hw

lemma bridge_x (ha : ∀ j, a j < p) (hb : ∀ j, b j < p)
    (hta : permits p t a) (htb : permits p t b) (j : J)
    (hv : lives t M v) :
    bridge c t M a b (Raw.Dx c j v) =
      ((↑(p*p:ℕ)):ℂ_[p]) • Dx (powerUp (powerUp c)) j (bridge c t M a b v) +
      ((↑(a j+p*b j:ℕ)):ℂ_[p]) • bridge c t M a b v := by
  let D := Dx (powerUp (powerUp c)) j
  let L := arrow c t M a b
  let O := ((↑(p*p:ℕ)):ℂ_[p]) • (D * L) + ((↑(a j+p*b j:ℕ)):ℂ_[p]) • L
  have hw : (L * scaledDx c j) (load c v) = O (load c v) := by
    refine scaled_test _ _ ?_ (load_live c hv)
    intro x hx
    rw [← ContinuousLinearMap.mul_apply (L * scaledDx c j),mul_assoc,← scale_Dx,← mul_assoc]
    unfold O L
    rw [arrow_scale,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply D,
      ← ContinuousLinearMap.mul_apply (arrow c t M a b),arrow_scale]
    exact (packet c ha hb hta htb).x M j x hx
  change L ((change c * scale p B J) (Raw.Dx c j v)) = O (load c v)
  rw [← ContinuousLinearMap.mul_apply _ (Raw.Dx c j),change_Dx]
  exact hw


lemma load_raise (j : Option J) :
    Commute (load c) (along p (raiseX j)) :=
  (Commute.mul_right (raise_comm c j) (scale_raise p j)).symm

lemma loaded (t : ℕ) (M : Finset B) (a b : J → ℕ) (v : Space p (Index B J)) :
    bridge c t M a b v = arrow c t M a b (load c v) := rfl

lemma load_line (j : Option J) (v : Space p (Index B J)) :
    load c (along p (raiseX j) v) = along p (raiseX j) (load c v) :=
  DFunLike.congr_fun (load_raise c j).eq v

lemma raise_scale (p : ℕ) [Fact p.Prime] (j : Option J) (v : Space p (Index B J)) :
    along p (raiseX j) (scale p B J v) = scale p B J (along p (raiseX j) v) :=
  by rw [← ContinuousLinearMap.mul_apply,(scale_raise p j).eq,ContinuousLinearMap.mul_apply]

lemma bridge_up (t : ℕ) (hta : permits p t a) (b : J → ℕ)
    (j : J) (hv : lives (t+1) M v) :
    bridge c t M (up a j) b (along p (raiseX (some j)) v) =
      bridge c t M a b v := by
  rw [loaded,loaded,load_line]
  refine scaled_test ((arrow c t M (up a j) b) * along p (raiseX (some j)))
    (arrow c t M a b) ?_ (load_live c hv)
  intro x hx
  rw [ContinuousLinearMap.mul_apply,raise_scale,arrow_scaled,arrow_scaled,chain_up hta c j x hx]

lemma bridge_zero (hta : permits p (t+1) a) (htb : permits p (t+1) b)
    (hv : lives (t+1) M v) :
    bridge c t M a b v = bridge c (t+1) M a b v := by
  rw [loaded,loaded]
  refine scaled_test _ _ ?_ (load_live c hv)
  intro x hx
  rw [arrow_scaled,arrow_scaled,chain_zero hta c x hx,
    chain_zero htb (powerUp c) _ (op_lives _ _ _ _ _)]

lemma bridge_mid (hta : permits p (t+1) a) (htb : permits p t b) {j : J} (ha : a j = p-1)
    (hv : lives (t+1) M v) :
    bridge c t M (reset a j) (up b j) (along p (raiseX (some j)) v) =
      bridge c t M a b v := by
  rw [loaded,loaded,load_line]
  refine scaled_test ((arrow c t M (reset a j) (up b j)) * along p (raiseX (some j)))
    (arrow c t M a b) ?_ (load_live c hv)
  intro x hx
  rw [ContinuousLinearMap.mul_apply,raise_scale,arrow_scaled,arrow_scaled,chain_hit hta c ha x hx,
    chain_up htb (powerUp c) j _ (op_lives _ _ _ _ _),chain_zero hta c x hx]

lemma bridge_hit (hta : permits p (t+1) a) (htb : permits p (t+1) b)
    {j : J} (ha : a j = p-1) (hb : b j = p-1) (hv : lives (t+1) M v) :
    bridge c t M (reset a j) (reset b j) (along p (raiseX (some j)) v) =
      along p (raiseX (some j)) (bridge c (t+1) M a b v) := by
  rw [loaded,loaded,load_line]
  refine scaled_test ((arrow c t M (reset a j) (reset b j)) * along p (raiseX (some j)))
    (along p (raiseX (some j)) * arrow c (t+1) M a b) ?_ (load_live c hv)
  intro x hx
  rw [ContinuousLinearMap.mul_apply,raise_scale,arrow_scaled,ContinuousLinearMap.mul_apply,
    arrow_scaled,chain_hit hta c ha x hx,chain_hit htb (powerUp c) hb _ (op_lives _ _ _ _ _),map_smul]


def lo (p : ℕ) (a : J → ℕ) (j : J) := a j % p
def hi (p : ℕ) (a : J → ℕ) (j : J) := a j / p

lemma lo_lt (p : ℕ) [Fact p.Prime] (a : J → ℕ) (j : J) : lo p a j < p :=
  Nat.mod_lt _ (Fact.out : p.Prime).pos

lemma hi_lt (ha : ∀ j, a j < p*p) (j : J) : hi p a j < p :=
  (Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).mpr (ha j)

lemma split_of {d : J → ℕ} (ha : ∀ j, a j < p) (h : ∀ j, d j = a j + p * b j) :
    lo p d = a ∧ hi p d = b := by
  constructor
  · funext j
    rw [lo,h j,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (ha j)]
  funext j
  rw [hi,h j,Nat.add_mul_div_left _ _ (Fact.out : p.Prime).pos,Nat.div_eq_of_lt (ha j),zero_add]

lemma split_max {j : J} (ha : a j = p*p-1) :
    lo p a j = p-1 ∧ hi p a j = p-1 := by
  have hp := (Fact.out : p.Prime).pos
  have he : a j = (p-1) + p*(p-1) := by
    have hl : p ≤ p*p := Nat.le_mul_of_pos_left p hp
    rw [ha,Nat.mul_sub_one];omega
  have hl : p-1 < p := by omega
  rw [lo,hi,he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl,
    Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hl,zero_add]
  exact ⟨rfl,rfl⟩

lemma permits_one {j : J} (ha : a j = p-1) : permits p 1 a := by
  rw [permits,mul_one,← ha]
  exact single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_univ j)

lemma split_up (a : J → ℕ) (j : J) :
    (lo p a j < p-1 ∧ lo p (up a j) = up (lo p a) j ∧ hi p (up a j) = hi p a) ∨
    (lo p a j = p-1 ∧ lo p (up a j) = reset (lo p a) j ∧ hi p (up a j) = up (hi p a) j) := by
  have hp := (Fact.out : p.Prime).pos
  have he (i) : lo p a i + p * hi p a i = a i := Nat.mod_add_div _ _
  by_cases h : lo p a j < p-1
  · left
    refine ⟨h,split_of (a:=up (lo p a) j) (fun i => ?_) ?_⟩
    · by_cases hi : i = j
      · simp only [up,hi,ite_true]; omega
      simpa [up,hi] using lo_lt p a i
    intro i
    simp only [up,add_right_comm _ (if i = j then 1 else 0) (p * hi p a i),he]
  have hn := lo_lt p a j
  have hm : lo p a j = p-1 := by omega
  right
  refine ⟨hm,split_of (a:=reset (lo p a) j) (fun i => ?_) ?_⟩
  · rw [reset]
    split
    · exact hp
    exact lo_lt p a _
  intro i
  by_cases hu : i = j
  · subst i
    simp only [up,reset,ite_true,Nat.mul_add,mul_one,zero_add]
    have := he j
    omega
  simp [up,reset,hu,he]

def pair (t : ℕ) (M : Finset B) (a : J → ℕ) :=
  bridge c t M (lo p a) (hi p a)

lemma pair_up (a : J → ℕ) (j : J) (hv : lives 1 M v) :
    pair c 0 M (up a j) (along p (raiseX (some j)) v) = pair c 0 M a v := by
  have hp0 (b : J → ℕ) : permits p 0 b := by simp [permits]
  unfold pair
  rcases split_up (p:=p) a j with ⟨_,hl,hh⟩ | ⟨he,hl,hh⟩
  · rw [hl,hh]
    exact bridge_up c _ (hp0 _) _ _ hv
  rw [hl,hh]
  exact bridge_mid c (permits_one he) (hp0 _) he hv

lemma pair_hit {j : J} (ha : a j = p*p-1) (hv : lives 1 M v) :
    pair c 0 M (reset a j) (along p (raiseX (some j)) v) =
    along p (raiseX (some j)) (pair c 1 M a v) := by
  have hl : lo p (reset a j) = reset (lo p a) j := by
    funext k; by_cases he : k = j <;> simp [reset,he,lo]
  have hh : hi p (reset a j) = reset (hi p a) j := by
    funext k; by_cases he : k = j <;> simp [reset,he,hi]
  obtain ⟨ha,hb⟩ := split_max ha
  rw [pair,pair,hl,hh]
  exact bridge_hit c (permits_one ha) (permits_one hb) ha hb hv

lemma pair_zero {j : J} (ha : a j = p*p-1) (hv : lives 1 M v) :
    pair c 0 M a v = pair c 1 M a v := by
  obtain ⟨ha,hb⟩ := split_max ha
  exact bridge_zero c (permits_one ha) (permits_one hb) hv

def Legal (p t : ℕ) (a : J → ℕ) : Prop :=
  (∀ j, a j < p*p) ∧ permits p t (lo p a) ∧ permits p t (hi p a)

lemma legal_zero (ha : ∀ j, a j < p*p) : Legal p 0 a :=
  ⟨ha,by simp [permits],by simp [permits]⟩

lemma legal_one {j : J} (ha : ∀ j, a j < p*p) (hj : a j = p*p-1) : Legal p 1 a :=
  ⟨ha,permits_one (split_max hj).1,permits_one (split_max hj).2⟩

lemma pair_y (ha : Legal p t a) {i : B} (hi' : i ∈ M) (hv : lives t M v) :
    pair c t (M.erase i) a (Raw.Dy c i v) =
      Dy (powerUp (powerUp c)) i (pair c t M a v) :=
  bridge_y c (lo_lt p a) (hi_lt ha.1) ha.2.1 ha.2.2 hi' hv

lemma pair_x (ha : Legal p t a) (j : J) (hv : lives t M v) :
    pair c t M a (Raw.Dx c j v) =
      ((↑(p*p:ℕ)):ℂ_[p]) • Dx (powerUp (powerUp c)) j (pair c t M a v) +
      (a j:ℂ_[p]) • pair c t M a v := by
  have h := bridge_x c (lo_lt p a) (hi_lt ha.1) ha.2.1 ha.2.2 j hv
  rwa [show lo p a j + p * hi p a j = a j from Nat.mod_add_div _ _] at h

theorem approximate_pair {x : Space p (Index B J)} (hx : lives 0 ∅ x) (hn : ‖x‖ ≤ 1) :
    ∃ u : Space p (Index B J), lives 0 ∅ u ∧
      ∀ a : J → ℕ, (∀ j, a j < p*p) →
        ‖pair c 0 ∅ a u - (if a = 0 then x else 0)‖ ≤ err p := by
  obtain ⟨u,hu,h⟩ := approximate c hx hn
  refine ⟨u,hu,fun a ha => ?_⟩
  have he : (lo p a = 0 ∧ hi p a = 0) ↔ a = 0 := by
    constructor
    · intro hs
      funext i
      have hh : lo p a i + p * hi p a i = a i := Nat.mod_add_div _ _
      simpa [hs] using hh.symm
    rintro rfl
    simp [lo,hi,funext_iff]
  have hh := h _ _ (lo_lt p a) (hi_lt ha)
  simp only [he] at hh
  exact hh

end GpFruit.Raw.Canonical.Gauge
end
