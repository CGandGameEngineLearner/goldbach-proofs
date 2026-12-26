import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Oriented
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPGenerators

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Canonical
section
/- Artin-Hasse coefficients without linearization. The normalization of a jump of
   size p^i costs at most p^(1-p^i), including at the primes two and three. -/
open Finset Filter GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical Topology
noncomputable section
namespace GpFruit.Raw.Canonical
open LinearTheta
variable {p : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]
variable {a : J → ℕ} {x y : Index B J} {M : Finset B} {t : ℕ} {k : Digit B J}

def jump (p : ℕ) [Fact p.Prime] (m : ℕ) :=
  dworkEtaCoeff p m / dworkGamma p ^ (p^m)

lemma jump_zero (p : ℕ) [Fact p.Prime] : jump p 0 = 1 := by
  rw [jump,dworkEtaCoeff_zero,pow_zero,pow_one,div_self (gamma_ne _)]

lemma jump_bound (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ‖jump p m‖ ≤ rate p ^ (p^m - 1) := by
  have ha := prime_gt p
  have ha' := zero_lt_one.trans ha
  have hsub : (p:ℝ)-1 ≠ 0 := by linarith
  have he : 0 < ‖dworkGamma p‖ := norm_pos_iff.mpr (gamma_ne _)
  rw [jump,norm_div,norm_pow,div_le_iff₀ (pow_pos he _),dworkEtaCoeff,
    norm_mul,norm_pow,norm_p_padicComplex]
  refine (mul_le_mul_of_nonneg_left (norm_dworkACoeff_le m) (by positivity)).trans_eq ?_
  rw [rate,norm_dworkGamma,inv_pow,inv_pow,← Real.rpow_natCast _ m,
    ← Real.rpow_neg ha'.le,← Real.rpow_add ha',← Real.rpow_natCast _ (p^m-1),
    ← Real.rpow_neg ha'.le,← Real.rpow_mul_natCast ha'.le,← Real.rpow_add ha',
    Nat.cast_sub (one_le_pow₀ (Fact.out : p.Prime).one_le)]
  congr 1
  rw [pow_succ (p:ℝ)]
  push_cast
  field_simp
  ring

lemma ga_sum (p n : ℕ) [Fact p.Prime] {k : ℕ} (hk : k < p^n) :
    (∑ i ∈ range n, pulse p i k) = gaCoeff p k := by
  have hp := (Fact.out : p.Prime).one_lt
  by_cases h : ∃ i, k=p^i
  · obtain ⟨i,rfl⟩ := h
    have hi := (Nat.pow_lt_pow_iff_right hp).mp hk
    rw [sum_eq_single_of_mem i (mem_range.mpr hi),pulse,ite_eq_left rfl,ga_pow]
    intro j _ hj
    exact ite_eq_right (fun he => hj ((Nat.pow_right_injective hp) he.symm))
  rw [sum_eq_zero,gaCoeff,coeff_primePowIndicator,
    ite_eq_right (fun hb => h ⟨_,hb.2.symm⟩),Rat.cast_zero,zero_mul]
  exact fun j _ => ite_eq_right (fun he => h ⟨j,he⟩)

lemma eta_sum (p n k : ℕ) [Fact p.Prime] :
    (∑ i ∈ range n, (LinearTheta.eta p i k - (if k=p^(i+1) then (p:ℂ_[p])*dworkEtaCoeff p i else 0))) =
      ∑ i ∈ range (n+1), pulse p i k - LinearTheta.eta p n k := by
  induction n with
  | zero => simp [pulse,LinearTheta.eta]
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ _ (n+1)]
    simp only [LinearTheta.eta,pulse]
    by_cases hk : k=p^(n+1)
    · rw [ite_eq_left hk,ite_eq_left hk,ite_eq_left hk,← dworkEtaCoeff_sub]
      ring
    simp only [ite_eq_right hk]
    ring

lemma log_raw (p n k : ℕ) [Fact p.Prime] (hk : k < p^n) :
    gaCoeff p k =
    ∑ i ∈ range n, (LinearTheta.eta p i k - (if k=p^(i+1) then (p:ℂ_[p])*dworkEtaCoeff p i else 0)) := by
  rw [eta_sum,sum_range_succ,ga_sum p n hk,LinearTheta.eta,pulse,ite_eq_right hk.ne,
    ite_eq_right hk.ne,add_zero,sub_zero]

def part (p n k : ℕ) [Fact p.Prime] (w : ℂ_[p]) :=
  if n ≤ k then w * thCoeff p (k-n) else 0

lemma log_formula (p n k : ℕ) [Fact p.Prime] (hk : k < p^n) :
    (k:ℂ_[p])*thCoeff p k =
      ∑ i ∈ range n, (part p (p^i) k (dworkEtaCoeff p i) -
        part p (p^(i+1)) k ((p:ℂ_[p])*dworkEtaCoeff p i)) := by
  have h := congrArg (PowerSeries.coeff k) (initial_log p).2
  rw [euler_derivative,logs_mul_coeff,initial,PowerSeries.coeff_mk] at h
  rw [h]
  have he (j) (hj : j ∈ Icc 1 k) := log_raw p n j ((mem_Icc.mp hj).2.trans_lt hk)
  simp only [PowerSeries.coeff_mk]
  rw [sum_congr rfl (fun j hj => congrArg (· * thCoeff p (k-j)) (he j hj))]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [LinearTheta.eta,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_Icc,
    show 1 ≤ p^i from pow_pos (Fact.out : p.Prime).pos _,
    show 1 ≤ p^(i+1) from pow_pos (Fact.out : p.Prime).pos _,true_and,part]

def operator (c : B → Option J → Bar p) (t : ℕ) (M : Finset B)
    (a : J → ℕ) := (transfer c t M a).choose

lemma nuclear (c : B → Option J → Bar p) (t : ℕ) (M : Finset B)
    (a : J → ℕ) : IsNuclear (operator c t M a) :=
  (transfer c t M a).choose_spec.1

lemma norm_operator (c : B → Option J → Bar p) (t : ℕ) (M : Finset B)
    (a : J → ℕ) : ‖operator c t M a‖ ≤ 1 :=
  (transfer c t M a).choose_spec.2.1

lemma matrix (c : B → Option J → Bar p) (t : ℕ) (M : Finset B)
    (a : J → ℕ) (y x : Index B J) :
    matrixEntry (operator c t M a) y x = entry c t M a y x :=
  (transfer c t M a).choose_spec.2.2 y x

lemma op_basis (c : B → Option J → Bar p) (t : ℕ) (M : Finset B)
    (a : J → ℕ) (x y : Index B J) :
    operator c t M a (basis p x) y = entry c t M a y x := matrix _ _ _ _ _ _

lemma op_bounds (c : B → Option J → Bar p) (t : ℕ) (M : Finset B)
    (a : J → ℕ) (v : Space p (Index B J)) (y : Index B J) :
    ‖operator c t M a v y‖ ≤ bound p t M y * ‖v‖ := by
  have h : rowSup (operator c t M a) y ≤ bound p t M y := by
    apply (rowSup_le_iff (bound_nonneg _ _ _ _)).mpr
    intro x
    simpa only [PosReal.one_val,div_one,mul_one,matrix] using bound_entry c t M a y x
  have he := norm_apply_coord_mul_le_rowSup (operator c t M a) v y
  simp only [PosReal.one_val,mul_one] at he
  exact he.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

lemma op_lives (c : B → Option J → Bar p) (t : ℕ) (M : Finset B)
    (a : J → ℕ) (v : Space p (Index B J)) : lives t M (operator c t M a v) := by
  intro y hy
  have he := op_bounds c t M a v y
  simpa [bound,hy] using he



/- Higher jumps in each of the exponential variables. -/
variable {l : B} {j : Option J}

lemma raw_carry (ha : ∀ v, a v < p) (c : B → Option J → Bar p)
    (l : B) (j : Option J) (x y : Index B J) :
    raw c a y (slide p l j x) = pull l j (fun z => raw c a z x) y := by
  by_cases h : ∃ z, shift l j z = y
  · obtain ⟨z,rfl⟩ := h
    rw [pull_shift]
    exact tsum_congr fun k => by simp only [slice,slide_carry]
  rw [pull_zero _ h,raw]
  have hz : slice c a y (slide p l j x) = 0 := by
    funext k
    exact ite_eq_right fun hk => h (hk.preimage ha)
  simp [hz]

def atom (c : B → Option J → Bar p) (k : Digit B J) (s : B × Option J) : ℂ_[p] :=
  thCoeff p (k s) * teichLift p (c s.1 s.2) ^ k s

def termBack (c : B → Option J → Bar p) (s : B × Option J) (n : ℕ) (k : Digit B J) :=
  if n ≤ k s then term c (dropAt n s k) else 0

lemma term_at (c : B → Option J → Bar p) (k : Digit B J) (s : B × Option J) :
    term c k = atom c k s * ∏ u ∈ univ.erase s, atom c k u := by
  rw [mul_prod_erase _ _ (mem_univ _),Fintype.prod_prod_type]
  rfl

lemma termBack_at (c : B → Option J → Bar p) (s : B × Option J)
    (n : ℕ) (k : Digit B J) :
    teichLift p (c s.1 s.2)^n * termBack c s n k =
      (if n ≤ k s then thCoeff p (k s - n) else 0) *
        teichLift p (c s.1 s.2)^(k s) * ∏ u ∈ univ.erase s, atom c k u := by
  rw [termBack]
  split
  · rename_i hn
    have he : (∏ u ∈ univ.erase s, atom c (dropAt n s k) u) =
        ∏ u ∈ univ.erase s, atom c k u :=
      prod_congr rfl fun u hu => by simp [atom,dropAt,(mem_erase.mp hu).1]
    rw [term_at c _ s,he,show atom c (dropAt n s k) s =
      thCoeff p (k s - n) * teichLift p (c s.1 s.2)^(k s-n) by simp [atom,dropAt]]
    have hq : teichLift p (c s.1 s.2)^(k s) =
        teichLift p (c s.1 s.2)^n * teichLift p (c s.1 s.2)^(k s-n) := by
      rw [← pow_add,Nat.add_sub_of_le hn]
    rw [hq]
    ring
  simp


def contribution (c : B → Option J → Bar p) (s : B × Option J) (i : ℕ) :=
  dworkEtaCoeff p i * teichLift p (c s.1 s.2) ^ (p^i)

lemma term_rec (c : B → Option J → Bar p) (s : B × Option J) (k : Digit B J) {n : ℕ}
    (hn : k s < p^n) :
    (k s:ℂ_[p]) * term c k =
      ∑ i ∈ range n, (contribution c s i * termBack c s (p^i) k -
        (p:ℂ_[p]) * contribution (powerUp c) s i * termBack c s (p^(i+1)) k) := by
  rw [term_at c k s,atom,← mul_assoc,← mul_assoc,log_formula p n _ hn,sum_mul,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [contribution,powerUp,teichLift_pow,← pow_mul _ p,← pow_succ',
    mul_assoc (dworkEtaCoeff p i),mul_assoc (p:ℂ_[p]),termBack_at,part]
  split_ifs <;> ring

def sliceBack (c : B → Option J → Bar p) (a : J → ℕ) (y x : Index B J)
    (s : B × Option J) (n : ℕ) (k : Digit B J) :=
  if advances p a x y k then termBack c s n k else 0

lemma sum_back (c : B → Option J → Bar p) (a : J → ℕ) (y x : Index B J)
    (s : B × Option J) (n : ℕ) :
    HasSum (sliceBack c a y x s n) (raw c a y (slide n s.1 s.2 x)) := by
  have h : Function.support (sliceBack c a y x s n) ⊆ Set.range (bump n s) := by
    intro k hk
    by_cases hh : n ≤ k s
    · exact ⟨_,bump_drop hh⟩
    exact (hk (by simp [sliceBack,termBack,hh])).elim
  have hz (k) (hk : k ∉ Set.range (bump n s)) : sliceBack c a y x s n k = 0 :=
    Classical.byContradiction fun he => hk (h he)
  apply ((bump_injective n s).hasSum_iff hz).mp
  refine (summable_slice c a y (slide n s.1 s.2 x)).hasSum.congr_fun fun k => ?_
  rcases s with ⟨l,j⟩
  simp only [sliceBack,Function.comp_apply,advances_bump,termBack,drop_bump,slice]
  rw [ite_eq_left (show n ≤ bump n (l,j) k (l,j) by simp [bump])]

def moment (c : B → Option J → Bar p) (a : J → ℕ) (y x : Index B J)
    (s : B × Option J) : ℂ_[p] :=
  ∑' k : Digit B J, (k s:ℂ_[p]) * slice c a y x k


lemma moment_sum (c : B → Option J → Bar p) (a : J → ℕ) (y x : Index B J)
    (s : B × Option J) {n : ℕ} (hn : p * mass y < p^n) :
    HasSum (fun k : Digit B J => (k s:ℂ_[p]) * slice c a y x k)
      (∑ i ∈ range n, (contribution c s i * raw c a y (slide (p^i) s.1 s.2 x) -
        (p:ℂ_[p]) * contribution (powerUp c) s i * raw c a y (slide (p^(i+1)) s.1 s.2 x))) := by
  refine (hasSum_sum (s:=range n) fun i _ =>
    ((sum_back c a y x s (p^i)).mul_left (contribution c s i)).sub
      ((sum_back c a y x s (p^(i+1))).mul_left ((p:ℂ_[p]) * contribution (powerUp c) s i))
    ).congr_fun fun k => ?_
  by_cases h : advances p a x y k
  · simpa only [sliceBack,slice,ite_eq_left h] using term_rec c s k ((h.le s).trans_lt hn)
  simp [sliceBack,slice,h]

lemma moment_hasSum (c : B → Option J → Bar p) (a : J → ℕ) (y x : Index B J)
    (s : B × Option J) :
    HasSum (fun k : Digit B J => (k s:ℂ_[p]) * slice c a y x k) (moment c a y x s) :=
  (moment_sum c a y x s (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)).summable.hasSum

theorem row_moment (c : B → Option J → Bar p) (a : J → ℕ)
    (y x : Index B J) (l : B) :
    (∑ j, moment c a y x (l,j)) =
      ((p:ℂ_[p]) * y.1 l - x.1 l) * raw c a y x := by
  have hm (j) : HasSum (fun k : Digit B J => (k (l,j):ℂ_[p]) * slice c a y x k)
      (moment c a y x (l,j)) := (moment_hasSum c a y x (l,j)).summable.hasSum
  refine HasSum.unique (hasSum_sum fun j _ => hm j) ?_
  refine ((summable_slice c a y x).hasSum.mul_left _).congr_fun fun k => ?_
  rw [← sum_mul,← Nat.cast_sum,slice]
  split
  · rename_i h
    have he : ((∑ j, k (l,j)):ℕ) + x.1 l = p*y.1 l := h.1 l
    congr 1
    exact eq_sub_of_add_eq (by exact_mod_cast he)
  simp

theorem col_moment (c : B → Option J → Bar p) (a : J → ℕ)
    (y x : Index B J) (j : J) :
    (∑ l, moment c a y x (l,some j)) =
      ((p:ℂ_[p]) * y.2 j + a j - x.2 j) * raw c a y x := by
  have hm (l) : HasSum (fun k : Digit B J => (k (l,some j):ℂ_[p]) * slice c a y x k)
      (moment c a y x (l,some j)) := (moment_hasSum c a y x (l,some j)).summable.hasSum
  refine HasSum.unique (hasSum_sum fun l _ => hm l) ?_
  refine ((summable_slice c a y x).hasSum.mul_left _).congr_fun fun k => ?_
  rw [← sum_mul,← Nat.cast_sum,slice]
  split
  · rename_i h
    congr 1
    exact eq_sub_of_add_eq (by exact_mod_cast h.2 j)
  simp
def core (c : B → Option J → Bar p) (M : Finset B) (a : J → ℕ) (y x : Index B J) :=
  normFac p M y x * raw c a y x

lemma entry_eq (c : B → Option J → Bar p) (ht : permits p t a)
    (hx : valid t M x) (y : Index B J) : entry c t M a y x = core c M a y x := by
  by_cases h : valid t M y
  · exact ite_eq_left ⟨h,hx⟩
  have he : slice c a y x = 0 := by
    funext k
    exact ite_eq_right fun hk => h (hk.valid ht hx)
  simp [entry,core,h,raw,he]

lemma core_erase (c : B → Option J → Bar p) (a : J → ℕ) (hl : l ∈ M) (x y : Index B J) :
    (p:ℂ_[p]) * core c (M.erase l) a y x = core c M a y x := by
  rw [core,core,← mul_assoc,erase_fac p hl]

lemma core_pull (c : B → Option J → Bar p) (M : Finset B) (a : J → ℕ)
    (x y : Index B J) (l : B) (j : Option J) :
    pull l j (fun z => core c M a z x) y =
      normFac p M y x * dworkGamma p * pull l j (fun z => raw c a z x) y := by
  by_cases h : ∃ z, shift l j z = y
  · obtain ⟨z,rfl⟩ := h
    rw [pull_shift,pull_shift,shift_out,core]
  rw [pull_zero _ h,pull_zero _ h,mul_zero]


lemma slide_zero (l : B) (j : Option J) (x : Index B J) : slide 0 l j x = x := by
  simp [slide]

lemma slide_add (m n : ℕ) (l : B) (j : Option J) (x : Index B J) :
    slide (m+n) l j x = slide m l j (slide n l j x) := by
  unfold slide
  ext u <;> dsimp only <;> split <;> omega

lemma valid_slide (hx : valid t M x) (l : B) (j : Option J) (n : ℕ) :
    valid t M (slide n l j x) := by
  induction n with
  | zero => rwa [slide_zero]
  | succ n ih =>
    rw [Nat.add_comm,slide_add]
    exact ih.shifted l j

lemma shift_in_many (p : ℕ) [Fact p.Prime] (M : Finset B) (x y : Index B J)
    (l : B) (j : Option J) (n : ℕ) :
    normFac p M y (slide n l j x) = normFac p M y x * dworkGamma p ^ n := by
  induction n with
  | zero => rw [slide_zero,pow_zero,mul_one]
  | succ n ih =>
    rw [Nat.add_comm,slide_add]
    change normFac p M y (shift l j (slide n l j x)) = _
    rw [shift_in,ih,add_comm 1,pow_succ,mul_assoc]

lemma pull_iter (ha : ∀ v, a v < p) (c : B → Option J → Bar p) (M : Finset B)
    (l : B) (j : Option J) (x y : Index B J) (v : Space p (Index B J))
    (hv : ∀ z, v z = core c M a z x) (n : ℕ) :
    (along p (shift l j) ^ n) v y =
      normFac p M y x * dworkGamma p ^ n * raw c a y (slide (p*n) l j x) := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero,ContinuousLinearMap.one_apply,hv,mul_zero,slide_zero,pow_zero,mul_one,core]
  | succ n ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,move_coord,mul_add,mul_one,
      Nat.add_comm (p*n),slide_add,raw_carry ha]
    by_cases h : ∃ z, shift l j z = y
    · obtain ⟨z,rfl⟩ := h
      rw [pull_shift,pull_shift,ih,pow_succ',← mul_assoc (normFac p M (shift l j z) x),shift_out]
    rw [pull_zero _ h,pull_zero _ h,mul_zero]

lemma along_le (p : ℕ) [Fact p.Prime] {I K : Type} (f : I → K) : ‖along p f‖ ≤ 1 :=
  WeightedC0.norm_mkCLM_le (fun i => basis p (f i)) 1 zero_le_one
    (fun i => by simp only [basis,pt_norm,PosReal.one_val,mul_one,le_refl])

lemma along_slide (l : B) (j : Option J) (n : ℕ) (x : Index B J) :
    (along p (shift l j) ^ n) (basis p x) = basis p (slide n l j x) := by
  induction n with
  | zero => rw [pow_zero,ContinuousLinearMap.one_apply,slide_zero]
  | succ n ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,ih,along_basis,Nat.add_comm n,slide_add]
    rfl

def jumpMap (c : B → Option J → Bar p) (l : B) (j : Option J) (i : ℕ) : Op p (Index B J) :=
  (jump p i * teichLift p (c l j) ^ p^i) • (along p (shift l j) ^ p^i)

lemma norm_jumpMap (c : B → Option J → Bar p) (l : B) (j : Option J) (i : ℕ) :
    ‖jumpMap c l j i‖ ≤ rate p ^ (p^i-1) := by
  rw [jumpMap,norm_smul,norm_mul,norm_pow]
  have hpw (n : ℕ) : ‖(along p (shift l j))^n‖ ≤ 1 := by
    induction n with
    | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ n ih => rw [pow_succ]; exact (norm_mul_le _ _).trans (mul_le_one₀ ih (norm_nonneg _) (along_le p _))
  refine (mul_le_of_le_one_right (by positivity) (hpw _)).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (norm_teichLift_le_one _))).trans (jump_bound _ _)

lemma jump_summable (c : B → Option J → Bar p) (l : B) (j : Option J) :
    Summable (jumpMap c l j) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (rate_pos p).le (rate_lt_one p))
  intro i
  have hi := Nat.lt_pow_self (n:=i) (Fact.out : p.Prime).one_lt
  exact (norm_jumpMap c l j i).trans (pow_le_pow_of_le_one (rate_pos p).le
    (rate_lt_one p).le (by omega))

def flux (c : B → Option J → Bar p) (l : B) (j : Option J) : Op p (Index B J) :=
  ∑' i, jumpMap c l j i

lemma flux_sum (c : B → Option J → Bar p) (l : B) (j : Option J) (v : Space p (Index B J))
    (U : Op p (Index B J)) (y : Index B J) :
    Tendsto (fun n => ∑ i ∈ range n, U (jumpMap c l j i v) y) atTop
      (𝓝 (U (flux c l j v) y)) := by
  let L := (WeightedC0.coordCLM y).comp (U.comp
    (ContinuousLinearMap.apply ℂ_[p] (Space p (Index B J)) v))
  exact (L.hasSum (jump_summable c l j).hasSum).tendsto_sum_nat

lemma jump_input (c : B → Option J → Bar p) (M : Finset B) (a : J → ℕ)
    (l : B) (j : Option J) (x y : Index B J) (U : Op p (Index B J))
    (hu : ∀ i, U (basis p (slide (p^i) l j x)) y = core c M a y (slide (p^i) l j x))
    (i : ℕ) :
    U (jumpMap c l j i (basis p x)) y =
      normFac p M y x * (contribution c (l,j) i * raw c a y (slide (p^i) l j x)) := by
  rw [jumpMap,ContinuousLinearMap.smul_apply,along_slide,map_smul,
    WeightedC0.smul_apply,hu,core,shift_in_many,jump,contribution]
  have he := gamma_ne p
  field_simp

lemma jump_output (ha : ∀ v, a v < p) (c : B → Option J → Bar p) (M : Finset B)
    (l : B) (j : Option J) (x y : Index B J) (v : Space p (Index B J))
    (hv : ∀ z, v z = core c M a z x) (i : ℕ) :
    jumpMap (powerUp c) l j i v y =
      normFac p M y x * (contribution (powerUp c) (l,j) i * raw c a y (slide (p^(i+1)) l j x)) := by
  rw [jumpMap,ContinuousLinearMap.smul_apply,WeightedC0.smul_apply,
    pull_iter ha c M l j x y v hv,jump,contribution,pow_succ' p i]
  have he := gamma_ne p
  field_simp

theorem transport (ha : ∀ v, a v < p) (c : B → Option J → Bar p) (M : Finset B)
    (l : B) (j : Option J) (x y : Index B J) (U : Op p (Index B J))
    (hu : ∀ i, U (basis p (slide (p^i) l j x)) y = core c M a y (slide (p^i) l j x))
    (v : Space p (Index B J)) (hv : ∀ z, v z = core c M a z x) :
    normFac p M y x * moment c a y x (l,j) =
      U (flux c l j (basis p x)) y - (p:ℂ_[p]) * flux (powerUp c) l j v y := by
  have ht := (flux_sum c l j (basis p x) U y).sub
    ((flux_sum (powerUp c) l j v 1 y).const_mul (p:ℂ_[p]))
  refine tendsto_nhds_unique tendsto_const_nhds (ht.congr' ?_)
  filter_upwards [eventually_gt_atTop (p*mass y)] with n hn
  have hn' := hn.trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  have hm := (moment_sum c a y x (l,j) hn').tsum_eq
  simp only [Function.comp_apply,ContinuousLinearMap.one_apply,moment,hm,mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [jump_input c M a l j x y U hu,jump_output ha c M l j x y v hv]
  ring

def Dy (c : B → Option J → Bar p) (l : B) : Op p (Index B J) :=
  diagonal p (fun x => x.1 l) + ∑ j, flux c l j

def Dx (c : B → Option J → Bar p) (j : J) : Op p (Index B J) :=
  diagonal p (fun x => x.2 j) + ∑ l, flux c l (some j)

lemma op_core (ht : permits p t a) (c : B → Option J → Bar p)
    (hx : valid t M x) (y : Index B J) :
    operator c t M a (basis p x) y = core c M a y x := by
  rw [op_basis,entry_eq c ht hx]

lemma diag_at (f : Index B J → ℕ) (v : Space p (Index B J)) (y : Index B J) :
    diagonal p f v y = (f y:ℂ_[p]) * v y := rfl

theorem chain_X (ha : ∀ j, a j < p) (ht : permits p t a)
    (c : B → Option J → Bar p) (j : J) (v : Space p (Index B J)) (hv : lives t M v) :
    operator c t M a (Dx c j v) =
      (p:ℂ_[p]) • Dx (powerUp c) j (operator c t M a v) +
        (a j:ℂ_[p]) • operator c t M a v := by
  let U := operator c t M a
  refine on_lives (U:=U.comp (Dx c j))
    (V:=(p:ℂ_[p]) • (Dx (powerUp c) j).comp U + (a j:ℂ_[p]) • U) ?_ v hv
  intro x hx
  apply WeightedC0.ext
  intro y
  have hf (l : B) := transport ha c M l (some j) x y U
    (fun i => op_core ht c (valid_slide hx l _ _) y) (U (basis p x)) (op_core ht c hx)
  have h := congrArg (fun v => normFac p M y x * v) (col_moment c a y x j)
  rw [mul_sum] at h
  simp only [hf,sum_sub_distrib] at h
  rw [← mul_sum (a:=(p:ℂ_[p]))] at h
  have hv (z : Index B J) : U (basis p x) z = normFac p M z x * raw c a z x := op_core ht c hx z
  simp only [ContinuousLinearMap.comp_apply,Dx,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,diagonal_basis,map_add,map_smul,
    map_sum,WeightedC0.add_apply,WeightedC0.sum_apply,WeightedC0.smul_apply,diag_at,hv]
  linear_combination h

theorem chain_Y (ha : ∀ j, a j < p) (ht : permits p t a)
    (c : B → Option J → Bar p) (hl : l ∈ M) (v : Space p (Index B J)) (hv : lives t M v) :
    operator c t (M.erase l) a (Dy c l v) = Dy (powerUp c) l (operator c t M a v) := by
  let U := operator c t (M.erase l) a
  let V := operator c t M a
  refine on_lives (U:=U.comp (Dy c l)) (V:=(Dy (powerUp c) l).comp V) ?_ v hv
  intro x hx
  apply WeightedC0.ext
  intro y
  have he : (p:ℂ_[p]) * ((x.1 l:ℂ_[p]) * U (basis p x) y) =
      (x.1 l:ℂ_[p]) * core c M a y x := by
    by_cases h : x.1 l = 0
    · simp [h]
    unfold U
    rw [op_core ht c (hx.erase (Nat.pos_of_ne_zero h)),
      mul_left_comm,core_erase c a hl]
  have hs (j : Option J) (i : ℕ) :
      ((p:ℂ_[p]) • U) (basis p (slide (p^i) l j x)) y = core c M a y (slide (p^i) l j x) := by
    have hy := (valid_slide hx l j (p^i)).erase (l:=l)
      (by simp [slide,(Fact.out : p.Prime).pos])
    rw [ContinuousLinearMap.smul_apply,WeightedC0.smul_apply]
    exact (congrArg ((p:ℂ_[p]) * ·) (op_core ht c hy y)).trans (core_erase c a hl _ _)
  have hf (j : Option J) := transport ha c M l j x y _ (hs j) (V (basis p x)) (op_core ht c hx)
  have h := congrArg (fun v => normFac p M y x * v) (row_moment c a y x l)
  rw [mul_sum] at h
  simp only [hf,sum_sub_distrib,ContinuousLinearMap.smul_apply,WeightedC0.smul_apply] at h
  simp only [← mul_sum (a:=(p:ℂ_[p]))] at h
  have hw (z : Index B J) : V (basis p x) z = core c M a z x := op_core ht c hx z
  apply mul_left_cancel₀ (show (p:ℂ_[p]) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  simp only [ContinuousLinearMap.comp_apply,Dy,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply,diagonal_basis,map_add,map_smul,map_sum,
    WeightedC0.add_apply,WeightedC0.sum_apply,WeightedC0.smul_apply,diag_at,hw]
  rw [mul_add,he,core]
  linear_combination h

end GpFruit.Raw.Canonical
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.CanonicalCycle
section
/- Canonical branch composition and equivariance. -/
open Finset Filter GammaDwork GammaProg.RH GammaProg.RH.Toric Equiv
open scoped Classical Topology
noncomputable section
namespace GpFruit.Raw.Canonical
variable {p t n m : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]
variable {a : J → ℕ} {M : Finset B} {x y : Index B J} {j : J}
theorem no_carry (ht : permits p t a) (c : B → Option J → Bar p)
    (hx : valid (t+1) M x) (j : J) (y : Index B J) :
    entry c t M (up a j) y (raiseX (some j) x) =
      entry c t M a y (raiseX none x) := by
  rw [entry_eq c (ht.up j) (hx.raised _),entry_eq c ht (hx.raised _),raise_none]
  simp only [core,normFac,mass,raw,slice,advances_up]
  rfl

theorem carry_zero (ht : permits p (t+1) a) (c : B → Option J → Bar p)
    (hx : valid (t+1) M x) (y : Index B J) :
    entry c t M a y (raiseX none x) = entry c (t+1) M a y x := by
  rw [entry_eq c ht.lower (hx.raised _),entry_eq c ht hx,raise_none]

theorem carry_hit (ht : permits p (t+1) a) (c : B → Option J → Bar p)
    (hx : valid (t+1) M x) (hj : a j = p-1) (y : Index B J) :
    entry c t M (reset a j) (raiseX (some j) y) (raiseX (some j) x) =
      entry c (t+1) M a y x := by
  rw [entry_eq c (ht.reset hj) (hx.raised _),entry_eq c ht hx]
  have hp := (Fact.out : p.Prime).pos
  simp only [core,normFac,mass,raw,slice,advances_reset p a _ _ _ _ hj hp]
  rfl

theorem carry_miss (c : B → Option J → Bar p)
    (hy : ¬ ∃ z, raiseX (some j) z = y) (a : J → ℕ)
    (t : ℕ) (M : Finset B) (x : Index B J) :
    entry c t M (reset a j) y (raiseX (some j) x) = 0 := by
  have h : slice c (reset a j) y (raiseX (some j) x) = 0 := by
    funext k
    exact ite_eq_right fun hk => hy hk.raise_range
  simp [entry,raw,h]

theorem chain_up (ht : permits p t a)
    (c : B → Option J → Bar p) (j : J) (v : Space p (Index B J)) (hv : lives (t+1) M v) :
    operator c t M (up a j) (along p (raiseX (some j)) v) = operator c t M a v := by
  refine on_lives (U:=(operator c t M (up a j)).comp (along p (raiseX (some j))))
    (V:=operator c t M a) ?_ v hv
  intro x hx
  apply WeightedC0.ext
  intro y
  rw [ContinuousLinearMap.comp_apply,along_basis,op_basis,op_basis]
  simpa only [raise_none] using no_carry ht c hx j y

theorem chain_zero (ht : permits p (t+1) a)
    (c : B → Option J → Bar p) (v : Space p (Index B J)) (hv : lives (t+1) M v) :
    operator c t M a v = operator c (t+1) M a v := by
  refine on_lives (U:=operator c t M a) (V:=operator c (t+1) M a) ?_ v hv
  intro x hx
  apply WeightedC0.ext
  intro y
  rw [op_basis,op_basis]
  simpa only [raise_none] using carry_zero ht c hx y

set_option maxHeartbeats 1200000 in
theorem chain_hit (ht : permits p (t+1) a)
    (c : B → Option J → Bar p) (hj : a j = p-1)
    (v : Space p (Index B J)) (hv : lives (t+1) M v) :
    operator c t M (reset a j) (along p (raiseX (some j)) v) =
      along p (raiseX (some j)) (operator c (t+1) M a v) := by
  let E : Op p (Index B J) := along p (raiseX (some j))
  let F := operator c t M (reset a j)
  let G := operator c (t+1) M a
  have he (x : Index B J) (hx : valid (t+1) M x) :
      (F.comp E) (basis p x) = (E.comp G) (basis p x) := by
    apply WeightedC0.ext
    intro y
    simp only [F,E,G,ContinuousLinearMap.comp_apply,along_basis,op_basis]
    by_cases h : ∃ z, raiseX (some j) z = y
    · obtain ⟨z,rfl⟩ := h
      rw [along_coord (raise_injective _),op_basis,carry_hit ht c hx hj]
    rw [along_miss _ h,carry_miss _ h]
  have hh := on_lives (U:=F.comp E) (V:=E.comp G) he v hv
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply] at hh
  exact hh

variable {c c' c'' : B → Option J → Bar p} {a' : J → ℕ}
variable {U V : Family p B J} {π τ : Perm J} {Q Q' : ℕ}

structure Branch (c c' : B → Option J → Bar p) (t : ℕ) (π : Perm J)
    (Q : ℕ) (a : J → ℕ) (U : Family p B J) : Prop where
  norm : ∀ M, ‖U M‖ ≤ 1
  stable : ∀ M v, lives t M v → lives t M (U M v)
  y : ∀ M i, i ∈ M → ∀ v, lives t M v →
    U (M.erase i) (Dy c i v) = Dy c' i (U M v)
  x : ∀ M j v, lives t M v →
    U M (Dx c j v) = (Q:ℂ_[p]) • Dx c' (π j) (U M v) + (a j:ℂ_[p]) • U M v

lemma Branch.comp (h₁ : Branch c c' t π Q a U) (h₂ : Branch c' c'' t τ Q' a' V) :
    Branch c c'' t (τ * π) (Q * Q') (fun j => a j + Q * a' (π j))
      (fun M => (V M).comp (U M)) := by
  refine ⟨fun M => ?_,fun M v hv => h₂.stable _ _ (h₁.stable _ _ hv),?_,?_⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_one₀ (h₂.norm _) (norm_nonneg _) (h₁.norm _))
  · intro M i hi v hv
    simp only [ContinuousLinearMap.comp_apply,h₁.y M i hi v hv,h₂.y M i hi _ (h₁.stable M v hv)]
  intro M j v hv
  simp only [ContinuousLinearMap.comp_apply,h₁.x M j v hv,map_add,map_smul,
    h₂.x M (π j) _ (h₁.stable M v hv),Perm.mul_apply,Nat.cast_mul,Nat.cast_add]
  module

lemma then_branch (h₁ : Active t U) (h₂ : Branch c' c'' t τ Q' a' V) :
    Active t (fun M => (V M).comp (U M)) := by
  refine ⟨fun M => (h₁.nuclear M).comp_left _,fun M v => h₂.stable _ _ (h₁.range _ _),?_⟩
  intro M x hx
  simp only [ContinuousLinearMap.comp_apply,h₁.input _ _ hx,map_zero]

lemma step_branch (c : B → Option J → Bar p)
    (ha : ∀ j, a j < p) (ht : permits p t a) :
    Branch c (powerUp c) t 1 p a (fun M => operator c t M a) :=
  ⟨fun _ => norm_operator _ _ _ _,fun _ _ _ => op_lives _ _ _ _ _,
    fun _ _ hi _ hv => chain_Y ha ht c hi _ hv,
    fun _ j _ hv => chain_X ha ht c j _ hv⟩

lemma step_active (c : B → Option J → Bar p) (t : ℕ) (a : J → ℕ) :
    Active t (fun M => operator c t M a) := by
  refine ⟨fun M => nuclear c t M a,fun M => op_lives c t M a,?_⟩
  intro M x hx
  apply WeightedC0.ext
  intro y
  simp only [op_basis,entry,hx,and_false,ite_false,WeightedC0.zero_apply]


lemma close_flux (h : Twist π c c') (i : B) (j : Option J) (v : Space p (Index B J)) :
    close p π (flux c i j v) = flux c' i (Option.map π j) (close p π v) := by
  have hh : SemiconjBy (close p π) (along p (shift i j))
      (along p (shift i (Option.map π j))) := by
    apply eq_points
    intro x
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,along_basis,close_basis,
      close_basis,along_basis,roll_shift]
  apply WeightedC0.ext
  intro y
  have ha := flux_sum c i j v (close p π) y
  have hb := flux_sum c' i (Option.map π j) (close p π v) 1 y
  refine tendsto_nhds_unique (ha.congr' ?_) hb
  refine Eventually.of_forall fun n => sum_congr rfl fun r _ => ?_
  rw [jumpMap,jumpMap,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    map_smul,h,one_apply_eq_self]
  have he := DFunLike.congr_fun ((hh.pow_right (p^r)).eq) v
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply] at he
  rw [he]

lemma close_Y (h : Twist π c c') (i : B) (v : Space p (Index B J)) :
    close p π (Dy c i v) = Dy c' i (close p π v) := by
  let e := Equiv.optionCongr π
  simp only [Dy,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,map_add,map_sum]
  rw [← Equiv.sum_comp e (fun j => flux c' i j (close p π v))]
  congr 1
  · apply WeightedC0.ext
    intro x
    rw [close_val,diag_at,diag_at,close_val]
    rfl
  refine sum_congr rfl fun j _ => ?_
  rw [close_flux h,show e j = Option.map π j by cases j <;> rfl]

lemma close_X (h : Twist π c c') (j : J) (v : Space p (Index B J)) :
    close p π (Dx c j v) = Dx c' (π j) (close p π v) := by
  simp only [Dx,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,map_add,map_sum,
    close_flux h,Option.map_some]
  congr 1
  apply WeightedC0.ext
  intro x
  rw [close_val,diag_at,diag_at,close_val]
  rfl

theorem close_branch (h : Twist π c c') (t : ℕ) :
    Branch c c' t π 1 (fun _ => 0) (fun _ => close p π) := by
  refine ⟨fun _ => WeightedC0.norm_mkCLM_le _ _ _ _,?_,?_,?_⟩
  · intro M v hv x hx
    rw [close_val]
    exact hv _ (mt (roll_valid π x).mp hx)
  · exact fun M i _ v _ => close_Y h i v
  intro M j v _
  rw [close_X h,Nat.cast_one,Nat.cast_zero,one_smul,zero_smul,add_zero]

def walk (c : B → Option J → Bar p) (t : ℕ) (f : ℕ → J → ℕ) (n : ℕ) :
    Family p B J :=
  fun M => Word.compose (fun k => operator (evolve c k) t M (f k)) n

lemma walk_succ (c : B → Option J → Bar p) (t : ℕ) (f : ℕ → J → ℕ) (n : ℕ) :
    walk c t f (n+1) = fun M =>
      (operator (evolve c n) t M (f n)).comp (walk c t f n M) := rfl

theorem walk_branch (c : B → Option J → Bar p)
    {f : ℕ → J → ℕ} (hf : ∀ k < n, (∀ j, f k j < p) ∧ permits p t (f k)) :
    Branch c (evolve c n) t 1 (p^n) (Word.carrySum p n f) (walk c t f n) := by
  induction n with
  | zero =>
    have he : evolve c 0 = c := by funext i j; simp [evolve]
    rw [he]
    refine ⟨fun M => ContinuousLinearMap.norm_id_le,fun _ _ hv => hv,
      fun _ _ _ _ _ => rfl,?_⟩
    intro M j v _
    simp [Word.carrySum,walk,Word.compose]
  | succ n ih =>
    have h := (ih (fun k hk => hf k (by omega))).comp
      (step_branch (evolve c n) (hf n (Nat.lt_succ_self n)).1 (hf n (Nat.lt_succ_self n)).2)
    rw [evolve_succ,one_mul,← pow_succ] at h
    rw [Word.carrySum_succ,walk_succ]
    exact h

lemma walk_active (c : B → Option J → Bar p)
    (f : ℕ → J → ℕ) (t : ℕ) (hn : 0 < n) : Active t (walk c t f n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [walk_succ]
    refine ⟨fun M => (nuclear _ _ _ _).comp_right _,fun M v => op_lives _ _ _ _ _,?_⟩
    intro M x hx
    have hh (r : ℕ) : walk c t f (r+1) M (basis p x) = 0 := by
      induction r with
      | zero =>
        rw [walk_succ,ContinuousLinearMap.comp_apply]
        exact (step_active (evolve c 0) t (f 0)).input M x hx
      | succ r ih =>
        rw [walk_succ,ContinuousLinearMap.comp_apply,ih,map_zero]
    exact hh n

def cycle (π : Perm J) (c : B → Option J → Bar p) (t : ℕ)
    (f : ℕ → J → ℕ) (n : ℕ) : Family p B J :=
  fun M => (close p π).comp (walk c t f n M)

theorem cycle_branch (h : Twist π (evolve c n) c)
    {f : ℕ → J → ℕ} (hf : ∀ k < n, (∀ j, f k j < p) ∧ permits p t (f k)) :
    Branch c c t π (p^n) (Word.carrySum p n f) (cycle π c t f n) := by
  have hh := (walk_branch c hf).comp (close_branch h t)
  simp only [mul_one,Nat.mul_zero,Nat.add_zero] at hh
  exact hh

theorem cycle_active (h : Twist π (evolve c n) c)
    (f : ℕ → J → ℕ) (t : ℕ) (hn : 0 < n) :
    Active t (cycle π c t f n) :=
  then_branch (walk_active c f t hn) (close_branch h t)
lemma term_rep (h : Twist π c c') (k : Digit B J) :
    term c' (repDigit π k) = term c k := by
  unfold term
  refine prod_congr rfl fun i _ => ?_
  rw [← Equiv.prod_comp (optionCongr π) (fun j =>
    thCoeff p (repDigit π k (i,j)) * teichLift p (c' i j) ^ repDigit π k (i,j))]
  apply prod_congr rfl
  intro j _
  rw [rep_val,show optionCongr π j = Option.map π j by cases j <;> rfl,h]

lemma raw_rep (h : Twist π c c') (ha : ∀ j, a' (π j) = a j) (x y : Index B J) :
    raw c' a' ((roll π).symm y) ((roll π).symm x) = raw c a y x := by
  unfold raw
  rw [← (repDigit π).tsum_eq (slice c' a' ((roll π).symm y) ((roll π).symm x))]
  apply tsum_congr
  intro k
  simp only [slice,advances_rep ha,term_rep h]

lemma entry_rep (h : Twist π c c') (ha : ∀ j, a' (π j) = a j) (t : ℕ)
    (M : Finset B) (x y : Index B J) :
    entry c' t M a' ((roll π).symm y) ((roll π).symm x) = entry c t M a y x := by
  have hv (z : Index B J) : valid t M ((roll π).symm z) ↔ valid t M z := roll_valid π.symm z
  rw [entry,entry,hv,hv,raw_rep h ha]
  rfl

theorem close_operator (h : Twist π c c') (ha : ∀ j, a' (π j) = a j)
    (t : ℕ) (M : Finset B) (v : Space p (Index B J)) :
    close p π (operator c t M a v) = operator c' t M a' (close p π v) := by
  have he : (close p π).comp (operator c t M a) =
      (operator c' t M a').comp (close p π) := by
    apply eq_points
    intro x
    apply WeightedC0.ext
    intro y
    obtain ⟨z,rfl⟩ := (roll π).symm.surjective y
    change close p π (operator c t M a (basis p x)) ((roll π).symm z) =
      operator c' t M a' (close p π (basis p x)) ((roll π).symm z)
    rw [close_val,close_basis,apply_symm_apply,op_basis,op_basis,entry_rep h ha]
  exact DFunLike.congr_fun he v

lemma walk_congr (c : B → Option J → Bar p) (t : ℕ)
    {f g : ℕ → J → ℕ} (hf : ∀ i < n, f i = g i) :
    walk c t f n = walk c t g n := by
  have he {S : Type} (u v : ℕ → Word.Op p S) (r : ℕ) (h : ∀ i < r, u i = v i) :
      Word.compose u r = Word.compose v r := by
    induction r with
    | zero => rw [Word.compose,Word.compose]
    | succ r ih =>
      rw [Word.compose,Word.compose,h r (Nat.lt_succ_self r),ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
  funext M
  unfold walk
  refine he _ _ _ ?_
  intro i hi
  exact congrArg (operator (evolve c i) t M) (hf i hi)

theorem walk_add (h : Twist π (evolve c n) c') (t : ℕ)
    {f g r : ℕ → J → ℕ} (hf : ∀ i < n, f i = g i)
    (hr : ∀ i < m, ∀ j, f (n+i) j = r i (π j)) (M : Finset B) (v : Space p (Index B J)) :
    close p π (walk c t f (n+m) M v) =
      walk c' t r m M (close p π (walk c t g n M v)) := by
  induction m with
  | zero =>
    rw [Nat.add_zero,walk_congr c t hf]
    rfl
  | succ m ih =>
    rw [← Nat.add_assoc,walk_succ,walk_succ,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,close_operator (h.after m)
        (a':=r m) (fun j => (hr m (by omega) j).symm),ih (fun i hi => hr i (by omega))]

theorem cycle_add (h : Twist π (evolve c n) c') (τ : Perm J) (t : ℕ)
    (z : J → Fin (p^n)) (d : J → Fin (p^m)) :
    cycle (τ*π) c t (Word.digit p (Digits.append p π z d)) (n+m) =
      fun M => (cycle τ c' t (Word.digit p d) m M).comp
        (cycle π c t (Word.digit p z) n M) := by
  funext M
  apply ContinuousLinearMap.ext
  intro v
  simp only [cycle,ContinuousLinearMap.comp_apply,close_mul]
  rw [walk_add h t (g:=Word.digit p z) (r:=Word.digit p d) (m:=m)
    (fun i hi => Digits.first_digit π z d hi) (fun i _ j => Digits.last_digit π z d i j)]

theorem cycle_digits (h : Twist π (evolve c n) c')
    {z : J → Fin (p^n)} {I : Finset J} (hz : Word.Layer (p^n) I (Grid.digits z)) :
    Branch c c' I.card π (p^n) (Grid.digits z) (cycle π c I.card (Word.digit p z) n) := by
  have he := (walk_branch c (Digits.read_digit hz)).comp (close_branch h I.card)
  simp only [mul_one,Nat.mul_zero,Nat.add_zero,Word.digit_sum] at he
  exact he

theorem cycle_active' (h : Twist π (evolve c n) c')
    (f : ℕ → J → ℕ) (t : ℕ) (hn : 0 < n) :
    Active t (cycle π c t f n) :=
  then_branch (walk_active c f t hn) (close_branch h t)

end GpFruit.Raw.Canonical
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Vertical
section
/- Bounds for the change of variables in one row. -/
open Finset Filter GammaDwork GammaProg.RH GammaProg.RH.Toric Equiv
open scoped Classical Topology
noncomputable section
namespace GpFruit.Raw.Canonical

variable {p t n m : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]
variable {x y : Index B J} {l : B} {j : Option J}
variable {V W : Op p (Index B J)} {d e : ℤ}

def depth (x : Index B J) : ℤ := (degX x : ℤ) - mass x

def ticket (p : ℕ) (d : ℤ) (x y : Index B J) : ℝ :=
  if depth y ≤ depth x + d then rate p ^ (mass y - mass x) else 0

lemma ticket_pos (p : ℕ) [Fact p.Prime] (d : ℤ) (x y : Index B J) : 0 ≤ ticket p d x y := by
  unfold ticket
  split
  · exact pow_nonneg (rate_pos p).le _
  exact le_rfl

lemma ticket_mul (p : ℕ) [Fact p.Prime] (x y z : Index B J) (d e : ℤ) :
    ticket p d x y * ticket p e y z ≤ ticket p (d+e) x z := by
  by_cases hd : depth y ≤ depth x + d
  · by_cases he : depth z ≤ depth y + e
    · rw [ticket,ite_eq_left hd,ticket,ite_eq_left he,ticket,ite_eq_left (by omega),← pow_add]
      exact pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by omega)
    rw [ticket,ticket,ite_eq_right he,mul_zero]
    exact ticket_pos _ _ _ _
  rw [ticket,ite_eq_right hd,zero_mul]
  exact ticket_pos _ _ _ _

def Preserves (d : ℤ) (V : Op p (Index B J)) :=
  ∀ x y, ‖V (basis p x) y‖ ≤ ticket p d x y

lemma op_bound_basis {I K : Type} (A : Space p I →L[ℂ_[p]] Space p K) {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ i, ‖A (basis p i)‖ ≤ r) : ‖A‖ ≤ r := by
  have h (i) : ‖A (basis p i)‖ ≤ r * PosReal.one.val := by simpa using ha i
  let T : Space p I →L[ℂ_[p]] Space p K :=
    WeightedC0.mkCLM (fun i => A (basis p i)) r hr h
  have he : A = T := by
    apply eq_points
    intro i
    change A (pt _ i) = T (pt _ i)
    unfold T
    rw [mk_points]
  rw [he]
  exact WeightedC0.norm_mkCLM_le _ _ _ h

lemma Preserves.norm (hv : Preserves d V) : ‖V‖ ≤ 1 := by
  apply op_bound_basis V zero_le_one
  intro i
  apply (WeightedC0.norm_le_iff zero_le_one).mpr
  intro j
  simp only [PosReal.one_val,mul_one]
  refine (hv i j).trans ?_
  unfold ticket
  split
  · exact pow_le_one₀ (rate_pos p).le (rate_lt_one p).le
  exact zero_le_one

lemma Preserves.one (p : ℕ) [Fact p.Prime] (B J : Type) [Fintype B] [Fintype J] :
    Preserves 0 (1 : Op p (Index B J)) := by
  intro i j
  rw [one_apply_eq_self,basis,pt_apply]
  by_cases h : j = i
  · subst j
    simp [ticket]
  rw [ite_eq_right h,norm_zero]
  exact ticket_pos _ _ _ _

lemma Preserves.add (hv : Preserves d V) (hw : Preserves d W) : Preserves d (V+W) := by
  intro i j
  rw [ContinuousLinearMap.add_apply,WeightedC0.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hv i j) (hw i j))

lemma Preserves.smul (hv : Preserves d V) {r : ℂ_[p]} (hr : ‖r‖ ≤ 1) :
    Preserves d (r • V) := by
  intro i j
  rw [ContinuousLinearMap.smul_apply,WeightedC0.smul_apply,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans (hv i j)

lemma Preserves.sub (hv : Preserves d V) (hw : Preserves d W) : Preserves d (V-W) := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ_[p] W]
  exact hv.add (hw.smul (by simp))

lemma Preserves.sum {I : Type} (s : Finset I) (f : I → Op p (Index B J))
    (h : ∀ i ∈ s, Preserves d (f i)) : Preserves d (∑ i ∈ s, f i) := by
  intro x y
  simp only [ContinuousLinearMap.sum_apply,WeightedC0.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (ticket_pos _ _ _ _) fun i hi =>
    h i hi _ _

lemma Preserves.tsum {I : Type} (f : I → Op p (Index B J)) (hs : Summable f)
    (h : ∀ i, Preserves d (f i)) : Preserves d (∑' i, f i) := by
  intro x y
  let L := (WeightedC0.coordCLM y).comp
    (ContinuousLinearMap.apply ℂ_[p] (Space p (Index B J)) (basis p x))
  change ‖L (∑' i, f i)‖ ≤ _
  rw [L.map_tsum hs]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (ticket_pos _ _ _ _) fun i => h i _ _

lemma Preserves.mul (hv : Preserves d V) (hw : Preserves e W) : Preserves (e+d) (V*W) := by
  intro i k
  rw [ContinuousLinearMap.mul_apply]
  apply Rank.Tate.output_bound V _ _ (ticket_pos _ _ _ _)
  intro j
  exact (mul_le_mul (hw i j) (hv j k) (norm_nonneg _) (ticket_pos _ _ _ _)).trans
    (ticket_mul p i j k e d)

lemma Preserves.pow (hv : Preserves 0 V) (n : ℕ) : Preserves 0 (V^n) := by
  induction n with
  | zero => rw [pow_zero];exact Preserves.one p B J
  | succ n ih => rw [pow_succ];simpa using ih.mul hv

lemma Preserves.travel {I : Type} {T : Space p I →L[ℂ_[p]] Space p (Index B J)}
    (hv : Preserves d V) (hf : Rank.Tate.Travel (rate p) mass T) :
    Rank.Tate.Travel (rate p) mass (V.comp T) := by
  intro i y
  apply Rank.Tate.output_bound V _ _ (pow_nonneg (rate_pos p).le _)
  intro x
  refine (mul_le_mul (hf i x) (hv x y) (norm_nonneg _) (pow_nonneg (rate_pos p).le _)).trans ?_
  rw [ticket]
  split
  · rw [← pow_add]
    exact pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by omega)
  rw [mul_zero]
  exact pow_nonneg (rate_pos p).le _

lemma Preserves.inverse (hv : Preserves 0 V) (hs : ‖1 - V‖ < 1) :
    ∃ U : Op p (Index B J), Preserves 0 U ∧ V*U = 1 ∧ U*V = 1 := by
  let u := Units.oneSub (1 - V) hs
  have he : u.val = V := by simp [u,Units.oneSub]
  refine ⟨u.inv,?_,he ▸ u.val_inv,he ▸ u.inv_val⟩
  exact Preserves.tsum _ (summable_geometric_of_norm_lt_one hs)
    ((Preserves.one p B J).sub hv).pow


/- Simultaneous substitution in commuting variables. -/

def X (p : ℕ) [Fact p.Prime] (j : J) : Op p (Index B J) := along p (raiseX (some j))

lemma X_pt (j : J) (x : Index B J) :
    X p j (basis p x) = basis p (raiseX (some j) x) := along_basis _ _ _

lemma mass_raise (j : J) (x : Index B J) : mass (raiseX (some j) x) = mass x := rfl

lemma deg_raise (j : J) (x : Index B J) : degX (raiseX (some j) x) = degX x + 1 := by
  simp [degX,raiseX,sum_add_distrib]

lemma depth_raise (j : J) (x : Index B J) : depth (raiseX (some j) x) = depth x + 1 := by
  rw [depth,deg_raise,mass_raise,depth]
  omega

lemma preserves_atom (V : Op p (Index B J)) (d : ℤ)
    (f : Index B J → Index B J) (v : Index B J → ℂ_[p])
    (he : ∀ x, V (basis p x) = v x • basis p (f x))
    (hs : ∀ x, v x ≠ 0 → depth (f x) ≤ depth x + d)
    (hv : ∀ x, ‖v x‖ ≤ rate p ^ (mass (f x) - mass x)) :
    Preserves d V := by
  intro x y
  rw [he,WeightedC0.smul_apply,basis,pt_apply]
  by_cases h : y = f x
  · subst y
    rw [ite_eq_left rfl,mul_one]
    by_cases hz : v x = 0
    · rw [hz,norm_zero];exact ticket_pos _ _ _ _
    rw [ticket,ite_eq_left (hs x hz)]
    exact hv _
  rw [ite_eq_right h,mul_zero,norm_zero]
  exact ticket_pos _ _ _ _

lemma X_preserves (p : ℕ) [Fact p.Prime] (j : J) :
    Preserves 1 (X p j : Op p (Index B J)) := by
  exact preserves_atom _ _ (raiseX (some j)) (fun _ => 1) (by simp [X_pt])
    (fun x _ => (depth_raise j x).le) (by simp [mass_raise])

lemma raise_induction (P : Index B J → Prop) (z : ∀ u, P (u,fun _ => 0))
    (s : ∀ x j, P x → P (raiseX (some j) x)) (x : Index B J) : P x := by
  induction hn : degX x generalizing x with
  | zero =>
    have he (j : J) : x.2 j = 0 :=
      Nat.eq_zero_of_le_zero ((single_le_sum (f:=x.2) (fun _ _ => Nat.zero_le _)
        (mem_univ j)).trans hn.le)
    exact (show (x.1,fun _ => 0) = x by rw [← funext he]) ▸ z x.1
  | succ n ih =>
    have hj : ∃ j, 0 < x.2 j := by
      by_contra! hz
      have ht : degX x = 0 := sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hz j)
      omega
    obtain ⟨j,hj⟩ := hj
    let y : Index B J := (x.1,fun i => x.2 i - if i = j then 1 else 0)
    have he : raiseX (some j) y = x := by
      refine Prod.ext rfl ?_
      funext i
      by_cases hi : i = j
      · simp only [raiseX,y,hi,ite_true]; omega
      simp [raiseX,y,hi]
    rw [← he] at hn ⊢
    rw [deg_raise] at hn
    exact s y j (ih y (by omega))

variable (g : J → Op p (Index B J))

def stack (x : Index B J) : List J → Space p (Index B J)
  | [] => basis p (x.1, fun _ => 0)
  | j :: js => (g j ^ x.2 j) (stack x js)

lemma stack_raise (hc : ∀ i j, Commute (g i) (g j)) (x : Index B J) (j : J) (u : List J)
    (hu : u.Nodup) :
    stack g (raiseX (some j) x) u =
      if j ∈ u then g j (stack g x u) else stack g x u := by
  induction u with
  | nil => simp [stack,raiseX]
  | cons i u ih =>
    rw [List.nodup_cons] at hu
    rw [stack,ih hu.2,stack]
    simp only [List.mem_cons]
    by_cases hij : i = j
    · subst i
      simp only [raiseX,ite_eq_right hu.1,ite_true,true_or,pow_succ',ContinuousLinearMap.mul_apply]
    have he : (raiseX (some j) x).2 i = x.2 i := by simp [raiseX,hij]
    simp only [he,or_iff_right (Ne.symm hij)]
    split
    · exact DFunLike.congr_fun ((hc i j).pow_left (x.2 i)).eq _
    rfl

def imagePt (x : Index B J) : Space p (Index B J) := stack g x univ.toList

lemma imagePt_raise (hc : ∀ i j, Commute (g i) (g j)) (x : Index B J) (j : J) :
    imagePt g (raiseX (some j) x) = g j (imagePt g x) := by
  unfold imagePt
  rw [stack_raise g hc x j _ (nodup_toList _),ite_eq_left (by simp)]

lemma imagePt_zero (u : B → ℕ) : imagePt g (u,fun _ => 0) = basis p (u,fun _ => 0) := by
  unfold imagePt
  induction (univ : Finset J).toList with
  | nil => rfl
  | cons i u ih => simp only [stack,pow_zero,one_apply_eq_self,ih]

structure Substitution (g : J → Op p (Index B J)) : Prop where
  preserves : ∀ j, Preserves 1 (g j)
  commute : ∀ i j, Commute (g i) (g j)

variable {g}
namespace Substitution
variable (h : Substitution g)

include h in
lemma norm_point (x : Index B J) : ‖imagePt g x‖ ≤ 1 := by
  refine raise_induction (fun x => ‖imagePt g x‖ ≤ 1) ?_ ?_ x
  · intro u;simp [imagePt_zero,basis,pt_norm]
  intro x j ih
  rw [imagePt_raise _ h.commute]
  exact ((g j).le_opNorm _).trans (mul_le_one₀ (h.preserves j).norm (norm_nonneg _) ih)

def map : Op p (Index B J) := WeightedC0.mkCLM (imagePt g) 1 zero_le_one
  (fun x => by simpa only [PosReal.one_val,mul_one] using h.norm_point x)

lemma map_pt (x : Index B J) : h.map (basis p x) = imagePt g x :=
  mk_points _ _ _ _

lemma map_zero (u : B → ℕ) :
    h.map (basis p (u,fun _ => 0)) = basis p (u,fun _ => 0) := by
  rw [h.map_pt,imagePt_zero]

lemma map_raise (x : Index B J) (j : J) :
    h.map (basis p (raiseX (some j) x)) = g j (h.map (basis p x)) := by
  rw [h.map_pt,h.map_pt,imagePt_raise _ h.commute]

lemma semi (j : J) : h.map * X p j = g j * h.map := by
  apply eq_points
  intro x
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,X_pt,h.map_raise]

lemma filtered : Preserves 0 h.map := by
  intro x
  refine raise_induction (fun x => ∀ y, ‖h.map (basis p x) y‖ ≤ ticket p 0 x y) ?_ ?_ x
  · intro u y
    rw [h.map_zero]
    exact Preserves.one p B J _ y
  intro x j ih y
  rw [h.map_raise]
  apply Rank.Tate.output_bound (g j) _ _ (ticket_pos _ _ _ _)
  intro k
  have ht := ticket_mul p x k y 0 1
  rw [zero_add] at ht
  refine (mul_le_mul (ih k) (h.preserves j k y) (norm_nonneg _) (ticket_pos _ _ _ _)).trans
    (ht.trans_eq ?_)
  rw [ticket,ticket,mass_raise,depth_raise,add_zero]

end Substitution

lemma X_comm (p : ℕ) [Fact p.Prime]  (i j : J) :
    Commute (X p i : Op p (Index B J)) (X p j) := by
  apply eq_points
  intro x
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,X_pt,X_pt,X_pt,X_pt]
  refine congrArg (basis p) ?_
  exact Prod.ext rfl (funext fun _ => Nat.add_right_comm _ _ _)

lemma X_substitution (p : ℕ) [Fact p.Prime] (B J : Type) [Fintype B] [Fintype J] :
    Substitution (X p : J → Op p (Index B J)) :=
  ⟨X_preserves p,X_comm p⟩

namespace Substitution

variable {u : J → Op p (Index B J)} (h : Substitution g) (k : Substitution u)

lemma near (hs : ∀ j, ‖g j - u j‖ ≤ rate p) : ‖h.map - k.map‖ ≤ rate p := by
  apply op_bound_basis _ (rate_pos p).le
  intro x
  refine raise_induction (fun x => ‖(h.map-k.map) (basis p x)‖ ≤ rate p) ?_ ?_ x
  · intro w
    rw [ContinuousLinearMap.sub_apply,h.map_zero,k.map_zero,sub_self,norm_zero]
    exact (rate_pos p).le
  intro x j ih
  have he : (h.map-k.map) (basis p (raiseX (some j) x)) =
      (g j-u j) (h.map (basis p x)) + u j ((h.map-k.map) (basis p x)) := by
    simp only [ContinuousLinearMap.sub_apply,map_sub,h.map_raise,k.map_raise]
    abel
  rw [he]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  apply max_le
  · refine ((g j-u j).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_ |>.trans
      (hs j))
    rw [h.map_pt]
    exact h.norm_point _
  exact ((u j).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (k.preserves j).norm).trans ih)

lemma commute_deriv (D : Op p (Index B J))
    (hx : ∀ j, Commute D (X p j)) (hg : ∀ j, Commute D (g j))
    (hz : ∀ w : B → ℕ, h.map (D (basis p (w,fun _ => 0))) = D (basis p (w,fun _ => 0))) :
    Commute h.map D := by
  apply eq_points
  intro x
  refine raise_induction (fun x => (h.map*D) (basis p x) = (D*h.map) (basis p x)) ?_ ?_ x
  · intro w
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hz,h.map_zero]
  intro x j ih
  rw [← X_pt,← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,
    mul_assoc,(hx j).eq,← mul_assoc,h.semi,mul_assoc,mul_assoc D,h.semi,← mul_assoc D,
    (hg j).eq,mul_assoc,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply (g j) (D*h.map),ih]

lemma composition_id (he : ∀ j, h.map * u j = X p j * h.map) : h.map * k.map = 1 := by
  apply eq_points
  intro x
  refine raise_induction (fun x => (h.map*k.map) (basis p x) = (1 : Op p _) (basis p x)) ?_ ?_ x
  · intro w
    rw [ContinuousLinearMap.mul_apply,k.map_zero,h.map_zero,one_apply_eq_self]
  intro x j ih
  rw [← X_pt,← ContinuousLinearMap.mul_apply,mul_assoc,k.semi,← mul_assoc,he,
    mul_assoc,ContinuousLinearMap.mul_apply,ih,one_apply_eq_self,one_apply_eq_self]

lemma near_iso (hf : Substitution u) (ht : Substitution g)
    {D : Op p (Index B J)} (hd : Preserves 0 D) (hd₀ : hf.map * D = 1)
    (hd₁ : D * hf.map = 1) (hs : ∀ j, ‖g j - u j‖ ≤ rate p) :
    ∃ V : Op p (Index B J), Preserves 0 V ∧ ht.map*V = 1 ∧ V*ht.map = 1 := by
  have hc : ‖1 - ht.map * D‖ < 1 := by
    rw [← hd₀,← sub_mul]
    have hn := ht.near hf hs
    rw [norm_sub_rev] at hn
    exact (norm_mul_le _ _).trans_lt
      ((mul_le_of_le_one_right (norm_nonneg _) hd.norm).trans_lt (hn.trans_lt (rate_lt_one _)))
  obtain ⟨U,hu,h₁,h₂⟩ := Preserves.inverse
    (show Preserves 0 (ht.map * D) by simpa using ht.filtered.mul hd) hc
  refine ⟨D*U,by simpa using hd.mul hu,by rw [← mul_assoc,h₁],?_⟩
  have hh := congrArg (· * hf.map) h₂
  rw [mul_assoc U,mul_assoc ht.map,hd₁,mul_one,one_mul] at hh
  rw [mul_assoc,hh,hd₁]

end Substitution


/- Differentiation after removing one mandatory factor from each active Y. -/
def lower (l : B) (x : Index B J) : Index B J :=
  (fun i => x.1 i - if i = l then 1 else 0,x.2)

def der (p : ℕ) [Fact p.Prime] (l : B) : Op p (Index B J) :=
  (along p (lower l)).comp (diagonal p (fun x => x.1 l))

lemma der_basis (l : B) (x : Index B J) :
    der p l (basis p x) = (x.1 l:ℂ_[p]) • basis p (lower l x) := by
  rw [der,ContinuousLinearMap.comp_apply,diagonal_basis,map_smul,along_basis]

lemma mass_lower (l : B) (x : Index B J) (h : 0 < x.1 l) :
    mass (lower l x) + 1 = mass x := by
  have he (i : B) : (lower l x).1 i + (if i = l then 1 else 0) = x.1 i := by
    by_cases hi : i = l <;> simp [lower,hi] <;> omega
  simpa only [mass,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    using sum_congr (s₁:=univ) rfl (fun i _ => he i)

lemma der_preserves (p : ℕ) [Fact p.Prime] (l : B) :
    Preserves 1 (der p l : Op p (Index B J)) := by
  apply preserves_atom _ _ (lower l) (fun x => x.1 l) (der_basis l)
  · intro x hx
    have h := mass_lower l x (Nat.pos_of_ne_zero (by exact_mod_cast hx))
    have he : degX (lower l x) = degX x := rfl
    unfold depth
    rw [he]
    omega
  intro x
  have hm : mass (lower l x) ≤ mass x := sum_le_sum fun i _ => Nat.sub_le _ _
  rw [Nat.sub_eq_zero_of_le hm,pow_zero]
  exact IsUltrametricDist.norm_natCast_le_one _ _

lemma der_X (p : ℕ) [Fact p.Prime] (l : B) (j : J) :
    Commute (der p l) (X p j) := by
  apply eq_points
  intro x
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,X_pt,der_basis,der_basis,
    map_smul,X_pt]
  rfl

lemma der_comm (p : ℕ) [Fact p.Prime] (J : Type) [Fintype J] (l i : B) :
    Commute (der p l : Op p (Index B J)) (der p i) := by
  by_cases hi : i=l
  · subst i;exact Commute.refl _
  apply eq_points
  intro x
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,der_basis,der_basis,
    map_smul,map_smul,der_basis,der_basis,smul_comm]
  have he : lower l (lower i x) = lower i (lower l x) :=
    Prod.ext (funext fun _ => Nat.sub_right_comm _ _ _) rfl
  rw [he]
  simp [lower,hi,Ne.symm hi]

def hop (l : B) (j : Option J) (m : ℕ) (x : Index B J) :=
  raiseX j (slide m l j x)

lemma hop_comm (l i : B) (j k : Option J) (m n : ℕ) (x : Index B J) :
    hop l j m (hop i k n x) = hop i k n (hop l j m x) := by
  ext u <;> simp only [hop,raiseX,slide] <;> omega

lemma mass_hop (l : B) (j : Option J) (m : ℕ) (x : Index B J) :
    mass (hop l j m x) = mass x + m := by simp [hop,raiseX,slide,mass,sum_add_distrib]

lemma depth_hop (l : B) (j : Option J) (m : ℕ) (x : Index B J) :
    depth (hop l j m x) ≤ depth x + 1 := by
  have he : degX (hop l j m x) ≤ degX x + m + 1 := by
    cases j <;> simp [degX,hop,raiseX,slide,sum_add_distrib] <;> omega
  rw [depth,depth,mass_hop]
  omega

lemma hop_lower (i l : B) (hi : i ≠ l) (j : Option J) (m : ℕ) (x : Index B J) :
    lower i (hop l j m x) = hop l j m (lower i x) := by
  refine Prod.ext (funext fun k => ?_) rfl
  by_cases h : k = i
  · simp [lower,hop,raiseX,slide,h,hi]
  simp [lower,hop,raiseX,slide,h]

def pulseMap (c : B → Option J → Bar p) (l : B) (j : Option J) (i : ℕ) : Op p (Index B J) :=
  (jump p (i+1) * teichLift p (c l j) ^ p^(i+1)) • along p (hop l j (p^(i+1)-1))

lemma pulseMap_preserves (c : B → Option J → Bar p) (l : B) (j : Option J) (i : ℕ) :
    Preserves 1 (pulseMap c l j i) := by
  refine preserves_atom _ _ (hop l j (p^(i+1)-1))
    (fun _ => jump p (i+1) * teichLift p (c l j) ^ p^(i+1)) ?_
    (fun x _ => depth_hop l j _ x) ?_
  · intro x;rw [pulseMap,ContinuousLinearMap.smul_apply,along_basis]
  intro x
  rw [mass_hop,Nat.add_sub_cancel_left,norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (norm_teichLift_le_one _))).trans (jump_bound _ _)

lemma pulseMap_norm (c : B → Option J → Bar p) (l : B) (j : Option J) (i : ℕ) :
    ‖pulseMap c l j i‖ ≤ rate p ^ (i+1) := by
  rw [pulseMap,norm_smul,norm_mul,norm_pow]
  refine (mul_le_of_le_one_right (by positivity) (along_le _ _)).trans ?_
  refine ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (norm_teichLift_le_one _))).trans (jump_bound _ _)).trans ?_
  have hi := Nat.lt_pow_self (n:=i+1) (Fact.out : p.Prime).one_lt
  exact pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by omega)

lemma pulseMap_summable (c : B → Option J → Bar p) (l : B) (j : Option J) :
    Summable (pulseMap c l j) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (rate_pos p).le (rate_lt_one p))
  intro i
  exact (pulseMap_norm c l j i).trans (pow_le_pow_of_le_one (rate_pos p).le
    (rate_lt_one p).le (by omega))

def spill (c : B → Option J → Bar p) (l : B) : Op p (Index B J) :=
  ∑ j, ∑' i, pulseMap c l j i

lemma spill_norm (c : B → Option J → Bar p) (l : B) : ‖spill c l‖ ≤ rate p := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (rate_pos p).le fun j _ =>
    IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (rate_pos p).le fun i => ?_
  exact (pulseMap_norm c l j i).trans (pow_le_of_le_one (rate_pos p).le
    (rate_lt_one p).le (by omega))

lemma spill_preserves (c : B → Option J → Bar p) (l : B) : Preserves 1 (spill c l) :=
  Preserves.sum _ _ fun j _ => Preserves.tsum _ (pulseMap_summable _ _ _) (pulseMap_preserves c l j)


lemma spill_X (c : B → Option J → Bar p) (l : B) (j : J) :
    Commute (spill c l) (X p j) := by
  apply Commute.sum_left
  intro u _
  apply Commute.tsum_left
  intro n
  unfold pulseMap
  apply Commute.smul_left
  apply eq_points
  intro x
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,X_pt,along_basis,
    along_basis,X_pt]
  refine congrArg (basis p) ?_
  exact Prod.ext rfl (funext fun k => by simp only [raiseX,hop,slide]; omega)

lemma spill_comm (c : B → Option J → Bar p) (l i : B) :
    Commute (spill c l) (spill c i) := by
  apply Commute.sum_left
  intro u _
  apply Commute.sum_right
  intro v _
  apply Commute.tsum_left
  intro n
  apply Commute.tsum_right
  intro m
  unfold pulseMap
  apply Commute.smul_left
  apply Commute.smul_right
  apply eq_points
  intro x
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,along_basis,along_basis,
    along_basis,along_basis,hop_comm]

lemma der_spill (c : B → Option J → Bar p) (i l : B) (hi : i ≠ l) :
    Commute (der p i) (spill c l) := by
  apply Commute.sum_right
  intro j _
  apply Commute.tsum_right
  intro n
  unfold pulseMap
  apply Commute.smul_right
  apply eq_points
  intro x
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,along_basis,der_basis,
    der_basis,map_smul,along_basis,hop_lower _ _ hi]
  simp [hop,raiseX,slide,hi]

structure Components (Z : B → Op p (Index B J)) : Prop where
  paid : ∀ i, Preserves 1 (Z i)
  commute_x : ∀ i j, Commute (Z i) (X p j)
  pairwise : ∀ i l, Commute (Z i) (Z l)

lemma plain (p : ℕ) [Fact p.Prime] (B J : Type) [Fintype B] [Fintype J] :
    Components (der p : B → Op p (Index B J)) :=
  ⟨der_preserves p,der_X p,der_comm p J⟩

def modDer (c : B → Option J → Bar p) (i : B) : Op p (Index B J) :=
  der p i + spill c i

lemma revised (c : B → Option J → Bar p) : Components (modDer c) := by
  refine ⟨fun i => (der_preserves p i).add (spill_preserves c i),
    fun i j => (der_X p i j).add_left (spill_X c i j),fun i l => ?_⟩
  by_cases hi : i = l
  · subst i; exact Commute.refl _
  exact ((der_comm p J i l).add_right (der_spill c i l hi)).add_left
    (((der_spill c l i (Ne.symm hi)).symm).add_right (spill_comm c i l))

variable {Z : B → Op p (Index B J)}
variable {A : J → B → ℂ_[p]}

def translate (Z : B → Op p (Index B J)) (A : J → B → ℂ_[p]) (j : J) :=
  X p j + ∑ i, A j i • Z i

def Small (A : J → B → ℂ_[p]) := ∀ j i, ‖A j i‖ ≤ 1

lemma Components.transform (h : Components Z) (hA : Small A) :
    Substitution (translate Z A) := by
  refine ⟨fun j => (X_preserves p j).add (Preserves.sum _ _ fun i _ => (h.paid i).smul
    (hA j i)),fun i j => ?_⟩
  unfold translate
  apply Commute.add_left
  · exact (X_comm p i j).add_right (Commute.sum_right _ _ _ fun k _ =>
      (h.commute_x k i).symm.smul_right _)
  apply Commute.sum_left
  intro k _
  exact ((h.commute_x k j).add_right (Commute.sum_right _ _ _ fun l _ =>
    (h.pairwise k l).smul_right _)).smul_left _

lemma ordinary (hA : Small A) : Substitution (translate (der p) A) := (plain p B J).transform hA

lemma ordinary_commute (hA : Small A) (l : B) :
    Commute (ordinary hA).map (der p l) := by
  refine (ordinary hA).commute_deriv _ (der_X _ _) ?_ ?_
  · intro j
    exact (der_X p l j).add_right (Commute.sum_right _ _ _ fun i _ =>
      (der_comm p J l i).smul_right _)
  intro w
  rw [der_basis,map_smul]
  exact congrArg (_ • ·) ((ordinary hA).map_zero _)

lemma Small.neg (hA : Small A) : Small (-A) := fun j i => by
  simpa using hA j i

lemma ordinary_inverse {A' : J → B → ℂ_[p]} (hA : Small A) (hA' : Small A')
    (he : A' = -A) :
    (ordinary hA).map * (ordinary hA').map = 1 := by
  apply Substitution.composition_id
  intro j
  rw [translate,mul_add,(ordinary hA).semi,translate,add_mul,he,mul_sum,sum_mul]
  have hx (i : B) :
      (ordinary hA).map * ((-A) j i • der p i) =
      -((A j i • der p i) * (ordinary hA).map) := by
    rw [Pi.neg_apply,Pi.neg_apply,mul_smul_comm,(ordinary_commute hA i).eq,neg_smul,
      smul_mul_assoc]
  rw [sum_congr rfl (fun i _ => hx i),sum_neg_distrib]
  abel

lemma deform (c : B → Option J → Bar p) (hA : Small A) : Substitution (translate (modDer c) A) := (revised c).transform hA

lemma translated_gap (c : B → Option J → Bar p) (hA : Small A) (j : J) :
    ‖translate (modDer c) A j - translate (der p) A j‖ ≤ rate p := by
  rw [translate,translate,add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (rate_pos p).le
  intro l _
  rw [← smul_sub,modDer,add_sub_cancel_left,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hA j l)).trans (spill_norm _ _)

theorem deform_inverse (c : B → Option J → Bar p) (hA : Small A) :
    ∃ U : Op p (Index B J), Preserves 0 U ∧
      (deform c hA).map * U = 1 ∧ U * (deform c hA).map = 1 :=
  Substitution.near_iso (ordinary hA) (deform c hA)
    (ordinary hA.neg).filtered (ordinary_inverse hA hA.neg rfl)
    (ordinary_inverse hA.neg hA (neg_neg A).symm) (translated_gap c hA)


/- A right inverse for the linear coefficients makes the substitution an
   intertwiner for all the Y differentials at once. -/
def dualTo (A : J → B → ℂ_[p]) (c : B → Option J → Bar p) :=
  ∀ i l, ∑ j, teichLift p (c i (some j)) * A j l = if i = l then 1 else 0

def linearPart (c : B → Option J → Bar p) (i : B) : Op p (Index B J) :=
  teichLift p (c i none) • 1 + ∑ j : J, teichLift p (c i (some j)) • X p j

lemma Components.intertwine (h : Components Z) (hA : Small A) (c : B → Option J → Bar p)
    (ha : dualTo A c) (i : B) :
    (h.transform hA).map * linearPart c i =
      (linearPart c i + Z i) * (h.transform hA).map := by
  let T := (h.transform hA).map
  have hlin : (∑ j : J, teichLift p (c i (some j)) • translate Z A j) =
      (∑ j : J, teichLift p (c i (some j)) • (X p j : Op p (Index B J))) + Z i := by
    simp only [translate,smul_add,sum_add_distrib,Finset.smul_sum,smul_smul]
    congr 1
    rw [sum_comm]
    unfold dualTo at ha
    simp only [← Finset.sum_smul,ha,ite_smul,one_smul,zero_smul,sum_ite_eq,mem_univ,ite_true]
  have hprod (j : J) : T * X p j = translate Z A j * T := (h.transform hA).semi _
  change T * _ = _ * T
  rw [linearPart,mul_add,mul_sum,add_assoc,← hlin,add_mul,sum_mul]
  simp only [mul_smul_comm,smul_mul_assoc,hprod,mul_one,one_mul]

structure Switch (c : B → Option J → Bar p) where
  f : Op p (Index B J)
  g : Op p (Index B J)
  fg : f*g = 1
  gf : g*f = 1
  pf : Preserves 0 f
  pg : Preserves 0 g
  small : ‖f-1‖ ≤ rate p
  rule : ∀ i, f * (linearPart c i + der p i) = (linearPart c i + modDer c i) * f

theorem switch_exists (hA : Small A) (c : B → Option J → Bar p) (ha : dualTo A c) :
    Nonempty (Switch c) := by
  let T := (ordinary hA).map
  let U := (ordinary hA.neg).map
  let S := (deform c hA).map
  have htu : T * U = 1 := ordinary_inverse hA hA.neg rfl
  have hut : U * T = 1 := ordinary_inverse hA.neg hA (neg_neg A).symm
  obtain ⟨V,hv,hsv,hvs⟩ := deform_inverse c hA
  change S*V = 1 at hsv
  change V*S = 1 at hvs
  have hu : Preserves 0 U := (ordinary hA.neg).filtered
  refine ⟨S*U,T*V,?_,?_,?_,?_,?_,?_⟩
  · rw [mul_assoc,← mul_assoc U,hut,one_mul,hsv]
  · rw [mul_assoc,← mul_assoc V,hvs,one_mul,htu]
  · simpa using (deform c hA).filtered.mul hu
  · simpa using (ordinary hA).filtered.mul hv
  · rw [← htu,← sub_mul]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hu.norm).trans
      ((deform c hA).near (ordinary hA) (translated_gap c hA)))
  intro i
  have e₁ : T * linearPart c i = (linearPart c i + der p i) * T :=
    (plain p B J).intertwine hA c ha i
  have e₂ : S * linearPart c i = (linearPart c i + modDer c i) * S :=
    (revised c).intertwine hA c ha i
  have e₃ := congrArg (fun L => U * L * U) e₁
  simp only [← mul_assoc,hut,one_mul] at e₃
  rw [mul_assoc (U * _),htu,mul_one] at e₃
  rw [mul_assoc,← e₃,← mul_assoc,e₂,mul_assoc]

open Fiber.Row Rank.Chart
variable {F : Frame B (padicValSubring p)} {c : Coeff B (Bar p)}

def rightCoeffs (F : Frame B (padicValSubring p)) (j : Option B) (i : B) : ℂ_[p] :=
  j.elim 0 (fun k => ((↑(F.s k) * F.Q k i : padicValSubring p) : ℂ_[p]))

lemma right_small (F : Frame B (padicValSubring p)) : Small (rightCoeffs F) := by
  intro j i
  cases j with
  | none => simp [rightCoeffs]
  | some k =>
    unfold rightCoeffs
    simp only [Option.elim_some]
    generalize (↑(F.s k) * F.Q k i : padicValSubring p) = a
    exact a.property

lemma right_dual (h : matchesFrame F (Float.liftCoeff c)) : dualTo (rightCoeffs F) c := by
  intro i l
  rw [Fintype.sum_option]
  have he (k : B) : teichLift p (c i (some (some k))) * rightCoeffs F (some k) l =
      ((F.P i k * F.Q k l : padicValSubring p) : ℂ_[p]) := by
    change ((Float.liftCoeff c i (some (some k)) * (↑(F.s k) * F.Q k l) :
      padicValSubring p) : ℂ_[p]) = _
    rw [← h.1,← mul_assoc,mul_assoc (F.P i k),Units.inv_mul,mul_one]
  simp only [rightCoeffs,Option.elim_none,mul_zero,zero_add] at *
  rw [sum_congr rfl (fun k _ => he k)]
  have hh := congrArg (padicValSubring p).subtype (F.pq i l)
  simp only [map_sum,apply_ite (padicValSubring p).subtype,map_one,map_zero] at hh
  exact hh

def buildSwitch (h : matchesFrame F (Float.liftCoeff c)) : Switch c :=
  (switch_exists (right_small F) c (right_dual h)).some

end GpFruit.Raw.Canonical
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Attach
section
/- Put the mandatory factors back into a face of the raw row. -/
open Finset Filter GammaDwork GammaProg.RH GammaProg.RH.Toric Equiv
open scoped Classical Topology
noncomputable section
namespace GpFruit.Raw.Canonical
open Cut

variable {p t n m : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]
variable {x y : Index B J} {l i : B} {j : Option J} {M : Finset B}
variable {V W : Op p (Index B J)} {c : B → Option J → Bar p}
variable [DecidableEq B]

def pin (M : Finset B) (x : Index B J) : Index B J :=
  (fun l => x.1 l + if l ∈ M then 0 else 1,x.2)

def unpin (M : Finset B) (x : Index B J) : Index B J :=
  (fun l => x.1 l - if l ∈ M then 0 else 1,x.2)

lemma unpin_pin (M : Finset B) (x : Index B J) : unpin M (pin M x) = x := by
  simp [pin,unpin]

lemma pin_unpin (hx : valid t M x) : pin M (unpin M x) = x := by
  refine Prod.ext (funext fun l => ?_) rfl
  by_cases h : l ∈ M
  · simp [pin,unpin,h]
  simpa only [pin,unpin,ite_eq_right h] using Nat.sub_add_cancel (hx.1 l h)

lemma pin_inj (M : Finset B) : Function.Injective (pin M : Index B J → Index B J) :=
  Function.LeftInverse.injective (unpin_pin M)

lemma mass_pin (M : Finset B) (x : Index B J) :
    mass (pin M x) = mass x + ∑ i, if i ∈ M then 0 else 1 := by
  simp only [mass,pin,sum_add_distrib]

lemma valid_pin (M : Finset B) (t : ℕ) (x : Index B J) :
    valid t M (pin M x) ↔ depth x + (t:ℤ) ≤ (∑ i, if i ∈ M then 0 else 1 : ℕ) := by
  have he : degX (pin M x) = degX x := rfl
  rw [valid,he,mass_pin,depth]
  exact ⟨fun h => by omega, fun h => ⟨fun i hi => by simp [pin,hi],by omega⟩⟩

lemma ticket_pin (p : ℕ) (M : Finset B) (x y : Index B J) :
    ticket p 0 (pin M x) (pin M y) = ticket p 0 x y := by
  have h (z : Index B J) : degX (pin M z) = degX z := rfl
  have hd (z : Index B J) : depth (pin M z) = depth z - (↑(∑ i, if i ∈ M then 0 else 1 : ℕ) : ℤ) := by
    simp only [depth,h,mass_pin,Nat.cast_add]
    omega
  have he : depth (pin M y) ≤ depth (pin M x) + 0 ↔ depth y ≤ depth x + 0 := by
    rw [hd,hd]
    omega
  simp only [ticket,he,mass_pin,Nat.add_sub_add_right]

def adjust (t : ℕ) (M : Finset B) (V : Op p (Index B J)) : Op p (Index B J) :=
  1 + along p (pin M) * (V-1) * along p (unpin M) * mask p (valid t M)

lemma mask_point (p : ℕ) [Fact p.Prime] (t : ℕ) (M : Finset B) (x : Index B J) :
    mask p (valid t M) (basis p x) = if valid t M x then basis p x else 0 :=
  mask_basis _ _ _

lemma adjust_out (V : Op p (Index B J)) (hx : ¬valid t M x) :
    adjust t M V (basis p x) = basis p x := by
  rw [adjust,ContinuousLinearMap.add_apply,one_apply_eq_self,ContinuousLinearMap.mul_apply,
    mask_point,ite_eq_right hx,map_zero,add_zero]

lemma adjust_pin (V : Op p (Index B J)) (hx : valid t M (pin M x)) :
    adjust t M V (basis p (pin M x)) = along p (pin M) (V (basis p x)) := by
  rw [adjust,ContinuousLinearMap.add_apply,one_apply_eq_self,ContinuousLinearMap.mul_apply,
    mask_point,ite_eq_left hx,ContinuousLinearMap.mul_apply,along_basis,unpin_pin,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,one_apply_eq_self,map_sub,along_basis]
  abel

lemma adjust_live_basis (hv : Preserves 0 V) (hx : valid t M x) :
    Live (valid t M) (adjust t M V (basis p x)) := by
  generalize he : unpin M x = z
  have hz : pin M z = x := by rw [← he,pin_unpin hx]
  subst x
  rw [adjust_pin V hx]
  intro y hy
  by_cases h : ∃ w, pin M w = y
  · obtain ⟨w,rfl⟩ := h
    rw [along_coord (pin_inj M)]
    have hw := hv z w
    rw [valid_pin] at hx hy
    rw [ticket,ite_eq_right (by omega),norm_le_zero_iff] at hw
    exact hw
  exact along_miss _ h _

lemma adjust_live (hv : Preserves 0 V) {x : Space p (Index B J)} (hx : Live (valid t M) x) :
    Live (valid t M) (adjust t M V x) :=
  maps_live (F:=adjust t M V) (fun _ h => adjust_live_basis hv h) x hx

lemma adjust_rule (V : Op p (Index B J)) {x : Space p (Index B J)} (hx : Live (valid t M) x) :
    adjust t M V x = along p (pin M) (V (along p (unpin M) x)) := by
  refine on_lives (U:=adjust t M V) (V:=along p (pin M) * V * along p (unpin M)) ?_ x hx
  intro y hy
  have h := pin_unpin hy
  have hv : valid t M (pin M (unpin M y)) := by rwa [h]
  simpa only [ContinuousLinearMap.mul_apply,along_basis,h] using adjust_pin V hv

lemma adjust_preserves (hv : Preserves 0 V) (t : ℕ) (M : Finset B) :
    Preserves 0 (adjust t M V) := by
  intro x y
  by_cases hx : valid t M x
  · generalize hz : unpin M x = z
    have he : pin M z = x := by rw [← hz,pin_unpin hx]
    subst x
    rw [adjust_pin V hx]
    by_cases h : ∃ w, pin M w = y
    · obtain ⟨w,rfl⟩ := h
      rw [along_coord (pin_inj M),ticket_pin]
      exact hv _ _
    rw [along_miss _ h,norm_zero]
    exact ticket_pos _ _ _ _
  rw [adjust_out V hx]
  exact Preserves.one p B J x y

lemma along_back (M : Finset B) (v : Space p (Index B J)) :
    along p (unpin M) (along p (pin M) v) = v := by
  have he : along p (unpin M) * along p (pin M) = (1 : Op p (Index B J)) := by
    apply eq_points
    intro x
    rw [ContinuousLinearMap.mul_apply,along_basis,along_basis,unpin_pin,one_apply_eq_self]
  exact DFunLike.congr_fun he v

lemma adjust_inv (h : V*W = 1) (hw : Preserves 0 W) (t : ℕ) (M : Finset B) :
    adjust t M V * adjust t M W = 1 := by
  apply eq_points
  intro x
  change adjust t M V (adjust t M W (basis p x)) = basis p x
  by_cases hx : valid t M x
  · rw [adjust_rule V (adjust_live_basis hw hx),show adjust t M W (basis p x) = _ from adjust_rule W (live_basis p hx)]
    change along p (pin M) (V (along p (unpin M) (along p (pin M)
      (W (along p (unpin M) (basis p x)))))) = _
    rw [along_back,← ContinuousLinearMap.mul_apply V W,h,one_apply_eq_self,along_basis,along_basis,
      pin_unpin hx]
  rw [adjust_out W hx,adjust_out V hx]

lemma adjust_mask (hv : Preserves 0 V) (t : ℕ) (M : Finset B) :
    Commute (adjust t M V) (mask p (valid t M)) := by
  apply eq_points
  intro x
  change adjust t M V (mask p (valid t M) (basis p x)) = mask p (valid t M) (adjust t M V (basis p x))
  by_cases hx : valid t M x
  · rw [mask_point,ite_eq_left hx,(adjust_live_basis hv hx).fixed]
  rw [adjust_out V hx,mask_point,ite_eq_right hx,map_zero]


lemma shift_pin (hi : i ∉ M) (j : Option J) (x : Index B J) :
    shift i j (pin (insert i M) x) = pin M (raiseX j x) := by
  refine Prod.ext (funext fun l => ?_) rfl
  by_cases hl : l = i <;> simp [shift,pin,raiseX,hl,hi]

lemma slide_pin (hi : i ∉ M) (j : Option J) (x : Index B J) (hn : 0 < n) :
    slide n i j (pin (insert i M) x) = pin M (hop i j (n-1) x) := by
  ext l
  · by_cases hl : l = i <;> simp [pin,slide,hop,raiseX,hl,hi] <;> omega
  by_cases hl : some l = j <;> simp [pin,slide,hop,raiseX,hl] <;> omega

lemma der_pin (p : ℕ) [Fact p.Prime] (hi : i ∉ M) (x : Index B J) :
    ((pin (insert i M) x).1 i:ℂ_[p]) • basis p (pin (insert i M) x) =
    along p (pin M) (der p i (basis p x)) := by
  have he : (pin (insert i M) x).1 i = x.1 i := by simp [pin]
  rw [he,der_basis,map_smul,along_basis]
  by_cases h : x.1 i = 0
  · simp [h]
  have hl : pin (insert i M) x = pin M (lower i x) := by
    refine Prod.ext (funext fun l => ?_) rfl
    by_cases hm : l = i <;> simp [pin,lower,hm,hi] <;> omega
  rw [hl]

lemma linearPart_pt (c : B → Option J → Bar p) (i : B) (x : Index B J) :
    linearPart c i (basis p x) = ∑ j, teichLift p (c i j) • basis p (raiseX j x) := by
  have he : raiseX none x = x := by simp [raiseX]
  simp only [linearPart,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply,X_pt,one_apply_eq_self,Fintype.sum_option,he]

lemma dy_pin (c : B → Option J → Bar p) (hi : i ∉ M) :
    Raw.Dy c i * along p (pin (insert i M)) = along p (pin M) * (linearPart c i + der p i) := by
  apply eq_points
  intro x
  rw [ContinuousLinearMap.mul_apply,along_basis,Raw.dy_pt,der_pin p hi,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,linearPart_pt,map_add,add_comm]
  simp only [map_sum,map_smul,along_basis,shift_pin hi]


def tailFlux (c : B → Option J → Bar p) (i : B) (j : Option J) : Op p (Index B J) :=
  ∑' r, jumpMap c i j (r+1)

lemma flux_expand (c : B → Option J → Bar p) (i : B) (j : Option J) :
    flux c i j = teichLift p (c i j) • along p (shift i j) + tailFlux c i j := by
  rw [flux,(jump_summable c i j).tsum_eq_zero_add]
  simp only [tailFlux,jumpMap,jump_zero,one_mul,pow_zero,pow_one]

lemma dy_expand (c : B → Option J → Bar p) (i : B) :
    Dy c i = Raw.Dy c i + ∑ j, tailFlux c i j := by
  simp only [Dy,Raw.Dy,flux_expand,sum_add_distrib,add_assoc]

lemma tail_pin (c : B → Option J → Bar p) (hi : i ∉ M) (j : Option J) :
    tailFlux c i j * along p (pin (insert i M)) =
      along p (pin M) * ∑' r, pulseMap c i j r := by
  have hs : Summable fun r => jumpMap c i j (r+1) :=
    (summable_nat_add_iff 1).mpr (jump_summable c i j)
  rw [tailFlux,← hs.tsum_mul_right,← (pulseMap_summable c i j).tsum_mul_left]
  apply tsum_congr
  intro r
  apply eq_points
  intro x
  simp only [ContinuousLinearMap.mul_apply,along_basis,pulseMap,jumpMap,
    ContinuousLinearMap.smul_apply,along_slide,map_smul,slide_pin hi j x
      (pow_pos (Fact.out : p.Prime).pos (r+1))]

lemma new_pin (c : B → Option J → Bar p) (hi : i ∉ M) :
    Dy c i * along p (pin (insert i M)) =
      along p (pin M) * (linearPart c i + modDer c i) := by
  rw [dy_expand,add_mul,dy_pin c hi,modDer,← add_assoc,mul_add (along p (pin M))
    (linearPart c i + der p i),spill,Finset.sum_mul,Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => tail_pin c hi j)


lemma along_live {v : Space p (Index B J)} (hx : Live (valid t M) v) :
    along p (pin M) (along p (unpin M) v) = v := by
  have he : (along p (pin M) * along p (unpin M) : Op p (Index B J)) v = (1:Op p (Index B J)) v := by
    refine on_lives ?_ _ hx
    intro x hg
    rw [one_apply_eq_self,ContinuousLinearMap.mul_apply,along_basis,along_basis,pin_unpin hg]
  rw [one_apply_eq_self] at he
  exact he

lemma Switch.in_row {c : B → Option (Option B) → Bar p} (S : Switch c) (hi : i ∉ M)
    {v : Space p (Index B (Option B))} (hv : Live (valid t (insert i M)) v) :
    adjust t M S.f (Raw.Dy c i v) = Dy c i (adjust t (insert i M) S.f v) := by
  have hdy : Live (valid t M) (Raw.Dy c i v) := by
    have h := Float.dy_live (t:=t) (M:=insert i M) c (mem_insert_self _ _) v hv
    rwa [erase_insert hi] at h
  have hin : along p (unpin M) (Raw.Dy c i v) =
      (linearPart c i + der p i : Op p (Index B (Option B))) (along p (unpin (insert i M)) v) := by
    have hh := congrArg (fun u => along p (unpin M) (Raw.Dy c i u)) (along_live hv)
    refine hh.symm.trans ?_
    rw [← ContinuousLinearMap.mul_apply (Raw.Dy c i),dy_pin c hi,ContinuousLinearMap.mul_apply,
      along_back]
  rw [adjust_rule S.f hdy,adjust_rule S.f hv,hin,← ContinuousLinearMap.mul_apply S.f,
    S.rule,← ContinuousLinearMap.mul_apply (Dy c i),new_pin c hi,ContinuousLinearMap.mul_apply]
  rfl

lemma Switch.intertwine {c : B → Option (Option B) → Bar p} (S : Switch c) (hi : i ∉ M) (t : ℕ) :
    adjust t M S.f * Float.delta c t M i =
      (Dy c i * mask p (valid t (insert i M))) * adjust t (insert i M) S.f := by
  change adjust t M S.f * (Raw.Dy c i * mask p (valid t (insert i M))) = _
  rw [mul_assoc (Dy c i),← (adjust_mask S.pf t (insert i M)).eq]
  ext1 v
  exact S.in_row hi (masked _ _)


lemma adjust_bound (V : Op p (Index B J)) (t : ℕ) (M : Finset B) :
    ‖adjust t M V - 1‖ ≤ ‖V-1‖ := by
  rw [adjust,add_sub_cancel_left]
  refine (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (Rank.Tate.norm_extend _)).trans ?_)
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (along_le p _)).trans ?_)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (along_le p _))

lemma Switch.small_g (S : Switch c) : ‖S.g-1‖ ≤ rate p := by
  have he : S.g - 1 = -(S.f-1)*S.g := by rw [neg_mul,sub_mul,S.fg,one_mul,neg_sub]
  rw [he,neg_mul,norm_neg]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) S.pg.norm).trans S.small)

lemma Preserves.travel_height {I : Type} {T : Space p I →L[ℂ_[p]] Space p (Index B J)}
    (hv : Preserves 0 V) (hf : Rank.Tate.Travel (rate p) (height M) T) :
    Rank.Tate.Travel (rate p) (height M) (V.comp T) := by
  intro i y
  apply Rank.Tate.output_bound V _ _ (pow_nonneg (rate_pos p).le _)
  intro x
  refine (mul_le_mul (hf i x) (hv x y) (norm_nonneg _) (pow_nonneg (rate_pos p).le _)).trans ?_
  rw [ticket]
  split
  · rw [← pow_add]
    exact pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by unfold height; omega)
  rw [mul_zero]
  exact pow_nonneg (rate_pos p).le _

namespace Switch
open Fiber.Row
open Rank.Line (usable indexWeight)
open Float (rawSpace quotient Chart)
variable {c c' c'' : Coeff B (Bar p)}
variable {F F' F'' : Rank.Chart.Frame B (padicValSubring p)}
variable {π : Perm (Option B)} {a : Option B → ℕ} {Q : ℕ}
variable {U : Family p B (Option B)}

variable (S : Switch c) (D : Switch c') (C : Chart F c) (E : Chart F' c')

lemma fg_apply (t : ℕ) (M : Finset B) (v : rawSpace p B) :
    adjust t M S.f (adjust t M S.g v) = v := by
  rw [← ContinuousLinearMap.mul_apply,adjust_inv S.fg S.pg,one_apply_eq_self]

lemma gf_apply (t : ℕ) (M : Finset B) (v : rawSpace p B) :
    adjust t M S.g (adjust t M S.f v) = v := by
  rw [← ContinuousLinearMap.mul_apply,adjust_inv S.gf S.pf,one_apply_eq_self]

lemma out_row (hi : i ∉ M) {v : rawSpace p B} (hv : Live (valid t (insert i M)) v) :
    adjust t M S.g (Dy c i v) =
      Raw.Dy c i (adjust t (insert i M) S.g v) := by
  have he := S.in_row hi (adjust_live S.pg hv)
  rw [fg_apply] at he
  rw [← he,gf_apply]

include S in
lemma dy_live (hi : i ∉ M) {v : rawSpace p B} (hv : Live (valid t (insert i M)) v) :
    Live (valid t M) (Dy c i v) := by
  have he := S.in_row hi (adjust_live S.pg hv)
  rw [fg_apply] at he
  rw [← he]
  apply adjust_live S.pf
  have h := Float.dy_live (t:=t) (M:=insert i M) c (mem_insert_self _ _) _ (adjust_live S.pg hv)
  rwa [erase_insert hi] at h

def project (t : ℕ) : rawSpace p B →L[ℂ_[p]] quotient p B :=
  (Float.proj C t).comp (adjust t ∅ S.g)

def lift (t : ℕ) : quotient p B →L[ℂ_[p]] rawSpace p B :=
  (adjust t ∅ S.f).comp (Float.incl C t)

def reduce (t : ℕ) (U : Family p B (Option B)) : Op p (Rank.Line.Index B) :=
  (D.project E t).comp ((U ∅).comp (S.lift C t))

lemma projected (t : ℕ) (v : rawSpace p B) :
    Live (usable t) (S.project C t v) := Float.projected C t _

lemma lifted (t : ℕ) (v : quotient p B) :
    Live (valid t ∅) (S.lift C t v) := adjust_live S.pf (Float.included C t v)

lemma project_lift {v : quotient p B} (hv : Live (usable t) v) :
    S.project C t (S.lift C t v) = v := by
  rw [project,lift,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,gf_apply]
  exact (DFunLike.congr_fun (Float.projected_incl C t) v).trans hv.fixed

lemma kill {v : rawSpace p B} (hv : Live (valid t (insert i ∅)) v) :
    S.project C t (Dy c i v) = 0 := by
  rw [project,ContinuousLinearMap.comp_apply,out_row S (notMem_empty _) hv,
    ← Float.delta_on (adjust_live S.pg hv)]
  exact DFunLike.congr_fun (Float.project_delta C t i) _

lemma pass {I : Type} (L : rawSpace p B →L[ℂ_[p]] Space p I)
    (h : ∀ i v, Live (valid t (insert i ∅)) v → L (Dy c i v) = 0)
    {x : rawSpace p B} (hx : Live (valid t ∅) x) :
    L (S.lift C t (S.project C t x)) = L x := by
  have he := Float.resolution C t _ (adjust_live S.pg hx)
  have hv (i : B) :=
    S.in_row (notMem_empty i) (Float.hom_live (t:=t) C (notMem_empty i) (adjust t ∅ S.g x))
  have hz (i : B) :
      L (adjust t ∅ S.f (Raw.Dy c i (Float.hom C t ∅ i (adjust t ∅ S.g x)))) = 0 := by
    rw [hv]
    exact h i _ (adjust_live S.pf (Float.hom_live C (notMem_empty i) _))
  have eq := congrArg (fun v => L (adjust t ∅ S.f v)) he
  simp only [fg_apply,map_add,map_sum,hz,sum_const_zero,add_zero] at eq
  exact eq.symm


lemma reduce_val (t : ℕ) (U : Family p B (Option B)) (x : quotient p B) :
    S.reduce D C E t U x = D.project E t (U ∅ (S.lift C t x)) := rfl

lemma dye (hi : i ∉ M) (h : Branch c c' t π Q a U)
    (x : rawSpace p B) (hx : Live (valid t (insert i M)) x) :
    U M (Dy c i x) = Dy c' i (U (insert i M) x) := by
  have he := h.y (insert i M) i (mem_insert_self _ _) x hx
  convert he using 3
  ext j
  by_cases hj : j=i <;> simp [hj,hi]

lemma reduce_project (h : Branch c c' t π Q a U) (x : rawSpace p B)
    (hx : Live (valid t ∅) x) :
    S.reduce D C E t U (S.project C t x) = D.project E t (U ∅ x) := by
  refine S.pass C ((D.project E t).comp (U ∅)) ?_ hx
  intro i v hv
  have he := dye (notMem_empty i) h v hv
  rw [ContinuousLinearMap.comp_apply,he]
  exact D.kill E (h.stable _ _ hv)

lemma reduce_comp (H : Switch c'') (G : Chart F'' c'') (h₁ : Branch c c' t π Q a U)
    {τ : Perm (Option B)} {P : ℕ} {a' : Option B → ℕ} {V : Family p B (Option B)}
    (h₂ : Branch c' c'' t τ P a' V) :
    S.reduce H C G t (fun M => (V M).comp (U M)) =
    (D.reduce H E G t V).comp (S.reduce D C E t U) := by
  apply ContinuousLinearMap.ext
  intro x
  exact (D.reduce_project H E G h₂ _ (h₁.stable _ _ (S.lifted C t x))).symm

def back (t : ℕ) (U : Family p B (Option B)) : Family p B (Option B) :=
  fun M => adjust t M D.g * U M * adjust t M S.f

lemma back_active (h : Active t U) : Active t (S.back D t U) := by
  refine ⟨fun M => ((h.nuclear M).comp_left _).comp_right _,
    fun M v => adjust_live D.pg (h.range _ _),?_⟩
  intro M x hx
  simp only [back,ContinuousLinearMap.mul_apply,adjust_out S.f hx,h.input _ _ hx,map_zero]

lemma back_acts (h : Branch c c t π Q a U) (hu : Active t U) :
    (Float.retract C t).Acts (S.back S t U) := by
  have hv := S.back_active S hu
  refine ⟨fun M => Cut.supported_left (Q:=valid t M) (F:=S.back S t U M) (fun x => hv.range M x),
    fun M => Cut.supported (P:=valid t M) (F:=S.back S t U M) (hv.input M),?_⟩
  intro M i hi
  apply ContinuousLinearMap.ext
  intro x
  have hr : Live (valid t (insert i M)) (S.back S t U (insert i M) x) := hv.range _ _
  change Float.delta c t M i (S.back S t U (insert i M) x) =
    S.back S t U M (Float.delta c t M i x)
  rw [Float.delta_on hr,Float.delta,ContinuousLinearMap.comp_apply]
  simp only [back,ContinuousLinearMap.mul_apply]
  have hy := dye hi h _ (adjust_live S.pf (masked (valid t (insert i M)) x))
  rw [S.in_row hi (masked _ _),hy,S.out_row hi (h.stable _ _ (adjust_live S.pf (masked _ _))),
    ← ContinuousLinearMap.mul_apply (adjust t (insert i M) S.f), (adjust_mask S.pf _ _).eq,
    ContinuousLinearMap.mul_apply]
  have he : U (insert i M) (mask p (valid t (insert i M)) (adjust t (insert i M) S.f x)) =
      U (insert i M) (adjust t (insert i M) S.f x) :=
    DFunLike.congr_fun (Cut.supported (P:=valid t (insert i M)) (F:=U (insert i M))
      (hu.input (insert i M))) _
  rw [he]

theorem trace (h : Branch c c t π Q a U) (hu : Active t U) (hn : 1 ≤ n) :
    (∑ M, (-1:ℂ_[p])^M.card * nuclearTrace (U M ^ n)) =
      nuclearTrace (S.reduce S C C t U ^ n) := by
  refine Eq.trans ?_ ((S.back_acts C h hu).trace_power (S.back_active S hu).nuclear hn)
  refine sum_congr rfl fun M _ => congrArg (_ * ·) ?_
  have he (k : ℕ) : S.back S t U M ^ k = adjust t M S.g * (U M ^ k) * adjust t M S.f := by
    induction k with
    | zero => rw [pow_zero,pow_zero,mul_one,adjust_inv S.gf S.pf]
    | succ k ih =>
      rw [pow_succ,pow_succ,ih,back]
      simp only [mul_assoc,← mul_assoc (adjust t M S.f) (adjust t M S.g),adjust_inv S.fg S.pg,
        one_mul]
  rw [he]
  have hh := (hu.nuclear M).pow hn
  have hh' : IsNuclear (adjust t M S.g * (U M ^ n)) := hh.comp_left _
  have he' := (nuclearTrace_comp_comm hh' (adjust t M S.f)).symm
  change nuclearTrace (adjust t M S.f * (adjust t M S.g * U M ^ n)) = _ at he'
  rw [← mul_assoc,adjust_inv S.fg S.pg,one_mul] at he'
  exact he'


lemma norm_lift (t : ℕ) : ‖S.lift C t‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (adjust_preserves S.pf _ _).norm (norm_nonneg _) ?_)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (Rank.Tate.norm_extend _) (norm_nonneg _) (Rank.Tate.norm_extend _))

lemma norm_project (t : ℕ) : ‖S.project C t‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ ?_ (norm_nonneg _) (adjust_preserves S.pg _ _).norm)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (Rank.Tate.norm_extend _) (norm_nonneg _) (Rank.Tate.norm_extend _))

lemma reduce_travel (h : Active t U)
    (hu : Rank.Tate.Travel (rate p) (height ∅) (U ∅)) :
    Rank.Tate.Travel (rate p) indexWeight (S.reduce D C E t U) := by
  have hr := (rate_pos p).le
  have hs := (rate_lt_one p).le
  have hz := (adjust_preserves D.pg t ∅).travel_height (hu.pre hr _ (S.norm_lift C t))
  have hw := Cut.travel_extend (Float.project_unit E t) hr hs hz
    (fun x => adjust_live D.pg (show Live (valid t ∅) (U ∅ (S.lift C t x)) from h.range _ _))
  have he : S.reduce D C E t U = (GpFruit.Rank.Tate.extend E.project).comp
      ((adjust t ∅ D.g).comp ((U ∅).comp (S.lift C t))) := by
    apply ContinuousLinearMap.ext
    intro x
    have hv : Live (valid t ∅) (adjust t ∅ D.g (U ∅ (S.lift C t x))) :=
      adjust_live D.pg (h.range _ _)
    rw [reduce_val,project,Float.proj,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      hv.fixed]
    rfl
  rw [he]
  exact hw

end Switch

section
variable {π : Perm J} {c' : B → Option J → Bar p} {a : J → ℕ}

def link (π : Perm J) (c : B → Option J → Bar p) (t : ℕ) (a : J → ℕ) :
    Family p B J :=
  fun M => (close p π).comp (operator c t M a)

theorem link_branch (h : Twist π (powerUp c) c')
    (ha : ∀ j, a j < p) (ht : permits p t a) :
    Branch c c' t π p a (link π c t a) := by
  have he := (step_branch c ha ht).comp (close_branch h t)
  simp only [mul_one,mul_zero,add_zero] at he
  exact he

lemma link_active (h : Twist π (powerUp c) c')
    (t : ℕ) (a : J → ℕ) : Active t (link π c t a) :=
  then_branch (step_active c t a) (close_branch h t)

lemma link_travel (π : Perm J) (c : B → Option J → Bar p)
    (t : ℕ) (a : J → ℕ) (M : Finset B) :
    Rank.Tate.Travel (rate p) (height M) (link π c t a M) := by
  intro x y
  change ‖close p π (operator c t M a (basis p x)) y‖ ≤ _
  rw [close_val,op_basis]
  exact entry_bound c t M a _ _

end
end GpFruit.Raw.Canonical


end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Horizontal
section
/- Horizontal maps on the quotient row. -/
open Finset Filter GammaDwork GammaProg.RH GammaProg.RH.Toric Equiv
open scoped Classical Topology
noncomputable section
namespace GpFruit.Raw.Canonical
open Cut

variable {p t : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]
variable {M : Finset B} {i l : B} {j k : J}
variable {c : B → Option J → Bar p}

lemma commute_flux {U : Op p (Index B J)} {v : Option J}
    (hu : Commute U (along p (shift i v))) :
    Commute U (flux c i v) := by
  apply Commute.tsum_right
  intro n
  exact (hu.pow_right _).smul_right _

lemma flux_comm (c : B → Option J → Bar p) (i l : B) (v w : Option J) :
    Commute (flux c i v) (flux c l w) := by
  apply commute_flux
  apply Commute.symm
  apply commute_flux
  apply eq_points
  intro x
  simp only [ContinuousLinearMap.mul_apply,along_basis]
  apply congrArg (basis p)
  exact Prod.ext (funext fun _ => Nat.add_right_comm _ _ _) (funext fun _ => Nat.add_right_comm _ _ _)

def xdeg (p : ℕ) [Fact p.Prime] (B : Type) (j : J) : Op p (Index B J) :=
  diagonal p (fun x => x.2 j)

def ydeg (p : ℕ) [Fact p.Prime] (J : Type) (i : B) : Op p (Index B J) :=
  diagonal p (fun x => x.1 i)

lemma diag_diag (p : ℕ) [Fact p.Prime] {I : Type} (f g : I → ℕ) :
    Commute (diagonal p f) (diagonal p g) := by
  apply eq_points
  intro x
  simp only [ContinuousLinearMap.mul_apply,diagonal_basis,map_smul]
  rw [smul_comm]

lemma xdeg_flux {v : Option J} (h : some j ≠ v) :
    Commute (xdeg p B j) (flux c i v) := by
  apply commute_flux
  apply eq_points
  intro x
  have he : (shift i v x).2 j = x.2 j := by simp [shift,h]
  simp only [xdeg,ContinuousLinearMap.mul_apply,diagonal_basis,map_smul,along_basis,he]

lemma ydeg_flux {v : Option J} (h : i ≠ l) :
    Commute (ydeg p J i) (flux c l v) := by
  apply commute_flux
  apply eq_points
  intro x
  have he : (shift l v x).1 i = x.1 i := by simp [shift,h]
  simp only [ydeg,ContinuousLinearMap.mul_apply,diagonal_basis,map_smul,along_basis,he]

lemma diff_flux (c : B → Option J → Bar p) (i : B) (j : J) :
    Commute (xdeg p B j - ydeg p J i) (flux c i (some j)) := by
  apply commute_flux
  apply eq_points
  intro x
  have hx : (shift i (some j) x).2 j = x.2 j + 1 := by simp [shift]
  have hy : (shift i (some j) x).1 i = x.1 i + 1 := by simp [shift]
  simp only [xdeg,ydeg,ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,
    diagonal_basis,map_sub,map_smul,along_basis,hx,hy,Nat.cast_add,add_smul]
  abel

lemma dx_comm (c : B → Option J → Bar p) (j k : J) : Commute (Dx c j) (Dx c k) := by
  by_cases h : j = k
  · rw [h]
  unfold Dx
  apply Commute.add_left <;> apply Commute.add_right
  · exact diag_diag _ _ _
  · exact Commute.sum_right _ _ _ fun _ _ => xdeg_flux (by simpa)
  · exact (Commute.sum_right _ _ _ fun _ _ => xdeg_flux (by simpa using Ne.symm h)).symm
  apply Commute.sum_left
  intro i _
  apply Commute.sum_right
  exact fun l _ => flux_comm _ _ _ _ _

lemma dx_dy (c : B → Option J → Bar p) (j : J) (i : B) : Commute (Dx c j) (Dy c i) := by
  let X := xdeg p B j
  let Y := ydeg p J i
  let U := ∑ l, flux c l (some j)
  let V := ∑ v, flux c i v
  let W := flux c i (some j)
  have huv : U * V = V * U := by
    apply Commute.sum_left
    intro l _
    apply Commute.sum_right
    exact fun _ _ => flux_comm _ _ _ _ _
  have hx : X * V - V * X = X * W - W * X := by
    unfold V
    rw [Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
    exact sum_eq_single _ (fun v _ h => sub_eq_zero.mpr (xdeg_flux (Ne.symm h)).eq)
      (fun h => (h (mem_univ _)).elim)
  have hy : Y * U - U * Y = Y * W - W * Y := by
    unfold U
    rw [Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
    exact sum_eq_single _ (fun v _ h => sub_eq_zero.mpr (ydeg_flux (Ne.symm h)).eq)
      (fun h => (h (mem_univ _)).elim)
  have hd : (X-Y) * W = W * (X-Y) := (diff_flux c i j).eq
  have hxy : X * Y = Y * X := (diag_diag _ _ _).eq
  change (X+U)*(Y+V) = (Y+V)*(X+U)
  rw [sub_mul,mul_sub] at hd
  simp only [add_mul,mul_add,hxy,huv]
  linear_combination (norm := abel) hx - hy + hd


lemma flux_live (c : B → Option J → Bar p) (i : B) (v : Option J) {z : Index B J}
    (hz : valid t M z) : Live (valid t M) (flux c i v (basis p z)) := by
  intro y hy
  let L := (WeightedC0.coordCLM y).comp
    (ContinuousLinearMap.apply ℂ_[p] (Space p (Index B J)) (basis p z))
  change L (∑' r, jumpMap c i v r) = 0
  rw [L.map_tsum (jump_summable c i v)]
  refine (tsum_congr (g:=fun _ : ℕ => (0:ℂ_[p])) ?_).trans tsum_zero
  intro r
  change jumpMap c i v r (basis p z) y = 0
  rw [jumpMap,ContinuousLinearMap.smul_apply,along_slide,WeightedC0.smul_apply,
    show basis p (slide (p^r) i v z) y = 0 from live_basis p (valid_slide hz i v _) y hy,mul_zero]

lemma dx_live (c : B → Option J → Bar p) (j : J) {x : Space p (Index B J)}
    (hx : Live (valid t M) x) : Live (valid t M) (Dx c j x) := by
  refine maps_live ?_ x hx
  intro z hz y hy
  rw [show Rank.Tate.basis p z = basis p z from rfl,Dx,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply,diagonal_basis,WeightedC0.add_apply,WeightedC0.smul_apply,
    show basis p z y = 0 from live_basis p hz y hy,mul_zero,zero_add,WeightedC0.sum_apply]
  exact sum_eq_zero fun i _ => flux_live c i (some j) hz y hy

lemma raise_flux (c : B → Option J → Bar p) (v w : Option J) (i : B) :
    Commute (along p (raiseX v)) (flux c i w) := by
  apply commute_flux
  apply eq_points
  intro x
  simp only [ContinuousLinearMap.mul_apply,along_basis,shift_raise]

lemma raise_dy (c : B → Option J → Bar p) (v : Option J) (i : B) :
    Commute (along p (raiseX v)) (Dy c i) := by
  apply Commute.add_right
  · apply eq_points
    intro x
    simp only [ContinuousLinearMap.mul_apply,diagonal_basis,along_basis,map_smul]
    rfl
  apply Commute.sum_right
  exact fun w _ => raise_flux _ _ _ _

theorem move_var (c : B → Option J → Bar p) (v : Option J) (k : J)
    (x : Space p (Index B J)) :
    along p (raiseX v) (Dx c k x) =
      Dx c k (along p (raiseX v) x) + shiftBy p v k • along p (raiseX v) x := by
  let U : Op p (Index B J) := along p (raiseX v)
  have he : U * xdeg p B k = xdeg p B k * U + shiftBy p v k • U := by
    apply eq_points
    intro z
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,xdeg,diagonal_basis,map_smul,U,along_basis]
    rw [show (raiseX v z).2 k = z.2 k + if some k = v then 1 else 0 from rfl,
      Nat.cast_add,shiftBy,add_smul,neg_smul]
    abel
  have hu : Commute U (∑ i, flux c i (some k)) := by
    apply Commute.sum_right
    exact fun _ _ => raise_flux _ _ _ _
  have hh : U * Dx c k = Dx c k * U + shiftBy p v k • U := by
    change U * (xdeg p B k + _) = (xdeg p B k + _) * U + _
    rw [mul_add,add_mul,he,hu.eq,add_right_comm]
  exact DFunLike.congr_fun hh x

lemma dx_expand (c : B → Option J → Bar p) (j : J) :
    Dx c j = Raw.Dx c j + ∑ i, tailFlux c i (some j) := by
  simp only [Dx,Raw.Dx,flux_expand,sum_add_distrib,add_assoc]

lemma dx_near (c : B → Option J → Bar p) (j : J) : ‖Dx c j - Raw.Dx c j‖ ≤ rate p := by
  rw [dx_expand,add_sub_cancel_left]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (rate_pos p).le
  intro i _
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (rate_pos p).le fun r =>
    (norm_jumpMap _ _ _ _).trans ?_
  exact pow_le_of_le_one (rate_pos p).le (rate_lt_one p).le
    (by have := Nat.lt_pow_self (n:=r+1) (Fact.out : p.Prime).one_lt; omega)


namespace Switch
open Fiber.Row
open Rank.Line (usable indexWeight)
open Float (rawSpace quotient Chart)
variable [DecidableEq B]
variable {c c' c'' : Coeff B (Bar p)}
variable {F F' F'' : Rank.Chart.Frame B (padicValSubring p)}
variable {π : Perm (Option B)} {a : Option B → ℕ} {Q : ℕ}
variable {U : Family p B (Option B)}
variable (S : Switch c) (D : Switch c') (C : Chart F c) (E : Chart F' c')

def column (t : ℕ) (k : Option B) : Op p (Rank.Line.Index B) :=
  (S.project C t).comp ((Dx c k).comp (S.lift C t))

def line (t : ℕ) (j : Option (Option B)) : Op p (Rank.Line.Index B) :=
  (S.project C t).comp ((along p (raiseX j)).comp (S.lift C (t+1)))

lemma column_live (t : ℕ) (k : Option B) (x : quotient p B) :
    Live (usable t) (S.column C t k x) := S.projected C t _

lemma line_live (t : ℕ) (j : Option (Option B)) (x : quotient p B) :
    Live (usable t) (S.line C t j x) := S.projected C t _

lemma column_val (t : ℕ) (k : Option B) (x : quotient p B) :
    S.column C t k x = S.project C t (Dx c k (S.lift C t x)) := rfl

lemma line_val (t : ℕ) (j : Option (Option B)) (x : quotient p B) :
    S.line C t j x = S.project C t (along p (raiseX j) (S.lift C (t+1) x)) := rfl

lemma column_apply {x : rawSpace p B} (hx : Live (valid t ∅) x) (k : Option B) :
    S.column C t k (S.project C t x) = S.project C t (Dx c k x) := by
  refine S.pass C ((S.project C t).comp (Dx c k)) ?_ hx
  intro i v hv
  have he : Dx c k (Dy c i v) = Dy c i (Dx c k v) := DFunLike.congr_fun (dx_dy c k i).eq v
  rw [ContinuousLinearMap.comp_apply,he]
  exact S.kill C (dx_live c k hv)

lemma line_apply {x : rawSpace p B} (hx : Live (valid (t+1) ∅) x) (j : Option (Option B)) :
    S.line C t j (S.project C (t+1) x) = S.project C t (along p (raiseX j) x) := by
  refine S.pass C ((S.project C t).comp (along p (raiseX j))) ?_ hx
  intro i v hv
  have he : along p (raiseX j) (Dy c i v) = Dy c i (along p (raiseX j) v) :=
    DFunLike.congr_fun (raise_dy c j i).eq v
  rw [ContinuousLinearMap.comp_apply,he]
  exact S.kill C (Float.times_live _ _ hv)

lemma column_comm (t : ℕ) (j k : Option B) : Commute (S.column C t j) (S.column C t k) := by
  apply ContinuousLinearMap.ext
  intro x
  have hx := S.lifted C t x
  have he : Dx c j (Dx c k (S.lift C t x)) = Dx c k (Dx c j (S.lift C t x)) :=
    DFunLike.congr_fun (dx_comm c j k).eq _
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,column_val S C t j x,
    column_val S C t k x,S.column_apply C (dx_live c k hx),S.column_apply C (dx_live c j hx),he]

lemma line_comm (t : ℕ) (j k : Option (Option B)) (x : quotient p B) :
    S.line C t j (S.line C (t+1) k x) = S.line C t k (S.line C (t+1) j x) := by
  have hx := S.lifted C (t+2) x
  rw [line_val S C (t+1) k x,line_val S C (t+1) j x,
    S.line_apply C (Float.times_live k _ hx),S.line_apply C (Float.times_live j _ hx),
    Raw.commute_along j k]

lemma line_var (t : ℕ) (j : Option (Option B)) (k : Option B) (x : quotient p B) :
    S.line C t j (S.column C (t+1) k x) =
      S.column C t k (S.line C t j x) + shiftBy p j k • S.line C t j x := by
  have hx := S.lifted C (t+1) x
  rw [column_val S C (t+1) k x,line_val S C t j x,
    S.line_apply C (dx_live c k hx),S.column_apply C (Float.times_live j _ hx),
    Canonical.move_var,map_add,map_smul]

lemma reduce_column (h : Branch c c' t π Q a U) (k : Option B) (x : quotient p B) :
    S.reduce D C E t U (S.column C t k x) =
      (Q:ℂ_[p]) • D.column E t (π k) (S.reduce D C E t U x) +
        (a k:ℂ_[p]) • S.reduce D C E t U x := by
  have hx := S.lifted C t x
  rw [column_val,S.reduce_project D C E h _ (dx_live c k hx),h.x _ _ _ hx,map_add,map_smul,
    map_smul,reduce_val,D.column_apply E (h.stable _ _ hx)]

def turn (π : Perm (Option B)) (t : ℕ) (a : Option B → ℕ) :=
  S.reduce D C E t (link π c t a)

lemma turn_travel (h : Twist π (powerUp c) c') (t : ℕ) (a : Option B → ℕ) :
    Rank.Tate.Travel (rate p) indexWeight (S.turn D C E π t a) :=
  S.reduce_travel D C E (link_active h t a) (link_travel π c t a ∅)

lemma turn_raw (h : Twist π (powerUp c) c') (ha : ∀ j, a j < p)
    (ht : permits p t a) (j : Option (Option B)) (x : quotient p B) :
    S.turn D C E π t a (S.line C t j x) =
      D.project E t (close p π (operator c t ∅ a
        (along p (raiseX j) (S.lift C (t+1) x)))) := by
  rw [line_val,turn,S.reduce_project D C E (link_branch h ha ht) _
    (Float.times_live j _ (S.lifted C (t+1) x))]
  rfl

lemma turn_no_carry (h : Twist π (powerUp c) c') (ha : ∀ j, a j < p)
    (ht : permits p t a) (j : Option B) (hj : a j + 1 < p) (x : quotient p B) :
    S.turn D C E π t (up a j) (S.line C t (some j) x) =
      S.turn D C E π t a (S.line C t none x) := by
  have ha' (i) : up a j i < p := by
    by_cases he : i=j
    · simpa [up,he] using hj
    simpa [up,he] using ha i
  rw [turn_raw S D C E h ha' (ht.up j),turn_raw S D C E h ha ht,raise_zero]
  rw [Canonical.chain_up ht c j _ (S.lifted C (t+1) x)]


lemma turn_carry_zero (h : Twist π (powerUp c) c') (ha : ∀ j, a j < p)
    (ht : permits p (t+1) a) (x : quotient p B) :
    S.turn D C E π t a (S.line C t none x) =
      D.line E t none (S.turn D C E π (t+1) a x) := by
  have hh := (link_active h (t+1) a).range ∅ (S.lift C (t+1) x)
  rw [turn_raw S D C E h ha ht.lower,raise_zero,Canonical.chain_zero ht c _ (S.lifted C (t+1) x)]
  rw [turn,reduce_val,D.line_apply E hh,raise_zero]
  rfl

lemma turn_carry (h : Twist π (powerUp c) c') (ha : ∀ j, a j < p)
    (ht : permits p (t+1) a) (j : Option B) (hj : a j = p-1) (x : quotient p B) :
    S.turn D C E π t (reset a j) (S.line C t (some j) x) =
      D.line E t (some (π j)) (S.turn D C E π (t+1) a x) := by
  have ha' (i) : reset a j i < p := by
    unfold reset
    split
    · exact (Fact.out : p.Prime).pos
    exact ha _
  have hh := (link_active h (t+1) a).range ∅ (S.lift C (t+1) x)
  rw [turn_raw S D C E h ha' (ht.reset hj),Canonical.chain_hit ht c hj _ (S.lifted C (t+1) x),
    close_raise,turn,reduce_val,D.line_apply E hh]
  rfl

end Switch
end GpFruit.Raw.Canonical


namespace GpFruit.Raw.Canonical

open Cut
variable {p t n m d e : ℕ} [Fact p.Prime] {I K L : Type}
variable {g : I → ℕ} {h : K → ℕ} {w : L → ℕ}

abbrev Hom (p : ℕ) [Fact p.Prime] (I K : Type) := Space p I →L[ℂ_[p]] Space p K

def Tilt (g : I → ℕ) (h : K → ℕ) (d : ℕ) (A : Hom p I K) : Prop :=
  ∀ i k, ‖A (basis p i) k‖ ≤ rate p ^ (h k - (g i + d))

def Near (A B : Hom p I K) : Prop := ‖A-B‖ ≤ rate p

variable {A A' V : Hom p I K} {D D' : Hom p K L}

lemma tilt_comp_bound (a b c d e : ℕ) (p : ℕ) [Fact p.Prime] :
    rate p ^ (b - (a+d)) * rate p ^ (c - (b+e)) ≤ rate p ^ (c - (a+(d+e))) := by
  rw [← pow_add]
  exact pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by omega)

lemma Tilt.norm (ha : Tilt g h d A) : ‖A‖ ≤ 1 := by
  apply op_bound_basis A zero_le_one
  intro i
  apply (WeightedC0.norm_le_iff zero_le_one).mpr
  intro k
  simp only [PosReal.one_val,mul_one]
  exact (ha i k).trans (pow_le_one₀ (rate_pos p).le (rate_lt_one p).le)

lemma Tilt.comp (hd : Tilt h w e D) (ha : Tilt g h d A) :
    Tilt g w (d+e) (D.comp A) := by
  intro i l
  apply Rank.Tate.output_bound D _ _ (pow_nonneg (rate_pos p).le _)
  intro k
  exact (mul_le_mul (ha i k) (hd k l) (norm_nonneg _) (pow_nonneg (rate_pos p).le _)).trans
    (tilt_comp_bound _ _ _ _ _ _)

lemma Tilt.after (hd : Tilt h w 0 D) (ha : Tilt g h d A) :
    Tilt g w d (D.comp A) := hd.comp ha

lemma Tilt.before (hd : Tilt h w e D) (ha : Tilt g h 0 A) :
    Tilt g w e (D.comp A) := by simpa using hd.comp ha

lemma Tilt.travel (hd : Tilt h w 0 D) (ha : Rank.Tate.Travel (rate p) h A) :
    Rank.Tate.Travel (rate p) w (D.comp A) := by
  intro i l
  apply Rank.Tate.output_bound D _ _ (pow_nonneg (rate_pos p).le _)
  intro k
  refine (mul_le_mul (ha i k) (hd k l) (norm_nonneg _) (pow_nonneg (rate_pos p).le _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by omega)

lemma Tilt.step (ha : Tilt g h d A) (he : d ≤ e) : Tilt g h e A := by
  intro i k
  exact (ha i k).trans (pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by omega))

lemma Tilt.one (p : ℕ) [Fact p.Prime] (g : I → ℕ) : Tilt g g 0 (1:Op p I) := by
  intro i k
  rw [one_apply_eq_self,show basis p i k = _ from Rank.Tate.basis_apply _ _]
  split
  · subst k; simp
  rw [norm_zero]
  exact pow_nonneg (rate_pos p).le _

lemma Tilt.add (ha : Tilt g h d A) (hv : Tilt g h d V) : Tilt g h d (A+V) := by
  intro i k
  rw [ContinuousLinearMap.add_apply,WeightedC0.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha i k) (hv i k))

lemma Tilt.sub (ha : Tilt g h d A) (hv : Tilt g h d V) : Tilt g h d (A-V) := by
  intro i k
  rw [ContinuousLinearMap.sub_apply,WeightedC0.sub_apply]
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha i k) (by rw [norm_neg]; exact hv i k))

lemma Tilt.sum {ι : Type} (s : Finset ι) (f : ι → Hom p I K)
    (hf : ∀ i ∈ s, Tilt g h d (f i)) : Tilt g h d (∑ i ∈ s, f i) := by
  intro i k
  rw [ContinuousLinearMap.sum_apply,WeightedC0.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg (rate_pos p).le _)
    fun j hj => hf j hj _ _

lemma Tilt.tsum {ι : Type} (f : ι → Hom p I K) (hs : Summable f)
    (hf : ∀ i, Tilt g h d (f i)) : Tilt g h d (∑' i, f i) := by
  intro i k
  let T := (WeightedC0.coordCLM k).comp
    (ContinuousLinearMap.apply ℂ_[p] (Space p K) (basis p i))
  change ‖T (∑' j, f j)‖ ≤ _
  rw [T.map_tsum hs]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (pow_nonneg (rate_pos p).le _)
    fun j => hf j _ _

lemma Tilt.mul {A V : Op p I} (ha : Tilt g g d A) (hv : Tilt g g e V) :
    Tilt g g (e+d) (A*V) := ha.comp hv

lemma Tilt.pow {A : Op p I} (ha : Tilt g g d A) (n : ℕ) :
    Tilt g g (n*d) (A^n) := by
  induction n with
  | zero => rw [pow_zero,zero_mul]; exact Tilt.one _ _
  | succ n ih => rw [pow_succ',Nat.succ_mul]; exact ha.mul ih

lemma Tilt.inverse {A : Op p I} (ha : Tilt g g 0 A) (hn : Near A 1) :
    ∃ U : Op p I, Tilt g g 0 U ∧ A*U = 1 ∧ U*A = 1 := by
  have hs : ‖1-A‖ < 1 := by rw [norm_sub_rev]; exact lt_of_le_of_lt (show ‖A-1‖ ≤ rate p from hn) (rate_lt_one p)
  let u := Units.oneSub (1 - A) hs
  have he : u.val = A := by simp [u,Units.oneSub]
  refine ⟨u.inv,?_,he ▸ u.val_inv,he ▸ u.inv_val⟩
  have hh (i : ℕ) : Tilt g g 0 ((1-A)^i) := by
    simpa only [Nat.mul_zero] using ((Tilt.one p g).sub ha).pow i
  exact Tilt.tsum _ (summable_geometric_of_norm_lt_one hs) hh

lemma Tilt.lower {T : Rank.Tate.Lattice p I →ₗ[padicValSubring p] Rank.Tate.Lattice p K}
    (hl : Rank.Tate.Lower g h T) : Tilt g h 0 (Rank.Tate.extend T) := by
  intro i k
  change ‖Rank.Tate.extend T (Rank.Tate.basis p i) k‖ ≤ _
  rw [Rank.Tate.extend_matrix]
  by_cases hh : g i < h k
  · rw [hl i k hh]
    change ‖(0 : ℂ_[p])‖ ≤ _
    rw [norm_zero]
    exact pow_nonneg (rate_pos p).le _
  rw [Nat.add_zero,Nat.sub_eq_zero_of_le (not_lt.mp hh),pow_zero]
  exact (T (Finsupp.single i 1) k).property

lemma Near.refl (A : Hom p I K) : Near A A := by
  rw [Near,sub_self,norm_zero]; exact (rate_pos p).le

lemma Near.symm (ha : Near A V) : Near V A := by rw [Near,norm_sub_rev]; exact ha

lemma Near.trans (ha : Near A A') (hb : Near A' V) : Near A V := by
  rw [Near,← sub_add_sub_cancel A A' V]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

lemma Near.comp (hd : Near D D') (ha : Near A A') (hd' : ‖D'‖ ≤ 1) (ha' : ‖A‖ ≤ 1) :
    Near (D.comp A) (D'.comp A') := by
  refine Near.trans (A':=D'.comp A) ?_ ?_
  · rw [Near,← ContinuousLinearMap.sub_comp]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ha').trans hd)
  rw [Near,← ContinuousLinearMap.comp_sub]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hd').trans ha)

lemma Near.apply (ha : Near A V) {x : Space p I} (hx : ‖x‖ ≤ 1) : ‖A x - V x‖ ≤ rate p :=
  ((A-V).le_opNorm x).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans ha)


variable {B J : Type} [Fintype B] [Fintype J] {M : Finset B}
variable {U : Op p (Index B J)}

lemma Preserves.tilt (hu : Preserves 0 U) (M : Finset B) :
    Tilt (height M) (height M) 0 U := by
  intro i k
  refine (hu _ _).trans ?_
  rw [ticket]
  split
  · exact pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by unfold height; omega)
  exact pow_nonneg (rate_pos p).le _

lemma tilt_monomial (f : I → K) (a : I → ℂ_[p])
    (hf : ∀ i, A (basis p i) = a i • basis p (f i))
    (hb : ∀ i, ‖a i‖ ≤ rate p ^ (h (f i) - (g i + d))) : Tilt g h d A := by
  intro i k
  rw [hf,WeightedC0.smul_apply,show basis p (f i) k = _ from Rank.Tate.basis_apply _ _]
  split
  · subst k; rw [mul_one];exact hb i
  rw [mul_zero,norm_zero]
  exact pow_nonneg (rate_pos p).le _

lemma tilt_along (p : ℕ) [Fact p.Prime] (f : I → K) (hf : ∀ i, h (f i) ≤ g i + d) :
    Tilt g h d (along p f) := by
  refine tilt_monomial f (fun _ => 1) (by simp [along_basis]) ?_
  intro i
  rw [Nat.sub_eq_zero_of_le (hf i),pow_zero,norm_one]

lemma tilt_raise (p : ℕ) [Fact p.Prime] (M : Finset B) (j : Option J) :
    Tilt (height M) (height M) 0 (along p (raiseX j)) :=
  tilt_along _ _ (fun _ => le_rfl)

lemma tilt_diagonal (p : ℕ) [Fact p.Prime] (g : I → ℕ) (f : I → ℕ) :
    Tilt g g 0 (diagonal p f) := by
  refine tilt_monomial id (fun x => f x) (diagonal_basis p f) ?_
  intro i
  simp only [id_eq,Nat.add_zero,Nat.sub_self,pow_zero]
  exact IsUltrametricDist.norm_natCast_le_one _ _

lemma tilt_jump (c : B → Option J → Bar p) (M : Finset B) (i : B) (v : Option J) (n : ℕ) :
    Tilt (height M) (height M) 1 (jumpMap c i v n) := by
  refine tilt_monomial (slide (p^n) i v) (fun _ => jump p n * teichLift p (c i v) ^ p^n) ?_ ?_
  · intro x
    rw [jumpMap,ContinuousLinearMap.smul_apply,along_slide]
  intro x
  have ht : mass (slide (p^n) i v x) = mass x + p^n := mass_hop i v (p^n) x
  rw [norm_mul,norm_pow]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (norm_teichLift_le_one _))).trans ((jump_bound p n).trans ?_)
  exact pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by unfold height; omega)

lemma tilt_flux (c : B → Option J → Bar p) (M : Finset B) (i : B) (v : Option J) :
    Tilt (height M) (height M) 1 (flux c i v) :=
  Tilt.tsum _ (jump_summable c i v) (tilt_jump c M i v)

lemma tilt_dx (c : B → Option J → Bar p) (M : Finset B) (j : J) :
    Tilt (height M) (height M) 1 (Dx c j) :=
  ((tilt_diagonal p (height M) (fun x => x.2 j)).step zero_le_one).add
    (Tilt.sum _ _ fun i _ => tilt_flux c M i (some j))

lemma Near.norm (ha : Near A V) (hv : ‖V‖ ≤ 1) : ‖A‖ ≤ 1 := by
  have he : ‖A - V + V‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((show ‖A-V‖ ≤ rate p from ha).trans (rate_lt_one p).le) hv)
  rwa [sub_add_cancel] at he

namespace Switch
open Fiber.Row
open Rank.Line (usable indexWeight)
open Float (rawSpace quotient Chart)
variable [DecidableEq B]
variable {c : Coeff B (Bar p)} {F : Rank.Chart.Frame B (padicValSubring p)}
variable (S : Switch c) (C : Chart F c)

lemma proj_tilt (t : ℕ) : Tilt (height ∅) indexWeight 0 (Float.proj C t) := by
  have ha := Tilt.lower (Cut.lower (Float.project_unit C t))
  rw [Rank.Tate.extend_comp] at ha
  exact ha

lemma incl_tilt (t : ℕ) : Tilt indexWeight (height ∅) 0 (Float.incl C t) := by
  have ha := Tilt.lower (Cut.lower (Float.lift_unit C t))
  rw [Rank.Tate.extend_comp] at ha
  exact ha

lemma project_tilt (t : ℕ) : Tilt (height ∅) indexWeight 0 (S.project C t) :=
  (proj_tilt C t).after ((adjust_preserves S.pg t ∅).tilt ∅)

lemma lift_tilt (t : ℕ) : Tilt indexWeight (height ∅) 0 (S.lift C t) :=
  ((adjust_preserves S.pf t ∅).tilt ∅).after (incl_tilt C t)

lemma column_tilt (t : ℕ) (k : Option B) : Tilt indexWeight indexWeight 1 (S.column C t k) :=
  (S.project_tilt C t).after ((tilt_dx c ∅ k).before (S.lift_tilt C t))

lemma line_tilt (t : ℕ) (j : Option (Option B)) : Tilt indexWeight indexWeight 0 (S.line C t j) :=
  (S.project_tilt C t).after ((tilt_raise p ∅ j).after (S.lift_tilt C (t+1)))

lemma project_near (t : ℕ) : Near (S.project C t) (Float.proj C t) := by
  have hg : Near (adjust t ∅ S.g) 1 := (adjust_bound S.g t ∅).trans S.small_g
  have hn := (Near.refl (Float.proj C t)).comp hg (proj_tilt C t).norm (adjust_preserves S.pg t ∅).norm
  have he : (Float.proj C t).comp (1:Op p (Key B)) = Float.proj C t := by ext1; rfl
  rwa [he] at hn

lemma lift_near (t : ℕ) : Near (S.lift C t) (Float.incl C t) := by
  have hf : Near (adjust t ∅ S.f) 1 := (adjust_bound S.f t ∅).trans S.small
  have hn := hf.comp (Near.refl (Float.incl C t)) ContinuousLinearMap.norm_id_le (incl_tilt C t).norm
  have he : (1:Op p (Key B)).comp (Float.incl C t) = Float.incl C t := by ext1; rfl
  rwa [he] at hn

lemma column_near (t : ℕ) (k : Option B) :
    Near (S.column C t k) ((Float.proj C t).comp ((Raw.Dx c k).comp (Float.incl C t))) := by
  have hx : Near (Dx c k) (Raw.Dx c k) := dx_near c k
  exact (S.project_near C t).comp
    (hx.comp (S.lift_near C t) (hx.symm.norm (tilt_dx c ∅ k).norm) (S.norm_lift C t))
    (proj_tilt C t).norm ((tilt_dx c ∅ k).before (S.lift_tilt C t)).norm

lemma line_near (t : ℕ) (j : Option (Option B)) :
    Near (S.line C t j) ((Float.proj C t).comp ((along p (raiseX j)).comp (Float.incl C (t+1)))) :=
  (S.project_near C t).comp
    ((Near.refl _).comp (S.lift_near C (t+1)) (along_le p _) (S.norm_lift C _))
    (proj_tilt C t).norm ((tilt_raise p ∅ j).after (S.lift_tilt C _)).norm


lemma column_apply_near (k : Option B) {x : quotient p B} (hx : Live (usable t) x)
    (hn : ‖x‖ ≤ 1) :
    ‖S.column C t k x - Rank.Tate.extend (Rank.Line.column F.a 1 k) x‖ ≤ rate p := by
  have he := (S.column_near C t k).apply hn
  rwa [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Float.project_dx C (Float.included C t x),Float.project_included C x hx] at he

lemma line_apply_near (j : Option (Option B)) {x : quotient p B} (hx : Live (usable (t+1)) x)
    (hn : ‖x‖ ≤ 1) :
    ‖S.line C t j x - Rank.Tate.extend (lineMult F j) x‖ ≤ rate p := by
  have he := (S.line_near C t j).apply hn
  rwa [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Float.project_times C (Float.included C (t+1) x),Float.project_included C x hx] at he

end Switch
end GpFruit.Raw.Canonical


end
end
