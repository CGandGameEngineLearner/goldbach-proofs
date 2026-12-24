import Conjectures.Goldbach.DswStepGammaProgression.GPCartier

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
