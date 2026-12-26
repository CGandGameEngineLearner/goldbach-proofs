import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup014

-- Abel
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {k l n : ℕ} {X B S : ℝ}

lemma partial_range {A : Type*} [AddCommMonoid A] (f : ℕ → A) (hf : f 0 = 0) (n : ℕ) :
    ∑ i ∈ range (n+1), f i = ∑ i ∈ Ioc 0 n, f i := by
  rw [show range (n+1) = insert 0 (Ioc 0 n) by
    ext i; simp only [mem_range,mem_insert,mem_Ioc];omega,
    sum_insert (by simp),hf,zero_add]

lemma abel_down (f : ℕ → ℂ) (w : ℕ → ℝ) (h0 : f 0 = 0) (h : l < n)
    (hf : ∀ i ≤ n, ‖∑ j ∈ Ioc 0 i, f j‖ ≤ B)
    (hw : ∀ i ∈ Ioc l n, 0 ≤ w i)
    (hm : ∀ i ∈ Ioc l (n-1), w (i+1) ≤ w i) :
    ‖∑ i ∈ Ioc l n, w i • f i‖ ≤ 2 * w (l+1) * B := by
  have h1 (i : ℕ) (hi : i ≤ n) : ‖∑ j ∈ range (i+1), f j‖ ≤ B := by
    rw [partial_range f h0]; exact hf i hi
  have h2 (a i : ℕ) (ha : a ∈ Ioc l n) (hi : i ≤ n) :
      ‖w a • ∑ j ∈ range (i+1), f j‖ ≤ w a * B := by
    rw [norm_smul,Real.norm_of_nonneg (hw _ ha)]
    exact mul_le_mul_of_nonneg_left (h1 _ hi) (hw _ ha)
  have hd (i : ℕ) (hi : i ∈ Ioc l (n-1)) :
      ‖(w (i+1)-w i) • ∑ j ∈ range (i+1), f j‖ ≤ (w i-w (i+1))*B := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hm i hi)),neg_sub]
    exact mul_le_mul_of_nonneg_left (h1 _ ((mem_Ioc.mp hi).2.trans (Nat.sub_le _ _)))
      (sub_nonneg.mpr (hm i hi))
  rw [sum_Ioc_by_parts w f h]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (h2 n n (mem_Ioc.mpr ⟨h,le_rfl⟩) le_rfl)
      (h2 (l+1) l (mem_Ioc.mpr ⟨by omega,by omega⟩) h.le))) ((norm_sum_le _ _).trans
        (sum_le_sum hd))).trans ?_)
  rw [← sum_mul,show Ioc l (n-1) = Ico (l+1) n by
    ext i;rw [mem_Ioc,mem_Ico];omega,sum_sub_distrib]
  have he := sum_Ico_sub w (show l+1 ≤ n from h)
  rw [sum_sub_distrib] at he
  linear_combination -B*he

def compensation (k : ℕ) (X : ℝ) (m : ℕ) := (X/m)^(k-1) * Real.exp (m/X)

lemma comp_atom (hk : 1 ≤ k) (hx : 0 < X) (hn : 0 < n) :
    compensation k X n * atom k X n = 1/X := by
  unfold compensation atom
  rw [div_pow,Real.exp_neg,show X^k = X^(k-1) * X by rw [← pow_succ,
    Nat.sub_add_cancel hk]]
  field_simp

lemma comp_down (hk : 2 ≤ k) (hx : 0 < X) (hl : 0 < l) (h : l ≤ n) (hn : (n:ℝ) ≤ X) :
    compensation k X n ≤ compensation k X l := by
  have h0 : 0 < (l:ℝ) := by exact_mod_cast hl
  have h1 : (l:ℝ) ≤ n := by exact_mod_cast h
  have h2 := h0.trans_le h1
  have he : (l:ℝ)/n ≤ Real.exp (l/X-n/X) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    field_simp
    nlinarith
  have he' : ((l:ℝ)/n)^(k-1) ≤ (l:ℝ)/n :=
    pow_le_of_le_one (by positivity) ((div_le_one h2).mpr h1) (by omega)
  unfold compensation
  rw [show X/(n:ℝ) = X/l*((l:ℝ)/n) by field_simp,mul_pow,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.exp_sub] at he
  exact (le_div_iff₀ (Real.exp_pos _)).mp (he'.trans he)


lemma remove_weight (hk : 2 ≤ k) (hx : 0 < X) (hs : 0 < S)
    (W : ℕ → ℂ) (c : ℝ) {E B : ℝ} (he : 0 ≤ E) (hb : 0 ≤ B)
    (h : ∀ m : ℕ, (m:ℝ) ≤ X →
      ‖∑ i ∈ Ioc 0 m, remainder k X W c i‖ ≤ E / S^k)
    (hf : ∀ m : ℕ, ‖∑ i ∈ Ioc 0 m, (W i - c)‖ ≤ B*m)
    (hn : (n:ℝ) ≤ X) :
    ‖∑ i ∈ Ioc 0 n, (W i - c)‖ ≤ (B+6*E)*X/S := by
  let m := ⌊X/S⌋₊
  have hm : (m:ℝ) ≤ X/S := Nat.floor_le (by positivity)
  have hm' : X/S < ((m+1:ℕ):ℝ) := by simpa only [Nat.cast_add,Nat.cast_one] using
    (Nat.lt_floor_add_one (X/S))
  have h0 : B*(X/S) + 6*E*(X/S) = (B+6*E)*X/S := by ring
  rw [← h0]
  by_cases hc : n ≤ m
  · refine (hf n).trans (le_add_of_le_of_nonneg ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hc).trans hm) hb
  have hmn : m < n := not_le.mp hc
  have hmn' : ((m+1:ℕ):ℝ) ≤ X := (Nat.cast_le.mpr hmn).trans hn
  have hc1 : compensation k X (m+1) ≤ S^(k-1)*3 := by
    unfold compensation
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ _) ?_ (by positivity) (by positivity)
    · exact (div_le_iff₀ (by positivity)).mpr ((div_lt_iff₀' hs).mp hm').le
    · exact (Real.exp_le_exp.mpr ((div_le_one hx).mpr hmn')).trans
        (by linarith [Real.exp_one_lt_d9])
  have he1 := abel_down (remainder k X W c) (compensation k X)
    (by simp [remainder,atom_zero hk]) hmn
    (fun i hi => h i ((Nat.cast_le.mpr hi).trans hn))
    (fun i _ => by unfold compensation;positivity) (fun i hi => by
      obtain ⟨hi1,hi2⟩ := mem_Ioc.mp hi
      exact comp_down hk hx (by omega) (by omega)
        ((Nat.cast_le.mpr (show i+1 ≤ n by omega)).trans hn))
  have he2 : ‖∑ i ∈ Ioc m n, (W i - c)‖ ≤ 6*E*(X/S) := by
    have he3 : ∀ i ∈ Ioc m n, compensation k X i • remainder k X W c i =
        (1/X) • (W i - c) := by
      intro i hi
      rw [remainder,Complex.real_smul,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,
        comp_atom (by omega) hx (by have := (mem_Ioc.mp hi).1;omega)]
    rw [sum_congr rfl he3,← smul_sum,norm_smul,Real.norm_of_nonneg (by positivity),
      one_div,inv_mul_le_iff₀ hx] at he1
    refine he1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc1 (by norm_num : (0:ℝ) ≤ 2)) (by positivity)) hx.le).trans ?_)
    apply le_of_eq
    rw [show S^k = S^(k-1)*S by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    field_simp
    ring
  rw [ioc_split _ (Nat.zero_le m) hmn.le]
  exact (norm_add_le _ _).trans (add_le_add ((hf _).trans (mul_le_mul_of_nonneg_left hm hb)) he2)


lemma absolute_prefix {a : ℕ → ℂ} {W : ℕ → ℂ} {c : ℝ}
    (h : ∀ n : ℕ, ∑ m ∈ Ioc 0 n, wt k a m ≤ B*n)
    (hw : ∀ n, ‖W n‖ ≤ wt k a n) (hc : c ∈ Set.Icc 0 S) (m : ℕ) :
    ‖∑ i ∈ Ioc 0 m, (W i - c)‖ ≤ (B+S)*m := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun i => wt k a i + S)
    (fun i _ => ?_)).trans ?_)
  swap
  · rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,add_mul,mul_comm S]
    exact add_le_add (h m) le_rfl
  · exact (norm_sub_le _ _).trans (add_le_add (hw i) (by
      rw [Complex.norm_real,Real.norm_of_nonneg hc.1]; exact hc.2))

end DM
end

-- Range
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {k N : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}

def RangeBound (W : ℕ → ℂ) (X c E : ℝ) : Prop :=
  ∀ n : ℕ, (n:ℝ) ≤ X → ‖∑ m ∈ Ioc 0 n, (W m - c)‖ ≤ E

theorem effective_range (f : Form N k χ a) (h : ¬ CM a) :
    ∃ (B : ℝ) (d : ℕ), 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ X : ℝ, T^d ≤ X →
      RangeBound (plain k a) X (mass k a) (B*X/T) ∧
      ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), ψ ≠ 1 → (q:ℝ) ≤ T →
        RangeBound (twisted k a ψ) X 0 (B*X/T) := by
  obtain ⟨b,hb,hb'⟩ := f.wave.mean
  obtain ⟨d,hd⟩ := effective f h
  have hm := mass_pos f
  have he := end_pos f
  let B := b + mass k a + 6*endCost k a
  let D := k*10*(d+1)
  have hk := f.weight
  refine ⟨B,D,by unfold B; positivity,?_⟩
  obtain ⟨x,hx⟩ := eventually_atTop.1 (large_flat (show 1 ≤ k by omega))
  obtain ⟨r,hr⟩ := eventually_atTop.1 hd
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop r,eventually_ge_atTop x]
    with T ht htr htx X hX
  let S := T^k
  let R := S^10
  have ht1 : 1 ≤ T := by linarith
  have ht' : 0 < T := by linarith
  have htS : T ≤ S := le_self_pow₀ ht1 (by omega)
  have hS : 4 ≤ S := ht.trans htS
  have hSR : S ≤ R := le_self_pow₀ (by linarith : 1 ≤ S) (by decide)
  have hRX : R^(d+1) ≤ X := by
    unfold D at hX
    rw [pow_mul,pow_mul] at hX
    exact hX
  have hRX' : R ≤ X := (le_self_pow₀ (show 1 ≤ R by linarith) (Nat.succ_ne_zero d)).trans hRX
  have hRXd : R^d ≤ X := (pow_le_pow_right₀ (show 1 ≤ R by linarith) (Nat.le_succ d)).trans hRX
  have hx0 : 0 < X := by linarith
  have hflat := hx (2*X) (by linarith)
  have h1 := hr R (by linarith)
  have h2 := (h1 (2*X) (by linarith)).1
  obtain ⟨h3,h4⟩ := h1 X hRXd
  have h5 := end_bounds f hS (le_refl R) (by linarith : S ≤ X) h3 h2 hflat
  constructor
  · intro n hn
    exact remove_weight hk hx0 ht' _ _ he.le (add_nonneg hb.le hm.le)
      (fun i hi => (h5 i hi).1)
      (absolute_prefix hb' (plain_bound _ _) ⟨hm.le,le_rfl⟩) hn
  · intro q _ ψ hne hq n hn
    have h6 := h4 q ψ hne (by linarith)
    exact remove_weight hk hx0 ht' _ _ he.le (add_nonneg hb.le hm.le)
      (fun i hi => (h5 i hi).2 q ψ h6)
      (absolute_prefix hb' (twisted_bound _ _ ψ) ⟨le_rfl,hm.le⟩) hn


def mean (W : ℕ → ℝ) := limUnder atTop (fun X : ℕ => (∑ n ∈ Icc 1 X, W n)/(X:ℝ))

lemma wt_sum_bound {X : ℕ} {B : ℝ} (h : RangeBound (plain k a) X (mass k a) B) :
    |(∑ n ∈ Icc 1 X, wt k a n) - mass k a * X| ≤ B := by
  have he := h X le_rfl
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero] at he
  rw [show Icc 1 X = Ioc 0 X by ext;rw [mem_Icc,mem_Ioc];omega,
    ← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_natCast,mul_comm (mass k a:ℂ)]
  exact he

theorem mean_tends (f : Form N k χ a) (h : ¬ CM a) :
    Tendsto (fun X : ℕ => (∑ n ∈ Icc 1 X, wt k a n)/(X:ℝ)) atTop (𝓝 (mass k a)) := by
  obtain ⟨B,d,hB,hd⟩ := effective_range f h
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨T,ht,hu,hv⟩ := (hd.and ((eventually_gt_atTop (B/ε)).and
    (eventually_gt_atTop (0:ℝ)))).exists
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (T^d)),
    eventually_gt_atTop 0] with X hx hx'
  have hx0 : 0 < (X:ℝ) := by exact_mod_cast hx'
  have h1 := wt_sum_bound (ht X hx).1
  rw [Real.dist_eq,div_sub' hx0.ne',mul_comm (X:ℝ) (mass k a),abs_div,abs_of_pos hx0,div_lt_iff₀ hx0]
  refine h1.trans_lt ?_
  rw [div_lt_iff₀ hv]
  nlinarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp hu) hx0]

lemma mean_eq (f : Form N k χ a) (h : ¬ CM a) : mean (wt k a) = mass k a :=
  (mean_tends f h).limUnder_eq

end DM
end
