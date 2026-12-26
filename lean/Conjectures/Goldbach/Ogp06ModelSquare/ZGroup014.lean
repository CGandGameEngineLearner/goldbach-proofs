import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup013

-- Approx
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

def Envelope (B X : ℝ) (D : ℕ → ℂ) : Prop :=
  ∃ A : ℕ → ℝ, Summable A ∧ ∑' m, A m ≤ B ∧ ∀ m : ℕ, ‖D m‖ * (1+m/X) ≤ A m

variable {S R X B : ℝ} {D : ℕ → ℂ} {F : ℝ → ℝ}

lemma Envelope.summable (h : Envelope B X D) (hx : 0 < X) : Summable D := by
  obtain ⟨A,ha,_,he⟩ := h
  exact Summable.of_norm_bounded ha (fun m =>
    (le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (by positivity) : 1 ≤ 1+(m:ℝ)/X)).trans (he m))

lemma Test.error (h : Test S F) (hs : 2 ≤ S) {x : ℝ} (hx : 0 ≤ x) {P : ℕ} [NeZero P]
    (hp : S^7 ≤ (P:ℝ)) :
    |F x - blur P S F x| ≤ 2/S * (1+x) := by
  have hs' : 0 < S := by linarith
  by_cases hu : x ≤ S/2
  · exact (h.near hs hx hu hp).trans (le_mul_of_one_le_right (by positivity) (by linarith))
  · refine (h.blur_le _ _).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hs']
    linarith

lemma Signal.accuracy (h : Signal X R D) (he : Envelope B X D)
    (hx : 0 < X) (hs : 4 ≤ S) (hr : S^10 ≤ R) (hf : Test S F) :
    Small (fun m => D m * F (m/X)) ((2+2*B)/S) := by
  let P := ⌈S^7⌉₊
  have hs' : 0 < S := by linarith
  have hp : S^7 ≤ (P:ℝ) := Nat.le_ceil _
  have hp' : 0 < (P:ℝ) := (by positivity : 0 < S^7).trans_le hp
  have : NeZero P := ⟨by exact_mod_cast hp'.ne'⟩
  have hR : 0 < R := (by positivity : 0 < S^10).trans_le hr
  have hu : (P:ℝ) ≤ 2*S^7 := by
    linarith [Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ S^7),
      one_le_pow₀ (by linarith : 1 ≤ S) (n := 7)]
  have h8 : (P:ℝ)/R ≤ 2/S := by
    rw [div_le_div_iff₀ hR hs']
    nlinarith [mul_le_mul_of_nonneg_right hu hs'.le,
      show S^8 ≤ S^10 from pow_le_pow_right₀ (by linarith) (by decide)]
  have h16 : 8*(P:ℝ) ≤ R := by
    have h' : 16 ≤ S^3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hs 3]
    nlinarith [mul_le_mul_of_nonneg_right h' (pow_nonneg hs'.le 7)]
  obtain ⟨h1,h2⟩ := h.test (by linarith : 1 ≤ S) h16 hf
  obtain ⟨A,ha,hb,ha'⟩ := he
  let e (m : ℕ) := D m * F (m/X) - D m * (blur P S F (m/X):ℂ)
  have hm (m : ℕ) : ‖e m‖ ≤ 2/S * A m := by
    unfold e
    rw [← mul_sub,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hf.error (by linarith) (by positivity) hp) (norm_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ha' _) (by positivity)
  have he' := Summable.of_norm_bounded (ha.mul_left _) hm
  have h3 := he'.hasSum.norm_le_of_bounded (ha.hasSum.mul_left _) hm
  have hh := he'.hasSum.add h1.hasSum
  simp only [e,sub_add_cancel] at hh
  refine ⟨hh.summable,?_⟩
  rw [hh.tsum_eq]
  refine (norm_add_le _ _).trans ((add_le_add (h3.trans
    (mul_le_mul_of_nonneg_left hb (by positivity))) (h2.trans h8)).trans ?_)
  right
  ring

end DM
end

-- Boundary
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

def Window (S X E : ℝ) (D : ℕ → ℂ) : Prop :=
  ∀ M : ℕ, ‖∑' n : ℕ, D n * ramp S (M/X) (n/X)‖ ≤ E

def overhang (S X : ℝ) (M H : ℕ) (A : ℕ → ℝ) :=
  ∑ n ∈ Ioc M (M+H), A n * ramp S (M/X) (n/X)

def diff (A B : ℕ → ℝ) (n : ℕ) : ℂ := A n - B n

variable {S R X E B : ℝ} {A L : ℕ → ℝ} {H M : ℕ} {D : ℕ → ℂ}

lemma Signal.window (h : Signal X R D) (he : Envelope B X D)
    (hx : 0 < X) (hs : 4 ≤ S) (hr : S^10 ≤ R) :
    Window S X ((2+2*B)/S) D :=
  fun _ => (h.accuracy he hx hs hr (ramp_test (by linarith : 0 ≤ S) _)).2

lemma ioc_split {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b c : ℕ}
    (h : a ≤ b) (g : b ≤ c) :
    ∑ n ∈ Ioc a c, f n = (∑ n ∈ Ioc a b, f n) + ∑ n ∈ Ioc b c, f n := by
  rw [← Ioc_union_Ioc_eq_Ioc h g,sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]

lemma Window.split (h : Window S X E D) (h0 : D 0 = 0)
    (hx : 0 < X) (hs : 0 < S) (hh : X/S ≤ H) (M : ℕ) :
    ‖(∑ n ∈ Ioc 0 M, D n) + ∑ n ∈ Ioc M (M+H), D n * ramp S (M/X) (n/X)‖ ≤ E := by
  have hz (n : ℕ) (hn : n ∉ Ioc 0 (M+H)) :
      D n * ramp S (M/X) (n/X) = 0 := by
    rcases n.eq_zero_or_pos with h'|h'
    · rw [h',h0,zero_mul]
    have hm : (M:ℝ)+H ≤ n := by
      rw [mem_Ioc,not_and] at hn
      exact_mod_cast le_of_not_ge (hn h')
    have he : (M:ℝ)/X+1/S ≤ n/X := by
      rw [← show X/S/X = 1/S by field_simp,← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hx.le
    rw [ramp_zero hs he,Complex.ofReal_zero,mul_zero]
  have e := h M
  rw [tsum_eq_sum hz,ioc_split _ (Nat.zero_le M) (Nat.le_add_right M H)] at e
  have he (n : ℕ) (hn : n ∈ Ioc 0 M) : D n * ramp S (M/X) (n/X) = D n := by
    have hm : (n:ℝ) ≤ M := by exact_mod_cast (mem_Ioc.mp hn).2
    rw [ramp_one hs.le (div_le_div_of_nonneg_right hm hx.le),Complex.ofReal_one,mul_one]
  rwa [sum_congr rfl he] at e

lemma Window.padded (h : Window S X E (diff A L)) (ha : A 0 = 0) (hl : L 0 = 0)
    (hx : 0 < X) (hs : 0 < S) (hh : X/S ≤ H) (M : ℕ) :
    |(∑ n ∈ Ioc 0 M, A n) - (∑ n ∈ Ioc 0 M, L n) +
      (overhang S X M H A - overhang S X M H L)| ≤ E := by
  have e := h.split (by simp [diff,ha,hl]) hx hs hh M
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  simpa only [diff,sub_mul,sum_sub_distrib,overhang,Complex.ofReal_add,Complex.ofReal_sum,
    Complex.ofReal_sub,Complex.ofReal_mul] using e

lemma overhang_nn (ha : ∀ n, 0 ≤ A n) (hs : 0 ≤ S) (X : ℝ) (M H : ℕ) :
    0 ≤ overhang S X M H A := sum_nonneg fun n _ =>
  mul_nonneg (ha n) ((ramp_test hs _).range _).1

lemma overhang_le (ha : ∀ n, 0 ≤ A n) (hs : 0 ≤ S) (X : ℝ) (M H : ℕ) :
    overhang S X M H A ≤ ∑ n ∈ Ioc M (M+H), A n := sum_le_sum fun n _ =>
  mul_le_of_le_one_right (ha n) ((ramp_test hs _).range _).2


lemma Window.sharp (h : Window S X E (diff A L)) (ha : A 0 = 0) (hl : L 0 = 0)
    (hx : 0 < X) (hs : 0 < S) (hh : X/S ≤ H)
    (ha' : ∀ n, 0 ≤ A n) (hl' : ∀ n, 0 ≤ L n)
    {u : ℝ} (hu : 0 ≤ u) (he : 0 ≤ E) (M : ℕ) (hc : ∀ n ≤ M+H, L n ≤ u) :
    |(∑ n ∈ Ioc 0 M, A n) - ∑ n ∈ Ioc 0 M, L n| ≤ E + H*u ∧
    overhang S X M H A ≤ 2 * (E + H*u) := by
  have cap (a b : ℕ) (hb : b ≤ M+H) (hab : b ≤ a+H) :
      ∑ n ∈ Ioc a b, L n ≤ H*u := by
    refine (sum_le_card_nsmul _ _ _ (fun n hn => hc n ((mem_Ioc.mp hn).2.trans hb))).trans ?_
    rw [Nat.card_Ioc,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show b-a ≤ H by omega)) hu
  have h0 := (abs_le.mp (h.padded ha hl hx hs hh M)).2
  have h1 := (overhang_le hl' hs.le X M H).trans (cap _ _ le_rfl le_rfl)
  have h2 := overhang_nn ha' hs.le X M H
  have h3 : -(E+H*u) ≤ (∑ n ∈ Ioc 0 M, A n) - ∑ n ∈ Ioc 0 M, L n := by
    by_cases hm : H ≤ M
    · have h4 := (abs_le.mp (h.padded ha hl hx hs hh (M-H))).1
      have h5 := overhang_le ha' hs.le X (M-H) H
      rw [Nat.sub_add_cancel hm] at h5
      have h6 := overhang_nn hl' hs.le X (M-H) H
      have h7 := cap (M-H) M (by omega) (by omega)
      rw [ioc_split A (Nat.zero_le (M-H)) (Nat.sub_le M H),
        ioc_split L (Nat.zero_le (M-H)) (Nat.sub_le M H)]
      linarith
    · have h4 := cap 0 M (by omega) (by omega)
      have h5 : 0 ≤ ∑ n ∈ Ioc 0 M, A n := sum_nonneg fun n _ => ha' n
      linarith
  exact ⟨abs_le.mpr ⟨h3,by linarith⟩,by linarith⟩

lemma Window.sharp_signed (h : Window S X E D) (h0 : D 0 = 0)
    (hx : 0 < X) (hs : 0 < S) (hh : X/S ≤ H)
    (hd : ∀ n, ‖D n‖ ≤ A n) (M : ℕ) :
    ‖∑ n ∈ Ioc 0 M, D n‖ ≤ E + overhang S X M H A := by
  have h1 := h.split h0 hx hs hh M
  let T := ∑ n ∈ Ioc M (M+H), D n * ramp S (M/X) (n/X)
  rw [← add_sub_cancel_right (∑ n ∈ Ioc 0 M, D n) T]
  refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
  unfold T
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  have hp := ((ramp_test hs.le ((M:ℝ)/X)).range ((n:ℝ)/X)).1
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right (hd n) hp

end DM
end

-- Reserve
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {k N q : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {R X t c B : ℝ} {U V : ℕ → ℝ}

lemma atom_ge (k : ℕ) (hx : 0 < X) (n : ℕ) : 0 ≤ atom k X n := by
  unfold atom; positivity

lemma atom_zero (hk : 2 ≤ k) (X : ℝ) : atom k X 0 = 0 := by
  simp [atom,zero_pow (show k-1 ≠ 0 by omega)]

lemma atom_bd (k : ℕ) (hx : 0 < X) (hk : 2 ≤ k) {n : ℕ} (hn : (n:ℝ) ≤ 2*X) :
    atom k X n ≤ 2^(k-1)/X := by
  unfold atom
  have he : Real.exp (-((n:ℝ)/X)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  refine (mul_le_of_le_one_right (by positivity) he).trans ?_
  rw [show X^k = X^(k-1)*X by rw [← pow_succ,Nat.sub_add_cancel (by omega)],← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
    (by rw [← mul_pow];gcongr)) hx.le

lemma atom_moment (k : ℕ) (hx : 0 < X) (n : ℕ) :
    atom k X n * (1+n/X) ≤ 2^(k+1) * atom k (2*X) n := by
  let t := (n:ℝ)/(2*X)
  have h1 : 1+(n:ℝ)/X ≤ 2 * Real.exp t := by
    have e : (n:ℝ)/X = t+t := by unfold t; ring
    linarith [Real.add_one_le_exp t]
  refine (mul_le_mul_of_nonneg_left h1 (atom_ge k hx n)).trans ?_
  unfold atom
  have he : Real.exp (-((n:ℝ)/X)) * Real.exp t = Real.exp (-((n:ℝ)/(2*X))) := by
    rw [← Real.exp_add];unfold t;congr 1;ring
  rw [← he,mul_pow,pow_succ]
  right
  field_simp

def loadWeight (k : ℕ) (X : ℝ) (U : ℕ → ℝ) (n : ℕ) := atom k X n * U n

def Reserve (k : ℕ) (X B : ℝ) (U : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ U n) ∧ Summable (loadWeight k X U) ∧ ∑' m, loadWeight k X U m ≤ B

lemma reserve_of_amp (hU : ∀ n, 0 ≤ U n)
    (hs : Summable (pulse k X 0 (fun n => (U n:ℂ))))
    (h : ‖amp k X 0 (fun n => (U n:ℂ))‖ ≤ B) : Reserve k X B U := by
  have he : pulse k X 0 (fun n => (U n:ℂ)) = fun n => (loadWeight k X U n:ℂ) := by
    funext n; simp [pulse,ph,loadWeight]
  rw [amp,he,← Complex.ofReal_tsum,Complex.norm_real,Real.norm_eq_abs] at h
  rw [he] at hs
  exact ⟨hU,Complex.summable_ofReal.mp hs,(le_abs_self _).trans h⟩

lemma Reserve.envelope (h : Reserve k (2*X) B U) (hx : 0 < X) {D : ℕ → ℂ}
    (hd : ∀ m, ‖D m‖ ≤ loadWeight k X U m) :
    Envelope (2^(k+1)*B) X D := by
  refine ⟨fun m => 2^(k+1)*loadWeight k (2*X) U m,h.2.1.mul_left _,?_,fun m => ?_⟩
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left h.2.2 (by positivity)
  · refine (mul_le_mul_of_nonneg_right (hd m) (by positivity : 0 ≤ 1+(m:ℝ)/X)).trans ?_
    dsimp only [loadWeight]
    rw [mul_right_comm,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (atom_moment k hx m) (h.1 m)

lemma Reserve.add {D : ℝ} (h : Reserve k X B U) (g : Reserve k X D V) :
    Reserve k X (B+D) (U+V) := by
  have he : loadWeight k X (U+V) = fun m => loadWeight k X U m + loadWeight k X V m := by
    ext m; simp [loadWeight,mul_add]
  rw [Reserve,he]
  exact ⟨fun m => add_nonneg (h.1 m) (g.1 m), h.2.1.add g.2.1,
    by rw [h.2.1.tsum_add g.2.1]; exact add_le_add h.2.2 g.2.2⟩

lemma Reserve.const_mul (h : Reserve k X B U) (hc : 0 ≤ c) :
    Reserve k X (c*B) (fun m => c * U m) := by
  have he : loadWeight k X (fun m => c * U m) = fun m => c * loadWeight k X U m := by
    ext m; unfold loadWeight;ring
  rw [Reserve,he]
  exact ⟨fun m => mul_nonneg hc (h.1 m),h.2.1.mul_left _,
    by rw [tsum_mul_left];exact mul_le_mul_of_nonneg_left h.2.2 hc⟩


lemma flat_summable (hk : 1 ≤ k) (hx : 0 < X) (t : ℝ) : Summable (pulse k X t 1) :=
  (summable_mul_left_iff (pow_ne_zero k (hzeta_ne t))).mp (flat_sum hk hx t).summable

lemma flat_limit (hk : 1 ≤ k) :
    Tendsto (fun X => amp k X 0 1) atTop (𝓝 ((k-1).factorial:ℂ)) := by
  have h1 : Tendsto (fun X : ℝ => beamQ X 0) atTop (𝓝 0) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero : Tendsto (fun X : ℝ => X⁻¹) atTop (𝓝 0))
    simpa [beamQ,hzeta,Function.comp_def] using h
  have h2 := (gammaModel_diff (k-1)).continuousAt.tendsto.comp h1
  rw [gammaModel_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  simpa [hzeta] using (flat_amp hk hx 0).symm

lemma large_flat (hk : 1 ≤ k) :
    ∀ᶠ X : ℝ in atTop, Reserve k X (1+(k-1).factorial) 1 := by
  filter_upwards [(Metric.tendsto_nhds.mp (flat_limit hk)) 1 one_pos,
    eventually_gt_atTop (0:ℝ)] with X h hx
  refine reserve_of_amp (fun _ => zero_le_one) (flat_summable hk hx 0) ?_
  change ‖amp k X 0 1‖ ≤ _
  rw [dist_eq_norm] at h
  simpa only [sub_add_cancel,Complex.norm_natCast] using
    ((norm_add_le (amp k X 0 1 - ((k-1).factorial:ℂ)) ((k-1).factorial:ℂ)).trans
      (add_le_add h.le le_rfl))

end DM
end

-- Remainder
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {N k q : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {R X S B c : ℝ} {W : ℕ → ℂ}

def remainder (k : ℕ) (X : ℝ) (W : ℕ → ℂ) (c : ℝ) (n : ℕ) :=
  (atom k X n:ℂ) * (W n - c)
def flatWeight (k : ℕ) (X c : ℝ) := loadWeight k X (fun _ => c)
def formWeight (k : ℕ) (a : ℕ → ℂ) (X : ℝ) := loadWeight k X (wt k a)
def formCost (k : ℕ) (a : ℕ → ℂ) := 1 + mass k a * (1 + (k-1).factorial)
def envelopeCost (k : ℕ) (a : ℕ → ℂ) :=
  2^(k+1) * (formCost k a + mass k a * (1 + (k-1).factorial))

lemma Accurate.sig (g : Accurate k R X W c) (hx : 0 < X) (hk : 1 ≤ k) :
    Signal X R (remainder k X W c) := by
  intro t ht
  obtain ⟨hs,h⟩ := g t ht
  have he : (fun m => remainder k X W c m * ph (t*(m/X))) =
      fun m => pulse k X t W m - (c:ℂ) * pulse k X t 1 m := by
    funext m
    simp only [remainder,pulse,Pi.one_apply]
    ring
  have h1 := (flat_summable hk hx t).mul_left (c:ℂ)
  rw [he]
  refine ⟨hs.sub h1,?_⟩
  rw [hs.tsum_sub h1,tsum_mul_left]
  exact h

lemma reserve_upper (hx : 0 < X) (h : Reserve k X B 1) :
    ‖amp k X 0 1‖ ≤ B := by
  have he : pulse k X 0 1 = fun m => (loadWeight k X 1 m:ℂ) := by
    funext m; simp [pulse,ph,loadWeight]
  rw [amp,he,← Complex.ofReal_tsum,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans (le_of_eq (abs_of_nonneg ?_)) h.2.2
  exact tsum_nonneg fun m => by simp [loadWeight]; exact atom_ge k hx m

lemma form_reserve (f : Form N k χ a) (hr : 1 ≤ R) (hx : 0 < X)
    (h1 : Accurate k R X (plain k a) (mass k a))
    (h2 : Reserve k X (1+(k-1).factorial) 1) :
    Reserve k X (formCost k a) (wt k a) := by
  obtain ⟨hs,h⟩ := h1 0 (by rw [abs_zero];linarith)
  have hm := mass_pos f
  refine reserve_of_amp (fun m => wt_nonneg m) hs ?_
  change ‖amp k X 0 (plain k a)‖ ≤ _
  let L := (mass k a:ℂ) * amp k X 0 1
  have hb : ‖L‖ ≤ mass k a * (1+(k-1).factorial) := by
    unfold L
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hm.le]
    exact mul_le_mul_of_nonneg_left (reserve_upper hx h2) hm.le
  simpa only [sub_add_cancel,formCost] using
    ((norm_add_le (amp k X 0 (plain k a)-L) L).trans
      (add_le_add (h.trans (one_div_le_one_div_of_le one_pos hr |>.trans_eq (by simp))) hb))

lemma envelope_pos (f : Form N k χ a) : 0 ≤ envelopeCost k a := by
  have := mass_pos f
  unfold envelopeCost formCost
  positivity

lemma remainder_window (f : Form N k χ a) (hs : 4 ≤ S) (hr : S^10 ≤ R)
    (hx : 0 < X) (hW : ∀ n, ‖W n‖ ≤ wt k a n) (hc : c ∈ Set.Icc 0 (mass k a))
    (he : Accurate k R X W c)
    (h1 : Accurate k R (2*X) (plain k a) (mass k a))
    (h2 : Reserve k (2*X) (1+(k-1).factorial) 1) :
    Window S X ((2+2*envelopeCost k a)/S) (remainder k X W c) := by
  have h := form_reserve f ((one_le_pow₀ (by linarith : 1 ≤ S)).trans hr)
    (by positivity) h1 h2
  refine (he.sig hx (by have := f.weight;omega)).window
    ((h.add (h2.const_mul (mass_pos f).le)).envelope hx ?_) hx hs hr
  intro n
  simp only [remainder,norm_mul,Complex.norm_real,Real.norm_of_nonneg (atom_ge k hx n),
    loadWeight,Pi.add_apply,Pi.one_apply,mul_one]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (atom_ge k hx _)
  rw [Complex.norm_real,Real.norm_of_nonneg hc.1]
  exact add_le_add (hW _) hc.2


lemma plain_bound (k : ℕ) (a : ℕ → ℂ) (n : ℕ) : ‖plain k a n‖ ≤ wt k a n := by
  rw [plain,Complex.norm_real,Real.norm_of_nonneg (wt_nonneg _)]

lemma twisted_bound (k : ℕ) (a : ℕ → ℂ) (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖twisted k a ψ n‖ ≤ wt k a n := by
  rw [twisted,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)).trans (plain_bound _ _ _)

lemma remainder_plain (k : ℕ) (a : ℕ → ℂ) (X c : ℝ) :
    remainder k X (plain k a) c = diff (formWeight k a X) (flatWeight k X c) := by
  funext m
  simp [remainder,plain,diff,loadWeight,formWeight,flatWeight,mul_sub]

lemma remainder_twist (hx : 0 < X) (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖remainder k X (twisted k a ψ) 0 n‖ ≤ formWeight k a X n := by
  rw [remainder,Complex.ofReal_zero,sub_zero,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (atom_ge _ hx _)]
  exact mul_le_mul_of_nonneg_left (twisted_bound _ _ _ _) (atom_ge _ hx _)

end DM
end

-- Cutoff
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {N k q : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {R X S : ℝ}

def endCost (k : ℕ) (a : ℕ → ℂ) :=
  3 * (2+2*envelopeCost k a + 2 * (2^(k-1) * mass k a))

lemma end_pos (f : Form N k χ a) : 0 < endCost k a := by
  have := envelope_pos f
  have := mass_pos f
  unfold endCost
  positivity

lemma end_bounds (f : Form N k χ a) (hs : 4 ≤ S) (hr : S^10 ≤ R)
    (hX : S ≤ X) (hp : Accurate k R X (plain k a) (mass k a))
    (h1 : Accurate k R (2*X) (plain k a) (mass k a))
    (h2 : Reserve k (2*X) (1+(k-1).factorial) 1) (M : ℕ) (hm : (M:ℝ) ≤ X) :
    ‖∑ n ∈ Ioc 0 M, remainder k X (plain k a) (mass k a) n‖ ≤ endCost k a/S ∧
    ∀ (q : ℕ) (ψ : DirichletCharacter ℂ q), Accurate k R X (twisted k a ψ) 0 →
      ‖∑ n ∈ Ioc 0 M, remainder k X (twisted k a ψ) 0 n‖ ≤ endCost k a/S := by
  let H := ⌈X/S⌉₊
  have hs0 : 0 < S := by linarith
  have hx : 0 < X := hs0.trans_le hX
  have hH : X/S ≤ H := Nat.le_ceil _
  have hu : (H:ℝ) ≤ 2*X/S := by
    rw [mul_div_assoc]
    have he := Nat.ceil_lt_add_one (show 0 ≤ X/S by positivity)
    unfold H
    linarith [(one_le_div hs0).mpr hX]
  have hv : (H:ℝ) ≤ X := hu.trans ((div_le_iff₀ hs0).mpr (by nlinarith))
  have hma := mass_pos f
  have hen := envelope_pos f
  have he := remainder_window f hs hr hx (plain_bound k a)
    ⟨hma.le,le_rfl⟩ hp h1 h2
  rw [remainder_plain] at he
  have ha : ∀ n, 0 ≤ formWeight k a X n := fun n =>
    mul_nonneg (atom_ge _ hx _) (wt_nonneg n)
  have hl : ∀ n, 0 ≤ flatWeight k X (mass k a) n := fun n =>
    mul_nonneg (atom_ge _ hx _) hma.le
  let B := 2^(k-1) * mass k a
  have hB : 0 < B := by unfold B;positivity
  have hb (n : ℕ) (hn : n ≤ M+H) : flatWeight k X (mass k a) n ≤ B/X := by
    have h' : (n:ℝ) ≤ 2*X := le_trans (by exact_mod_cast hn : (n:ℝ) ≤ (M:ℝ)+H) (by linarith)
    unfold flatWeight loadWeight B
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (atom_bd _ hx f.weight h') hma.le
  obtain ⟨h3,h4⟩ := he.sharp (by simp [formWeight,loadWeight,atom_zero f.weight])
    (by simp [flatWeight,loadWeight,atom_zero f.weight]) hx hs0 hH ha hl (by positivity)
    (by positivity) M hb
  have h5 : (H:ℝ)*(B/X) ≤ 2*B/S := by
    refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ B/X)).trans ?_
    apply le_of_eq
    field_simp
  have h6 : endCost k a/S = 3*((2+2*envelopeCost k a)/S+2*B/S) := by
    unfold endCost B; ring
  have h7 : 0 ≤ (2+2*envelopeCost k a)/S := by positivity
  have h8 : 0 ≤ 2*B/S := by positivity
  rw [h6]
  constructor
  · rw [remainder_plain]
    simp only [diff,sum_sub_distrib,← Complex.ofReal_sum,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs]
    linarith
  · intro q ψ hh
    have h9 := remainder_window f hs hr hx (twisted_bound k a ψ)
      ⟨le_rfl,hma.le⟩ hh h1 h2
    exact (h9.sharp_signed (by simp [remainder,atom_zero f.weight]) hx hs0 hH
      (remainder_twist hx ψ) M).trans (by linarith)

end DM
end
