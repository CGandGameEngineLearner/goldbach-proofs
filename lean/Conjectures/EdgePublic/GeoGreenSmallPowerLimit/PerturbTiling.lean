import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.PeakNet

noncomputable section
namespace GLim.Perturbation
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n m : ℕ} {p : ℝ} {x : Fin n → Y}

def strip (z : Y) (a b : ℝ) := {y | dot z y ∈ Icc a b}
lemma strip_m (z : Y) (a b : ℝ) : MeasurableSet (strip z a b) :=
  (dot_cont z).measurable measurableSet_Icc

def collar (j : ℕ) (η : ℝ) (a : Y) :=
  strip a (1-(1+η)^2/(2*j)) (1-(1-η)^2/(2*j))

lemma collar_vol {j : ℕ} (hj : 1 ≤ j) {η : ℝ} (hη : 0 < η) (a : Y) :
    μ.real (collar j η a) ≤ η/j := by
  have := np hj
  refine (band_le a _ _ (by
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (by linarith) (by positivity))).trans_eq ?_
  field_simp
  ring

lemma collar_in {j : ℕ} (hj : 1 ≤ j) {η : ℝ} (hη : η ≤ 1) (a y : Y)
    (h : |scaled j a y - 1| < η) : y ∈ collar j η a := by
  have := np hj
  have hl := pow_le_pow_left₀ (show 0 ≤ 1-η by linarith)
    (show 1-η ≤ scaled j a y by linarith [(abs_lt.mp h).1]) 2
  have hu := pow_le_pow_left₀ (scaled_nn j a y)
    (show scaled j a y ≤ 1+η by linarith [(abs_lt.mp h).2]) 2
  rw [scaled_sq] at hl hu
  constructor
  · rw [sub_le_comm,le_div_iff₀ (by positivity : (0:ℝ) < 2*j)]
    linarith
  · rw [le_sub_comm,div_le_iff₀ (by positivity : (0:ℝ) < 2*j)]
    linarith

lemma tile_raw {j : ℕ} (hj : 1 ≤ j) {η : ℝ} (hη : 0 < η) (he : η ≤ 1)
    (s : Finset Y) :
    ∃ (c : Y → Y) (w : Y → ℝ), Measurable c ∧ Continuous w ∧
      (∀ y, (∃ a ∈ s, scaled j a y ≤ 1) → c y ∈ s ∧ scaled j (c y) y ≤ 1) ∧
      (∀ y, 0 ≤ w y ∧ w y ≤ η) ∧
      (∀ y, y ∉ ⋃ a ∈ s, collar j η a → w y = η) ∧
      (∀ y z, w y ≤ w z + scaled j y z) ∧
      (∀ y z, c y ≠ c z → w y ≤ scaled j y z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => north,fun _ => η,measurable_const,continuous_const,by simp,
      fun _ => ⟨hη.le,le_rfl⟩,fun _ _ => rfl,fun y z => by linarith [scaled_nn j y z],by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c,w,hc,hw,hcover,hb,hout,hl,hd⟩ := ih
    let f := fun y => scaled j a y
    have hf : Continuous f := by unfold f scaled; fun_prop
    let g := fun y => |f y - 1|
    have hg : Continuous g := (hf.sub continuous_const).abs
    refine ⟨fun y => if f y ≤ 1 then a else c y,fun y => min (w y) (g y),
      Measurable.ite (measurableSet_le hf.measurable measurable_const) measurable_const hc,
      hw.min hg,?_,fun y => ⟨le_min (hb y).1 (abs_nonneg _),
        (min_le_left _ _).trans (hb y).2⟩,?_,?_,?_⟩
    · intro y hy
      dsimp only
      split
      · exact ⟨Finset.mem_insert_self _ _,by assumption⟩
      next h =>
        obtain ⟨b,hb',hy'⟩ := hy
        rcases Finset.mem_insert.mp hb' with rfl|hb''
        · exact (h hy').elim
        obtain ⟨h₁,h₂⟩ := hcover y ⟨b,hb'',hy'⟩
        exact ⟨Finset.mem_insert_of_mem h₁,h₂⟩
    · intro y hy
      have h₁ : w y = η := hout y fun h => by
        obtain ⟨b,hb',hy'⟩ := mem_iUnion₂.mp h
        exact hy (mem_iUnion₂.mpr ⟨b,Finset.mem_insert_of_mem hb',hy'⟩)
      have h₂ : η ≤ g y := le_of_not_gt fun h => hy
        (mem_iUnion₂.mpr ⟨a,Finset.mem_insert_self _ _,collar_in hj he _ _ h⟩)
      dsimp only
      rw [h₁,min_eq_left h₂]
    · intro y z
      have h₁ : f y ≤ f z + scaled j y z := by rw [sc j y z]; exact st _ _ _ _
      have h₂ : f z ≤ f y + scaled j y z := st _ _ _ _
      have hg' : g y ≤ g z + scaled j y z := by
        unfold g
        rw [abs_le]
        constructor <;> linarith [le_abs_self (f z - 1), neg_le_abs (f z - 1)]
      dsimp only
      rw [← min_add_add_right]
      exact min_le_min (hl y z) hg'
    · intro y z h
      have h₁ : f y ≤ f z + scaled j y z := by rw [sc j y z]; exact st _ _ _ _
      have h₂ : f z ≤ f y + scaled j y z := st _ _ _ _
      dsimp only at h
      split_ifs at h with h₃ h₄ h₅
      · contradiction
      · exact min_le_of_right_le (show |f y - 1| ≤ scaled j y z by
          rw [abs_le]; constructor <;> linarith [scaled_nn j y z])
      · exact min_le_of_right_le (show |f y - 1| ≤ scaled j y z by
          rw [abs_le]; constructor <;> linarith [scaled_nn j y z])
      · exact min_le_of_left_le (hd y z h)

lemma meas_patch {β : Type} [MeasurableSpace β] {s : Finset Y} {c : Y → Y}
    (hc : Measurable c) (hs : ∀ y, c y ∈ s) {f : Y → Y → β} (hf : ∀ a, Measurable (f a)) :
    Measurable (fun y => f (c y) y) := by
  classical
  intro t ht
  have he : (fun y => f (c y) y) ⁻¹' t = ⋃ a ∈ s, c ⁻¹' {a} ∩ f a ⁻¹' t := by
    ext y
    constructor
    · exact fun h => mem_iUnion₂.mpr ⟨c y,hs y,rfl,h⟩
    · intro h
      obtain ⟨a,_,ha,hy⟩ := mem_iUnion₂.mp h
      change c y = a at ha
      subst a
      exact hy
  rw [he]
  exact s.measurableSet_biUnion fun i _ =>
    (hc (measurableSet_singleton _)).inter (hf i ht)


structure Mosaic (n : ℕ) (K R β : ℝ) where
  s : Finset Y
  c : Y → Y
  w : Y → ℝ
  cm : Measurable c
  cs : ∀ y, c y ∈ s
  wc : Continuous w
  near : ∀ y, n*(dist (c y) y/2)^2 ≤ R
  wb : ∀ y, 0 ≤ w y ∧ w y ≤ 1
  bad : μ.real {y | w y ≠ 1} ≤ β
  lip : ∀ y z, w y ≤ w z + scaled n y z / K
  diff : ∀ y z, c y ≠ c z → w y ≤ scaled n y z / K

theorem tile {K β : ℝ} (hK : 1 ≤ K) (hβ : 0 < β) :
    ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ, R ≤ n → Nonempty (Mosaic n K R β) := by
  let η := min 1 (β/16)
  have hη : 0 < η := by unfold η; positivity
  have he : η ≤ 1 := min_le_left _ _
  have hk : 0 < K := by linarith
  let R := 2*(K/η)^2
  have hr : 0 < R := by unfold R; positivity
  refine ⟨R,hr,fun n hn => ?_⟩
  have hn' := hr.trans_le hn
  let j := ⌈(n:ℝ)/R⌉₊
  have hj : 1 ≤ j := Nat.ceil_pos.mpr (by positivity)
  have h₁ : (n:ℝ) ≤ j*R := (div_le_iff₀ hr).mp (Nat.le_ceil _)
  have h₂ : (j:ℝ)*R ≤ 2*n := by
    have ht : (j:ℝ) < (n:ℝ)/R + 1 := Nat.ceil_lt_add_one (by positivity)
    have hl := (lt_div_iff₀ hr).mp (show (j:ℝ)-1 < (n:ℝ)/R by linarith)
    linarith
  have comp (y z : Y) : scaled j y z / η ≤ scaled n y z / K := by
    have hh : Real.sqrt j * (K/η) ≤ Real.sqrt n := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]
      unfold R at h₂
      linarith
    unfold scaled
    have ht := mul_le_mul_of_nonneg_right hh (dist_nonneg (x := y) (y := z))
    field_simp at ht ⊢
    linarith
  obtain ⟨s,hs,hcov⟩ := net hj
  obtain ⟨c,w,hc,hw,hnear,hb,hout,hl,hd⟩ := tile_raw hj hη he s
  have hy (y) := hnear y (by
    obtain ⟨a,ha,ha'⟩ := hcov y
    exact ⟨a,ha,by rw [sc]; exact ha'⟩)
  refine ⟨⟨s,c,fun y => w y / η,hc,fun y => (hy y).1,hw.div_const _,?_,fun y =>
    ⟨div_nonneg (hb y).1 hη.le,(div_le_one hη).mpr (hb y).2⟩,?_,?_,?_⟩⟩
  · intro y
    have ht := pow_le_pow_left₀ (scaled_nn _ _ _) (hy y).2 2
    rw [scaled,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),one_pow] at ht
    calc
      _ ≤ (j*R)*(dist (c y) y / 2)^2 := mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
      _ ≤ R := by nlinarith only [mul_le_mul_of_nonneg_right ht hr.le,hr]
  · have card : (s.card:ℝ) ≤ 16*j := by
      have h := pack_cap hj hs (integrable_const (1:ℝ)) (fun _ => zero_le_one)
        (fun _ => 1) (fun _ _ _ => le_rfl)
      simpa using h
    have := np hj
    calc
      _ ≤ μ.real (⋃ a ∈ s, collar j η a) := measureReal_mono (by
        intro y hy
        by_contra h
        exact hy (by rw [hout y h,div_self hη.ne'])) (measure_ne_top _ _)
      _ ≤ ∑ a ∈ s, μ.real (collar j η a) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _a ∈ s, η/j := Finset.sum_le_sum fun a _ => collar_vol hj hη a
      _ ≤ 16*j*(η/j) := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right card (by positivity)
      _ = 16*η := by field_simp
      _ ≤ β := by linarith [show η ≤ β/16 from min_le_right _ _]
  · intro y z
    refine (div_le_div_of_nonneg_right (hl y z) hη.le).trans ?_
    rw [add_div]
    exact add_le_add le_rfl (comp y z)
  · intro y z h
    exact (div_le_div_of_nonneg_right (hd y z h) hη.le).trans (comp y z)


open GLim.Frame
lemma mul_i {f g : Y → ℂ} (hf : BddM f) (hg : BddM g) :
    Integrable (fun y => f y*g y) μ := by
  obtain ⟨a,A,ha⟩ := hf
  obtain ⟨b,B,hb⟩ := hg
  refine Integrable.of_bound (a.mul b).aestronglyMeasurable (A*B) (.of_forall fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul (ha _) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (ha y))

lemma bmadd {f g : Y → ℂ} (hf : BddM f) (hg : BddM g) : BddM (fun y => f y+g y) := by
  obtain ⟨a,A,ha⟩ := hf
  obtain ⟨b,B,hb⟩ := hg
  exact ⟨a.add b,A+B,fun y => (norm_add_le _ _).trans (add_le_add (ha y) (hb y))⟩
lemma bmconst {f : Y → ℂ} (hf : BddM f) (c : ℂ) : BddM (fun y => c*f y) := by
  obtain ⟨a,A,ha⟩ := hf
  exact ⟨measurable_const.mul a,‖c‖*A,fun y => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (ha y) (norm_nonneg _)⟩

open Polynomial in
lemma mon_chart (i : Ix n) : Chart n (mon i) := by
    refine ⟨C (scale i : ℂ)*X^i.val,(natDegree_C_mul_le _ _).trans (by
      rw [natDegree_X_pow]; exact Nat.le_of_lt_succ i.isLt),fun y hy => ?_⟩
    rw [mon,eval_mul,eval_C,eval_pow,eval_X,div_pow]
    conv_rhs => lhs; rw [← Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt),pow_add]
    field_simp

def proj (n : ℕ) (g : Y → ℂ) (z : Y) := ∫ y, ker n z y * g y ∂μ
lemma proj_ok {g : Y → ℂ} (hg : BddM g) (n : ℕ) : Chart n (proj n g) ∧ BddM (proj n g) := by
  classical
  let a (i : Ix n) := ∫ y, conj (mon i y)*g y ∂μ
  have eq : proj n g = fun z => ∑ i : Ix n, a i * mon i z := by
    funext z
    have e (y : Y) : ker n z y*g y = ∑ i : Ix n, (conj (mon i y)*g y)*mon i z := by
      rw [ker_expand,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hi (i : Ix n) : BddM (fun y => conj (mon i y)) := by
      obtain ⟨h,M,hM⟩ := mon_bdd i
      exact ⟨Complex.continuous_conj.measurable.comp h,M,fun y => by simpa using hM y⟩
    unfold proj a
    simp_rw [e]
    rw [integral_finsetSum _ (fun i _ => (mul_i (hi i) hg).mul_const (mon i z))]
    simp_rw [integral_mul_const]
  rw [eq]
  generalize (Finset.univ : Finset (Ix n)) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨Chart.zero,measurable_const,0,by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨((mon_chart i).smul _).add ih.1,bmadd (bmconst (mon_bdd i) _) ih.2⟩

def H := 8 * Real.exp 36
lemma Hp : 0 < H := by unfold H; positivity

variable {K R β M : ℝ}

def glue (D : Mosaic n K R β) (f : Y → Y → ℂ) (y : Y) :=
  (D.w y : ℂ) * f (D.c y) y

lemma glue_bm (D : Mosaic n K R β) {f : Y → Y → ℂ} (hf : ∀ a, BddM (f a))
    (hb : ∀ a y, ‖f a y‖ ≤ M) : BddM (glue D f) := by
  refine ⟨(Complex.continuous_ofReal.comp D.wc).measurable.mul
    (meas_patch D.cm D.cs (fun a => (hf a).1)),M,fun y => ?_⟩
  rw [glue,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (D.wb y).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (D.wb y).2).trans (hb _ _)

lemma glue_lip (D : Mosaic n K R β) (hK : 1 ≤ K) (hM : 0 ≤ M)
    {f : Y → Y → ℂ} (hb : ∀ a y, ‖f a y‖ ≤ M) (y z : Y) :
    ‖glue D f z - (D.w y : ℂ)*f (D.c y) z‖ ≤ (scaled n y z / K)*(2*M) := by
  have hk : 0 < K := by linarith
  have hr := scaled_nn n y z
  by_cases e : D.c z = D.c y
  · have h := D.lip z y
    rw [sc] at h
    have hl : |D.w z - D.w y| ≤ scaled n y z / K :=
      abs_le.mpr ⟨by linarith [D.lip y z],by linarith⟩
    rw [glue,e,← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hl ((hb _ _).trans (by linarith)) (norm_nonneg _) (by positivity)
  · apply (norm_sub_le _ _).trans
    have hz := D.diff z y e
    rw [sc] at hz
    rw [glue,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (D.wb z).1,abs_of_nonneg (D.wb y).1]
    linarith only [mul_le_mul hz (hb (D.c z) z) (norm_nonneg _) (by positivity),
      mul_le_mul (D.diff y z (Ne.symm e)) (hb (D.c y) z) (norm_nonneg _) (by positivity)]

lemma first_moment (hK : 1 ≤ K) (n : ℕ) (y z : Y) :
    ‖ker n y z‖ * (scaled n y z / K) ≤ gauss n y z * (Real.exp 36/K) := by
  have hk : 0 < K := by linarith
  have ht := scaled_nn n y z
  have h : scaled n y z * Real.exp (-scaled n y z ^ 2 / 8) ≤
      Real.exp 36 * Real.exp (-scaled n y z ^ 2 / 16) := by
    refine (mul_le_mul_of_nonneg_right
      (show scaled n y z ≤ Real.exp (scaled n y z) by linarith [Real.add_one_le_exp (scaled n y z)])
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    nlinarith [sq_nonneg (scaled n y z-8)]
  refine (mul_le_mul_of_nonneg_right (decay n y z) (by positivity)).trans ?_
  unfold gauss
  field_simp
  simpa [neg_div,mul_comm] using h


theorem glue_error (D : Mosaic n K R β) (hn : 1 ≤ n) (hK : 1 ≤ K) (hM : 0 ≤ M)
    {f : Y → Y → ℂ} (hf : ∀ a, BddM (f a)) (hb : ∀ a y, ‖f a y‖ ≤ M)
    (hr : ∀ a y, proj n (f a) y = f a y) (y : Y) :
    ‖proj n (glue D f) y - glue D f y‖ ≤ H/K * (2*M) := by
  have he : glue D f y = (D.w y : ℂ)*proj n (f (D.c y)) y := by rw [hr]; rfl
  rw [he,proj,proj,← integral_const_mul,← integral_sub
    (mul_i (ker_bdd n y) (glue_bm D hf hb)) ((mul_i (ker_bdd n y) (hf _)).const_mul _)]
  have hk : 0 < K := by linarith
  refine (norm_integral_le_of_norm_le ((ci (gauss_cont n y)).mul_const (Real.exp 36/K*(2*M)))
    (.of_forall fun z => ?_)).trans ?_
  · rw [mul_left_comm (D.w y : ℂ),← mul_sub,norm_mul]
    apply (mul_le_mul_of_nonneg_left (glue_lip D hK hM hb y z) (norm_nonneg _)).trans
    rw [← mul_assoc,← mul_assoc (gauss n y z)]
    exact mul_le_mul_of_nonneg_right (first_moment hK _ _ _) (by positivity)
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right (gauss_mass hn y) (by positivity)).trans_eq
    (by unfold H; ring)

def aa (z y : Y) : ℂ := (lift y).1 * conj (lift z).1 + (lift y).2 * conj (lift z).2
lemma aa_sq (z y : Y) : ‖aa z y‖^2 = 1 - (dist z y / 2)^2 := by
  rw [aa, dot_lift,dot_comm,dot_dist]
  ring
lemma factor_any (a b : ℂ) : ∃ (c : ℝ) (x : Y), ∀ y : Y,
    ‖a * (lift y).1 + b * (lift y).2‖ = c * dist y x := by
  by_cases h : a ≠ 0 ∨ b ≠ 0
  · exact linear_factor a b h
  push Not at h
  exact ⟨0,north,by simp [h.1,h.2]⟩


end GLim.Perturbation
end
