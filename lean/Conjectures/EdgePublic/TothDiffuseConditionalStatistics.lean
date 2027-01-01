import Mathlib

open Filter Topology

namespace TothSep

abbrev Z (d l : ℕ) := Fin d → ZMod (l+3)

def Sep (d : ℕ) (z y : ∀ l, Z d l) : Prop := ∀ a : Fin d → ℤ,
  ∀ᶠ l in atTop, y l ≠ (fun i => z l i + (a i : ZMod (l+3)))

private theorem weighted_triangle {I : Type} [Fintype I] (p f : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (c : ℝ) :
    |(∑ i, p i * f i) - c| ≤ ∑ i, p i * |f i - c| := by
  have ht : (∑ i, p i * f i) - c = ∑ i, p i * (f i - c) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  rw [ht]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [abs_mul,abs_of_nonneg (hp i)])

private theorem weighted_split {I : Type} [Fintype I] (p f : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (s : Finset I) (c a b δ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : ∑ i ∈ s, p i ≤ δ)
    (hnear : ∀ i, |f i - c| ≤ b) (hfar : ∀ i ∉ s, |f i - c| ≤ a) :
    |(∑ i, p i * f i) - c| ≤ a + δ * b := by
  classical
  refine (weighted_triangle p f hp hsum c).trans ?_
  calc
    _ ≤ ∑ i, (p i * a + if i ∈ s then p i * b else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split
      · exact (mul_le_mul_of_nonneg_left (hnear i) (hp i)).trans
          (le_add_of_nonneg_left (mul_nonneg (hp i) ha))
      · rename_i hi
        rw [add_zero]
        exact mul_le_mul_of_nonneg_left (hfar i hi) (hp i)
    _ = a + (∑ i ∈ s, p i) * b := by
      rw [Finset.sum_add_distrib,Finset.sum_ite_mem_eq,← Finset.sum_mul,
        ← Finset.sum_mul,hsum,one_mul]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hs hb) _

private theorem avoidance (d : ℕ) (p : ∀ l, Z d l → ℝ)
    (hatom : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ z, p l z < ε)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ S : ∀ l, Z d l → Finset (Z d l),
      (∀ l z, ∑ y ∈ S l z, p l y ≤ δ) ∧
      ∀ z y : ∀ l, Z d l, (∀ l, y l ∉ S l (z l)) → Sep d z y := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat (Fin d → ℤ)
  let near (l n : ℕ) (z : Z d l) : Finset (Z d l) :=
    (Finset.range n).image (fun j i => z i + (e j i : ZMod (l+3)))
  let ok (l n : ℕ) := ∀ z : Z d l, ∑ y ∈ near l n z, p l y ≤ δ
  have first (l : ℕ) : ok l 0 := by
    intro z
    simpa [near] using hδ.le
  have grows (n : ℕ) : ∀ᶠ l in atTop, ok l n := by
    have heps : 0 < δ / ((n : ℝ) + 1) := by positivity
    filter_upwards [hatom _ heps] with l hl
    intro z
    have hcard : (near l n z).card ≤ n :=
      Finset.card_image_le.trans (le_of_eq (Finset.card_range n))
    calc
      _ ≤ ∑ _y ∈ near l n z, δ / ((n : ℝ) + 1) :=
        Finset.sum_le_sum fun y _ => (hl y).le
      _ = ((near l n z).card : ℝ) * (δ / ((n : ℝ) + 1)) := by
        rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 1) * (δ / ((n : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_right _ heps.le
        exact (show ((near l n z).card : ℝ) ≤ n by exact_mod_cast hcard).trans
          (le_add_of_nonneg_right zero_le_one)
      _ = δ := mul_div_cancel₀ _ (by positivity)
  let size (l : ℕ) := Nat.findGreatest (ok l) l
  refine ⟨fun l => near l (size l), fun l => Nat.findGreatest_spec (Nat.zero_le l) (first l),?_⟩
  intro z y hy a
  obtain ⟨j,rfl⟩ := he a
  filter_upwards [grows (j+1), eventually_ge_atTop (j+1)] with l hl hle
  intro h
  have hj : j < size l := Nat.le_findGreatest hle hl
  exact hy l (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,h.symm⟩)

private theorem max_pair (d l : ℕ) (p : Z d l → ℝ) (hsum : ∑ z, p z = 1)
    (s : Z d l → Finset (Z d l)) (δ : ℝ) (hδ : δ < 1)
    (hs : ∀ z, ∑ y ∈ s z, p y ≤ δ) (f : Z d l → Z d l → ℝ) (c : ℝ) :
    ∃ z y, y ∉ s z ∧ ∀ u v, v ∉ s u → |f u v - c| ≤ |f z y - c| := by
  classical
  have h : ∃ y, y ∉ s 0 := by
    by_contra! hn
    have eq : s 0 = Finset.univ := Finset.eq_univ_of_forall hn
    have he := hs 0
    rw [eq,hsum] at he
    exact hδ.not_ge he
  obtain ⟨y,hy⟩ := h
  let W := Finset.univ.filter (fun w : Z d l × Z d l => w.2 ∉ s w.1)
  have hw : W.Nonempty :=
    ⟨(0,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩⟩
  obtain ⟨⟨z,v⟩,hz,hmax⟩ := Finset.exists_max_image W (fun w => |f w.1 w.2 - c|) hw
  exact ⟨z,v,(Finset.mem_filter.mp hz).2,fun i j hj =>
    hmax (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩

theorem pair_limit (d : ℕ) (p : ∀ l, Z d l → ℝ)
    (hp : ∀ l z, 0 ≤ p l z) (hsum : ∀ l, ∑ z, p l z = 1)
    (hatom : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ z, p l z < ε)
    (f : ∀ l, Z d l → Z d l → ℝ) (c C : ℝ) (hb : ∀ l z y, |f l z y| ≤ C)
    (hsep : ∀ z y, Sep d z y → Tendsto (fun l => f l (z l) (y l)) atTop (𝓝 c)) :
    Tendsto (fun l => ∑ z, p l z * ∑ y, p l y * f l z y) atTop (𝓝 c) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  let b := |C| + |c| + 1
  have hbp : 0 < b := by unfold b; positivity
  let δ := min (1/2) (ε / 2 / b)
  have hδp : 0 < δ := by unfold δ; positivity
  have hδ : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hsmall : δ * b ≤ ε / 2 := (le_div_iff₀ hbp).mp (min_le_right _ _)
  obtain ⟨S,hs,hescape⟩ := avoidance d p hatom δ hδp
  choose z y hy hm using fun l => max_pair d l (p l) (hsum l) (S l) δ hδ (hs l) (f l) c
  have hl := (Metric.tendsto_nhds.mp (hsep z y (hescape z y hy))) (ε/2) (half_pos hε)
  filter_upwards [hl] with l hfar
  rw [Real.dist_eq] at hfar ⊢
  refine (weighted_triangle (p l) (fun u => ∑ v, p l v * f l u v) (hp l) (hsum l) c).trans_lt ?_
  calc
    _ ≤ ∑ u, p l u * (|f l (z l) (y l) - c| + δ * b) := by
      apply Finset.sum_le_sum
      intro u _
      apply mul_le_mul_of_nonneg_left _ (hp l u)
      refine weighted_split _ _ (hp l) (hsum l) (S l u) c _ _ _ (abs_nonneg _) hbp.le
        (hs l u) ?_ (hm l u)
      intro v
      exact (abs_sub _ _).trans (by unfold b; linarith [hb l u v,le_abs_self C])
    _ = |f l (z l) (y l) - c| + δ * b := by rw [← Finset.sum_mul,hsum,one_mul]
    _ < ε := by linarith


end TothSep

namespace TothMom
open MeasureTheory Filter
noncomputable section
abbrev X := ℕ → ℝ
abbrev Z (d l : ℕ) := Fin d → ZMod (l+3)
abbrev BC (h : X → ℝ) := Continuous h ∧ ∃ b : ℝ, ∀ p, |h p| ≤ b
abbrev limit (f : ℕ → ℝ) (c : ℝ) := Tendsto f atTop (nhds c)
abbrev sep {d : ℕ} (z y : ∀ l, Z d l) := ∀ a : Fin d → ℤ,
    ∀ᶠ l in atTop, y l ≠ (fun i => z l i + (a i : ZMod (l+3)))
variable {d m : ℕ} {η M : ℝ} {Ω Θ : Type} [MeasurableSpace Ω] [MeasurableSpace Θ]
  {μ : Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {x : ℕ → Ω → X} {P : Θ → X}
  {g : ∀ l, Z d l → Ω → Fin m → ℝ} {G : X → Fin m → ℝ}
  {p : ∀ l, Z d l → ℝ}

def Discrete (p : ∀ l, Z d l → ℝ) : Prop :=
  ∀ (f : ∀ l, Z d l → Z d l → ℝ) (B c : ℝ), (∀ l z y, |f l z y| ≤ B) →
    (∀ z y, sep z y → limit (fun l => f l (z l) (y l)) c) →
    limit (fun l => ∑ z, p l z * ∑ y, p l y * f l z y) c

lemma average {I : Type} [Fintype I] (q : I → ℝ) (f : I → Ω → ℝ)
    (hf : ∀ i, Integrable (f i) μ) :
    (∫ w, ∑ i, q i * f i w ∂μ) = ∑ i, q i * ∫ w, f i w ∂μ := by
  rw [integral_finsetSum Finset.univ (f:=fun i w => q i * f i w)
    (fun i _ => (hf i).const_mul (q i))]
  simp only [integral_const_mul]

lemma bounded {f : Ω → ℝ} {b : ℝ} (hf : Measurable f) (hb : ∀ w, |f w| ≤ b) :
    Integrable f μ ∧ |∫ w, f w ∂μ| ≤ b := by
  have ha : ∀ᵐ w ∂μ, ‖f w‖ ≤ b := Eventually.of_forall (fun w => by simpa using hb w)
  exact ⟨Integrable.of_bound hf.aestronglyMeasurable _ ha,
    by simpa using norm_integral_le_of_norm_le_const ha⟩

lemma moments
    (hxm : ∀ l, Measurable (x l)) (hgm : ∀ l z, Measurable (g l z))
    (hg : ∀ l z w j, |g l z w j| ≤ M) (hM : 0 < M)
    (h1 : ∀ h, BC h → ∀ j : Fin m, ∀ z : ∀ l, Z d l,
      limit (fun l => ∫ w, h (x l w) * g l (z l) w j ∂μ)
        (∫ t, h (fun i => η * P t i) * G (P t) j ∂ν))
    (h2 : ∀ h, BC h → ∀ j : Fin m, ∀ z y : ∀ l, Z d l, sep z y →
      limit (fun l => ∫ w, h (x l w) * g l (z l) w j * g l (y l) w j ∂μ)
        (∫ t, h (fun i => η * P t i) * G (P t) j ^ 2 ∂ν))
    (hp : ∀ l, ∑ z, p l z = 1) (disc : Discrete p) :
    ∀ h, BC h → ∀ j : Fin m, ∀ k : ℕ, (k = 1 ∨ k = 2) →
      limit (fun l => ∫ w, h (x l w) * (∑ z, p l z * g l z w j)^k ∂μ)
        (∫ t, h (fun i => η * P t i) * (G (P t) j)^k ∂ν) := by
  intro h hh j k hk
  obtain ⟨b,hb⟩ := hh.2
  have hbn := (abs_nonneg _).trans (hb 0)
  have fg (l : ℕ) (z : Z d l) : Measurable (fun w => g l z w j) :=
    (measurable_pi_apply j).comp (hgm l z)
  have fh (l : ℕ) : Measurable (fun w => h (x l w)) := hh.1.measurable.comp (hxm l)
  let u := fun (l : ℕ) (z : Z d l) (w : Ω) => h (x l w) * g l z w j
  have hu (l : ℕ) (z : Z d l) (w : Ω) : |u l z w| ≤ b*M := by
    rw [show u l z w = h (x l w) * g l z w j from rfl,abs_mul]
    exact mul_le_mul (hb _) (hg _ _ _ _) (abs_nonneg _) hbn
  rcases hk with rfl|rfl
  · simp only [pow_one]
    have hbu (l : ℕ) (z : Z d l) := bounded (μ:=μ) ((fh l).mul (fg l z)) (hu l z)
    have hd := disc (fun l z _ => ∫ w, u l z w ∂μ) (b*M) _
      (fun l z _ => (hbu l z).2) (fun z _ _ => h1 h hh j z)
    have he (l : ℕ) : (∫ w, h (x l w) * (∑ z, p l z * g l z w j) ∂μ) =
        ∑ z, p l z * ∑ y, p l y * (∫ w, u l z w ∂μ) := by
      simp only [← Finset.sum_mul,hp,one_mul]
      rw [← average (p l) (u l) (fun z => (hbu l z).1)]
      apply integral_congr_ae
      filter_upwards with w
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by unfold u; ring
    simp_rw [he]
    exact hd
  · let v := fun (l : ℕ) (z y : Z d l) (w : Ω) => u l z w * g l y w j
    have hv (l : ℕ) (z y : Z d l) (w : Ω) : |v l z y w| ≤ b*M*M := by
      rw [show v l z y w = u l z w * g l y w j from rfl,abs_mul]
      exact mul_le_mul (hu l z w) (hg _ _ _ _) (abs_nonneg _) (mul_nonneg hbn hM.le)
    have hbv (l : ℕ) (z y : Z d l) :=
      bounded (μ:=μ) (((fh l).mul (fg l z)).mul (fg l y)) (hv l z y)
    have hd := disc (fun l z y => ∫ w, v l z y w ∂μ) (b*M*M) _
      (fun l z y => (hbv l z y).2) (fun z y hzy => h2 h hh j z y hzy)
    have he (l : ℕ) : (∫ w, h (x l w) * (∑ z, p l z * g l z w j)^2 ∂μ) =
        ∑ z, p l z * ∑ y, p l y * (∫ w, v l z y w ∂μ) := by
      have hsum (z : Z d l) : Integrable (fun w => ∑ y, p l y * v l z y w) μ :=
        integrable_finsetSum Finset.univ fun y _ => (hbv l z y).1.const_mul (p l y)
      have hav (z : Z d l) := average (μ:=μ) (p l) (v l z) (fun y => (hbv l z y).1)
      simp_rw [← hav]
      rw [← average (μ:=μ) (p l) (fun z w => ∑ y, p l y * v l z y w) hsum]
      apply integral_congr_ae
      filter_upwards with w
      rw [sq,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by unfold v u; ring
    simp_rw [he]
    exact hd


end
end TothMom

namespace TothLift
open MeasureTheory Filter Topology
noncomputable section
abbrev X := ℕ → ℝ
abbrev A (m : ℕ) := Fin m → ℝ
variable {m : ℕ} {M : ℝ}

def err (y z : A m) := ∑ i, (y i - z i)^2

theorem uniform_bound {F : X × A m → ℝ} (hc : Continuous F)
    {B : ℝ} (hb : ∀ q, |F q| ≤ B) {e : ℝ} (he : 0 < e) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : X) (y z : A m), (∀ i, x i ∈ Set.Icc (0:ℝ) 1) →
      (∀ j, |y j| ≤ M) → |F (x,y) - F (x,z)| ≤ e + C * err y z := by
  let S := Set.Icc (0:X) (fun _ => (1:ℝ))
  let T := Set.Icc (fun _ : Fin m => -M) (fun _ => M)
  let D := {p : (X × A m) × A m | |F p.1 - F (p.1.1,p.1.2 + p.2)| < e}
  have hD : IsOpen D := by
    apply isOpen_lt _ continuous_const
    exact ((hc.comp continuous_fst).sub (hc.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.add continuous_snd)))).abs
  have hs : IsCompact (S ×ˢ T) := isCompact_Icc.prod isCompact_Icc
  have hsub : (S ×ˢ T) ×ˢ ({0} : Set (A m)) ⊆ D := by
    rintro ⟨⟨x,y⟩,u⟩ ⟨_,hu⟩
    change u = 0 at hu
    simpa [D,hu] using he
  obtain ⟨U,V,_,hV,hu,hv,huv⟩ := generalized_tube_lemma hs isCompact_singleton hD hsub
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hV 0 (hv (by simp))
  have hb0 : 0 ≤ B := (abs_nonneg _).trans (hb (0,0))
  refine ⟨(2*B+1)/δ^2,by positivity,?_⟩
  intro x y z hx hy
  have hn : 0 ≤ err y z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases h : ‖z-y‖ < δ
  · have hp : (x,y) ∈ S ×ˢ T := by
      exact ⟨⟨fun i => (hx i).1,fun i => (hx i).2⟩,
        ⟨fun j => (abs_le.mp (hy j)).1,fun j => (abs_le.mp (hy j)).2⟩⟩
    have hm : z-y ∈ V := hball (by simpa [Metric.mem_ball] using h)
    have H := huv (show ((x,y),z-y) ∈ U ×ˢ V from ⟨hu hp,hm⟩)
    change |F (x,y) - F (x,y+(z-y))| < e at H
    rw [add_sub_cancel] at H
    exact H.le.trans (le_add_of_nonneg_right (by positivity))
  have hd : δ^2 ≤ err y z := by
    have ha : ‖z-y‖ ≤ Real.sqrt (err y z) := by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
      intro i
      rw [Pi.sub_apply,Real.norm_eq_abs,abs_sub_comm]
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      exact Finset.single_le_sum (f := fun j => (y j - z j)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact (Real.le_sqrt hδ.le hn).mp ((not_lt.mp h).trans ha)
  have hbig : 2*B+1 ≤ (2*B+1)/δ^2 * err y z := by
    calc
      _ = (2*B+1)/δ^2 * δ^2 := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  linarith [abs_sub (F (x,y)) (F (x,z)),hb (x,y),hb (x,z)]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem approx (R : Ω → X) (hm : Measurable R) (V : X → A m)
    (hv : Measurable V) (hM : 0 < M) (hb : ∀ x i, |V x i| ≤ M)
    {e : ℝ} (he : 0 < e) :
    ∃ H : BoundedContinuousFunction X (A m), (∫ t, ‖V (R t) - H (R t)‖ ^ 2 ∂μ) ≤ e := by
  have hlp : MemLp V (ENNReal.ofReal 2) (μ.map R) :=
    MemLp.of_bound hv.aestronglyMeasurable M (Eventually.of_forall fun x =>
      (pi_norm_le_iff_of_nonneg hM.le).mpr fun j => by simpa using hb x j)
  obtain ⟨H,hH,_⟩ := hlp.exists_boundedContinuous_integral_rpow_sub_le (by norm_num : (0 : ℝ) < 2) he
  have hmeas : Measurable (fun p => ‖V p - H p‖ ^ 2) :=
    ((hv.sub H.continuous.measurable).norm.pow_const _)
  refine ⟨H,?_⟩
  rw [← integral_map hm.aemeasurable hmeas.aestronglyMeasurable]
  simpa only [Real.rpow_two] using hH



end
end TothLift


namespace TothLift
open MeasureTheory Filter Topology
noncomputable section
variable {Ω Θ : Type} [MeasurableSpace Ω] [MeasurableSpace Θ]
  {μ : Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {m : ℕ} {M : ℝ} {R : Ω → X} {V : Ω → A m}

theorem bint {f : Ω → ℝ} (hm : Measurable f) {C : ℝ} (b : ∀ t, |f t| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable C <| Eventually.of_forall
    (fun t => by rw [Real.norm_eq_abs]; exact b t)

theorem bc_coord (H : BoundedContinuousFunction X (A m)) (j : Fin m) (p : X) : |H p j| ≤ ‖H‖ :=
  (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm (H p) j).trans (H.norm_coe_le_norm p))

theorem parts (hm : Measurable R) (hv : Measurable V) (bv : ∀ t j, |V t j| ≤ M)
    (H : BoundedContinuousFunction X (A m)) (j : Fin m) :
    Integrable (fun t => (V t j - H (R t) j)^2) μ ∧
    (∫ t, (V t j - H (R t) j)^2 ∂μ) =
      (∫ t, V t j ^ 2 ∂μ) - 2 * (∫ t, H (R t) j * V t j ∂μ) +
        (∫ t, H (R t) j ^ 2 ∂μ) := by
  have a : Measurable (fun t => V t j) := (measurable_pi_apply j).comp hv
  have b : Measurable (fun t => H (R t) j) :=
    (measurable_pi_apply j).comp (H.continuous.measurable.comp hm)
  have i1 : Integrable (fun t => V t j ^ 2) μ :=
    bint (a.pow_const _) (C := M^2) (fun t => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bv t j) _)
  have i2 : Integrable (fun t => H (R t) j * V t j) μ :=
    bint (b.mul a) (C := ‖H‖ * M) (fun t => by
      rw [abs_mul]; exact mul_le_mul (bc_coord H j _) (bv t j) (abs_nonneg _) (norm_nonneg _))
  have i3 : Integrable (fun t => H (R t) j ^ 2) μ :=
    bint (b.pow_const _) (C := ‖H‖^2) (fun t => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bc_coord H j _) _)
  have eq : (fun t => (V t j - H (R t) j)^2) =
      fun t => (V t j)^2 - 2 * (H (R t) j * V t j) + H (R t) j ^ 2 := by
    funext t; ring
  rw [eq]
  have i : Integrable (fun t => V t j ^ 2 - 2 * (H (R t) j * V t j)) μ := i1.sub (i2.const_mul 2)
  exact ⟨i.add i3,by
    rw [integral_add i i3,integral_sub i1 (i2.const_mul 2),integral_const_mul]⟩

theorem err_int (hm : Measurable R) (hv : Measurable V) (bv : ∀ t j, |V t j| ≤ M)
    (H : BoundedContinuousFunction X (A m)) :
    Integrable (fun t => err (V t) (H (R t))) μ ∧
    (∫ t, err (V t) (H (R t)) ∂μ) =
      ∑ j, ((∫ t, V t j ^ 2 ∂μ) - 2 * (∫ t, H (R t) j * V t j ∂μ) +
        (∫ t, H (R t) j ^ 2 ∂μ)) := by
  have i := fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) => (parts (μ := μ) hm hv bv H j).1
  unfold err
  refine ⟨integrable_finsetSum _ i,?_⟩
  rw [integral_finsetSum _ i]
  exact Finset.sum_congr rfl fun j _ => (parts hm hv bv H j).2

theorem est (hm : Measurable R) (hv : Measurable V) (bv : ∀ t j, |V t j| ≤ M)
    (br : ∀ t i, R t i ∈ Set.Icc (0:ℝ) 1)
    (H : BoundedContinuousFunction X (A m)) {F : X × A m → ℝ} (hc : Continuous F)
    {B : ℝ} (hb : ∀ q, |F q| ≤ B) {e C : ℝ}
    (bd : ∀ (x : X) (y z : A m), (∀ i, x i ∈ Set.Icc (0:ℝ) 1) →
      (∀ j, |y j| ≤ M) → |F (x,y) - F (x,z)| ≤ e + C * err y z) :
    |(∫ t, F (R t,V t) ∂μ) - ∫ t, F (R t,H (R t)) ∂μ| ≤
      e + C * (∫ t, err (V t) (H (R t)) ∂μ) := by
  have i : Integrable (fun t => F (R t,V t)) μ :=
    bint (hc.measurable.comp (hm.prodMk hv)) (C := B) fun t => hb _
  have j : Integrable (fun t => F (R t,H (R t))) μ :=
    bint (hc.measurable.comp (hm.prodMk (H.continuous.measurable.comp hm))) (C := B) fun t => hb _
  have ie := (err_int (μ := μ) hm hv bv H).1
  rw [← integral_sub i j,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have up : Integrable (fun t => e + C * err (V t) (H (R t))) μ := (integrable_const e).add (ie.const_mul C)
  have r := integral_mono (i.sub j).norm up
    (fun t => by simpa only [Pi.sub_apply,Real.norm_eq_abs] using bd (R t) (V t) (H (R t)) (br t) (bv t))
  rw [integral_add (integrable_const e) (ie.const_mul C),integral_const_mul] at r
  simp only [Pi.sub_apply,integral_const,probReal_univ,one_smul] at r
  exact r

end
end TothLift


namespace TothLift
open MeasureTheory Filter Topology
noncomputable section
variable {Ω Θ : Type} [MeasurableSpace Ω] [MeasurableSpace Θ]
  {μ : Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {m : ℕ} {M : ℝ} {x : ℕ → Ω → X} {Y : ℕ → Ω → A m}
  {R : Θ → X} {V : Θ → A m}

def BC (h : X → ℝ) := Continuous h ∧ ∃ b : ℝ, ∀ p, |h p| ≤ b

theorem errors (hx : ∀ l, Measurable (x l)) (hy : ∀ l, Measurable (Y l))
    (hr : Measurable R) (hv : Measurable V)
    (by' : ∀ l t j, |Y l t j| ≤ M) (bv : ∀ t j, |V t j| ≤ M)
    (h0 : ∀ h, BC h → Tendsto (fun l => ∫ t, h (x l t) ∂μ) atTop (𝓝 (∫ t, h (R t) ∂ν)))
    (hm : ∀ h, BC h → ∀ j : Fin m, ∀ k : ℕ, k = 1 ∨ k = 2 →
      Tendsto (fun l => ∫ t, h (x l t) * (Y l t j)^k ∂μ)
        atTop (𝓝 (∫ t, h (R t) * (V t j)^k ∂ν)))
    (H : BoundedContinuousFunction X (A m)) :
    Tendsto (fun l => ∫ t, err (Y l t) (H (x l t)) ∂μ)
      atTop (𝓝 (∫ t, err (V t) (H (R t)) ∂ν)) := by
  simp_rw [(err_int hr hv bv H (μ := ν)).2]
  have he := fun l => (err_int (hx l) (hy l) (by' l) H (μ := μ)).2
  simp_rw [he]
  apply tendsto_finsetSum
  intro j _
  have h1 := hm (fun _ => 1) ⟨continuous_const,1,by simp⟩ j 2 (Or.inr rfl)
  have hc : Continuous (fun p => H p j) := (continuous_apply j).comp H.continuous
  have h2 := hm (fun p => H p j) ⟨hc,‖H‖,bc_coord H j⟩ j 1 (Or.inl rfl)
  have h3 := h0 (fun p => H p j ^ 2) ⟨hc.pow 2,‖H‖^2,fun p => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bc_coord H j _) _⟩
  simp only [one_mul] at h1
  simp only [pow_one] at h2
  exact (h1.sub (h2.const_mul 2)).add h3

theorem small (hr : Measurable R) {W : X → A m} (hw : Measurable W)
    (hM : 0 < M) (bw : ∀ t j, |W t j| ≤ M) {e : ℝ} (he : 0 < e) :
    ∃ H : BoundedContinuousFunction X (A m),
      (∫ t, err (W (R t)) (H (R t)) ∂ν) < e := by
  let b : ℝ := e / (m + 1 : ℝ)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨H,hH⟩ := approx (μ := ν) R hr W hw hM bw hb
  have hm : Measurable (fun t => W (R t)) := hw.comp hr
  have bv : ∀ t j, |W (R t) j| ≤ M := fun t => bw _
  have ii := fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) => (parts (μ := ν) hr hm bv H j).1
  have hh : Integrable (fun t => ‖W (R t) - H (R t)‖ ^ 2) ν := by
    have hi : Measurable (fun t => ‖W (R t) - H (R t)‖ ^ 2) :=
      (hm.sub (H.continuous.measurable.comp hr)).norm.pow_const _
    refine bint hi (C := (M+‖H‖)^2) ?_
    intro t
    rw [abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_sub_le _ _).trans (add_le_add ?_ (H.norm_coe_le_norm _))
    exact (pi_norm_le_iff_of_nonneg hM.le).mpr (fun j => by simpa using bw (R t) j)
  refine ⟨H,?_⟩
  unfold err
  rw [integral_finsetSum _ ii]
  calc
    _ ≤ ∑ _j : Fin m, b := by
      refine Finset.sum_le_sum fun j hj => le_trans (integral_mono (ii j hj) hh ?_) hH
      intro t
      have hu := norm_le_pi_norm (W (R t) - H (R t)) j
      rw [Pi.sub_apply, Real.norm_eq_abs] at hu
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2
    _ = m * b := by simp
    _ < e := by
      have eq : b * (m + 1 : ℝ) = e := div_mul_cancel₀ _ (by positivity)
      nlinarith

set_option maxHeartbeats 800000 in
theorem joint (hx : ∀ l, Measurable (x l)) (hy : ∀ l, Measurable (Y l))
    (hr : Measurable R) (W : X → A m) (hw : Measurable W) (hM : 0 < M)
    (bx : ∀ l t i, x l t i ∈ Set.Icc (0:ℝ) 1) (br : ∀ t i, R t i ∈ Set.Icc (0:ℝ) 1)
    (by' : ∀ l t j, |Y l t j| ≤ M) (bw : ∀ t j, |W t j| ≤ M)
    (h0 : ∀ h, BC h → Tendsto (fun l => ∫ t, h (x l t) ∂μ) atTop (𝓝 (∫ t, h (R t) ∂ν)))
    (hm : ∀ h, BC h → ∀ j : Fin m, ∀ k : ℕ, k = 1 ∨ k = 2 →
      Tendsto (fun l => ∫ t, h (x l t) * (Y l t j)^k ∂μ)
        atTop (𝓝 (∫ t, h (R t) * (W (R t) j)^k ∂ν))) :
    ∀ F : X × A m → ℝ, Continuous F → (∃ b, ∀ q, |F q| ≤ b) →
      Tendsto (fun l => ∫ w, F (x l w, Y l w) ∂μ)
        atTop (𝓝 (∫ t, F (R t, W (R t)) ∂ν)) := by
  rintro F hc ⟨B,hB⟩
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  have hε : 0 < ε/6 := by positivity
  obtain ⟨C,hC,hU⟩ := uniform_bound hc hB hε M
  obtain ⟨H,hH⟩ := small (ν := ν) hr hw hM bw (show 0 < (ε/6)/C by positivity)
  have hv : Measurable (fun t => W (R t)) := hw.comp hr
  have bv := fun t => bw (R t)
  have hlim := errors hx hy hr hv by' bv h0 hm H
  have hnear := hlim.eventually (gt_mem_nhds hH)
  have ha := h0 (fun p => F (p,H p)) ⟨hc.comp (continuous_id.prodMk H.continuous),B,fun p => hB _⟩
  filter_upwards [hnear, Metric.tendsto_nhds.mp ha (ε/6) hε] with l hnow hclose
  have ha1 := abs_le.mp (est (μ := μ) (hx l) (hy l) (by' l) (bx l) H hc hB hU)
  have ha2 := abs_le.mp (est (μ := ν) hr hv bv br H hc hB hU)
  have hnow' := (lt_div_iff₀ hC).mp hnow
  have hH' := (lt_div_iff₀ hC).mp hH
  rw [Real.dist_eq,abs_lt] at hclose ⊢
  constructor <;> linarith


end
end TothLift

namespace TothAE
open MeasureTheory Filter Topology
noncomputable section

variable {Ω Θ : Type} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {μ : Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Use the closed complement of an interior sublevel set.  This avoids requiring
    continuity away from the support of the limiting law. -/
lemma small_loss {E : Type} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    {u : ℕ → Ω → E} {v : Θ → E}
    (hu : ∀ l, Measurable (u l)) (hv : Measurable v)
    (hw : ∀ F : E → ℝ, Continuous F → (∃ b, ∀ q, |F q| ≤ b) →
      Tendsto (fun l => ∫ w, F (u l w) ∂μ) atTop (𝓝 (∫ t, F (v t) ∂ν)))
    (L : E → ℝ) (C : ℝ) (hn : ∀ l w, 0 ≤ L (u l w))
    (hb : ∀ l w, L (u l w) ≤ C)
    (ha : ∀ᵐ t ∂ν, ContinuousAt L (v t) ∧ L (v t) = 0) :
    Tendsto (fun l => ∫ w, L (u l w) ∂μ) atTop (𝓝 0) := by
  have hdist : TendstoInDistribution (Ω := fun _ : ℕ => Ω) u atTop v (fun _ => μ) ν := by
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto (Ω := fun _ : ℕ => Ω) (μ := fun _ => μ) (μ' := ν) (X := u) (Z := v) (l := atTop) ℝ
      (fun l => (hu l).aemeasurable) hv.aemeasurable).mpr ?_
    intro f
    exact hw f f.continuous ⟨‖f‖,fun q => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm q⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hhalf := half_pos hε
  let B := (interior {q | L q < ε / 2})ᶜ
  have hclosed : IsClosed B := isOpen_interior.isClosed_compl
  have hz : ν.map v B = 0 := by
    rw [Measure.map_apply hv hclosed.measurableSet,measure_eq_zero_iff_ae_notMem]
    filter_upwards [ha] with t ht
    show v t ∉ B
    apply not_not.mpr
    apply mem_interior_iff_mem_nhds.mpr
    exact ht.1.preimage_mem_nhds (gt_mem_nhds (show L (v t) < ε / 2 by rw [ht.2]; exact hhalf))
  have hfront : ν.map v (frontier B) = 0 :=
    measure_mono_null (frontier_subset_closure.trans_eq hclosed.closure_eq) hz
  have hprob : Tendsto (fun l => μ (u l ⁻¹' B)) atTop (𝓝 0) := by
    have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      hdist.tendsto (E := B) hfront
    change Tendsto (fun l => μ.map (u l) B) atTop (𝓝 (ν.map v B)) at h
    rw [hz] at h
    exact Tendsto.congr (fun l => Measure.map_apply (μ := μ) (hu l) hclosed.measurableSet) h
  have hreal : Tendsto (fun l => μ.real (u l ⁻¹' B) * C) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero,zero_mul,Measure.real] using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hprob).mul_const C
  filter_upwards [hreal.eventually_lt_const hhalf] with l hl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (hn l))]
  let D := u l ⁻¹' B
  have hm : MeasurableSet D := (hu l) hclosed.measurableSet
  have hi : Integrable (D.indicator (fun _ => C)) μ := (integrable_const C).indicator hm
  have hle : (∫ w, L (u l w) ∂μ) ≤ ∫ w, ε/2 + D.indicator (fun _ => C) w ∂μ := by
    apply integral_mono_of_nonneg (ae_of_all μ (hn l)) ((integrable_const _).add hi)
    apply ae_of_all
    intro w
    change L (u l w) ≤ ε/2 + D.indicator (fun _ => C) w
    by_cases h : w ∈ D
    · rw [Set.indicator_of_mem h]
      exact (hb l w).trans (le_add_of_nonneg_left hhalf.le)
    · rw [Set.indicator_of_notMem h,add_zero]
      have hx : u l w ∈ interior {q | L q < ε / 2} := not_not.mp h
      exact le_of_lt (interior_subset hx)
  apply lt_of_le_of_lt hle
  rw [integral_add (integrable_const _) hi,integral_indicator_const C hm,integral_const,
    probReal_univ,one_smul,smul_eq_mul]
  change μ.real D * C < ε / 2 at hl
  linarith

theorem finish {m : ℕ} {M : ℝ} {x : ℕ → Ω → (ℕ → ℝ)} {Y : ℕ → Ω → Fin m → ℝ}
    {R : Θ → (ℕ → ℝ)} {V : Θ → Fin m → ℝ}
    (hx : ∀ l, Measurable (x l)) (hY : ∀ l, Measurable (Y l))
    (hR : Measurable R) (hV : Measurable V)
    (bY : ∀ l w j, |Y l w j| ≤ M) (_bV : ∀ t j, |V t j| ≤ M)
    (hlim : ∀ F : (ℕ → ℝ) × (Fin m → ℝ) → ℝ, Continuous F → (∃ b, ∀ q, |F q| ≤ b) →
      Tendsto (fun l => ∫ w, F (x l w, Y l w) ∂μ) atTop (𝓝 (∫ t, F (R t, V t) ∂ν))) :
    ∀ j : Fin m, ∀ H : (ℕ → ℝ) → ℝ, Measurable H → (∃ b, ∀ p, |H p| ≤ b) →
      (∀ᵐ t ∂ν, ContinuousAt H (R t) ∧ V t j = H (R t)) →
      Tendsto (fun l => ∫ w, (Y l w j - H (x l w))^2 ∂μ) atTop (𝓝 0) := by
  rintro j H _ ⟨b,hb⟩ ha
  let L := fun q : (ℕ → ℝ) × (Fin m → ℝ) => (q.2 j - H q.1)^2
  refine small_loss (u := fun l w => (x l w,Y l w)) (v := fun t => (R t,V t))
    (fun l => (hx l).prodMk (hY l)) (hR.prodMk hV) hlim L ((M+b)^2)
    (fun _ _ => sq_nonneg _) ?_ ?_
  · intro l w
    apply sq_le_sq.mpr
    exact (abs_sub _ _).trans ((add_le_add (bY l w j) (hb _)).trans (le_abs_self _))
  · filter_upwards [ha] with t ht
    constructor
    · exact (((continuous_apply j).comp continuous_snd).continuousAt.sub
        (ht.1.comp_of_eq (x := (R t,V t)) continuous_fst.continuousAt rfl)).pow 2
    · simp [L,ht.2]


end
end TothAE

theorem Conjectures.EdgePublic.TothDiffuseConditionalStatistics : (by
  classical
  exact (∀ d m : ℕ, 3 ≤ d →
let X := ℕ → ℝ
let Z := fun l : ℕ => Fin d → ZMod (l+3)
let A := Fin m → ℝ
∀ η M : ℝ, 0 < η → η ≤ 1 → 0 < M →
∀ (Ω Θ : Type) [MeasurableSpace Ω] [MeasurableSpace Θ]
  (μ : MeasureTheory.Measure Ω) (ν : MeasureTheory.Measure Θ)
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
  (x : ℕ → Ω → X) (P : Θ → X)
  (g : ∀ l, Z l → Ω → A) (G : X → A),
(∀ l, Measurable (x l)) → Measurable P →
(∀ l z, Measurable (g l z)) → Measurable G →
(∀ l w i, x l w i ∈ Set.Icc (0:ℝ) 1) → (∀ t i, P t i ∈ Set.Icc (0:ℝ) 1) →
(∀ l z w j, |g l z w j| ≤ M) → (∀ p j, |G p j| ≤ M) →
let rank := fun t i => η * P t i
let sep := fun (z y : ∀ l, Z l) => ∀ a : Fin d → ℤ,
 ∀ᶠ l in Filter.atTop, y l ≠ (fun i => z l i + (a i : ZMod (l+3)))
let limit := fun (f : ℕ → ℝ) (c : ℝ) => Filter.Tendsto f Filter.atTop (nhds c)
let BC := fun (h : X → ℝ) => Continuous h ∧ ∃ b : ℝ, ∀ p, |h p| ≤ b
(∀ h, BC h → limit (fun l => ∫ w, h (x l w) ∂μ) (∫ t, h (rank t) ∂ν)) →
(∀ h, BC h → ∀ j : Fin m, ∀ z : ∀ l, Z l,
 limit (fun l => ∫ w, h (x l w) * g l (z l) w j ∂μ)
  (∫ t, h (rank t) * G (P t) j ∂ν)) →
(∀ h, BC h → ∀ j : Fin m, ∀ z y : ∀ l, Z l, sep z y →
 limit (fun l => ∫ w, h (x l w) * g l (z l) w j * g l (y l) w j ∂μ)
  (∫ t, h (rank t) * G (P t) j ^ 2 ∂ν)) →
∀ p : ∀ l, Z l → ℝ, (∀ l z, 0 ≤ p l z) → (∀ l, ∑ z, p l z = 1) →
(∀ ε : ℝ, 0 < ε → ∀ᶠ l in Filter.atTop, ∀ z, p l z < ε) →
let Y := fun l w j => ∑ z, p l z * g l z w j
(∀ h, BC h → ∀ j : Fin m, ∀ k : ℕ, (k = 1 ∨ k = 2) →
 limit (fun l => ∫ w, h (x l w) * (Y l w j)^k ∂μ)
  (∫ t, h (rank t) * (G (P t) j)^k ∂ν)) ∧
(∀ F : X × A → ℝ, Continuous F → (∃ b, ∀ q, |F q| ≤ b) →
 limit (fun l => ∫ w, F (x l w, Y l w) ∂μ)
  (∫ t, F (rank t, G (P t)) ∂ν)) ∧
(∀ j : Fin m, ∀ H : X → ℝ, Measurable H → (∃ b, ∀ p, |H p| ≤ b) →
 (∀ᵐ t ∂ν, ContinuousAt H (rank t) ∧ G (P t) j = H (rank t)) →
 limit (fun l => ∫ w, (Y l w j - H (x l w))^2 ∂μ) 0))) := by
  classical
  intro d m _hd X Z A η M hη hη1 hM Ω Θ _ _ μ ν _ _ x P g G hx hP hg hG bx bP bg bG
  intro rank sep limit BC h0 h1 h2 p hp hsum hatom Y
  have disc : TothMom.Discrete p :=
    fun f B c hb hs => TothSep.pair_limit d p hp hsum hatom f c B hb hs
  have hm := TothMom.moments (η := η) (P := P) (G := G) (ν := ν) (μ := μ)
    (p := p) (x := x) (g := g) hx hg bg hM h1 h2 hsum disc
  have hy (l : ℕ) : Measurable (Y l) := by
    apply Measurable.of_eval
    intro j
    exact Finset.measurable_fun_sum _ fun z _ => measurable_const.mul
      ((measurable_pi_apply j).comp (hg l z))
  have by' (l : ℕ) (w : Ω) (j : Fin m) : |Y l w j| ≤ M := by
    change |∑ z, p l z * g l z w j| ≤ M
    calc
      _ ≤ ∑ z, |p l z * g l z w j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z, p l z * M := Finset.sum_le_sum fun z _ => by
        rw [abs_mul,abs_of_nonneg (hp l z)]
        exact mul_le_mul_of_nonneg_left (bg l z w j) (hp l z)
      _ = _ := by rw [← Finset.sum_mul,hsum,one_mul]
  have hr : Measurable rank :=
    by
      apply Measurable.of_eval
      intro i
      exact (show Measurable (fun _ : Θ => η) from measurable_const).mul ((measurable_pi_apply i).comp hP)
  have br (t : Θ) (i : ℕ) : rank t i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hη.le (bP t i).1,(mul_le_of_le_one_left (bP t i).1 hη1).trans (bP t i).2⟩
  let W := fun q : ℕ → ℝ => G (fun i => q i / η)
  have hdiv : Measurable (fun q : ℕ → ℝ => fun i => q i / η) := by
    apply Measurable.of_eval
    intro i
    exact (show Measurable (fun q : ℕ → ℝ => q i) from measurable_pi_apply i).div_const η
  have hw : Measurable W := hG.comp hdiv
  have bw (q : ℕ → ℝ) (i : Fin m) : |W q i| ≤ M := bG _ i
  have eq (t : Θ) : W (rank t) = G (P t) := by
    unfold W
    congr 1
    funext i
    exact mul_div_cancel_left₀ _ hη.ne'
  have hl := TothLift.joint (μ := μ) (ν := ν) hx hy hr W hw hM bx br by' bw h0 (by
    simp_rw [eq]
    exact hm)
  simp_rw [eq] at hl
  exact ⟨hm,hl,TothAE.finish (μ := μ) (ν := ν) hx hy hr (hG.comp hP) by' (fun t j => bG _ j) hl⟩
