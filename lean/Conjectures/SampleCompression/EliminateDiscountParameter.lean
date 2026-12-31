import Mathlib

private theorem discSion {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] (S : Set V) (hc : Convex ℝ S)
    (hk : IsCompact S) (E B : V → ℝ) (he : ContinuousOn E S) (hb : ContinuousOn B S)
    (ce : ConcaveOn ℝ S E) (cb : ConcaveOn ℝ S B)
    (h : ∀ L : ℝ, 0 < L → ∃ x ∈ S, 0 ≤ E x + L * B x) :
    ∃ x ∈ S, 0 ≤ E x ∧ 0 ≤ B x := by
  obtain ⟨x0,hx0,_⟩ := h 1 one_pos
  let I := Set.Icc (0 : ℝ) 1
  let f (a : ℝ) (x : V) := a * E x + (1-a) * B x
  have ci : Convex ℝ I := convex_Icc _ _
  have lin (x) : ConvexOn ℝ I (fun a => f a x) := by
    refine ⟨ci, ?_⟩
    intro u _ v _ a b _ _ hab
    simp only [f,smul_eq_mul]
    apply le_of_eq
    linear_combination -B x * hab
  have conc (a) (ha : a ∈ I) : ConcaveOn ℝ S (f a) := by
    refine ⟨hc,?_⟩
    intro u hu v hv t r ht hr htr
    have e := ce.2 hu hv ht hr htr
    have b := cb.2 hu hv ht hr htr
    simp only [f,smul_eq_mul] at e b ⊢
    linarith only [mul_le_mul_of_nonneg_left e ha.1,
      mul_le_mul_of_nonneg_left b (sub_nonneg.mpr ha.2)]
  obtain ⟨a,ha,y,hy,hs⟩ := Sion.exists_isSaddlePointOn (f := f)
    (show I.Nonempty from ⟨0,le_rfl,zero_le_one⟩) ci isCompact_Icc
    (fun x _ => (show Continuous (fun t => f t x) by unfold f; fun_prop).continuousOn.lowerSemicontinuousOn)
    (fun x _ => (lin x).quasiconvexOn) hc ⟨x0,hx0⟩ hk
    (fun t _ => ((continuousOn_const.mul he).add (continuousOn_const.mul hb)).upperSemicontinuousOn)
    (fun t ht => (conc t ht).quasiconcaveOn)
  obtain ⟨M,hM⟩ := hk.bddAbove_image (he.add hb)
  have pos (t : ℝ) (ht : t ∈ I) : 0 ≤ f t y := by
    by_contra! hn
    let δ := -f t y / (|M| + 1)
    have hδ : 0 < δ := div_pos (neg_pos.mpr hn) (by positivity)
    have ha' : 0 < a + δ := add_pos_of_nonneg_of_pos ha.1 hδ
    obtain ⟨x,hx,hp⟩ := h ((1-a+δ)/(a+δ)) (div_pos
      (add_pos_of_nonneg_of_pos (sub_nonneg.mpr ha.2) hδ) ha')
    have hi : 0 ≤ (a+δ)*E x + (1-a+δ)*B x := by
      have H := mul_nonneg ha'.le hp
      rwa [mul_add, ← mul_assoc, mul_div_cancel₀ _ ha'.ne'] at H
    have em : E x + B x ≤ |M| := le_trans (hM (Set.mem_image_of_mem _ hx)) (le_abs_self _)
    have eδ : δ * (|M| + 1) = -f t y := div_mul_cancel₀ _ (by positivity)
    have hh := hs t ht x hx
    change a * E x + (1-a) * B x ≤ f t y at hh
    linarith only [mul_le_mul_of_nonneg_left em hδ.le, hh, eδ, hδ, hi]
  exact ⟨y,hy,by simpa [f] using pos 1 ⟨zero_le_one,le_rfl⟩,
    by simpa [f] using pos 0 ⟨le_rfl,zero_le_one⟩⟩

private theorem ecScalar (a b x y u v : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hxu : u = 0 → x = 0) (hyv : v = 0 → y = 0) :
    a * (Real.negMulLog x + x * Real.log u) + b * (Real.negMulLog y + y * Real.log v) ≤
    Real.negMulLog (a*x + b*y) + (a*x + b*y) * Real.log (a*u + b*v) := by
  have iden (m t : ℝ) (h : m = 0 → t = 0) :
      m * Real.negMulLog (t/m) = Real.negMulLog t + t * Real.log m := by
    by_cases hm : m = 0
    · simp [hm,h hm]
    have e := Real.negMulLog_mul m (t/m)
    rw [mul_div_cancel₀ _ hm] at e
    rw [e,Real.negMulLog_def]
    field_simp
    ring
  have haux (m t : ℝ) (h : m = 0 → t = 0) : m * (t/m) = t := by
    by_cases hm : m = 0
    · simp [hm,h hm]
    exact mul_div_cancel₀ _ hm
  let w := a*u + b*v
  have hw : 0 ≤ w := add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
  have hw' : w = 0 → a*x + b*y = 0 := by
    intro h
    obtain ⟨h1,h2⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)).mp h
    have h3 : a*x = 0 := (mul_eq_zero.mp h1).elim (fun e => by rw [e,zero_mul])
      (fun e => by rw [hxu e,mul_zero])
    have h4 : b*y = 0 := (mul_eq_zero.mp h2).elim (fun e => by rw [e,zero_mul])
      (fun e => by rw [hyv e,mul_zero])
    rw [h3,h4,add_zero]
  rw [← iden u x hxu, ← iden v y hyv, ← iden w _ hw', ← mul_assoc, ← mul_assoc]
  rcases hw.eq_or_lt with h | h
  · obtain ⟨h1,h2⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)).mp h.symm
    rw [h1,h2,← h]
    simp
  have he : a*u/w + b*v/w = 1 := by rw [← add_div, div_self h.ne']
  have hj := Real.concaveOn_negMulLog.2 (show x/u ∈ Set.Ici (0:ℝ) from div_nonneg hx hu)
    (show y/v ∈ Set.Ici (0:ℝ) from div_nonneg hy hv)
    (div_nonneg (mul_nonneg ha hu) hw) (div_nonneg (mul_nonneg hb hv) hw) he
  have eq : a*u/w * (x/u) + b*v/w * (y/v) = (a*x + b*y)/w := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,mul_assoc,mul_assoc b,
      haux u x hxu,haux v y hyv]
  simp only [smul_eq_mul,eq] at hj
  rw [mul_comm w,← div_le_iff₀ h,add_div]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div] at hj
  exact hj

private theorem ecCol {X : Type} [Fintype X] (p : X → ℝ) (hp : ∀ i, 0 ≤ p i)
    (x y : X → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let m := fun z : X → ℝ => ∑ i, p i * z i
    let C := fun z : X → ℝ => (∑ i, p i * Real.negMulLog (z i)) - Real.negMulLog (m z)
    m (a • x + b • y) = a * m x + b * m y ∧
    a * C x + b * C y ≤ C (a • x + b • y) := by
  intro m C
  have he : m (a • x + b • y) = a * m x + b * m y := by
    simp only [m,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hh (z) : C z = ∑ i, p i * (Real.negMulLog (z i) + z i * Real.log (m z)) := by
    simp only [C,mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul]
    change _ - Real.negMulLog (m z) = _ + m z * Real.log (m z)
    simp [Real.negMulLog_def,sub_eq_add_neg]
  refine ⟨he,?_⟩
  rw [hh,hh,hh,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,he]
  apply Finset.sum_le_sum
  intro i _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [mul_left_comm a,mul_left_comm b,← mul_add]
  rcases (hp i).eq_or_lt with h | h
  · simp [← h]
  have h0 (z : X → ℝ) (hz : ∀ i, 0 ≤ z i) (heq : m z = 0) : z i = 0 := by
    have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hp j) (hz j))).mp heq
    exact (mul_eq_zero.mp (ht i (Finset.mem_univ i))).resolve_left h.ne'
  exact mul_le_mul_of_nonneg_left
    (ecScalar a b (x i) (y i) (m x) (m y) ha hb (hx i) (hy i)
      (Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (hx j))
      (Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (hy j)) (h0 x hx) (h0 y hy)) h.le

private theorem ecEnt {X M R : Type} [Fintype X] [Fintype M] [Fintype R]
    (p : X → ℝ) (hp : ∀ i, 0 ≤ p i) (S : Set (X → M → R → ℝ))
    (hc : Convex ℝ S) (hn : ∀ r ∈ S, ∀ i t f, 0 ≤ r i t f) :
    let E := fun r : X → M → R → ℝ =>
      let mass := fun t f => ∑ i, p i * r i t f
      let post := fun t f => mass t f / ∑ j, mass t j
      (∑ i, ∑ t, ∑ f, p i*r i t f*(-Real.log (r i t f))) -
      (∑ i, ∑ t, ∑ f, p i*r i t f*(-Real.log (post t f)))
    ContinuousOn E S ∧ ConcaveOn ℝ S E := by
  classical
  intro E
  let m := fun (r : X → M → R → ℝ) t f => ∑ i, p i * r i t f
  let T := fun r t => ∑ f, m r t f
  let C := fun r t f => (∑ i, p i * Real.negMulLog (r i t f)) - Real.negMulLog (m r t f)
  let F := fun r => ∑ t, ((∑ f, C r t f) + Real.negMulLog (T r t))
  have hm (r) (hr : r ∈ S) (t f) : 0 ≤ m r t f :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hn r hr i t f)
  have ht (r) (hr : r ∈ S) (t) : 0 ≤ T r t := Finset.sum_nonneg fun f _ => hm r hr t f
  have eq (r) (hr : r ∈ S) : E r = F r := by
    let post := fun t f => m r t f / T r t
    change (∑ i, ∑ t, ∑ f, p i*r i t f*(-Real.log (r i t f))) -
      (∑ i, ∑ t, ∑ f, p i*r i t f*(-Real.log (post t f))) = _
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i t => ∑ f, p i*r i t f*(-Real.log (post t f))),
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    have hpost (f) : m r t f * (-Real.log (post t f)) =
        Real.negMulLog (m r t f) + m r t f * Real.log (T r t) := by
      by_cases he : m r t f = 0
      · simp [he]
      have hne : T r t ≠ 0 := by
        intro h
        apply he
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hm r hr t j)).mp h f
          (Finset.mem_univ _)
      rw [show post t f = _ from rfl,Real.log_div he hne,Real.negMulLog_def]
      ring
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i f => p i*r i t f*(-Real.log (post t f)))]
    simp_rw [← Finset.sum_mul]
    change _ - (∑ f, m r t f * (-Real.log (post t f))) = _
    simp_rw [hpost]
    unfold C
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul]
    have heq : (∑ f, ∑ i, p i*r i t f*(-Real.log (r i t f))) =
        ∑ f, ∑ i, p i * Real.negMulLog (r i t f) :=
      Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun i _ => by
        rw [Real.negMulLog_def]
        ring
    rw [heq]
    unfold T
    simp only [Real.negMulLog_def]
    ring
  have hcont : Continuous F := by
    unfold F C T m
    fun_prop
  refine ⟨hcont.continuousOn.congr (fun r hr => eq r hr),hc,?_⟩
  intro x hx y hy a b ha hb hab
  rw [eq x hx,eq y hy,eq _ (hc hx hy ha hb hab)]
  simp only [F,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  have hcol (f : R) :=
    ecCol p hp (fun i => x i t f) (fun i => y i t f)
      (fun i => hn x hx i t f) (fun i => hn y hy i t f) a b ha hb
  have hmass : T (a • x + b • y) t = a*T x t + b*T y t := by
    unfold T
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ => (hcol f).1
  rw [hmass,mul_add,mul_add b,add_add_add_comm]
  apply add_le_add
  · rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun f _ => (hcol f).2
  · exact Real.concaveOn_negMulLog.2 (ht x hx t) (ht y hy t) ha hb hab

private theorem discGibbs {R : Type} [Fintype R] (w q : R → ℝ)
    (hw : ∀ f, 0 ≤ w f) (hq : ∀ f, 0 ≤ q f) (h1 : ∑ f, q f = 1)
    (hs : ∀ f, q f = 0 → w f = 0) :
    (∑ f, w f * (-Real.log (w f / ∑ j, w j))) ≤ ∑ f, w f * (-Real.log (q f)) := by
  let D := ∑ f, w f
  have hd : 0 ≤ D := Finset.sum_nonneg fun f _ => hw f
  suffices (∑ f, (w f * (-Real.log (w f / D)) - w f * (-Real.log (q f)))) ≤
      ∑ f, (q f * D - w f) by
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,h1,one_mul,show ∑ f, w f = D from rfl,sub_self,sub_nonpos] at this
    exact this
  apply Finset.sum_le_sum
  intro f _
  rcases (hw f).eq_or_lt with h|hf
  · rw [← h,zero_mul,zero_mul,sub_zero,sub_zero]
    exact mul_nonneg (hq f) hd
  have hp : 0 < D := hf.trans_le (Finset.single_le_sum (f := w) (fun j _ => hw j) (Finset.mem_univ f))
  have hq' : 0 < q f := (hq f).lt_of_ne (fun h => hf.ne' (hs f h.symm))
  have hd' := div_pos hf hp
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq' hd')) hf.le
  rw [Real.log_div hq'.ne' hd'.ne', mul_sub _ (q f / _) 1, mul_one,
    show w f * (q f / (w f / D)) = q f * D by field_simp] at h
  linarith only [h]

private theorem discountR : (by
  classical
  exact ∀ (Y : Type) [Fintype Y] (H : Set (Y → Bool)) (k : ℕ),
    let X := {S : Finset (Y × Bool) // ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b}
    let M := Finset (Y × Bool)
    let R := Y → Bool
    let A (s : X) (t : M) (f : R) := t ⊆ s.1 ∧ ∀ x b, (x,b) ∈ s.1 → f x = b
    let cost (t : M) := t.card
    let budget (_ : X) := k
    let cover (z : ℝ) : Prop := ∃ q : Finset (Y × Bool) → (Y → Bool) → ℝ,
      (∀ T f, 0 ≤ q T f) ∧ (∀ T, ∑ f, q T f = 1) ∧
      ∀ S : Finset (Y × Bool), (∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b) →
        z^k ≤ ∑ T ∈ S.powerset, z^T.card *
          (∑ f : Y → Bool, if (∀ x b, (x,b) ∈ S → f x = b) then q T f else 0)
    let legal (r : X → M → R → ℝ) : Prop :=
      (∀ s t f, 0 ≤ r s t f) ∧ (∀ s, ∑ t, ∑ f, r s t f = 1) ∧
      ∀ s t f, 0 < r s t f → A s t f
    (∀ z : ℝ, 0 < z → z < 1 → cover z) → ∀ p : X → ℝ, (∀ s, 0 ≤ p s) → ∀ L : ℝ, 0 < L → ∃ r, legal r ∧
      let mass (t : M) (f : R) := ∑ s, p s * r s t f
      let post (t : M) (f : R) := mass t f / ∑ j, mass t j
      let avg (g : X → M → R → ℝ) := ∑ s, ∑ t, ∑ f, p s * r s t f * g s t f
      let h₁ := avg fun s t f => -Real.log (r s t f)
      let h₂ := avg fun _ t f => -Real.log (post t f)
      let slack := avg fun s t _ => (budget s : ℝ) - (cost t : ℝ)
      0 ≤ h₁ - h₂ + L * slack) := by
  classical
  intro Y _ H k X M R A cost budget cover legal hc p hp L hL
  let z := Real.exp (-L)
  have hz : 0 < z := Real.exp_pos _
  obtain ⟨q,hq,h1,hh⟩ := hc z hz (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hL))
  let w (s : X) (t : M) (f : R) := if A s t f then z ^ cost t * q t f else 0
  have hw (s : X) (t : M) (f : R) : 0 ≤ w s t f :=
    ite_nonneg (mul_nonneg (pow_nonneg hz.le _) (hq t f)) le_rfl
  let D (s : X) := ∑ t, ∑ f, w s t f
  have hd (s : X) : z ^ k ≤ D s := by
    apply (hh s.val s.property).trans
    have hs : s.val.powerset = Finset.univ.filter (fun t => t ⊆ s.val) := by ext; simp
    rw [hs,Finset.sum_filter]
    unfold D
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t ⊆ s.val
    · rw [ite_eq_left ht,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      by_cases hf : ∀ x b, (x,b) ∈ s.val → f x = b
      · rw [ite_eq_left hf]
        exact (ite_eq_left (show A s t f from ⟨ht,hf⟩)).symm
      rw [ite_eq_right hf,mul_zero]
      exact (ite_eq_right (show ¬ A s t f from fun h => hf h.2)).symm
    simp [w,A,ht]
  have hD (s : X) : 0 < D s := (pow_pos hz k).trans_le (hd s)
  let r (s : X) (t : M) (f : R) := w s t f / D s
  have hr (s t f) : 0 ≤ r s t f := div_nonneg (hw s t f) (hD s).le
  have ha (s t f) (h : 0 < r s t f) : A s t f := by
    by_contra he
    simp [r,w,he] at h
  have hzero (s t f) (h : q t f = 0) : r s t f = 0 := by simp [r,w,h]
  refine ⟨r,⟨hr,?_,ha⟩,?_⟩
  · intro s
    simp only [r,← Finset.sum_div]
    exact div_self (hD s).ne'
  intro mass post avg e₁ e₂ slack
  let cross := avg (fun _ t f => -Real.log (q t f))
  have hpost : e₂ ≤ cross := by
    have he (g : M → R → ℝ) : avg (fun _ t f => g t f) =
        ∑ t, ∑ f, mass t f * g t f := by
      unfold avg mass
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    unfold e₂ cross
    rw [he,he]
    apply Finset.sum_le_sum
    intro t _
    apply discGibbs (mass t) (q t) _ (hq t) (h1 t)
    · intro f hf
      simp [mass,fun s => hzero s t f hf]
    · intro f
      exact Finset.sum_nonneg fun s _ => mul_nonneg (hp s) (hr s t f)
  have hcost : cross ≤ e₁ + L * slack := by
    unfold cross e₁ slack avg
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s _
    apply Finset.sum_le_sum
    intro t _
    apply Finset.sum_le_sum
    intro f _
    rcases (hr s t f).eq_or_lt with h|h
    · simp [← h]
    have hq' : 0 < q t f := (hq t f).lt_of_ne (fun e => h.ne' (hzero s t f e.symm))
    have hlog : -Real.log (q t f) ≤ -Real.log (r s t f) + L * ((budget s : ℝ) - (cost t : ℝ)) := by
      have hl := Real.log_le_log (pow_pos hz k) (hd s)
      have hz' : Real.log z = -L := Real.log_exp _
      rw [Real.log_pow,hz'] at hl
      unfold r w budget
      rw [ite_eq_left (ha s t f h),Real.log_div (mul_pos (pow_pos hz _) hq').ne' (hD s).ne',
        Real.log_mul (pow_pos hz _).ne' hq'.ne',Real.log_pow,hz']
      linarith only [hl]
    have hm := mul_le_mul_of_nonneg_left hlog (mul_nonneg (hp s) h.le)
    linarith only [hm]
  linarith only [hpost,hcost]


theorem Conjectures.SampleCompression.EliminateDiscountParameter : (by
  classical
  exact ∀ (Y : Type) [Fintype Y] (H : Set (Y → Bool)) (k : ℕ),
    let X := {S : Finset (Y × Bool) // ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b}
    let M := Finset (Y × Bool)
    let R := Y → Bool
    let A (s : X) (t : M) (f : R) := t ⊆ s.1 ∧ ∀ x b, (x,b) ∈ s.1 → f x = b
    let cost (t : M) := t.card
    let budget (_ : X) := k
    let cover (z : ℝ) : Prop := ∃ q : Finset (Y × Bool) → (Y → Bool) → ℝ,
      (∀ T f, 0 ≤ q T f) ∧ (∀ T, ∑ f, q T f = 1) ∧
      ∀ S : Finset (Y × Bool), (∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b) →
        z^k ≤ ∑ T ∈ S.powerset, z^T.card *
          (∑ f : Y → Bool, if (∀ x b, (x,b) ∈ S → f x = b) then q T f else 0)
    let legal (r : X → M → R → ℝ) : Prop :=
      (∀ s t f, 0 ≤ r s t f) ∧ (∀ s, ∑ t, ∑ f, r s t f = 1) ∧
      ∀ s t f, 0 < r s t f → A s t f
    let test : Prop := ∀ p : X → ℝ, (∀ s, 0 ≤ p s) → ∃ r, legal r ∧
      let mass (t : M) (f : R) := ∑ s, p s * r s t f
      let post (t : M) (f : R) := mass t f / ∑ j, mass t j
      let avg (g : X → M → R → ℝ) := ∑ s, ∑ t, ∑ f, p s * r s t f * g s t f
      let h₁ := avg fun s t f => -Real.log (r s t f)
      let h₂ := avg fun _ t f => -Real.log (post t f)
      let slack := avg fun s t _ => (budget s : ℝ) - (cost t : ℝ)
      h₂ ≤ h₁ ∧ 0 ≤ slack
    (∀ z : ℝ, 0 < z → z < 1 → cover z) → test) := by
  classical
  intro Y _ H k X M R A cost budget cover legal test hcov
  intro p hp
  let S : Set (X → M → R → ℝ) := {r | legal r}
  have hc : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change legal x at hx
    change legal y at hy
    refine ⟨fun i t f => add_nonneg (mul_nonneg ha (hx.1 i t f)) (mul_nonneg hb (hy.1 i t f)),?_,?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.2.1,hy.2.1,mul_one,hab]
    · intro i t f h
      by_contra hn
      have h1 := le_of_not_gt (mt (hx.2.2 i t f) hn)
      have h2 := le_of_not_gt (mt (hy.2.2 i t f) hn)
      exact (not_lt.mpr (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha h1)
        (mul_nonpos_of_nonneg_of_nonpos hb h2))) h
  have cl : IsClosed S := by
    have e : S = {r : X → M → R → ℝ | ∀ i t f, 0 ≤ r i t f} ∩
        {r | ∀ i, ∑ t, ∑ f, r i t f = 1} ∩
        {r | ∀ i t f, ¬ A i t f → r i t f ≤ 0} := by
      ext r
      simp only [S,legal,Set.mem_setOf_eq,Set.mem_inter_iff]
      exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,fun i t f hn => le_of_not_gt (mt (h.2.2 i t f) hn)⟩,
        fun h => ⟨h.1.1,h.1.2,fun i t f hpos => Classical.byContradiction fun hn => (h.2 i t f hn).not_gt hpos⟩⟩
    rw [e]
    simp only [Set.ofPred_forall]
    exact ((isClosed_iInter fun i => isClosed_iInter fun t => isClosed_iInter fun f =>
      isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun i => isClosed_iInter fun t => isClosed_iInter fun f =>
        isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const)
  have hk : IsCompact S := by
    have c : IsCompact {r : X → M → R → ℝ | ∀ i t f, r i t f ∈ Set.Icc (0:ℝ) 1} :=
      isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
    refine c.of_isClosed_subset cl ?_
    intro r hr i t f
    change legal r at hr
    refine ⟨hr.1 i t f, ?_⟩
    calc
      _ ≤ ∑ g, r i t g := Finset.single_le_sum (fun g _ => hr.1 i t g) (Finset.mem_univ f)
      _ ≤ ∑ j, ∑ g, r i j g := Finset.single_le_sum
        (fun j _ => Finset.sum_nonneg fun g _ => hr.1 i j g) (Finset.mem_univ t)
      _ = 1 := hr.2.1 i
  let E := fun r : X → M → R → ℝ =>
    let mass := fun t f => ∑ i, p i * r i t f
    let post := fun t f => mass t f / ∑ j, mass t j
    (∑ i, ∑ t, ∑ f, p i*r i t f*(-Real.log (r i t f))) -
    (∑ i, ∑ t, ∑ f, p i*r i t f*(-Real.log (post t f)))
  let B := fun r : X → M → R → ℝ =>
    ∑ i, ∑ t, ∑ f, p i * r i t f * ((budget i:ℝ) - (cost t:ℝ))
  have he : ContinuousOn E S ∧ ConcaveOn ℝ S E := ecEnt p hp S hc (fun r hr => hr.1)
  have cb : ConcaveOn ℝ S B := by
    refine ⟨hc,?_⟩
    intro x _ y _ a b _ _ _
    apply le_of_eq
    simp only [B,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun f _ => ?_
    ring
  obtain ⟨r,hr,h1,h2⟩ := discSion S hc hk E B he.1
    (by unfold B; fun_prop) he.2 cb (discountR Y H k hcov p hp)
  exact ⟨r,hr,sub_nonneg.mp h1,h2⟩
