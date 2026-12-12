import B23ShoulderRectangle

/-! The integer rectangles used by the fixed-target estimate. -/
namespace B23ShoulderGeometry

open Finset Filter Real B23ShoulderSigned B23ShoulderRecords B23ShoulderCandidates B23ShoulderRectangle
open scoped BigOperators Classical Topology
noncomputable section

private theorem endpoint_bounds (η : ℝ) (i : ℕ) :
    (endpoint η i:ℝ) < Real.exp (rep η i) ∧
      Real.exp (rep η i) ≤ (endpoint η i:ℝ)+1 := by
  have hc : 0 < ⌈Real.exp (rep η i)⌉₊ :=
    Nat.lt_ceil.mpr (by simpa only [Nat.cast_zero] using Real.exp_pos (rep η i))
  simp only [endpoint,rep,Nat.cast_sub
    (show 1 ≤ ⌈Real.exp ((i:ℝ)*η)⌉₊ from hc),Nat.cast_one]
  exact ⟨by linarith only [Nat.ceil_lt_add_one (Real.exp_pos ((i:ℝ)*η)).le],
    by linarith only [Nat.le_ceil (Real.exp ((i:ℝ)*η))]⟩

theorem endpoint_relative_width {η σ : ℝ} (hσ' : σ ≤ 1)
    (hexp : Real.exp η ≤ 1+σ/2) (i : ℕ) (h₀ : 4 ≤ σ*(endpoint η i:ℝ)) :
    (endpoint η (i+1):ℝ) ≤ (1+σ)*(endpoint η i:ℝ) := by
  have hrep : rep η (i+1) = rep η i+η := by simp [rep,Nat.cast_add,add_mul]
  calc
    _ ≤ Real.exp (rep η (i+1)) := (endpoint_bounds η (i+1)).1.le
    _ = Real.exp (rep η i)*Real.exp η := by rw [hrep,Real.exp_add]
    _ ≤ ((endpoint η i:ℝ)+1)*(1+σ/2) := by
      exact mul_le_mul (endpoint_bounds η i).2 hexp (Real.exp_pos _).le (by positivity)
    _ ≤ _ := by nlinarith only [hσ',h₀]

theorem endpoint_lower_height {η X : ℝ} (hη : 0 < η) (hexp : Real.exp η ≤ 2)
    {x i : ℕ} (hx : 0 < x) (hi : cell η x = i) (hX : 2*(X+1) ≤ (x:ℝ)) :
    X ≤ (endpoint η i:ℝ) := by
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  have hread : Real.log (x:ℝ) < rep η (i+1) := by
    rw [← hi]
    have h := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one (Real.log (x:ℝ)/η))
    simpa only [cell,rep,Nat.cast_add,Nat.cast_one] using h
  have hlog := Real.exp_lt_exp.mpr hread
  have hrep : rep η (i+1) = rep η i + η := by simp [rep,Nat.cast_add,add_mul]
  rw [Real.exp_log hx',hrep,Real.exp_add] at hlog
  linarith only [hX,hlog,mul_le_mul (endpoint_bounds η i).2 hexp
    (Real.exp_pos η).le (show 0 ≤ ((endpoint η i:ℝ)+1) by positivity)]

structure Geometry (n j : ℕ) (η : ℝ) (g : Grid) : Prop where
  mLower : endpoint η g.m ≤ endpoint η (g.m+1)
  mUpper : endpoint η (g.m+1) ≤ 2*endpoint η g.m
  vLower : endpoint η g.v ≤ endpoint η (g.v+1)
  vUpper : endpoint η (g.v+1) ≤ 2*endpoint η g.v
  product_lt : endpoint η (g.m+1)*endpoint η (g.v+1) < n
  product_ge : (n:ℝ) ≤ ((2:ℕ)^j:ℝ)*(endpoint η g.m:ℝ)*(endpoint η g.v:ℝ)

/-- A retained label lies on the interior side of the physical target.
The two product conditions use the actual integer endpoints. -/
theorem geometry_of_witness {n j : ℕ} {η δ σ : ℝ} {g : Grid} {z : Record}
    (hn : 0 < n) (hη : 0 < η) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hσ : 0 ≤ σ) (hσδ : σ ≤ δ/20) (he : Real.exp η ≤ 1+σ/2)
    (hz : z.Positive) (hg : grid η z = g) (hbulk : bulk n δ z)
    (hm : 4 ≤ σ*(endpoint η g.m:ℝ)) (hv : 4 ≤ σ*(endpoint η g.v:ℝ))
    (hY : 2/δ ≤ ((2:ℕ)^j:ℝ)) :
    Geometry n j η g := by
  let M := endpoint η g.m
  let V := endpoint η g.v
  let M₂ := endpoint η (g.m+1)
  let V₂ := endpoint η (g.v+1)
  let y : ℝ := z.y
  have hσ' : σ ≤ 1 := by linarith
  have hM' : cell η z.roughDivisor = g.m := congrArg Grid.m hg
  have hV' : cell η z.v = g.v := congrArg Grid.v hg
  have hM := mem_Ioc.mp ((cell_integer_interval hη hz.m).mp hM')
  have hV := mem_Ioc.mp ((cell_integer_interval hη (Nat.mul_pos (Nat.mul_pos hz.s hz.b₀) hz.ℓ)).mp hV')
  have hM₂ : (M₂:ℝ) ≤ (1+σ)*M := endpoint_relative_width hσ' he _ hm
  have hV₂ : (V₂:ℝ) ≤ (1+σ)*V := endpoint_relative_width hσ' he _ hv
  have hY' : y = (z.roughDivisor:ℝ)*(z.v:ℝ) := by simp [y,Record.y]
  have hmin : (M:ℝ)*V ≤ y := by
    rw [hY']
    exact mul_le_mul (by exact_mod_cast hM.1.le) (by exact_mod_cast hV.1.le) (by positivity) (by positivity)
  have hmax : y ≤ (M₂:ℝ)*V₂ := by
    rw [hY']
    exact mul_le_mul (by exact_mod_cast hM.2) (by exact_mod_cast hV.2) (by positivity) (by positivity)
  have hprod : (M₂:ℝ)*V₂ ≤ (1+3*σ)*((M:ℝ)*V) := by
    calc
      _ ≤ ((1+σ)*M)*((1+σ)*V) := mul_le_mul hM₂ hV₂ (by positivity) (by positivity)
      _ = (1+σ)^2*((M:ℝ)*V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by nlinarith only [mul_le_mul_of_nonneg_left hσ' hσ]) (by positivity)
  have hwidth {a b : ℕ} (h : (b:ℝ) ≤ (1+σ)*a) : b ≤ 2*a := by
    have h₂ : 1+σ ≤ (2:ℝ) := by linarith only [hσ']
    exact_mod_cast h.trans (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg a))
  refine ⟨hM.1.le.trans hM.2,hwidth hM₂,hV.1.le.trans hV.2,hwidth hV₂,?_,?_⟩
  · have hy : y ≤ (n:ℝ) := hbulk.2.trans
      (by nlinarith only [mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) n)])
    have htop : (M₂:ℝ)*V₂ ≤ y+3*σ*n := by
      apply hprod.trans
      have h := mul_le_mul_of_nonneg_left hmin (show 0 ≤ 1+3*σ by positivity)
      nlinarith only [h,mul_le_mul_of_nonneg_left hy (show 0 ≤ 3*σ by positivity)]
    have hb : (M₂:ℝ)*V₂ < n := by
      have hδn : 0 < δ*(n:ℝ) := mul_pos hδ (by exact_mod_cast hn)
      nlinarith only [htop,hbulk.2,hδn,mul_le_mul_of_nonneg_right hσδ (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast hb
  · have h₁ : δ*(n:ℝ) ≤ 2*((M:ℝ)*V) := hbulk.1.trans
      (hmax.trans (hprod.trans (mul_le_mul_of_nonneg_right (by linarith only [hσδ,hδ']) (by positivity))))
    have h₂ : (2:ℝ) ≤ ((2:ℕ)^j:ℝ)*δ := (div_le_iff₀ hδ).mp hY
    apply (mul_le_mul_iff_of_pos_left hδ).mp
    calc
      δ*(n:ℝ) ≤ 2*((M:ℝ)*V) := h₁
      _ ≤ (((2:ℕ)^j:ℝ)*δ)*((M:ℝ)*V) := mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = _ := by ring

theorem logarithm_power_vs_power {a : ℝ} (ha : 0 < a) (b C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*(Real.log (n:ℝ))^b ≤ (n:ℝ)^a := by
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hT := (tendsto_exp_mul_div_rpow_atTop b a ha).comp hL
  filter_upwards [hT.eventually (eventually_ge_atTop C),eventually_ge_atTop (2:ℕ)] with n h hn
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  change C ≤ Real.exp (a*Real.log (n:ℝ))/(Real.log (n:ℝ))^b at h
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hn')]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (Real.log_pos hn') _)).mp (by simpa only [mul_comm a] using h)

theorem logarithm_power_vs_stretched_exp {a : ℝ} (ha : 0 < a) (b C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*(Real.log (n:ℝ))^b ≤ Real.exp ((Real.log (n:ℝ))^a) := by
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hT := (tendsto_exp_div_rpow_atTop (b/a)).comp ((tendsto_rpow_atTop ha).comp hL)
  filter_upwards [hT.eventually (eventually_ge_atTop C),eventually_ge_atTop (2:ℕ)] with n h hn
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hL' := Real.log_pos hn'
  change C ≤ Real.exp ((Real.log (n:ℝ))^a)/((Real.log (n:ℝ))^a)^(b/a) at h
  rw [← Real.rpow_mul hL'.le,show a*(b/a)=b by field_simp] at h
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hL' _)).mp h

theorem active_product_scales {α : ℝ} {n u : ℕ} {K : Finset ℕ}
    (hL : 1 ≤ Real.log (n:ℝ)) (hα : α < 1) (hK : K ⊆ markRange α n) (hne : K.Nonempty)
    (hu : readsProduct α n K u) :
    Real.exp ((Real.log (n:ℝ))^(α/8)) < (u:ℝ) ∧
      (u:ℝ) ≤ Real.exp (2*(Real.log (n:ℝ))^(1/2-α/8)) := by
  obtain ⟨f,hf,rfl⟩ := hu
  let L := Real.log (n:ℝ)
  let B := ⌊(1/2-α/4)*Real.log L/Real.log 2⌋₊
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ : 0 ≤ 1/2-α/4 := by linarith
  have hB : (B:ℝ) ≤ (1/2-α/4)*Real.log L/Real.log 2 :=
    Nat.floor_le (div_nonneg (mul_nonneg hβ (Real.log_nonneg hL)) h₂.le)
  have hcap : (2:ℝ)^B ≤ L^(1/2-α/4:ℝ) := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos (show (0:ℝ)<2 by norm_num),
      Real.rpow_def_of_pos hL₀]
    exact Real.exp_le_exp.mpr (by simpa only [mul_comm] using (le_div_iff₀ h₂).mp hB)
  have hgeo (b : ℕ) : (∑ i ∈ range b, (2:ℝ)^i)+1 = (2:ℝ)^b := by
    induction b with
    | zero => simp
    | succ b ih => rw [sum_range_succ,pow_succ]; linarith only [ih]
  constructor
  · obtain ⟨i,hi⟩ := hne
    have hl : Real.exp (L^(α/8)) ≤ Real.exp ((2:ℝ)^i*L^(α/8)) :=
      Real.exp_le_exp.mpr (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    have hdiv : f i ≤ B23ShoulderEnumeration.indexedProd K f :=
      single_le_prod (fun j hj => (hf j hj).1.one_le) hi
    exact (hl.trans_lt (hf i hi).2.2.1).trans_le (by exact_mod_cast hdiv)
  · have hsum : (∑ i ∈ K, (2:ℝ)^i) ≤ L^(1/2-α/4:ℝ) :=
      (sum_le_sum_of_subset_of_nonneg hK (fun _ _ _ => by positivity)).trans
        ((show (∑ i ∈ range B, (2:ℝ)^i) ≤ (2:ℝ)^B by linarith only [hgeo B]).trans hcap)
    simp only [B23ShoulderEnumeration.indexedProd,Nat.cast_prod]
    calc
      _ ≤ ∏ i ∈ K, Real.exp (2*((2:ℝ)^i*L^(α/8))) :=
        prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i hi => (hf i hi).2.2.2)
      _ = Real.exp (2*L^(α/8)*∑ i ∈ K, (2:ℝ)^i) := by
        rw [mul_sum,Real.exp_sum]
        exact prod_congr rfl fun i _ => by congr 1; ring
      _ ≤ Real.exp (2*L^(α/8)*L^(1/2-α/4:ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = _ := by
        rw [mul_assoc,← Real.rpow_add hL₀,show α/8+(1/2-α/4)=1/2-α/8 by ring]

theorem label_active_scales {α : ℝ} {dir : Direction} {k n j : ℕ} {P : Pattern} {z : Record}
    (hk : 1 ≤ k) (hα : α < 1) (hL : 1 ≤ Real.log (n:ℝ))
    (hz : z ∈ candidatePool dir α k n P) (hnon : bumpAt z.activeProduct j ≠ 0) :
    Real.exp ((Real.log (n:ℝ))^(α/8))/4 ≤ ((2:ℕ)^j:ℝ) ∧
      ((2:ℕ)^j:ℝ) ≤ Real.exp (2*(Real.log (n:ℝ))^(1/2-α/8)) := by
  obtain ⟨_,hmode,hproduct⟩ := mem_filter.mp (mem_candidatePool.mp hz).1
  have hK := B23ShoulderEnumeration.pattern_spec (T := P.inCutoff) hmode.1.2.1.ge
  have heq := congrArg Pattern.active hmode.2.2
  have hcard : P.active.card = k := heq.symm ▸ hK.2.1
  have hsub : P.active ⊆ P.selected := heq.symm ▸ hK.1
  have hne := card_pos.mp (hcard.symm ▸ hk)
  obtain ⟨hlo,hhi⟩ := active_product_scales hL hα (hsub.trans hmode.1.1) hne hproduct
  obtain ⟨hY₁,hY₂⟩ := bumpAt_support hnon
  have hey₁ : ((2:ℕ)^j:ℝ) ≤ (z.activeProduct:ℝ) := by exact_mod_cast hY₁.le
  have hey₂ : (z.activeProduct:ℝ) ≤ 4*((2:ℕ)^j:ℝ) := by exact_mod_cast hY₂.le
  exact ⟨(div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr (by linarith [hlo.le.trans hey₂]),hey₁.trans hhi⟩

theorem rough_complement_height :
    ∀ᶠ n : ℕ in atTop, ∀ s m : ℕ,
      (s:ℝ) ≤ Real.exp ((Real.log (n:ℝ))^(9/10:ℝ)) →
      cutoff n < s*m → (n:ℝ)^(1/32:ℝ) < (m:ℝ) := by
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hT := (tendsto_rpow_atTop (show (0:ℝ)<1/10 by norm_num)).comp hL
  filter_upwards [hT.eventually_ge_atTop (32:ℝ),eventually_ge_atTop (2:ℕ)] with n hlarge hn
  intro s m hs hcut
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₀ := zero_lt_one.trans hn'
  let L := Real.log (n:ℝ)
  change 32 ≤ L^(1/10:ℝ) at hlarge
  have hL₀ : 0 < L := Real.log_pos hn'
  have hcombine : L^(9/10:ℝ)*L^(1/10:ℝ) = L := by rw [← Real.rpow_add hL₀]; norm_num
  have hscale : L^(9/10:ℝ) ≤ (1/32:ℝ)*L := by
    linarith only [hcombine,mul_le_mul_of_nonneg_left hlarge (Real.rpow_nonneg hL₀.le (9/10:ℝ))]
  have hs' : (s:ℝ) ≤ (n:ℝ)^(1/32:ℝ) := hs.trans (by
    rw [Real.rpow_def_of_pos hn₀]
    exact Real.exp_le_exp.mpr (by simpa only [L,mul_comm] using hscale))
  have hc : (n:ℝ)^(1/16:ℝ) < (s:ℝ)*m := by
    simpa only [Nat.cast_mul] using (Nat.lt_of_floor_lt hcut)
  by_contra! hm
  have hle := mul_le_mul hs' hm (Nat.cast_nonneg m) (by positivity)
  rw [← Real.rpow_add hn₀,show (1/32:ℝ)+1/32=1/16 by norm_num] at hle
  exact (not_le_of_gt hc) hle

/-- The rough complement and the physical interior give a power of the
target of height on both sides of the integer product grid. -/
theorem shoulder_cell_heights {D ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, ∀ (z : Record),
      let η := (Real.log (n:ℝ))^(-ρ)
      let δ := (Real.log (n:ℝ))^(-D)
      let σ := 8*η
      let g := grid η z
      z.Positive → (z.b:ℝ) ≤ 2*(n:ℝ)^(2/3:ℝ) → cutoff n < z.c →
      (z.smoothDivisor:ℝ) ≤ Real.exp ((Real.log (n:ℝ))^(9/10:ℝ)) →
      bulk n δ z → Real.exp η ≤ 2 →
      (n:ℝ)^(1/100:ℝ) ≤ (endpoint η g.m:ℝ) ∧
      (n:ℝ)^(1/100:ℝ) ≤ (endpoint η g.v:ℝ) ∧
      4 ≤ σ*(endpoint η g.m:ℝ) ∧ 4 ≤ σ*(endpoint η g.v:ℝ) := by
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hgrow := (tendsto_rpow_atTop (show (0:ℝ)<1/32-1/100 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [rough_complement_height,logarithm_power_vs_power (show (0:ℝ)<1/32 by norm_num) ρ 4,
    logarithm_power_vs_power (show (0:ℝ)<1-2/3-1/32 by norm_num) D 2,
    hgrow.eventually_ge_atTop (4:ℝ),hL.eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2:ℕ)]
    with n hrough hlogs hpow hgrow hlog hn
  intro z η δ σ g hz hb hcut hs hbulk he
  let x := (n:ℝ)
  let L := Real.log (n:ℝ)
  change 4 ≤ x^(1/32-1/100:ℝ) at hgrow
  have hx : 1 ≤ x := by
    change (1:ℝ) ≤ (n:ℝ)
    exact_mod_cast (show 1 ≤ n by omega)
  have hx₀ := zero_lt_one.trans_le hx
  have hL₀ : 0 < L := zero_lt_one.trans_le hlog
  have hη : 0 < η := by dsimp [η]; positivity
  have hσ : 0 ≤ σ := by dsimp [σ]; positivity
  have hm : x^(1/32:ℝ) ≤ (z.roughDivisor:ℝ) :=
    (hrough z.smoothDivisor z.roughDivisor hs hcut).le
  have hm' : (z.roughDivisor:ℝ) ≤ 2*x^(2/3:ℝ) := by
    have hle : z.roughDivisor ≤ z.b := by
      simpa only [Record.b,mul_assoc] using Nat.le_mul_of_pos_right z.roughDivisor (Nat.mul_pos hz.s hz.b₀)
    exact (Nat.cast_le.mpr hle).trans hb
  have hVX : x^(1/32:ℝ) ≤ (z.v:ℝ) := by
    have hB : δ*x ≤ (z.roughDivisor:ℝ)*(z.v:ℝ) := by
      simpa only [Record.y,Nat.cast_mul,x] using hbulk.1
    have hV : 2*x^(2/3:ℝ)*x^(1/32:ℝ) ≤ δ*x := by
      have heq : δ*x=x/L^D := by dsimp [δ,L,x]; rw [Real.rpow_neg hL₀.le,div_eq_mul_inv,mul_comm]
      rw [heq,le_div_iff₀ (Real.rpow_pos_of_pos hL₀ _)]
      calc
        _ = (x^(2/3:ℝ)*x^(1/32:ℝ))*(2*L^D) := by ring
        _ ≤ (x^(2/3:ℝ)*x^(1/32:ℝ))*x^(1-2/3-1/32:ℝ) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = x := by rw [← Real.rpow_add hx₀,← Real.rpow_add hx₀]; norm_num
    exact (mul_le_mul_iff_of_pos_left (show 0 < 2*x^(2/3:ℝ) by positivity)).mp
      (hV.trans (hB.trans (mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg _))))
  have hHeight {m : ℕ} (hm : x^(1/32:ℝ) ≤ (m:ℝ)) :
      x^(1/100:ℝ) ≤ (endpoint η (cell η m):ℝ) ∧
      4 ≤ σ*(endpoint η (cell η m):ℝ) := by
    have hpos : 0 < m := by exact_mod_cast (Real.rpow_pos_of_pos hx₀ _).trans_le hm
    have hA : 4*x^(1/100:ℝ) ≤ x^(1/32:ℝ) := by
      refine (mul_le_mul_of_nonneg_right hgrow (by positivity)).trans_eq ?_
      rw [← Real.rpow_add hx₀]
      norm_num
    have hpowA : 1 ≤ x^(1/100:ℝ) := Real.one_le_rpow hx (by norm_num)
    have hpowL : 1 ≤ L^ρ := Real.one_le_rpow hlog hρ.le
    have hloA := endpoint_lower_height hη he hpos rfl
      ((show 2*(x^(1/100:ℝ)+1) ≤ 4*x^(1/100:ℝ) by linarith).trans (hA.trans hm))
    have hloL := endpoint_lower_height hη he hpos rfl
      ((show 2*(L^ρ+1) ≤ 4*L^ρ by linarith).trans (hlogs.trans hm))
    have heq : σ*L^ρ = 8 := by
      change 8*L^(-ρ)*L^ρ = 8
      rw [mul_assoc,← Real.rpow_add hL₀,neg_add_cancel,Real.rpow_zero,mul_one]
    exact ⟨hloA,by linarith only [mul_le_mul_of_nonneg_left hloL hσ,heq]⟩
  obtain ⟨h₁,h₂⟩ := hHeight hm
  obtain ⟨h₃,h₄⟩ := hHeight hVX
  exact ⟨h₁,h₃,h₂,h₄⟩

theorem shoulder_parameter_scales {D ρ : ℝ} (hD : 0 < D) (hρ : D < ρ) :
    ∀ᶠ n : ℕ in atTop,
      let η := (Real.log (n:ℝ))^(-ρ)
      let δ := (Real.log (n:ℝ))^(-D)
      let σ := 8*η
      0 < η ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ σ ∧ σ ≤ δ/20 ∧
        Real.exp η ≤ 1+σ/2 ∧ Real.exp (2*η) ≤ 1+σ ∧ Real.exp η ≤ 2 := by
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hρ₀ := hD.trans hρ
  have hT := (tendsto_rpow_atTop hρ₀).comp hL
  have hT' := (tendsto_rpow_atTop (sub_pos.mpr hρ)).comp hL
  filter_upwards [hL.eventually_ge_atTop (1:ℝ),hT.eventually_ge_atTop (4:ℝ),
    hT'.eventually_ge_atTop (160:ℝ)] with n hL hT hT'
  intro η δ σ
  let L := Real.log (n:ℝ)
  change 1 ≤ L at hL
  change 4 ≤ L^ρ at hT
  change 160 ≤ L^(ρ-D) at hT'
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hη : 0 < η := Real.rpow_pos_of_pos hL₀ _
  have hδ : 0 < δ := Real.rpow_pos_of_pos hL₀ _
  have hη₁ : η ≤ 1/4 := by
    change L^(-ρ) ≤ 1/4
    rw [Real.rpow_neg hL₀.le,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) hT
  have hδ₁ : δ ≤ 1 := by
    change L^(-D) ≤ 1
    rw [Real.rpow_neg hL₀.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hL hD.le)
  have hscale : 160*L^D ≤ L^ρ := by
    have h := mul_le_mul_of_nonneg_left hT' (Real.rpow_nonneg hL₀.le D)
    rwa [← Real.rpow_add hL₀,show D+(ρ-D)=ρ by ring,mul_comm (L^D)] at h
  have hσδ : σ ≤ δ/20 := by
    change 8*L^(-ρ) ≤ L^(-D)/20
    rw [Real.rpow_neg hL₀.le,Real.rpow_neg hL₀.le,←one_div,←one_div,mul_one_div,div_div]
    exact (div_le_div_iff₀ (Real.rpow_pos_of_pos hL₀ ρ)
      (mul_pos (Real.rpow_pos_of_pos hL₀ D) (by norm_num))).mpr (by linarith [hscale])
  have hexp {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) : Real.exp t ≤ 1+4*t :=
    (exp_bound_div_one_sub_of_interval ht (by linarith)).trans
      ((div_le_iff₀ (by linarith : 0 < 1-t)).mpr (by nlinarith [mul_nonneg ht (by linarith : 2-4*t ≥ 0)]))
  have hσ₀ : 0 ≤ σ := by dsimp [σ]; positivity
  refine ⟨hη,hδ,hδ₁,hσ₀,hσδ,?_,?_,?_⟩
  · change Real.exp η ≤ 1+(8*η)/2
    linarith only [hexp hη.le (by linarith)]
  · change Real.exp (2*η) ≤ 1+8*η
    linarith only [hexp (show 0 ≤ 2*η by positivity) (by linarith)]
  · linarith only [hexp hη.le (by linarith),hη₁]

theorem dyadic_label_target_scales {α D : ℝ} (hα : 0 < α) (hα' : α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
      Real.exp ((Real.log (n:ℝ))^(α/8))/4 ≤ ((2:ℕ)^j:ℝ) →
      ((2:ℕ)^j:ℝ) ≤ Real.exp (2*(Real.log (n:ℝ))^(1/2-α/8)) →
      2/(Real.log (n:ℝ))^(-D) ≤ ((2:ℕ)^j:ℝ) ∧ 4*2^j ≤ n := by
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hT := (tendsto_rpow_atTop (show (0:ℝ) < 1-(1/2-α/8) by linarith)).comp hL
  filter_upwards [hL.eventually_ge_atTop (1:ℝ),hL.eventually_ge_atTop (2*Real.log 4),
    hT.eventually_ge_atTop (4:ℝ),logarithm_power_vs_stretched_exp (show 0 < α/8 by positivity) D 8]
    with n hL hLn hT hS
  intro j hlo hhi
  let L := Real.log (n:ℝ)
  change 1 ≤ L at hL
  change 2*Real.log 4 ≤ L at hLn
  change 4 ≤ L^(1-(1/2-α/8):ℝ) at hT
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  constructor
  · change 2/L^(-D) ≤ _
    rw [Real.rpow_neg hL₀.le,div_inv_eq_mul]
    exact (show 2*L^D ≤ Real.exp (L^(α/8))/4 by linarith [hS]).trans hlo
  · have hpow : L^(1/2-α/8:ℝ)*L^(1-(1/2-α/8):ℝ) = L := by
      rw [← Real.rpow_add hL₀,show (1/2-α/8)+(1-(1/2-α/8))=1 by ring,Real.rpow_one]
    have hLinear : 2*L^(1/2-α/8:ℝ)+Real.log 4 ≤ L := by
      linarith only [hLn,hpow,mul_le_mul_of_nonneg_left hT (Real.rpow_nonneg hL₀.le (1/2-α/8))]
    have hN : 0 < (n:ℝ) := by
      by_contra! h
      have hz : (n:ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
      simp [L,hz] at hL₀
    have hExp := Real.exp_le_exp.mpr hLinear
    rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<4),Real.exp_log hN] at hExp
    have h : ((2:ℕ)^j:ℝ)*4 ≤ (n:ℝ) :=
      (mul_le_mul_of_nonneg_right hhi (by norm_num)).trans hExp
    rw [mul_comm] at h
    exact_mod_cast h

structure RetainedGeometry (α : ℝ) (k n j : ℕ) (η : ℝ) (P : Pattern) (g : Grid) : Prop where
  geometry : Geometry n j η g
  mode : validMode α k n P
  activeRange : P.active ⊆ markRange α n
  activeSize : P.active.card = k
  activeSpacing : ∀ i ∈ P.active, ∀ q ∈ P.active, i < q → i+3 ≤ q
  minM : (n:ℝ)^(1/100:ℝ) ≤ (endpoint η g.m:ℝ)
  minV : (n:ℝ)^(1/100:ℝ) ≤ (endpoint η g.v:ℝ)
  Ylower : Real.exp ((Real.log (n:ℝ))^(α/8))/4 ≤ ((2:ℕ)^j:ℝ)
  Yupper : ((2:ℕ)^j:ℝ) ≤ Real.exp (2*(Real.log (n:ℝ))^(1/2-α/8))
  Yfits : 4*2^j ≤ n
  mFits : endpoint η (g.m+1) ≤ n

/-- Every retained label meets the height, spacing and target conditions for
the rectangle estimate. The scale threshold is uniform in the mode and label. -/
theorem retained_window_geometry {α D ρ : ℝ} (hα : 0 < α) (hα' : α < 1)
    (hD : 0 < D) (hρ : D < ρ) :
    ∀ᶠ n : ℕ in atTop, ∀ (dir : Direction) (L R : ℕ × ℕ) (k i i' j : ℕ) (P : Pattern) (Cβ E : ℝ) (g : Grid),
      let η := (Real.log (n:ℝ))^(-ρ)
      let δ := (Real.log (n:ℝ))^(-D)
      1 ≤ k → 0 < cutoff n → (R.2:ℝ) ≤ 2*(n:ℝ)^(2/3:ℝ) →
      0 < (clipped L i).1 → 0 < (clipped L i).2 →
      0 < (clipped R i').1 → 0 < (clipped R i').2 →
      g ∈ kept (candidatePool dir α k n P) n P (boundsFor L R n i i') α δ Cβ η E j →
      RetainedGeometry α k n j η P g := by
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hL.eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2:ℕ),
    shoulder_parameter_scales hD hρ,shoulder_cell_heights (D := D) (hD.trans hρ),
    dyadic_label_target_scales (D := D) hα hα'] with n hL hn hparam hheight hdyad
  intro dir L R k i i' j P Cβ E g η δ hk hU hcap h₁ h₂ h₃ h₄ hg
  obtain ⟨z,hz,hgrid⟩ := mem_image.mp (mem_filter.mp hg).1
  obtain ⟨hz,ho,hbulk,hout,hnon⟩ := mem_filter.mp hz
  have hz' := candidate_positive hz
  have hsharp := (sharp_eq_windows L R n i i' P z hz' hU h₁ h₂ h₃ h₄).mp ho.2.1
  have hb' : (z.b:ℝ) ≤ 2*(n:ℝ)^(2/3:ℝ) :=
    (Nat.cast_le.mpr hsharp.2.1.2.1).trans hcap
  have hs : (z.smoothDivisor:ℝ) ≤ Real.exp ((Real.log (n:ℝ))^(9/10:ℝ)) :=
    not_not.mp (fun h => hout (Or.inl h))
  obtain ⟨hη,hδ,hδ',hσ,hσδ,he,_,he₂⟩ := hparam
  obtain ⟨hm,hv,hm',hv'⟩ := hheight z hz' hb' hsharp.2.2.2 hs hbulk he₂
  obtain ⟨hYlo,hYhi⟩ := label_active_scales hk hα' hL hz hnon
  obtain ⟨hY,hYcap⟩ := hdyad j hYlo hYhi
  have hgeom := geometry_of_witness (by omega : 0 < n) hη hδ hδ' hσ hσδ he hz' hgrid hbulk
    (hgrid ▸ hm') (hgrid ▸ hv') hY
  have hmCap : endpoint η (g.m+1) ≤ n := by
    have hcv : 0 < endpoint η (g.v+1) := by
      have hv' : cell η z.v = g.v := congrArg Grid.v hgrid
      have hv₀ : 0 < z.v := Nat.mul_pos (Nat.mul_pos hz'.s hz'.b₀) hz'.ℓ
      exact hv₀.trans_le (mem_Ioc.mp ((cell_integer_interval hη hv₀).mp hv')).2
    exact (Nat.le_mul_of_pos_right _ hcv).trans hgeom.product_lt.le
  have hmode := (mem_filter.mp (mem_candidatePool.mp hz).1).2.1
  have hK := B23ShoulderEnumeration.pattern_spec (T := P.inCutoff) hmode.1.2.1.ge
  have heq := congrArg Pattern.active hmode.2.2
  have hsub : P.active ⊆ P.selected := heq.symm ▸ hK.1
  exact ⟨hgeom,hmode,hsub.trans hmode.1.1,heq.symm ▸ hK.2.1,
    fun i hi q hq h => hmode.1.2.2 i (hsub hi) q (hsub hq) h,
    hgrid ▸ hm,hgrid ▸ hv,hYlo,hYhi,hYcap,hmCap⟩

theorem retained_geometry {α D ρ : ℝ} (hα : 0 < α) (hα' : α < 1)
    (hD : 0 < D) (hρ : D < ρ) :
    ∀ᶠ n : ℕ in atTop, ∀ (dir : Direction) (k i i' j : ℕ) (P : Pattern) (Cβ E : ℝ) (g : Grid),
      let η := (Real.log (n:ℝ))^(-ρ)
      let δ := (Real.log (n:ℝ))^(-D)
      1 ≤ k → 0 < cutoff n →
      0 < (clipped (dir.first (Q n)) i).1 → 0 < (clipped (dir.first (Q n)) i).2 →
      0 < (clipped (dir.second (Q n)) i').1 → 0 < (clipped (dir.second (Q n)) i').2 →
      g ∈ kept (candidatePool dir α k n P) n P (bounds dir n i i') α δ Cβ η E j →
      RetainedGeometry α k n j η P g := by
  filter_upwards [retained_window_geometry hα hα' hD hρ,eventually_ge_atTop (1:ℕ)] with n hgeom hn
  intro dir k i i' j P Cβ E g η δ hk hU h₁ h₂ h₃ h₄ hg
  have hq : (Q n:ℝ) ≤ (n:ℝ)^(2/3:ℝ) :=
    (Nat.floor_le (show 0 ≤ (n:ℝ)^(1/3:ℝ) by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))
  have hc : ((dir.second (Q n)).2:ℝ) ≤ 2*(n:ℝ)^(2/3:ℝ) := by
    cases dir
    · exact (show ((2*Q n:ℕ):ℝ) ≤ 2*(Q n:ℝ) by push_cast; rfl).trans
        (mul_le_mul_of_nonneg_left hq (by norm_num))
    · exact hq.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  exact hgeom dir _ _ k i i' j P Cβ E g hk hU hc h₁ h₂ h₃ h₄ hg

private theorem mu_abs_le_one (d : ℕ) : |μ d| ≤ 1 := by
  unfold μ
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)

private theorem vonMangoldt_le_target {p n : ℕ} (hp : 0 < p) (hn : p ≤ n) :
    ArithmeticFunction.vonMangoldt p ≤ Real.log (n:ℝ) :=
  ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hn))

theorem leftAtLabel_support {α η : ℝ} {k n j : ℕ} {P : Pattern} {g : Grid} {l : Left}
    (hl : l ∈ leftAtLabel α η k n j P g) :
    l.key ∈ Icc 1 n ∧ l.key ≤ n/2^j ∧ 0 < l.p ∧ l.inactive ∣ l.a₀ ∧ l.h ∣ l.a₀ ∧
      ‖leftCoeff α n P l‖ ≤ Real.log (n:ℝ) := by
  obtain ⟨hpool,_,_,_,_,hY⟩ := mem_filter.mp hl
  obtain ⟨ha,hp,_,_,_,hq,_,_,_,hdiv,_⟩ := mem_leftPool.mp hpool
  obtain ⟨hp₀,hpn⟩ := mem_Icc.mp hp
  refine ⟨mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp ha).1 hp₀,hq⟩,hY,hp₀,
    (dvd_mul_right _ _).trans hdiv,(dvd_mul_left _ _).trans hdiv,?_⟩
  have hinv : |((choiceCount α n P l.a₀:ℕ):ℝ)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    rcases Nat.eq_zero_or_pos (choiceCount α n P l.a₀) with h | h
    · simp [h]
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast h)
  have hΛ := vonMangoldt_le_target hp₀ hpn
  have hμ := mu_abs_le_one l.h
  have hlog := Real.log_natCast_nonneg n
  simp only [leftCoeff,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow,abs_one,
    one_pow,one_mul,abs_neg,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  calc
    _ ≤ 1*1*Real.log (n:ℝ) := by gcongr
    _ = _ := by simp

theorem rightAtLabel_support {dir : Direction} {α η Cβ : ℝ} {k n : ℕ} {g : Grid} {r : Right}
    (hr : r ∈ rightAtLabel dir α η Cβ k n g) :
    r.key ∈ Ioc (endpoint η g.v) (endpoint η (g.v+1)) ∧
      0 < r.s ∧ 0 < r.b₀ ∧ ‖rightCoeff r‖ ≤ Real.log (n:ℝ) ∧
      Real.log (n:ℝ)*(r.key.divisors.card:ℝ)^2 ≤ (Real.log (n:ℝ))^Cβ := by
  obtain ⟨hpool,hkey,_,_,_,henv⟩ := mem_filter.mp hr
  obtain ⟨hs,hb,hℓ,_⟩ := mem_rightPool.mp hpool
  obtain ⟨hℓ₀,hℓn⟩ := mem_Icc.mp hℓ
  refine ⟨hkey,(mem_Icc.mp hs).1,(mem_Icc.mp hb).1,?_,henv⟩
  have hΛ := vonMangoldt_le_target hℓ₀ hℓn
  have hμ := mu_abs_le_one r.s
  have hlog := Real.log_natCast_nonneg n
  simp only [rightCoeff,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  calc
    _ ≤ 1*Real.log (n:ℝ) := by gcongr
    _ = _ := one_mul _

theorem modes_card {α : ℝ} {k n : ℕ} (A : Finset Pattern)
    (hA : ∀ P ∈ A, validMode α k n P) :
    A.card ≤ ((markRange α n).card.choose (2*k))*2^(2*k) := by
  let S := (markRange α n).powersetCard (2*k)
  let records := S.sigma fun J => J.powerset
  have hb : A.card ≤ records.card := by
    apply card_le_card_of_injOn (fun P : Pattern => (⟨P.selected,P.inCutoff⟩ : Σ _ : Finset ℕ, Finset ℕ))
    · intro P hP
      obtain ⟨hJ,hT,_⟩ := hA P hP
      change (⟨P.selected,P.inCutoff⟩ : Σ _ : Finset ℕ, Finset ℕ) ∈ records
      exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hJ.1,hJ.2.1⟩,mem_powerset.mpr hT⟩
    · intro P hP Q hQ he
      have hJ := congrArg (fun t : Σ _ : Finset ℕ, Finset ℕ => t.1) he
      have hT := congrArg (fun t : Σ _ : Finset ℕ, Finset ℕ => t.2) he
      change P.selected = Q.selected at hJ
      change P.inCutoff = Q.inCutoff at hT
      calc
        P = B23ShoulderEnumeration.pattern P.selected P.inCutoff k := (hA P hP).2.2
        _ = B23ShoulderEnumeration.pattern Q.selected Q.inCutoff k := by rw [hJ,hT]
        _ = Q := (hA Q hQ).2.2.symm
  refine hb.trans_eq ?_
  rw [show records.card = ∑ J ∈ S, J.powerset.card from card_sigma S (fun J => J.powerset)]
  calc
    _ = ∑ _J ∈ S, 2^(2*k) := sum_congr rfl fun J hJ => by
      rw [card_powerset,(mem_powersetCard.mp hJ).2]
    _ = _ := by simp only [sum_const,nsmul_eq_mul,Nat.cast_id,S,card_powersetCard]

private theorem cell_le_of_le {η : ℝ} (hη : 0 < η) {u n : ℕ} (hu : 0 < u) (hun : u ≤ n) :
    cell η u ≤ cell η n :=
  Nat.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast hun)) hη.le)

theorem kept_labels_card {dir : Direction} {α δ Cβ η E : ℝ} {k n j : ℕ} {P : Pattern} {T : Tests}
    (hη : 0 < η) :
    (kept (candidatePool dir α k n P) n P T α δ Cβ η E j).card ≤ (cell η n+1)^8 := by
  let A := kept (candidatePool dir α k n P) n P T α δ Cβ η E j
  let D := range (cell η n+1)
  let reads (g : Grid) := (g.m,g.v,g.q,g.a₀,g.cut,g.h,g.s,g.b₀)
  have hcard : A.card ≤ (D ×ˢ D ×ˢ D ×ˢ D ×ˢ D ×ˢ D ×ˢ D ×ˢ D).card := by
    apply card_le_card_of_injOn reads
    · intro g hg
      obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_filter.mp (show g∈A from hg)).1
      have hz' := (mem_filter.mp hz).1
      obtain ⟨_,hl,hm,hr⟩ := mem_candidatePool.mp hz'
      obtain ⟨ha,hp,_,hc,hd,hq,_⟩ := mem_leftPool.mp hl
      obtain ⟨hs,hb,hℓ,hv,_⟩ := mem_rightPool.mp hr
      have hmem {r : ℕ} (h : r ∈ Icc 1 n) : cell η r ∈ D :=
        mem_range.mpr (Nat.lt_succ_of_le (cell_le_of_le hη (mem_Icc.mp h).1 (mem_Icc.mp h).2))
      have hq' : z.q ∈ Icc 1 n := mem_Icc.mpr
        ⟨Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hp).1,hq⟩
      have hv' : z.v ∈ Icc 1 n := mem_Icc.mpr
        ⟨Nat.mul_pos (Nat.mul_pos (mem_Icc.mp hs).1 (mem_Icc.mp hb).1) (mem_Icc.mp hℓ).1,hv⟩
      change reads (grid η z) ∈ (D ×ˢ D ×ˢ D ×ˢ D ×ˢ D ×ˢ D ×ˢ D ×ˢ D)
      simp only [reads,grid,mem_product]
      exact ⟨hmem ((mem_filter.mp hm).1),hmem hv',hmem hq',
        hmem ha,hmem hc,hmem hd,hmem hs,hmem hb⟩
    · intro g _ h _ he
      cases g
      cases h
      simpa only [reads,Prod.mk.injEq,Grid.mk.injEq] using he
  simpa only [A,D,card_product,card_range,pow_succ,pow_zero,one_mul,mul_assoc] using hcard

def markedPrimePairs (dir : Direction) (L R : ℕ × ℕ) (α : ℝ) (k n : ℕ) : Finset (Row × Row) :=
  ((rows n L.1 L.2 (cutoff n)) ×ˢ (rows n R.1 R.2 (cutoff n))).filter
    (fun r => r.1.2.Prime ∧ r.2.2.Prime ∧ physical r.1+physical r.2=n ∧
      marked α k n r.1.1 ∧ ¬B23ShoulderEnumeration.rowLargeSquare α n r.1.1 ∧
      (dir = .reversed → ¬marked α k n r.2.1))

/-- Each marked row pair occurs in exactly one pair of dyadic windows.
This partition takes place before any absolute value. -/
theorem marked_dyadic_window_partition (dir : Direction) (L R : ℕ × ℕ)
    (α : ℝ) (k n : ℕ) (w : Row × Row → ℂ) :
    (∑ i ∈ range (Nat.log 2 n+1), ∑ j ∈ range (Nat.log 2 n+1),
      ∑ r ∈ B23ShoulderEnumeration.markedWindowPairs dir L R α k n i j, w r) =
      ∑ r ∈ markedPrimePairs dir L R α k n, w r := by
  let A := markedPrimePairs dir L R α k n
  let indices := range (Nat.log 2 n+1)
  let index (r : Row × Row) := (Nat.log 2 r.1.1,Nat.log 2 r.2.1)
  have valid_window {a lo hi : ℕ} (ha : a ∈ Ioc lo hi) : window lo hi (Nat.log 2 a) a := by
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp ha
    exact ⟨hlo,hhi,Nat.pow_log_le_self _ (Nat.zero_lt_of_lt hlo).ne',
      Nat.lt_pow_succ_log_self (by decide) _⟩
  have read_window (ij : ℕ × ℕ) :
      B23ShoulderEnumeration.markedWindowPairs dir L R α k n ij.1 ij.2 =
        A.filter (fun r => index r = ij) := by
    ext r
    constructor
    · intro hr
      obtain ⟨hrows,hwa,hwb,hp,hℓ,hphase,hmark,hsq,hop⟩ := mem_filter.mp hr
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hrows,hp,hℓ,hphase,hmark,hsq,hop⟩,?_⟩
      exact Prod.ext (Nat.log_eq_of_pow_le_of_lt_pow hwa.2.2.1 hwa.2.2.2)
        (Nat.log_eq_of_pow_le_of_lt_pow hwb.2.2.1 hwb.2.2.2)
    · intro hr
      obtain ⟨hr,hidx⟩ := mem_filter.mp hr
      obtain ⟨hrows,hp,hℓ,hphase,hmark,hsq,hop⟩ := mem_filter.mp hr
      have hwa := valid_window (mem_product.mp (mem_filter.mp (mem_product.mp hrows).1).1).1
      have hwb := valid_window (mem_product.mp (mem_filter.mp (mem_product.mp hrows).2).1).1
      have hia := congrArg (fun x : ℕ × ℕ => x.1) hidx
      have hib := congrArg (fun x : ℕ × ℕ => x.2) hidx
      change Nat.log 2 r.1.1 = ij.1 at hia
      change Nat.log 2 r.2.1 = ij.2 at hib
      exact mem_filter.mpr ⟨hrows,hia ▸ hwa,hib ▸ hwb,hp,hℓ,hphase,hmark,hsq,hop⟩
  have hin (r : Row × Row) (hr : r ∈ A) : index r ∈ indices ×ˢ indices := by
    obtain ⟨hrows,hp,hℓ,_⟩ := mem_filter.mp hr
    have ha : r.1.1 ≤ n := (Nat.le_mul_of_pos_right _ hp.pos).trans
      (mem_filter.mp (mem_product.mp hrows).1).2
    have hb : r.2.1 ≤ n := (Nat.le_mul_of_pos_right _ hℓ.pos).trans
      (mem_filter.mp (mem_product.mp hrows).2).2
    simp only [index,indices,mem_product,mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.log_mono_right ha),
      Nat.lt_succ_of_le (Nat.log_mono_right hb)⟩
  change (∑ i ∈ indices, ∑ j ∈ indices, ∑ r ∈
    B23ShoulderEnumeration.markedWindowPairs dir L R α k n i j, w r) = _
  calc
    _ = ∑ ij ∈ indices ×ˢ indices, ∑ r ∈
        B23ShoulderEnumeration.markedWindowPairs dir L R α k n ij.1 ij.2, w r :=
      (sum_product _ _ (fun ij => ∑ r ∈ B23ShoulderEnumeration.markedWindowPairs
        dir L R α k n ij.1 ij.2, w r)).symm
    _ = _ := by
      simp_rw [read_window]
      exact sum_fiberwise_of_maps_to hin w

def frozenBlock (n : ℕ) (K : ℤ → ℂ) : ℂ :=
  block n (cutoff n) K (rows n (B₁ n) (Q n) (cutoff n)) (rows n (Q n) (B₃ n) (cutoff n))

theorem frozenBlock_original_integral (n : ℕ) :
    let S := fun lo hi x =>
      ∑ m ∈ range (n+1), (divisorCoefficient (cutoff n) lo hi m : ℂ) * phase (m : ℤ) x
    frozenBlock n (kernel n) = ∫ x in (0:ℝ)..1, (wide n)ᶜ.indicator
      (fun y => S (B₁ n) (Q n) y * S (Q n) (B₃ n) y * phase (-(n:ℤ)) y) x := by
  dsimp only
  unfold frozenBlock
  rw [block_eq_integral]
  simp_rw [polynomial_eq_divisor_sum]

theorem frozenBlock_prepend_marked_partition (α : ℝ) (k n : ℕ) :
    let K : ℤ → ℂ := fun h => if h=0 then 1 else 0
    let s := rows n (B₁ n) (Q n) (cutoff n)
    let t := rows n (Q n) (B₃ n) (cutoff n)
    let P := fun r : Row => marked α k n r.1
    frozenBlock n (kernel n) =
      block n (cutoff n) K (s.filter P) t +
      block n (cutoff n) K (t.filter P) (s.filter (fun r => ¬P r)) +
      block n (cutoff n) K (s.filter (fun r => ¬P r)) (t.filter (fun r => ¬P r)) -
      frozenBlock n (wideKernel n) := by
  intro K s t P
  have h : frozenBlock n (kernel n) = frozenBlock n K - frozenBlock n (wideKernel n) := by
    unfold frozenBlock block term
    simp only [kernel_eq_exact_sub_wide,K,mul_sub,sum_sub_distrib]
  rw [h]
  exact congrArg (· - frozenBlock n (wideKernel n)) (signed_mark_reconstruction n _ K s t P)

end
end B23ShoulderGeometry
