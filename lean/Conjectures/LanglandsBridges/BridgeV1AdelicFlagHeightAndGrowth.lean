import Mathlib

theorem fh_sum {F ι : Type} [Field F] (ν : F → ℤ) (h0 : ν 0 = 0)
    (ha : ∀ x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → min (ν x) (ν y) ≤ ν (x + y))
    (A : ℤ) (hA : 0 ≤ A) (f : ι → F) (T : Finset ι) (hf : ∀ i ∈ T, -A ≤ ν (f i)) :
    -A ≤ ν (∑ i ∈ T, f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.sum_empty, h0]; omega
  | insert i T hi ih =>
    rw [Finset.sum_insert hi]
    have h1 := hf i (Finset.mem_insert_self _ _)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    by_cases hx : f i = 0
    · rw [hx, zero_add]; exact h2
    by_cases hy : ∑ i ∈ T, f i = 0
    · rw [hy]; simpa using h1
    by_cases hz : f i + ∑ i ∈ T, f i = 0
    · rw [hz, h0]; omega
    exact (le_min h1 h2).trans (ha _ _ hx hy hz)

theorem fh_mul {F : Type} [Field F] (ν : F → ℤ) (h0 : ν 0 = 0)
    (hm : ∀ x y, x ≠ 0 → y ≠ 0 → ν (x * y) = ν x + ν y)
    (A B : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B) (x y : F) (hx : -A ≤ ν x) (hy : -B ≤ ν y) :
    -(A + B) ≤ ν (x * y) := by
  by_cases h : x = 0
  · rw [h, zero_mul, h0]; omega
  by_cases h' : y = 0
  · rw [h', mul_zero, h0]; omega
  rw [hm x y h h']; omega

theorem fh_mat {F : Type} [Field F] (ν : F → ℤ) (h0 : ν 0 = 0)
    (hm : ∀ x y, x ≠ 0 → y ≠ 0 → ν (x * y) = ν x + ν y)
    (ha : ∀ x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → min (ν x) (ν y) ≤ ν (x + y))
    {d : ℕ} (A B : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B) (X Y : Matrix (Fin d) (Fin d) F)
    (hX : ∀ a b, -A ≤ ν (X a b)) (hY : ∀ a b, -B ≤ ν (Y a b)) (a b : Fin d) :
    -(A + B) ≤ ν ((X * Y) a b) := by
  rw [Matrix.mul_apply]
  exact fh_sum ν h0 ha (A + B) (by omega) _ _ fun i _ =>
    fh_mul ν h0 hm A B hA hB _ _ (hX a i) (hY i b)

theorem fh_place {F : Type} [Field F] (ν : F → ℤ) (h0 : ν 0 = 0)
    (hm : ∀ x y, x ≠ 0 → y ≠ 0 → ν (x * y) = ν x + ν y)
    (ha : ∀ x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → min (ν x) (ν y) ≤ ν (x + y))
    {d : ℕ} (k : Fin d) (x u t : Fin d → F) (c : F) (hc : c ≠ 0) (A : ℤ) (hA : 0 ≤ A)
    (hx : ∀ b, x b = c * u b) (hl : c = ∑ b, x b * t b)
    (hu : ∀ b, -A ≤ ν (u b)) (ht : ∀ b, -A ≤ ν (t b)) (hk : x k ≠ 0) :
    (∀ b, max (-ν (x b / x k)) 0 ≤ ν (x k) - ν c + A) ∧
      0 ≤ ν c - ν (x k) + ∑ b, max (-ν (x b / x k)) 0 + A := by
  have hdiv : ∀ z, z ≠ 0 → ν (z / x k) = ν z - ν (x k) := by
    intro z hz
    have h := hm (z / x k) (x k) (div_ne_zero hz hk) hk
    rw [div_mul_cancel₀ _ hk] at h
    omega
  have hxb : ∀ b, x b ≠ 0 → ν c - A ≤ ν (x b) := by
    intro b hb
    have h1 : u b ≠ 0 := fun h => hb (by rw [hx b, h, mul_zero])
    have h2 := hu b
    rw [hx b, hm _ _ hc h1]
    omega
  constructor
  · intro b
    have h1 := hxb k hk
    refine max_le ?_ (by omega)
    by_cases hb : x b = 0
    · rw [hb, zero_div, h0]; omega
    · have h2 := hxb b hb
      rw [hdiv _ hb]; omega
  · have h1 : ∀ b, 0 ≤ max (-ν (x b / x k)) 0 := fun b => le_max_right _ _
    have h2 : 0 ≤ ∑ b, max (-ν (x b / x k)) 0 := Finset.sum_nonneg fun b _ => h1 b
    have h3 : c / x k = ∑ b, (x b / x k) * t b := by
      conv_lhs => rw [hl]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun b _ => by ring
    have h4 := fh_sum ν h0 ha (∑ b, max (-ν (x b / x k)) 0 + A) (by omega)
      (fun b => (x b / x k) * t b) Finset.univ fun b _ => by
        refine fh_mul ν h0 hm _ A h2 hA _ _ ?_ (ht b)
        have h5 := Finset.single_le_sum (fun b _ => h1 b) (Finset.mem_univ b)
        have h6 := le_max_left (-ν (x b / x k)) 0
        have h7 := h6.trans h5
        omega
    rw [← h3, hdiv c hc] at h4
    omega

theorem fh_deg {S : Type} {d : ℕ} (f l : S →₀ ℤ) (A : S →₀ ℕ) (y : Fin d → S →₀ ℤ)
    (hf : (f.sum fun _ z => z) = 0)
    (h1 : ∀ s b, max (-(y b s)) 0 ≤ f s - l s + A s)
    (h2 : ∀ s, 0 ≤ l s - f s + ∑ b, max (-(y b s)) 0 + A s) :
    (∀ b, (((y b).sum fun _ z => (-z).toNat : ℕ) : ℤ) ≤
      -(l.sum fun _ z => z) + ((A.sum fun _ n => n : ℕ) : ℤ)) ∧
    0 ≤ (l.sum fun _ z => z) + ∑ b, (((y b).sum fun _ z => (-z).toNat : ℕ) : ℤ) +
      ((A.sum fun _ n => n : ℕ) : ℤ) := by
  classical
  let T : Finset S := (f.support ∪ l.support ∪ A.support) ∪ Finset.univ.biUnion fun b => (y b).support
  have ef : ∑ s ∈ T, f s = 0 := by
    rw [← hf]
    refine (Finsupp.sum_of_support_subset f ?_ (fun _ z => z) fun _ _ => rfl).symm
    intro s hs
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hs))
  have el : (l.sum fun _ z => z) = ∑ s ∈ T, l s := by
    refine Finsupp.sum_of_support_subset l ?_ (fun _ z => z) fun _ _ => rfl
    intro s hs
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hs))
  have eA : ((A.sum fun _ n => n : ℕ) : ℤ) = ∑ s ∈ T, (A s : ℤ) := by
    rw [Finsupp.sum_of_support_subset A (s := T) ?_ (fun _ n => n) fun _ _ => rfl, Nat.cast_sum]
    intro s hs
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hs)
  have ey : ∀ b, (((y b).sum fun _ z => (-z).toNat : ℕ) : ℤ) = ∑ s ∈ T, max (-(y b s)) 0 := by
    intro b
    rw [Finsupp.sum_of_support_subset (y b) (s := T) ?_ (fun _ z => (-z).toNat) fun _ _ => rfl,
      Nat.cast_sum]
    · exact Finset.sum_congr rfl fun s _ => Int.ofNat_toNat _
    · intro s hs
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, hs⟩)
  constructor
  · intro b
    rw [ey, el, eA]
    have h := Finset.sum_le_sum fun s (_ : s ∈ T) => h1 s b
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ef] at h
    omega
  · rw [el, eA, Finset.sum_congr rfl fun b _ => ey b, Finset.sum_comm]
    have h := Finset.sum_nonneg fun s (_ : s ∈ T) => h2 s
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ef] at h
    omega

theorem fh_cpt {G S : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (F : S → Type) [∀ s, Field (F s)] (ν : ∀ s, F s → ℤ)
    (hν : ∀ s, ν s 0 = 0 ∧ (∀ x y, x ≠ 0 → y ≠ 0 → ν s (x*y) = ν s x + ν s y) ∧
        ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ν s x) (ν s y) ≤ ν s (x+y))
    {r d : ℕ} (R : ∀ s, Fin r → G →* Matrix (Fin d) (Fin d) (F s))
    (hb : ∀ g : G, ∃ A : S →₀ ℕ, ∀ s j a b, -(A s : ℤ) ≤ ν s (R s j g a b))
    (J : Subgroup G) (hJ : IsOpen (J : Set G))
    (hJ' : ∀ g ∈ J, ∀ s j a b, 0 ≤ ν s (R s j g a b)) (C : Set G) (hC : IsCompact C) :
    ∃ A : S →₀ ℕ, ∀ c ∈ C, ∀ s j a b, -(A s : ℤ) ≤ ν s (R s j c a b) := by
  refine hC.induction_on (p := fun C => ∃ A : S →₀ ℕ, ∀ c ∈ C, ∀ s j a b,
    -(A s : ℤ) ≤ ν s (R s j c a b)) ⟨0, fun c hc => hc.elim⟩ ?_ ?_ ?_
  · rintro s t hst ⟨A, hA⟩
    exact ⟨A, fun c hc => hA c (hst hc)⟩
  · rintro s t ⟨A, hA⟩ ⟨B, hB⟩
    refine ⟨A + B, fun c hc p j a b => ?_⟩
    have e : ((A + B) p : ℤ) = A p + B p := by rw [Finsupp.add_apply, Nat.cast_add]
    rw [e]
    rcases hc with hc | hc
    · have := hA c hc p j a b; omega
    · have := hB c hc p j a b; omega
  · intro g _
    obtain ⟨A, hA⟩ := hb g
    refine ⟨{x | g⁻¹ * x ∈ J}, mem_nhdsWithin_of_mem_nhds
      ((hJ.preimage (continuous_const.mul continuous_id)).mem_nhds ?_), A, ?_⟩
    · change g⁻¹ * g ∈ J
      rw [inv_mul_cancel]; exact J.one_mem
    · intro c hc s j a b
      have e : R s j c = R s j g * R s j (g⁻¹ * c) := by rw [← map_mul, mul_inv_cancel_left]
      have h := fh_mat (ν s) (hν s).1 (hν s).2.1 (hν s).2.2 (A s) 0 (by omega) le_rfl
        (R s j g) (R s j (g⁻¹ * c)) (fun a b => hA s j a b) (fun a b => by have := hJ' _ hc s j a b; omega) a b
      rw [e]; omega

theorem fh_two {G S : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (F : S → Type) [∀ s, Field (F s)] (ν : ∀ s, F s → ℤ)
    (hν : ∀ s, ν s 0 = 0 ∧ (∀ x y, x ≠ 0 → y ≠ 0 → ν s (x*y) = ν s x + ν s y) ∧
        ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ν s x) (ν s y) ≤ ν s (x+y))
    {r d : ℕ} (R : ∀ s, Fin r → G →* Matrix (Fin d) (Fin d) (F s))
    (hb : ∀ g : G, ∃ A : S →₀ ℕ, ∀ s j a b, -(A s : ℤ) ≤ ν s (R s j g a b))
    (J : Subgroup G) (hJ : IsOpen (J : Set G))
    (hJ' : ∀ g ∈ J, ∀ s j a b, 0 ≤ ν s (R s j g a b)) (C : Subgroup G)
    (hC : IsCompact (C : Set G)) (g : G) :
    ∃ A : S →₀ ℕ, ∀ c ∈ C, ∀ s j a b, -(A s : ℤ) ≤ ν s (R s j (c * g⁻¹) a b) ∧
      -(A s : ℤ) ≤ ν s (R s j (g * c⁻¹) a b) := by
  obtain ⟨A, hA⟩ := fh_cpt F ν hν R hb J hJ hJ' _ hC
  obtain ⟨B, hB⟩ := hb g⁻¹
  obtain ⟨B', hB'⟩ := hb g
  refine ⟨A + B + B', fun c hc s j a b => ?_⟩
  have e : ((A + B + B') s : ℤ) = A s + B s + B' s := by
    rw [Finsupp.add_apply, Finsupp.add_apply, Nat.cast_add, Nat.cast_add]
  rw [e, map_mul, map_mul]
  have h1 := fh_mat (ν s) (hν s).1 (hν s).2.1 (hν s).2.2 (A s) (B s) (by omega) (by omega) _ _
    (fun a b => hA c hc s j a b) (fun a b => hB s j a b) a b
  have h2 := fh_mat (ν s) (hν s).1 (hν s).2.1 (hν s).2.2 (B' s) (A s) (by omega) (by omega) _ _
    (fun a b => hB' s j a b) (fun a b => hA c⁻¹ (C.inv_mem hc) s j a b) a b
  constructor <;> omega

theorem fh_real {N r d : ℕ} (W : Matrix (Fin r) (Fin N) ℝ) (D₀ : Matrix (Fin N) (Fin r) ℝ)
    (hD : D₀ * W = 1) (Z : Fin N → ℝ) (q : Fin r → ℝ) (hq : ∀ j, q j = ∑ i, W j i * Z i)
    (H n : ℝ) (h1 : ∀ j, q j ≤ n) (h2 : ∀ j, -q j ≤ d * H + n) (hH : 0 ≤ H) :
    ∑ i, |Z i| ≤ (∑ i, ∑ j, |D₀ i j|) * n + (∑ i, ∑ j, |D₀ i j|) * d * H := by
  have hZ : ∀ i, Z i = ∑ j, D₀ i j * q j := by
    intro i
    have e : D₀.mulVec (W.mulVec Z) = Z := by rw [Matrix.mulVec_mulVec, hD, Matrix.one_mulVec]
    have e2 : W.mulVec Z = q := funext fun j => (hq j).symm
    rw [e2] at e
    exact (congrFun e i).symm
  have h3 : ∀ j, |q j| ≤ d * H + n := by
    intro j
    have : 0 ≤ (d : ℝ) * H := by positivity
    exact abs_le.2 ⟨by linarith [h2 j], by linarith [h1 j]⟩
  calc ∑ i, |Z i| ≤ ∑ i, ∑ j, |D₀ i j| * (d * H + n) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hZ i]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h3 j) (abs_nonneg _)
    _ = _ := by
        simp_rw [← Finset.sum_mul]
        ring

theorem fh_growth {P V : Type} [Group P] [TopologicalSpace P] [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ P V) (ℓ : V →ₗ[ℂ] ℂ) (N : ℕ) (h : P →* Multiplicative (Fin N → ℤ))
    (Q : P → Prop) (hQ : ∀ p, Q p → h p = 1 ∧ ∀ v, ℓ (τ p v) = ℓ v)
    (hh : ∀ j, IsLocallyConstant (fun p : P => Multiplicative.toAdd (h p) j))
    (hτ : ∀ v, IsLocallyConstant (fun p : P => τ p v))
    (Z₀ : Subgroup P) (χ : Z₀ →* ℂˣ) (u : Fin N → ℝ)
    (hχ : ∀ z : Z₀, (∀ v, τ z.val v = (χ z : ℂ) • v) ∧
        ‖(χ z : ℂ)‖ = Real.exp (∑ j, u j * (Multiplicative.toAdd (h z.val) j : ℝ)))
    (v : V) (A : Set P) (hA : IsCompact A) (hv : ∀ p : P, ℓ (τ p v) ≠ 0 →
        ∃ (q : P) (z : Z₀) (a : P), Q q ∧ a ∈ A ∧ p = q*z.val*a) :
    ∃ M : ℝ, 0 < M ∧ ∀ p : P, ‖ℓ (τ p v)‖ ≤
      M * Real.exp ((∑ j, |u j|) * ∑ j, |(Multiplicative.toAdd (h p) j : ℝ)|) := by
  have hc : Continuous fun a : P => ‖ℓ (τ a v)‖ *
      Real.exp (∑ j, |u j| * |(Multiplicative.toAdd (h a) j : ℝ)|) := by
    refine ((hτ v).comp fun w => ‖ℓ w‖).continuous.mul (Real.continuous_exp.comp ?_)
    exact continuous_finsetSum _ fun j _ => ((hh j).comp fun n : ℤ => |u j| * |(n : ℝ)|).continuous
  obtain ⟨M, hM⟩ := hA.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|M| + 1, by positivity, fun p => ?_⟩
  by_cases h0 : ℓ (τ p v) = 0
  · rw [h0, norm_zero]; positivity
  obtain ⟨q, z, a, hq, ha, rfl⟩ := hv p h0
  have e1 : ℓ (τ (q * z.val * a) v) = (χ z : ℂ) * ℓ (τ a v) := by
    have e : τ (q * z.val * a) v = τ q (τ z.val (τ a v)) := by
      rw [map_mul, map_mul]; rfl
    rw [e, (hQ q hq).2, (hχ z).1, map_smul, smul_eq_mul]
  have e2 : ∀ j, (Multiplicative.toAdd (h (q * z.val * a)) j : ℝ) =
      Multiplicative.toAdd (h z.val) j + Multiplicative.toAdd (h a) j := by
    intro j
    have e : h (q * z.val * a) = h z.val * h a := by rw [map_mul h, map_mul h, (hQ q hq).1, one_mul]
    rw [e, toAdd_mul, Pi.add_apply, Int.cast_add]
  have h1 := hM a ha
  rw [Real.norm_of_nonneg (by positivity)] at h1
  have h2 : ∑ j, u j * (Multiplicative.toAdd (h z.val) j : ℝ) ≤
      (∑ j, |u j| * |(Multiplicative.toAdd (h a) j : ℝ)|) +
      (∑ j, |u j|) * ∑ j, |(Multiplicative.toAdd (h (q * z.val * a)) j : ℝ)| := by
    have h3 : ∑ j, |u j| * |(Multiplicative.toAdd (h (q * z.val * a)) j : ℝ)| ≤
        (∑ j, |u j|) * ∑ j, |(Multiplicative.toAdd (h (q * z.val * a)) j : ℝ)| := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact Finset.single_le_sum
        (f := fun j => |(Multiplicative.toAdd (h (q * z.val * a)) j : ℝ)|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ j)
    refine le_trans ?_ (add_le_add le_rfl h3)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [e2 j, ← mul_add]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h4 := abs_sub ((Multiplicative.toAdd (h z.val) j : ℝ) + Multiplicative.toAdd (h a) j)
      (Multiplicative.toAdd (h a) j : ℝ)
    rw [add_sub_cancel_right] at h4
    linarith
  rw [e1, norm_mul, (hχ z).2]
  calc _ ≤ Real.exp ((∑ j, |u j| * |(Multiplicative.toAdd (h a) j : ℝ)|) +
        (∑ j, |u j|) * ∑ j, |(Multiplicative.toAdd (h (q * z.val * a)) j : ℝ)|) * ‖ℓ (τ a v)‖ :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h2) (norm_nonneg _)
    _ = (‖ℓ (τ a v)‖ * Real.exp (∑ j, |u j| * |(Multiplicative.toAdd (h a) j : ℝ)|)) *
        Real.exp ((∑ j, |u j|) * ∑ j, |(Multiplicative.toAdd (h (q * z.val * a)) j : ℝ)|) := by
        rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [le_abs_self M]) (Real.exp_pos _).le

theorem Conjectures.LanglandsBridges.BridgeV1AdelicFlagHeightAndGrowth : (by
  classical
  exact
    ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [AddCommGroup V] [Module ℂ V] (P C Γ : Subgroup G) (τ : Representation ℂ (↥P) V)
      (ℓ : V →ₗ[ℂ] ℂ) (N : ℕ) (h : ↥P →* Multiplicative (Fin N → ℤ)),
      IsCompact (C : Set G) → (∀ g : G, ∃ p : ↥P, ∃ c : ↥C, g = p.val*c.val) →
      (∀ p : ↥P, p.val ∈ Γ → h p = 1 ∧ ∀ v, ℓ (τ p v) = ℓ v) →
      (∀ j, IsLocallyConstant (fun p : ↥P => Multiplicative.toAdd (h p) j)) →
      (∀ v, IsLocallyConstant (fun p : ↥P => τ p v)) →
      ∀ (Z₀ : Subgroup (↥P)) (χ : ↥Z₀ →* ℂˣ) (u : Fin N → ℝ),
      (∀ z : ↥Z₀, (∀ v, τ z.val v = (χ z : ℂ) • v) ∧
        ‖(χ z : ℂ)‖ = Real.exp (∑ j, u j * (Multiplicative.toAdd (h z.val) j : ℝ))) →
      (∀ v : V, ∃ A : Set (↥P), IsCompact A ∧ ∀ p : ↥P, ℓ (τ p v) ≠ 0 →
        ∃ (q : ↥P) (z : ↥Z₀) (a : ↥P), q.val ∈ Γ ∧ a ∈ A ∧ p = q*z.val*a) →
      ∀ (K S : Type) [Field K] (F : S → Type) [∀ s, Field (F s)]
        (ι : ∀ s, K →+* F s) (ν : ∀ s, F s → ℤ) (div : K → S →₀ ℤ),
      (∀ s, ν s 0 = 0 ∧ (∀ x y, x ≠ 0 → y ≠ 0 → ν s (x*y) = ν s x + ν s y) ∧
        ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ν s x) (ν s y) ≤ ν s (x+y)) →
      (∀ x s, div x s = ν s (ι s x)) → (∀ x, (div x).sum (fun _ z => z) = 0) →
      ∀ (r d : ℕ) (o : Fin d)
        (ρ : Fin r → ↥Γ →* Matrix (Fin d) (Fin d) K)
        (R : ∀ s, Fin r → G →* Matrix (Fin d) (Fin d) (F s)),
      (∀ s j γ a b, R s j γ.val a b = ι s (ρ j γ a b)) →
      (∀ γ : ↥Γ, Iff (γ.val ∈ P) (∀ j i, i ≠ o → ρ j γ o i = 0)) →
      (∀ g : G, ∃ A : S →₀ ℕ, ∀ s j a b, -(A s : ℤ) ≤ ν s (R s j g a b)) →
      (∃ J : Subgroup G, IsOpen (J : Set G) ∧
        ∀ g ∈ J, ∀ s j a b, 0 ≤ ν s (R s j g a b)) →
      ∀ (W : Matrix (Fin r) (Fin N) ℝ) (D₀ : Matrix (Fin N) (Fin r) ℝ),
      D₀ * W = 1 →
      (∀ (p : ↥P) (j : Fin r), (∀ s i, i ≠ o → R s j p.val o i = 0) ∧
        (∀ s, R s j p.val o o ≠ 0) ∧
        ∃ l : S →₀ ℤ, (∀ s, l s = ν s (R s j p.val o o)) ∧
          (l.sum (fun _ z => z) : ℝ) = ∑ i, W j i * (Multiplicative.toAdd (h p) i : ℝ)) →
      ∀ (D : Type) (δ : D → ↥Γ), (∀ γ : ↥Γ, ∃! i, γ.val * (δ i).val⁻¹ ∈ P) →
      let pole := fun x : K => (div x).sum (fun _ z => (-z).toNat)
      ∃ (m : ℕ) (coord : D → Fin m → K), Function.Injective coord ∧
      let H := fun i => Finset.univ.sup (fun j => pole (coord i j))
      let Z := fun p : ↥P => Multiplicative.toAdd (h p)
      let size := fun p : ↥P => ∑ j, |(Z p j : ℝ)|
      ∃ (w : Fin N → ℝ) (B b : ℝ), 0 ≤ B ∧ 0 ≤ b ∧
      (∀ v : V, ∃ A : ℝ, 0 < A ∧ ∀ p : ↥P, ‖ℓ (τ p v)‖ ≤ A * Real.exp (b * size p)) ∧
      (∀ a : G, ∃ A : ℝ, 0 ≤ A ∧ ∀ i : D, ∃ (p : ↥P) (c : ↥C),
        (δ i).val * a = p.val * c.val ∧
        (H i : ℝ) ≤ A + ∑ j, w j * (Z p j : ℝ) ∧ size p ≤ A + B * H i)) := by
  classical
  intro G V _ _ _ _ _ _ P C Γ τ ℓ N h hC hIw hΓ hh hτ Z₀ χ u hχ hcusp K S _ F _ ι ν div hν hdiv
    hprod r d o ρ R hRρ hstab hRb hJ W D₀ hD hchar D δ hδ pole
  obtain ⟨J, hJo, hJi⟩ := hJ
  have hrow : ∀ (i : D) (j : Fin r), ∃ k, ρ j (δ i) o k ≠ 0 := by
    intro i j
    by_contra hn
    push Not at hn
    have h1 : (ρ j (δ i) * ρ j (δ i)⁻¹) o o = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun k _ => by rw [hn k, zero_mul]] at h1
    exact zero_ne_one h1
  choose k hk using hrow
  let Y : D → Fin r → Fin d → K := fun i j b => ρ j (δ i) o b / ρ j (δ i) o (k i j)
  refine ⟨r * d, fun i t => Y i (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2, ?_, ?_⟩
  · intro i i' hii
    have hY : ∀ j b, Y i j b = Y i' j b := by
      intro j b
      have h1 := congrFun hii (finProdFinEquiv (j, b))
      simpa only [Equiv.symm_apply_apply] using h1
    have hP : (δ i).val * (δ i').val⁻¹ ∈ P := by
      refine (hstab (δ i * (δ i')⁻¹)).2 fun j b hb => ?_
      have h1 : ∀ e, ρ j (δ i) o e =
          (ρ j (δ i) o (k i j) / ρ j (δ i') o (k i' j)) * ρ j (δ i') o e := by
        intro e
        have h2 : ρ j (δ i) o e / ρ j (δ i) o (k i j) = ρ j (δ i') o e / ρ j (δ i') o (k i' j) :=
          hY j e
        rw [div_eq_iff (hk i j)] at h2
        rw [h2]; ring
      rw [map_mul, Matrix.mul_apply]
      rw [Finset.sum_congr rfl fun e _ => by rw [h1 e, mul_assoc], ← Finset.mul_sum,
        ← Matrix.mul_apply, ← map_mul, mul_inv_cancel, map_one, Matrix.one_apply_ne hb.symm,
        mul_zero]
    refine (hδ (δ i)).unique ?_ hP
    rw [mul_inv_cancel]; exact P.one_mem
  intro H Z size
  have hpole : ∀ i j b, pole (Y i j b) ≤ H i := by
    intro i j b
    have h1 := Finset.le_sup (f := fun t => pole (Y i (finProdFinEquiv.symm t).1
      (finProdFinEquiv.symm t).2)) (Finset.mem_univ (finProdFinEquiv (j, b)))
    simpa only [Equiv.symm_apply_apply] using h1
  refine ⟨fun i => -∑ j, W j i, (∑ i, ∑ j, |D₀ i j|) * d, ∑ j, |u j|, by positivity,
    by positivity, ?_, ?_⟩
  · intro v
    obtain ⟨A, hA, hv⟩ := hcusp v
    exact fh_growth τ ℓ N h (fun p => p.val ∈ Γ) hΓ hh hτ Z₀ χ u hχ v A hA hv
  intro a
  obtain ⟨A, hA⟩ := fh_two F ν hν R hRb J hJo hJi C hC a
  let n : ℕ := A.sum fun _ n => n
  refine ⟨r * n + (∑ i, ∑ j, |D₀ i j|) * n, by positivity, fun i => ?_⟩
  obtain ⟨p, c, hpc⟩ := hIw ((δ i).val * a)
  refine ⟨p, c, hpc, ?_⟩
  have main : ∀ j, (∀ b, (pole (Y i j b) : ℝ) ≤ -(∑ e, W j e * (Z p e : ℝ)) + n) ∧
      0 ≤ (∑ e, W j e * (Z p e : ℝ)) + ∑ b, (pole (Y i j b) : ℝ) + n := by
    intro j
    obtain ⟨hz, hne, l, hl, hld⟩ := hchar p j
    have hpl : ∀ s, _ := fun s => fh_place (ν s) (hν s).1 (hν s).2.1 (hν s).2.2 (k i j)
      (fun b => ι s (ρ j (δ i) o b)) (fun b => R s j (c.val * a⁻¹) o b)
      (fun b => R s j (a * c.val⁻¹) b o) (R s j p.val o o) (hne s) (A s) (by omega)
      (by
        intro b
        have e : (δ i).val = p.val * (c.val * a⁻¹) := by
          rw [← mul_assoc, ← hpc, mul_inv_cancel_right]
        change ι s (ρ j (δ i) o b) = _
        rw [← hRρ, e, map_mul, Matrix.mul_apply]
        refine Finset.sum_eq_single o (fun e _ he => ?_) (fun h => absurd (Finset.mem_univ _) h)
        rw [hz s e he, zero_mul])
      (by
        have e : p.val = (δ i).val * (a * c.val⁻¹) := by
          rw [← mul_assoc, hpc, mul_inv_cancel_right]
        conv_lhs => rw [e, map_mul, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun b _ => by rw [hRρ])
      (fun b => (hA c.val c.2 s j o b).1) (fun b => (hA c.val c.2 s j b o).2)
      ((map_ne_zero (ι s)).2 (hk i j))
    have hy : ∀ s b, div (Y i j b) s = ν s (ι s (ρ j (δ i) o b) / ι s (ρ j (δ i) o (k i j))) := by
      intro s b
      rw [hdiv, map_div₀]
    have hd := fh_deg (div (ρ j (δ i) o (k i j))) l A (fun b => div (Y i j b)) (hprod _)
      (by
        intro s b
        rw [hy, hdiv, hl]
        exact (hpl s).1 b)
      (by
        intro s
        rw [Finset.sum_congr rfl fun b _ => by rw [hy], hdiv, hl]
        exact (hpl s).2)
    rw [← hld]
    constructor
    · intro b
      have h1 : ((pole (Y i j b) : ℤ) : ℝ) ≤ ((-(l.sum fun _ z => z) + (n : ℤ) : ℤ) : ℝ) :=
        Int.cast_le.2 (hd.1 b)
      push_cast at h1 ⊢
      exact h1
    · have h1 : (0 : ℝ) ≤ (((l.sum fun _ z => z) + ∑ b, (pole (Y i j b) : ℤ) + (n : ℤ) : ℤ) : ℝ) :=
        Int.cast_nonneg hd.2
      push_cast at h1 ⊢
      exact h1
  have hq1 : ∀ j, 0 ≤ -(∑ e, W j e * (Z p e : ℝ)) + n := fun j =>
    (Nat.cast_nonneg _).trans ((main j).1 o)
  have hM : 0 ≤ (∑ i, ∑ j, |D₀ i j|) * (n : ℝ) := by positivity
  constructor
  · have hT : (H i : ℝ) ≤ ∑ j, (-(∑ e, W j e * (Z p e : ℝ)) + n) := by
      refine (Nat.le_floor_iff (Finset.sum_nonneg fun j _ => hq1 j)).1
        (Finset.sup_le fun t _ => Nat.le_floor ?_)
      exact ((main _).1 _).trans (Finset.single_le_sum (fun j _ => hq1 j) (Finset.mem_univ _))
    have e : ∑ j, (-(∑ e, W j e * (Z p e : ℝ)) + n) =
        r * n + ∑ e, (-∑ j, W j e) * (Z p e : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_comm, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp_rw [neg_mul, Finset.sum_mul]
      rw [Finset.sum_neg_distrib]
      ring
    rw [e] at hT
    linarith
  · have h1 := fh_real (d := d) W D₀ hD (fun e => (Z p e : ℝ))
      (fun j => ∑ e, W j e * (Z p e : ℝ)) (fun _ => rfl) (H i) n
      (fun j => by linarith [hq1 j]) (fun j => by
        have h2 : ∑ b, (pole (Y i j b) : ℝ) ≤ d * (H i : ℝ) := by
          refine (Finset.sum_le_card_nsmul _ _ (H i : ℝ) fun b _ =>
            Nat.cast_le.2 (hpole i j b)).trans ?_
          rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith [(main j).2]) (Nat.cast_nonneg _)
    have h2 : (0 : ℝ) ≤ r * n := by positivity
    change ∑ e, |(Z p e : ℝ)| ≤ _
    linarith
