import Mathlib
import Conjectures.LanglandsBridges.V4SlAdelicRationalFourierDuality

set_option maxHeartbeats 2000000 in
theorem Conjectures.LanglandsBridges.V4SlUnramifiedQuadraticConductorParity : (by
  classical
  exact
    ∀ (k F : Type) [Field k] [Finite k] [Field F]
      [Algebra (RatFunc k) F] [FunctionField k F],
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let K := fun v : P => v.val.valuation.Completion
    let O := fun v : P => (Valued.v (R := K v)).valuationSubring
    let A := RestrictedProduct K (fun v => (O v : Set (K v))) Filter.cofinite
    ∀ [DecidableEq P] (d : F →+* A) (ψ : A → ℂˣ) (c : ∀ v, (K v)ˣ),
    let single := fun (v : P) (x : K v) => RestrictedProduct.singleAddMonoidHom O v x
    let evenOrd := fun (v : P) (x : K v) =>
      ∃ y u : (K v)ˣ, u.val ∈ O v ∧ (u⁻¹).val ∈ O v ∧ x = y.val^2 * u.val
    ringChar F ≠ 2 →
    (∀ a w, (d a) w = (↑(WithVal.toVal w.val.valuation a) : K w)) →
    Continuous ψ → (∀ x y, ψ (x+y) = ψ x * ψ y) →
    (∀ a, ψ (d a) = 1) → (∃ x, ψ x ≠ 1) →
    Set.Finite {v | c v ≠ 1} →
    (∀ v (x : K v), (∀ t ∈ O v, ψ (single v (x*t)) = 1) ↔
      ∃ y ∈ O v, x = (c v).val * y) →
    ∀ b : Fˣ, (∀ v, evenOrd v (d b.val v)) →
    ∀ a : Fˣ,
      let S := {v : P | ¬ evenOrd v ((c v).val * d a.val v) ∧
        ¬ ∃ z : K v, z^2 = d b.val v}
      S.Finite ∧ Even S.ncard) := by
  classical
  have separate {F A : Type} [Field F] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
      (d : F →+* A) (ψ : A → ℂˣ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
      (hf : ∀ f : A → ℂ, IsLocallyConstant f → (∀ a x, f (x + d a) = f x) →
          ∃! c : F →₀ ℂ, ∀ x, f x = ∑ a ∈ c.support, c a * (ψ (d a * x) : ℂ))
      (L : AddSubgroup A) (hL : IsOpen (L : Set A)) (x : A)
      (hx : ∀ a : F, (∀ l ∈ L, ψ (d a * l) = 1) → ψ (d a * x) = 1) :
      ∃ a, x - d a ∈ L := by
    classical
    let W := L ⊔ d.toAddMonoidHom.range
    have hmem (z : A) : z ∈ W ↔ ∃ a, z - d a ∈ L := by
      constructor
      · intro hz
        obtain ⟨l,hl,y,⟨a,rfl⟩,rfl⟩ := AddSubgroup.mem_sup.mp hz
        exact ⟨a, by change l + d a - d a ∈ L; rwa [add_sub_cancel_right]⟩
      · rintro ⟨a,ha⟩
        exact AddSubgroup.mem_sup.mpr ⟨_,ha,d a,⟨a,rfl⟩,sub_add_cancel _ _⟩
    let f : A → ℂ := fun z => if z ∈ W then 1 else 0
    have hp (l : A) (hl : l ∈ W) (z : A) : f (z+l) = f z := by
      simp only [f, W.add_mem_cancel_right hl]
    have hlc : IsLocallyConstant f := by
      intro U
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      have ho : IsOpen {t : A | t-z ∈ L} := hL.preimage (continuous_id.sub continuous_const)
      apply Filter.mem_of_superset (ho.mem_nhds (show z-z ∈ L by simp))
      intro t ht
      have h := hp (t-z) ((show L ≤ W from le_sup_left) ht) z
      rw [add_sub_cancel] at h
      exact show f t ∈ U from h.symm ▸ (show f z ∈ U from hz)
    obtain ⟨c,hc,hu⟩ := hf f hlc (fun a => hp (d a) ((hmem _).mpr ⟨a, by simp⟩))
    have hvan (a : F) (hm : a ∈ c.support) (l : A) (hl : l ∈ L) : ψ (d a * l) = 1 := by
      let b : F →₀ ℂ := Finsupp.onFinset c.support
        (fun i => c i * (ψ (d i * l) : ℂ))
        (by intro i hi; exact Finsupp.mem_support_iff.mpr fun e => hi (by simp [e]))
      have hb (i) : b i = c i * (ψ (d i * l) : ℂ) := rfl
      have he : b.support = c.support := by
        ext i
        simp [Finsupp.mem_support_iff, hb, (ψ (d i * l)).ne_zero]
      have eq : b = c := by
        apply hu
        intro y
        rw [← hp l ((show L ≤ W from le_sup_left) hl) y,hc,he]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hb,mul_add,ha,Units.val_mul]
        ring
      apply Units.ext
      apply mul_left_cancel₀ (Finsupp.mem_support_iff.mp hm)
      rw [Units.val_one,mul_one,← hb,eq]
    have hfx : f x = f 0 := by
      rw [hc,hc]
      refine Finset.sum_congr rfl fun a hm => ?_
      rw [mul_zero,hx a (hvan a hm)]
      have h0 : ψ 0 = 1 := by
        apply mul_left_cancel (a := ψ 0)
        rw [← ha,zero_add,mul_one]
      rw [h0]
    apply (hmem _).mp
    by_contra h
    simp [f,h] at hfx
  have average {V : Type} [AddCommGroup V] [Fintype V] (W : AddSubgroup V) [Fintype W]
      (q : V → ℂ) (hw : ∀ x ∈ W, q x = 1)
      (hb : ∀ x, x ∉ W → ∃ w : W, ∃ a : ℂ, a ≠ 1 ∧ ∀ t : W, q (x + (t+w).val) = a*q (x+t.val)) :
      ∑ x, q x = Fintype.card W := by
    classical
    have h (x : V) : ∑ t : W, q (x+t.val) = if x ∈ W then (Fintype.card W : ℂ) else 0 := by
      by_cases hx : x ∈ W
      · rw [if_pos hx]
        simp [fun t : W => hw _ (W.add_mem hx t.property)]
      rw [if_neg hx]
      obtain ⟨w,a,ha,he⟩ := hb x hx
      have hh := Equiv.sum_comp (Equiv.addRight w) (fun t : W => q (x+t.val))
      simp only [Equiv.coe_addRight, he, ← Finset.mul_sum] at hh
      by_contra hn
      exact ha ((mul_eq_right₀ hn).mp hh)
    have he := congrArg (fun f : V → ℂ => ∑ x, f x) (funext h)
    rw [Finset.sum_comm] at he
    have ht (t : W) : ∑ x, q (x + t.val) = ∑ x, q x := Equiv.sum_comp (Equiv.addRight t.val) q
    simp only [ht,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.sum_filter] at he
    have hcard : (Finset.univ.filter (fun x => x ∈ W)).card = Fintype.card W := by
      rw [← Fintype.card_subtype]
    rw [hcard] at he
    exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero) he
  have charSum {K : Type} [Field K] [Fintype K] [DecidableEq K] (hK : ringChar K ≠ 2)
      (f : K → ℂ) (hf : ∑ x, f x = 0) (u : Kˣ) :
      ∑ x, f (u.val * x^2) = (quadraticChar K u.val : ℂ) * ∑ x, f (x^2) := by
    classical
    have fsum (g : K → ℂ) : ∑ x, g (x^2) = ∑ y, ((quadraticChar K y : ℂ) + 1) * g y := by
      calc
        _ = ∑ x : K, ∑ y : K, if x^2 = y then g y else 0 := by simp
        _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
          congr 1
          have he : Finset.univ.filter (fun x : K => x ^ 2 = y) = {x : K | x^2 = y}.toFinset := by ext; simp
          rw [he]
          exact_mod_cast quadraticChar_card_sqrts hK y
    have e := Equiv.sum_comp (Equiv.mulLeft₀ u.val u.ne_zero) (fun y : K => (quadraticChar K y : ℂ) * f y)
    have z := Equiv.sum_comp (Equiv.mulLeft₀ u.val u.ne_zero) f
    change ∑ y, f (u.val*y) = _ at z
    change ∑ y, (quadraticChar K (u.val*y) : ℂ) * f (u.val*y) = _ at e
    simp only [map_mul,Int.cast_mul,mul_assoc,← Finset.mul_sum] at e
    rw [fsum (fun t => f (u.val*t)),fsum f]
    simp only [add_mul,one_mul,Finset.sum_add_distrib,z,hf,add_zero]
    rw [← e,← mul_assoc,← sq, ← Int.cast_pow, quadraticChar_sq_one u.ne_zero,Int.cast_one,one_mul]
  have liftRoot {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [Valued K Γ]
      (hO : IsCompact ((Valued.v (R := K)).valuationSubring : Set K))
      (h2 : Valued.v (2 : K) = 1) (u : K) (hu : Valued.v u = 1)
      (y : K) (hy : Valued.v y ≤ 1) (hy' : Valued.v (u-y^2) < 1) :
      ∃ x : K, x^2 = u := by
    classical
    by_contra! h
    let v := Valued.v (R := K)
    let f (x : K) := u-x^2
    have hn (x : K) : f x ≠ 0 := sub_ne_zero.mpr (h x).symm
    let U (x : K) := {z : K | v (f z) = v (f x)}
    have ho (x : K) : IsOpen (U x) := by
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      have hf : Continuous f := continuous_const.sub (continuous_id.pow 2)
      have H := (hf.continuousAt (x := z)).eventually (Valued.locally_const (v.ne_zero_iff.mpr (hn z)))
      exact H.mono fun t ht => ht.trans hz
    obtain ⟨s,hs⟩ := hO.elim_finite_subcover U ho (fun z _ => Set.mem_iUnion.mpr ⟨z,rfl⟩)
    have hv (z : K) (hz : v z ≤ 1) : ∃ i ∈ s, v (f z) = v (f i) :=
      by obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp (hs hz); exact ⟨i,hi,he⟩
    obtain ⟨i,hi,hiy⟩ := hv y hy
    obtain ⟨x,hx,hm⟩ := s.exists_min_image (fun z => v (f z)) ⟨i,hi⟩
    have hx' : v (f x) < 1 := lt_of_le_of_lt (hm i hi) (hiy ▸ hy')
    have vx : v x = 1 := by
      have H := Valuation.map_add_eq_of_lt_left v (show v (f x) < v (-u) by rw [Valuation.map_neg,hu]; exact hx')
      rw [show -u + f x = -(x^2) by dsimp [f]; ring, Valuation.map_neg,map_pow,Valuation.map_neg,hu] at H
      exact (pow_left_inj₀ zero_le zero_le (by decide : (2:ℕ) ≠ 0)).mp (H.trans (one_pow 2).symm)
    have hd : v (2*x) = 1 := by rw [map_mul,h2,vx,one_mul]
    have hd0 : 2*x ≠ 0 := v.ne_zero_iff.mp (hd ▸ one_ne_zero)
    let z := f x / (2*x)
    have vz : v z = v (f x) := by dsimp only [z]; rw [map_div₀,hd,div_one]
    obtain ⟨j,hj,hj'⟩ := hv (x+z) ((v.map_add x z).trans (max_le vx.le (vz.trans_lt hx').le))
    have e : f (x+z) = -(z^2) := by
      have hz : z * (2*x) = u-x^2 := div_mul_cancel₀ _ hd0
      dsimp only [f]
      linear_combination -hz
    have := hm j hj
    rw [← hj',e,Valuation.map_neg,map_pow,vz,pow_two] at this
    exact (not_lt_of_ge this) (mul_lt_of_lt_one_right (v.pos_iff.mpr (hn x)) hx')
  have parity {ι : Type} [Fintype ι] [DecidableEq ι] (K : ι → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
      (u : ∀ i, (K i)ˣ) (f : ∀ i, K i → ℂ) (s : Finset ι)
      (hl : ∀ i, ∑ x, f i ((u i).val*x^2) =
        (if i ∈ s then (-1 : ℂ) else 1) * ∑ x, f i (x^2))
      (h : 0 < (∑ x : ∀ i, K i, ∏ i, f i (x i ^ 2)).re)
      (h' : 0 < (∑ x : ∀ i, K i, ∏ i, f i ((u i).val*x i ^ 2)).re) :
      Even s.card := by
    classical
    have p (g : ∀ i, K i → ℂ) :
        (∑ x : ∀ i, K i, ∏ i, g i (x i)) = ∏ i, ∑ x, g i x := by
      rw [← Fintype.prod_sum]
    have hh := p (fun i x => f i ((u i).val*x^2))
    simp only [hl,Finset.prod_mul_distrib] at hh
    have he : (∏ i, if i ∈ s then (-1 : ℂ) else 1) = (-1)^s.card := by
      rw [← Finset.prod_filter,show Finset.univ.filter (· ∈ s) = s by ext; simp,
        Finset.prod_const]
    by_contra hn
    have ho := Nat.not_even_iff_odd.mp hn
    rw [he,ho.neg_one_pow,neg_one_mul,← p (fun i x => f i (x^2))] at hh
    rw [hh,Complex.neg_re] at h'
    linarith
  have rationalGauss {F A V : Type} [Field F] [CommRing A] [AddCommGroup V] [Fintype V]
      (d : F →+* A) (ψ : A → ℂˣ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
      (hd : ∀ a, ψ (d a) = 1) (t : Fˣ) (ht : (2:F) ≠ 0)
      (H : AddSubgroup A) (p : H →+ V) (hp : Function.Surjective p)
      (q : V → ℂ) (hq : ∀ x : H, q (p x) = (ψ (d t.val * x.val^2) : ℂ))
      (hs : ∀ x : H, (∀ a : F, d (a/(2*t.val)) ∈ H → ψ (d a * x.val) = 1) →
        ∃ z : H, p z = p x ∧ z.val ∈ Set.range d)
      :
      ∃ W : AddSubgroup V, (∀ x ∈ W, q x = 1) ∧
        ∀ x, x ∉ W → ∃ w : W, ∃ a : ℂ, a ≠ 1 ∧ ∀ r : W, q (x + (r+w).val) = a*q (x+r.val) := by
    classical
    let W := (d.toAddMonoidHom.range.comap H.subtype).map p
    have hmem (v : V) : v ∈ W ↔ ∃ z : H, z.val ∈ Set.range d ∧ p z = v := Iff.rfl
    refine ⟨W,?_,?_⟩
    · intro v hv
      obtain ⟨z,⟨a,ha'⟩,rfl⟩ := (hmem v).mp hv
      rw [hq,← ha',← map_pow,← map_mul,hd,Units.val_one]
    intro v hv
    obtain ⟨x,rfl⟩ := hp v
    have he : ¬∀ a : F, d (a/(2*t.val)) ∈ H → ψ (d a * x.val) = 1 := by
      intro e
      obtain ⟨z,hz,hz'⟩ := hs x e
      exact hv ((hmem _).mpr ⟨z,hz',hz⟩)
    push Not at he
    obtain ⟨a,haH,hne⟩ := he
    let b := a/(2*t.val)
    let z : H := ⟨d b,haH⟩
    have hz : p z ∈ W := (hmem _).mpr ⟨z,⟨b,rfl⟩,rfl⟩
    refine ⟨⟨p z,hz⟩, (ψ (d a * x.val) : ℂ),fun e => hne (Units.ext e),?_⟩
    intro r
    obtain ⟨y,⟨c,hc⟩,hy⟩ := (hmem _).mp r.property
    change q (p x + (r.val + p z)) = _ * q (p x + r.val)
    rw [← hy,← map_add,← map_add,← map_add,hq,hq]
    have hb : 2*d t.val*d b = d a := by
      rw [← map_ofNat d 2,← map_mul,← map_mul,mul_div_cancel₀ _ (mul_ne_zero ht t.ne_zero)]
    change (ψ (d t.val * (x.val + (y.val + d b))^2) : ℂ) = _ * (ψ (d t.val * (x.val + y.val)^2) : ℂ)
    rw [← hc,show d t.val * (x.val + (d c + d b))^2 =
        (d a * x.val + d t.val * (x.val + d c)^2) + d (a*c+t.val*b^2) by
          rw [map_add,map_mul,map_mul,map_pow,← hb]; ring,ha,ha,hd,mul_one,Units.val_mul]
  have factor {ι : Type} [DecidableEq ι] (R : ι → Type) [∀ i, CommRing (R i)]
      [∀ i, TopologicalSpace (R i)]
      (f : (∀ i, R i) → ℂˣ) (hf : IsLocallyConstant f) (ha : ∀ x y, f (x+y) = f x * f y)
      (s : Finset ι) (x : ∀ i, R i) (hx : ∀ i, i ∉ s → f (Pi.single i (x i)) = 1) :
      f x = ∏ i ∈ s, f (Pi.single i (x i)) := by
    classical
    have hlim : Filter.Tendsto (fun t : Finset ι => ∑ i ∈ t, Pi.single i (x i))
        Filter.atTop (nhds x) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply Filter.Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [Filter.eventually_ge_atTop ({i} : Finset ι)] with t ht
      have hi : i ∈ t := ht (by simp)
      rw [Finset.sum_apply,Finset.sum_eq_single_of_mem i hi]
      · simp
      · intro j _ hj
        exact Pi.single_eq_of_ne (Ne.symm hj) _
    have h0 : f 0 = 1 := by
      apply mul_left_cancel (a := f 0)
      rw [← ha,zero_add,mul_one]
    have hp (t : Finset ι) : f (∑ i ∈ t, Pi.single i (x i)) = ∏ i ∈ t, f (Pi.single i (x i)) := by
      induction t using Finset.induction_on with
      | empty => simp [h0]
      | @insert i t hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,ha,ih]
    obtain ⟨t,ht,he⟩ := ((Filter.eventually_ge_atTop s).and
      (hlim.eventually ((hf.isOpen_fiber (f x)).mem_nhds (show x ∈ f ⁻¹' {f x} from rfl)))).exists
    change f (∑ i ∈ t, Pi.single i (x i)) = f x at he
    rw [← he,hp]
    exact (Finset.prod_subset ht (fun i _ h => hx i h)).symm
  have halfOrder {k F : Type} [Field k] [Finite k] [Field F] [Algebra k F]
      (v : ValuationSubring F) [IsDiscreteValuationRing v] :
      let K := v.valuation.Completion
      let O := (Valued.v (R := K)).valuationSubring
      ∀ m : Kˣ, ∃ r : Kˣ, m.val / r.val^2 ∈ O ∧
        ∀ x : K, Valued.v x < 1 → x * r.val^2 / m.val ∈ O := by
    classical
    intro K O m
    let w := ResearchSupport.Defs.Ramanujan.asCurvePlace k v
    let e : F →+* K := UniformSpace.Completion.coeRingHom.comp (WithVal.equiv v.valuation).symm.toRingHom
    have ev (x : F) : Valued.v (e x) = v.valuation x :=
      (Valued.valuedCompletion_apply _).trans (WithVal.valued_toVal _ _)
    obtain ⟨a,ha⟩ := v.valuation_surjective (Valued.v m.val)
    have ha0 : a ≠ 0 := by
      intro h
      rw [h,map_zero] at ha
      exact m.ne_zero ((map_eq_zero _).mp ha.symm)
    obtain ⟨p,hp⟩ := w.exists_ord_eq_one
    have hp0 : p ≠ 0 := by intro h; rw [h,w.ord_zero] at hp; omega
    let q := p ^ (w.ord a / 2 : ℤ)
    have hq : q ≠ 0 := zpow_ne_zero _ hp0
    have ho : w.ord (q^2) = 2 * (w.ord a / 2) := by
      rw [pow_two,w.ord_mul hq hq]
      simp only [q,w.ord_zpow,hp,mul_one,two_mul]
    refine ⟨Units.mk0 (e q) ((map_ne_zero_iff e e.injective).mpr hq),?_,?_⟩
    · change Valued.v (m.val / (e q)^2) ≤ 1
      rw [← map_pow, map_div₀, ev, ← ha, ← map_div₀, v.valuation_le_one_iff]
      apply w.mem_toValuationSubring_of_ord_nonneg
      rw [div_eq_mul_inv,w.ord_mul ha0 (inv_ne_zero (pow_ne_zero 2 hq)),w.ord_inv,ho]
      omega
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    obtain ⟨z,hz⟩ := v.valuation_surjective (Valued.v x)
    have hz0 : z ≠ 0 := by
      intro h
      rw [h,map_zero] at hz
      exact hx0 ((map_eq_zero _).mp hz.symm)
    have hz' : v.valuation z < 1 := hz.trans_lt hx
    have hzv : z ∈ v := (v.valuation_le_one_iff _).mp hz'.le
    have hi : (⟨z,hzv⟩ : v) ∈ IsLocalRing.maximalIdeal v :=
      (v.valuation_lt_one_iff _).mpr hz'
    have hiw : (⟨z,hzv⟩ : w.toValuationSubring) ∈ IsLocalRing.maximalIdeal w.toValuationSubring := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hi ⊢
      exact hi
    have hzord := ((w.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos hzv).mp hiw).resolve_left hz0
    change Valued.v (x * (e q)^2 / m.val) ≤ 1
    rw [← map_pow,map_div₀,map_mul,ev,← hz,← ha,← map_mul,← map_div₀,v.valuation_le_one_iff]
    apply w.mem_toValuationSubring_of_ord_nonneg
    rw [div_eq_mul_inv,w.ord_mul (mul_ne_zero hz0 (pow_ne_zero 2 hq)) (inv_ne_zero ha0),
      w.ord_inv,w.ord_mul hz0 (pow_ne_zero 2 hq),ho]
    omega
  have finiteResidue {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [Valued K Γ] :
      let O := (Valued.v (R := K)).valuationSubring
      IsCompact (O : Set K) →
      Finite (IsLocalRing.ResidueField O) ∧
      ∀ z : O, IsLocalRing.residue O z = 0 ↔ Valued.v z.val < 1 := by
    classical
    intro O hc
    let v := Valued.v (R := K)
    have hr (z : O) : IsLocalRing.residue O z = 0 ↔ v z.val < 1 := by
      rw [IsLocalRing.residue_eq_zero_iff,O.valuation_lt_one_iff]
      exact (Valuation.isEquiv_valuation_valuationSubring v).lt_one_iff_lt_one.symm
    refine ⟨?_,hr⟩
    let U (x : O) := {y : K | v (y-x.val) < 1}
    have hu (x : O) : IsOpen (U x) := by
      have h := (Valued.isOpen_ball K 1).preimage (continuous_id.sub (continuous_const (y := x.val)))
      convert h using 1
      ext y
      change v (y-x.val) < 1 ↔ v.restrict (y-x.val) < 1
      rw [← map_one v.restrict, v.restrict_lt_iff,map_one]
    obtain ⟨s,hs⟩ := hc.elim_finite_subcover U hu (by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,show v (x-x) < 1 by simp⟩)
    apply Finite.of_surjective (fun x : s => IsLocalRing.residue O x.val)
    intro t
    obtain ⟨y,rfl⟩ := IsLocalRing.residue_surjective (R := O) t
    obtain ⟨x,hx,he⟩ := Set.mem_iUnion₂.mp (hs y.property)
    refine ⟨⟨x,hx⟩,?_⟩
    exact (sub_eq_zero.mp (by rw [← map_sub,hr]; exact he)).symm
  have descend {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [Valued K Γ] :
      let O := (Valued.v (R := K)).valuationSubring
      ∀ [Fintype (IsLocalRing.ResidueField O)] (f : K → ℂˣ),
      (∀ z : O, IsLocalRing.residue O z = 0 ↔ Valued.v z.val < 1) →
      (∀ x y, f (x+y) = f x * f y) →
      (∀ x : K, Valued.v x < 1 → f x = 1) →
      (¬ ∀ x ∈ O, f x = 1) →
      ∃ g : IsLocalRing.ResidueField O → ℂ, (∑ x, g x) = 0 ∧
        ∀ x : O, g (IsLocalRing.residue O x) = (f x.val : ℂ) := by
    classical
    intro O ft f hr ha hvan hn
    let r := IsLocalRing.residue O
    choose l hl using IsLocalRing.residue_surjective (R := O)
    let g : IsLocalRing.ResidueField O → ℂ := fun x => (f (l x).val : ℂ)
    have he (x : O) : g (r x) = (f x.val : ℂ) := by
      have h : r (l (r x) - x) = 0 := by rw [map_sub,show r (l (r x)) = r x from hl _,sub_self]
      have h' : f ((l (r x)).val - x.val) = 1 := hvan _ ((hr _).mp h)
      have he := ha ((l (r x)).val - x.val) x.val
      rw [sub_add_cancel,h',one_mul] at he
      exact congrArg Units.val he
    refine ⟨g,?_,he⟩
    push Not at hn
    obtain ⟨a,ha',hne⟩ := hn
    let z : O := ⟨a,ha'⟩
    have htr (y : IsLocalRing.ResidueField O) : g (y+r z) = (f a : ℂ) * g y := by
      obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective (R := O) y
      change g (r x + r z) = _ * g (r x)
      rw [← map_add,he,he]
      change (f (x.val+a) : ℂ) = _
      rw [add_comm,ha,Units.val_mul]
    have heq := Equiv.sum_comp (Equiv.addRight (r z)) g
    simp only [Equiv.coe_addRight,htr,← Finset.mul_sum] at heq
    by_contra h
    exact hne (Units.ext ((mul_eq_right₀ h).mp heq))
  have testDual {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [Valued K Γ] :
      let O := (Valued.v (R := K)).valuationSubring
      ∀ (f : K → ℂˣ) (g : Kˣ),
      (∀ x : K, (∀ y ∈ O, f (x*y) = 1) ↔ x / g.val ∈ O) →
      g.val ∈ O →
      (∀ x, Valued.v x < 1 → x / g.val ∈ O) →
      ∀ z : K, (∀ y ∈ O, (g.val⁻¹ ∈ O ∨ Valued.v y < 1) → f (z*y) = 1) → z ∈ O := by
    intro O f g hc hg hm z hz
    by_cases h : g.val⁻¹ ∈ O
    · have h' := (hc z).mp (fun y hy => hz y hy (.inl h))
      simpa only [div_mul_cancel₀ _ g.ne_zero] using mul_mem h' hg
    have hl : Valued.v g.val < 1 := by
      apply lt_of_le_of_ne (show Valued.v g.val ≤ 1 from hg)
      intro e
      apply h
      change Valued.v g.val⁻¹ ≤ 1
      rw [map_inv₀,e,inv_one]
    have h' := (hc (z*g.val)).mp (by
      intro y hy
      rw [mul_assoc]
      refine hz _ (mul_mem hg hy) (.inr ?_)
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (show Valued.v y ≤ 1 from hy)) hl)
    rwa [mul_div_cancel_right₀ _ g.ne_zero] at h'
  have lattice {F A V : Type} [Field F] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
      [AddCommGroup V] (d : F →+* A) (ψ : A → ℂˣ) (t : Fˣ)
      (O : Subring A) (p : O →+ V) (hp : Function.Surjective p)
      (U : Aˣ) (q : V → ℂ)
      (hq : ∀ x : O, q (p x) = (ψ (d t.val * (U.val*x.val)^2) : ℂ))
      (hopen : IsOpen {z : A | ∃ x : O, p x = 0 ∧ x.val = z})
      (hdual : ∀ a : F, (∀ y : O, p y = 0 → ψ (d a * (U.val*y.val)) = 1) →
          (U⁻¹).val * d (a/(2*t.val)) ∈ O)
      (hsep : ∀ (L : AddSubgroup A), IsOpen (L : Set A) → ∀ x : A,
        (∀ a : F, (∀ l ∈ L, ψ (d a * l) = 1) → ψ (d a * x) = 1) → ∃ a, x - d a ∈ L) :
      ∃ (H : AddSubgroup A) (r : H →+ V), Function.Surjective r ∧
        (∀ x : H, q (r x) = (ψ (d t.val * x.val^2) : ℂ)) ∧
        (∀ x : H, (∀ a : F, d (a/(2*t.val)) ∈ H → ψ (d a * x.val) = 1) →
          ∃ z : H, r z = r x ∧ z.val ∈ Set.range d) := by
    classical
    let e : A →+ A := AddMonoidHom.mulLeft (U⁻¹).val
    let H := O.toAddSubgroup.comap e
    let j : H →+ O := (e.comp H.subtype).codRestrict O.toAddSubgroup (fun x => x.property)
    let r := p.comp j
    have hj (x : H) : U.val * (j x).val = x.val := by
      change U.val * ((U⁻¹).val*x.val) = _
      rw [← mul_assoc,Units.mul_inv,one_mul]
    have hU (y : O) : e (U.val*y.val) = y.val := by
      change (U⁻¹).val * (U.val*y.val) = _
      rw [← mul_assoc,Units.inv_mul,one_mul]
    refine ⟨H,r,?_,?_,?_⟩
    · intro v
      obtain ⟨y,rfl⟩ := hp v
      let z : H := ⟨U.val*y.val,show e (U.val*y.val) ∈ O by rw [hU]; exact y.property⟩
      exact ⟨z,congrArg p (show j z = y from Subtype.ext (hU y))⟩
    · intro x
      exact (hq (j x)).trans (by rw [hj])
    intro x hx
    let L := (p.ker.map O.subtype.toAddMonoidHom).comap e
    have ho : IsOpen (L : Set A) :=
      hopen.preimage (show Continuous e from continuous_const.mul continuous_id)
    obtain ⟨a,ha⟩ := hsep L ho x.val (by
      intro a h
      apply hx
      change (U⁻¹).val * d (a/(2*t.val)) ∈ O
      exact hdual a (fun y hy => h _ (show U.val*y.val ∈ L from ⟨y,hy,(hU y).symm⟩)))
    obtain ⟨y,hy,he⟩ := ha
    change y.val = e (x.val-d a) at he
    let w : H := ⟨x.val-d a, show e (x.val-d a) ∈ O by rw [← he]; exact y.property⟩
    have hw : r w = 0 := by
      change p (j w) = 0
      rw [show j w = y from Subtype.ext he.symm]
      exact hy
    exact ⟨x-w,by rw [map_sub,hw,sub_zero],a,(sub_sub_cancel _ _).symm⟩
  have liftUnit {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [Valued K Γ] :
      let O := (Valued.v (R := K)).valuationSubring
      ∀ (u b y : Kˣ), u.val ∈ O → (u⁻¹).val ∈ O → b.val = y.val^2*u.val →
      (∀ z : O, IsLocalRing.residue O z = 0 ↔ Valued.v z.val < 1) →
      (∀ z : K, Valued.v z ≤ 1 → Valued.v (u.val-z^2) < 1 → ∃ x : K, x^2 = u.val) →
      ∃ w : (IsLocalRing.ResidueField O)ˣ,
        (∀ z : O, ∀ t : O, t.val = u.val*z.val →
          IsLocalRing.residue O t = w.val * IsLocalRing.residue O z) ∧
        (IsSquare w.val ↔ ∃ j : K, j^2 = b.val) := by
    intro O u b y hu hi hb hr hl
    let U : Oˣ := ⟨⟨u.val,hu⟩,⟨(u⁻¹).val,hi⟩,Subtype.ext u.mul_inv,Subtype.ext u.inv_mul⟩
    let r := IsLocalRing.residue O
    let w := Units.map r.toMonoidHom U
    refine ⟨w,fun z t ht => ?_,?_⟩
    · change r t = r U.val * r z
      rw [← map_mul,show t = U.val*z from Subtype.ext ht]
    constructor
    · rintro ⟨t,ht⟩
      obtain ⟨a,rfl⟩ := IsLocalRing.residue_surjective (R := O) t
      have he : r (U.val-a^2) = 0 := by
        rw [map_sub,map_pow,sub_eq_zero,pow_two]
        exact ht
      obtain ⟨x,hx⟩ := hl a.val a.property ((hr _).mp he)
      exact ⟨y.val*x,by rw [mul_pow,hx,hb]⟩
    rintro ⟨j,hj⟩
    have e : (j/y.val)^2 = u.val := by rw [div_pow,hj,hb,mul_div_cancel_left₀ _ (pow_ne_zero 2 y.ne_zero)]
    have hm : j/y.val ∈ O := by
      change Valued.v (j/y.val) ≤ 1
      have h : Valued.v u.val ≤ 1 := hu
      rw [← e,map_pow] at h
      exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) zero_le (by rwa [one_pow])
    let a : O := ⟨j/y.val,hm⟩
    refine ⟨r a,?_⟩
    change r U.val = r a * r a
    rw [← map_mul,← pow_two,show a^2 = U.val from Subtype.ext e]
  intro k F _ _ _ _ _ P K O A dec d ψ c single evenOrd hodd hd hcont hadd htriv hne hc hcond b hb a S
  letI : Fact (∀ w : P, IsOpen (O w : Set (K w))) := ⟨fun _ => Valued.isOpen_valuationSubring _⟩
  letI : IsTopologicalRing A := by unfold A; infer_instance
  let D (v : P) : F →+* K v := UniformSpace.Completion.coeRingHom.comp
    (WithVal.equiv v.val.valuation).symm.toRingHom
  have hD (x : F) (v : P) : d x v = D v x := hd x v
  let m (v : P) := c v * Units.map (D v).toMonoidHom a
  let T := {v : P | ¬ evenOrd v (m v).val}
  have hT : T.Finite := by
    have ha (u : Fˣ) : Set.Finite {v | D v u.val ∉ O v} := by
      simp_rw [← hD]
      exact Filter.eventually_cofinite.mp (d u.val).property
    refine ((hc.union (ha a)).union (ha a⁻¹)).subset ?_
    intro v hv
    by_contra e
    simp only [Set.mem_union,Set.mem_setOf_eq,not_or,not_not] at e
    apply hv
    refine ⟨1,Units.map (D v).toMonoidHom a,e.1.2,?_,?_⟩
    · rw [← map_inv]
      exact e.2
    · simp [m,e.1.1]
  have hS : S.Finite := hT.subset fun v hv => by
    change ¬evenOrd v ((c v).val*D v a.val)
    rw [← hD]
    exact hv.1
  refine ⟨hS,?_⟩
  letI : Algebra k F := ((algebraMap (RatFunc k) F).comp (algebraMap k (RatFunc k))).toAlgebra
  have htwo : (2 : F) ≠ 0 := by
    intro e
    have h : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by exact_mod_cast e)
    exact hodd ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left (fun he => one_ne_zero (α := F) (by simpa only [he,Nat.cast_one] using (ringChar.Nat.cast_ringChar : (ringChar F : F) = 0))))
  have hval (v : P) : Valued.v (2 : K v) = 1 := by
    have h (x : k) : Valued.v (D v (algebraMap k F x)) ≤ 1 := by
      rw [show Valued.v (D v (algebraMap k F x)) = v.val.valuation (algebraMap k F x) from
        (Valued.valuedCompletion_apply _).trans (WithVal.valued_toVal _ _),v.val.valuation_le_one_iff]
      exact ResearchSupport.Defs.Ramanujan.finiteConstants _ _ _
    have hl := h 2
    have hr := h (2⁻¹)
    rw [map_ofNat,map_ofNat] at hl
    rw [map_inv₀,map_ofNat,map_inv₀,map_ofNat,map_inv₀] at hr
    have hne : (2 : K v) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero_iff (D v) (D v).injective).mpr htwo
    exact le_antisymm hl ((inv_le_one₀ (Valued.v.pos_iff.mpr hne)).mp hr)
  let unitAt := fun (v : P) (x : (K v)ˣ) => x.val ∈ O v ∧ (x⁻¹).val ∈ O v
  have hunit (f : Fˣ) : ∀ᶠ v in Filter.cofinite, unitAt v (Units.map (D v).toMonoidHom f) := by
    filter_upwards [(d f.val).property,(d (f⁻¹).val).property] with v hv hw
    change d f.val v ∈ O v at hv
    change d (f⁻¹).val v ∈ O v at hw
    rw [hD] at hv hw
    exact ⟨hv,by rw [← map_inv]; exact hw⟩
  have hm : ∀ᶠ v in Filter.cofinite, unitAt v (m v) := by
    have h1 : ∀ᶠ v in Filter.cofinite, c v = 1 := Filter.eventually_cofinite.mpr hc
    filter_upwards [h1,hunit a] with v hv hw
    simpa only [m,hv,one_mul] using hw
  have chooseR (v : P) : ∃ r : (K v)ˣ, (unitAt v (m v) → r = 1) ∧
      (m v).val/r.val^2 ∈ O v ∧ (v ∉ T → r.val^2/(m v).val ∈ O v) ∧
      ∀ x : K v, Valued.v x < 1 → x*r.val^2/(m v).val ∈ O v := by
    by_cases hv : v ∈ T
    · letI : IsDiscreteValuationRing v.val := v.property
      obtain ⟨r,hr,he⟩ := halfOrder (k := k) v.val (m v)
      exact ⟨r,fun h => (hv ⟨1,m v,h.1,h.2,by simp⟩).elim,hr,fun e => (e hv).elim,he⟩
    have he : evenOrd v (m v).val := not_not.mp hv
    have hx : ∃ r u : (K v)ˣ, (unitAt v (m v) → r = 1) ∧ unitAt v u ∧ (m v).val = r.val^2*u.val := by
      by_cases e : unitAt v (m v)
      · exact ⟨1,m v,fun _ => rfl,e,by simp⟩
      obtain ⟨r,u,hu,hi,he⟩ := he
      exact ⟨r,u,fun h => (e h).elim,⟨hu,hi⟩,he⟩
    obtain ⟨r,u,h1,hu,he⟩ := hx
    have he' : (m v).val/r.val^2 = u.val := by rw [he,mul_div_cancel_left₀ _ (pow_ne_zero 2 r.ne_zero)]
    have hi : r.val^2/(m v).val ∈ O v := by
      rw [← inv_div,he',← Units.val_inv_eq_inv_val]
      exact hu.2
    exact ⟨r,h1,he'.symm ▸ hu.1,fun _ => hi,fun x hx => by
      rw [mul_div_assoc]; exact mul_mem (show x ∈ O v from hx.le) hi⟩
  choose r hr1 hr hr' hrm using chooseR
  have hchooseB (v : P) : ∃ y u : (K v)ˣ, (unitAt v (Units.map (D v).toMonoidHom b) → y = 1) ∧
      unitAt v u ∧ D v b.val = y.val^2 * u.val := by
    by_cases e : unitAt v (Units.map (D v).toMonoidHom b)
    · exact ⟨1,_,fun _ => rfl,e,by simp⟩
    obtain ⟨y,u,hu,hi,he⟩ := hb v
    exact ⟨y,u,fun h => (e h).elim,⟨hu,hi⟩,(hD b.val v).symm.trans he⟩
  choose y u hy1 hu hy using hchooseB
  have hrfin : ∀ᶠ v in Filter.cofinite, r v = 1 := hm.mono hr1
  have hyfin : ∀ᶠ v in Filter.cofinite, y v = 1 := (hunit b).mono hy1
  let R := fun v => IsLocalRing.ResidueField (O v)
  let ρ := fun v => IsLocalRing.residue (O v)
  have hcompact (v : P) : IsCompact (O v : Set (K v)) :=
    ResearchSupport.Defs.Ramanujan.C3.GroupModel.compact_localIntegers k v
  have hres (v : P) := finiteResidue (K := K v) (hcompact v)
  letI : ∀ v, Fintype (R v) := fun v => @Fintype.ofFinite _ (hres v).1
  have hchar (v : P) : ringChar (R v) ≠ 2 := by
    intro h
    have he : ρ v 2 = 0 := by
      rw [map_ofNat]
      simpa only [h,Nat.cast_ofNat] using (ringChar.Nat.cast_ringChar : (ringChar (R v) : R v) = 0)
    have hlt : Valued.v (2 : K v) < 1 := (hres v).2 2 |>.mp he
    rw [hval] at hlt
    exact (lt_irrefl _ hlt)
  have hvalU (v : P) : Valued.v (u v).val = 1 := by
    have hi : Valued.v ((u v)⁻¹).val ≤ 1 := (hu v).2
    rw [Units.val_inv_eq_inv_val,map_inv₀,inv_le_one₀ (Valued.v.pos_iff.mpr (u v).ne_zero)] at hi
    exact le_antisymm (hu v).1 hi
  have hlift (v : P) := liftUnit (K := K v) (u v) (Units.map (D v).toMonoidHom b) (y v)
    (hu v).1 (hu v).2 (hy v) (hres v).2 (liftRoot (hcompact v) (hval v) _ (hvalU v))
  choose w hw hw' using hlift
  let f (v : P) (z : K v) := ψ (single v ((r v).val^2 / D v a.val * z))
  have hf (v : P) (x z : K v) : f v (x+z) = f v x * f v z := by
    dsimp only [f,single]
    rw [mul_add,map_add,hadd]
  have htest (v : P) (x : K v) :
      (∀ z ∈ O v, f v (x*z) = 1) ↔ x*(r v).val^2/(m v).val ∈ O v := by
    have h0 : D v a.val ≠ 0 := (map_ne_zero_iff _ (D v).injective).mpr a.ne_zero
    have h1 := (c v).ne_zero
    simp only [f,← mul_assoc]
    rw [hcond]
    change _ ↔ x*(r v).val^2/((c v).val*D v a.val) ∈ O v
    constructor
    · rintro ⟨z,hz,he⟩
      have e : x*(r v).val^2/((c v).val*D v a.val) = z := by
        field_simp at he ⊢
        linear_combination he
      rwa [e]
    · intro h
      exact ⟨_,h,by field_simp⟩
  have hvan (v : P) (x : K v) (hx : x*(r v).val^2/(m v).val ∈ O v) : f v x = 1 := by
    simpa only [mul_one] using (htest v x).mpr hx 1 (one_mem _)
  have hfast (v : P) (hv : v ∉ T) (x : K v) (hx : x ∈ O v) : f v x = 1 :=
    hvan v x (by rw [mul_div_assoc]; exact mul_mem hx (hr' v hv))
  have hnon (v : T) : ¬∀ x ∈ O v.val, f v.val x = 1 := by
    intro he
    have h := (htest v.val 1).mp (by simpa only [one_mul] using he)
    rw [one_mul] at h
    apply v.property
    let g := m v.val / r v.val ^ 2
    refine ⟨r v.val,g,?_,?_,?_⟩
    · simpa only [g,Units.val_div_eq_div_val,Units.val_pow_eq_pow_val] using hr v.val
    · simpa only [g,Units.val_inv_eq_inv_val,Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,inv_div] using h
    · simp only [g,Units.val_div_eq_div_val,Units.val_pow_eq_pow_val]
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 (r v.val).ne_zero)]
  letI : Fintype T := hT.fintype
  have hget (v : T) := descend (K := K v.val) (f v.val) (hres v.val).2 (hf v.val)
    (fun x hx => hvan v.val x (hrm v.val x hx)) (hnon v)
  choose g hg hg' using hget
  let V := ∀ v : T, R v.val
  let Z : Finset T := Finset.univ.filter (fun v => ¬ IsSquare (w v.val).val)
  have hZ : S.ncard = Z.card := by
    have he : S = Subtype.val '' (Z : Set T) := by
      ext v
      simp only [Set.mem_image,Finset.mem_coe,Z,Finset.mem_filter,Finset.mem_univ,true_and,hw']
      change (¬ evenOrd v ((c v).val * d a.val v) ∧ ¬∃ j, j^2 = d b.val v) ↔ _
      rw [hD,hD]
      exact ⟨fun h => ⟨⟨v,h.1⟩,h.2,rfl⟩,fun ⟨z,hz,e⟩ => e ▸ ⟨z.property,hz⟩⟩
    rw [he,Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_coe_finset]
  let carrier : Set A := {x | ∀ v, x v ∈ O v}
  let sm : Submonoid A := ⟨⟨carrier,fun h h' v => mul_mem (h v) (h' v)⟩,fun v => one_mem _⟩
  let sa : AddSubgroup A := ⟨⟨⟨carrier,fun h h' v => add_mem (h v) (h' v)⟩,fun v => zero_mem _⟩,
    fun h v => neg_mem (h v)⟩
  let I := Subring.mk' carrier sm sa rfl rfl
  let proj (v : P) (x : I) : O v := ⟨x.val v,x.property v⟩
  let p : I →+ V := {
    toFun := fun x v => ρ v.val (proj v.val x)
    map_zero' := by ext v; exact map_zero (ρ v.val)
    map_add' := by intro x y; ext v; exact map_add (ρ v.val) (proj v.val x) (proj v.val y) }
  let emb (x : ∀ v, O v) : A := RestrictedProduct.structureMap K (fun v => (O v : Set (K v))) Filter.cofinite x
  have hpe : Function.Surjective p := by
    intro z
    choose l hl using fun v : T => IsLocalRing.residue_surjective (R := O v.val) (z v)
    let t : ∀ v, O v := fun v => if hv : v ∈ T then l ⟨v,hv⟩ else 0
    refine ⟨⟨emb t,fun v => (t v).property⟩,?_⟩
    funext v
    change ρ v.val (t v.val) = z v
    dsimp only [t]
    rw [dif_pos v.property]
    exact hl v
  have hop : IsOpen {z : A | ∃ x : I, p x = 0 ∧ x.val = z} := by
    have hI : IsOpen (I : Set A) :=
      RestrictedProduct.isOpen_forall_mem (R := K) (A := fun v => (O v : Set (K v)))
        (fun _ => Valued.isOpen_valuationSubring _)
    have he : {z : A | ∃ x : I, p x = 0 ∧ x.val = z} =
        (I : Set A) ∩ ⋂ v : T, {x : A | Valued.v (x v.val) < 1} := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.property,Set.mem_iInter.mpr fun v => (hres _).2 (proj v.val x) |>.mp (congrFun hx v)⟩
      · rintro ⟨hz,hv⟩
        exact ⟨⟨z,hz⟩,funext fun v => ((hres _).2 (proj v.val ⟨z,hz⟩)).mpr (Set.mem_iInter.mp hv v),rfl⟩
    rw [he]
    apply hI.inter
    apply isOpen_iInter_of_finite
    intro v
    have h := (Valued.isOpen_ball (K v.val) 1).preimage (RestrictedProduct.continuous_eval (R := K)
      (A := fun v => (O v : Set (K v))) (𝓕 := Filter.cofinite) v.val)
    convert h using 1
    ext x
    change Valued.v (x v.val) < 1 ↔ Valued.v.restrict (x v.val) < 1
    rw [← map_one (Valued.v (R := K v.val)).restrict,Valuation.restrict_lt_iff,map_one]
  obtain ⟨hlc,_,hexp⟩ := Conjectures.LanglandsBridges.V4SlAdelicRationalFourierDuality k F d ψ hd hcont hadd htriv hne
  have hsep := separate d ψ hadd hexp
  have hpos (t : Fˣ) (U : Aˣ) (Q : V → ℂ)
      (hq : ∀ x : I, Q (p x) = (ψ (d t.val * (U.val*x.val)^2) : ℂ))
      (hd' : ∀ a : F, (∀ z : I, p z = 0 → ψ (d a * (U.val*z.val)) = 1) →
        (U⁻¹).val * d (a/(2*t.val)) ∈ I) :
      0 < (∑ x, Q x).re := by
    obtain ⟨H,p',hp',hq',hs⟩ := lattice d ψ t I p hpe U Q hq hop hd' hsep
    obtain ⟨W,hw,hb⟩ := rationalGauss d ψ hadd htriv t htwo H p' hp' Q hq' hs
    rw [average W Q hw hb,Complex.natCast_re]
    positivity
  have hmain (t : Fˣ) (s : ∀ v, (K v)ˣ) (hs : ∀ᶠ v in Filter.cofinite, s v = 1)
      (u' : ∀ v, (K v)ˣ) (hu' : ∀ v, unitAt v (u' v))
      (he : ∀ v, D v t.val * (s v).val^2 = (r v).val^2 / D v a.val * (u' v).val)
      (w' : ∀ v : T, (R v.val)ˣ)
      (hw' : ∀ (v : T) (x z : O v.val), z.val = (u' v.val).val*x.val →
        ρ v.val z = (w' v).val*ρ v.val x) :
      0 < (∑ x : V, ∏ v : T, g v ((w' v).val * x v ^ 2)).re := by
    let U : Aˣ := {
      val := ⟨fun v => (s v).val,hs.mono fun v hv => by simp [hv]⟩
      inv := ⟨fun v => ((s v)⁻¹).val,hs.mono fun v hv => by simp [hv]⟩
      val_inv := by apply RestrictedProduct.ext; exact fun v => (s v).mul_inv
      inv_val := by apply RestrictedProduct.ext; exact fun v => (s v).inv_mul }
    apply hpos t U
    · intro x
      let F' (z : ∀ v, O v) := ψ (d t.val * U.val^2 * emb z)
      have hc' : Continuous emb := RestrictedProduct.isEmbedding_structureMap.continuous
      have hl : IsLocallyConstant F' := hlc.comp_continuous (continuous_const.mul hc')
      have ha' (x y) : F' (x+y) = F' x * F' y := by
        have e : emb (x+y) = emb x + emb y := by apply RestrictedProduct.ext; exact fun v => rfl
        dsimp only [F']
        rw [e,mul_add,hadd]
      have hsing (v : P) (z : O v) : F' (Pi.single v z) = f v ((u' v).val*z.val) := by
        have e : emb (Pi.single v z) = RestrictedProduct.single O v z.val := by
          apply RestrictedProduct.ext
          intro j
          change ((Pi.single v z : ∀ i, O i) j).val = _
          by_cases hj : j = v
          · subst j; rw [Pi.single_eq_same,RestrictedProduct.single_eq_same]
          · rw [Pi.single_eq_of_ne hj,RestrictedProduct.single_eq_of_ne O _ hj]; rfl
        dsimp only [F',f,single]
        rw [e,← RestrictedProduct.mul_single]
        change ψ (RestrictedProduct.single O v (d t.val v * (s v).val^2 * z.val)) = _
        rw [hD,he,mul_assoc]; rfl
      let z := fun v => (proj v x)^2
      have hemb : emb z = x.val ^ 2 := by apply RestrictedProduct.ext; exact fun v => rfl
      have hh := factor (fun v => ↥(O v)) F' hl ha' hT.toFinset z (by
        intro v hv
        rw [hsing]
        exact hfast v (fun e => hv (hT.mem_toFinset.mpr e)) _ (mul_mem (hu' v).1 (z v).property))
      have eq : ψ (d t.val * (U.val*x.val)^2) = F' z := by
        dsimp only [F']
        rw [hemb,mul_pow,mul_assoc]
      rw [eq,hh,← Units.coeHom_apply,map_prod]
      refine Finset.prod_bij (fun v _ => v.val) (fun v _ => hT.mem_toFinset.mpr v.property)
        (fun _ _ _ _ e => Subtype.ext e) (fun v hv => ⟨⟨v,hT.mem_toFinset.mp hv⟩,Finset.mem_univ _,rfl⟩) ?_
      intro v _
      rw [hsing]
      let l : O v.val := ⟨_,mul_mem (hu' v.val).1 (z v.val).property⟩
      have h := hg' v l
      change g v (ρ v.val l) = _ at h
      rw [hw' v (z v.val) l rfl,show ρ v.val (z v.val) = (p x v)^2 from map_pow _ _ _] at h
      exact h
    · intro j hj v
      let G := (m v).val / (r v).val^2
      have hG : G ∈ O v := hr v
      have hsmall (hv : v ∈ T) : Valued.v G < 1 := by
        apply lt_of_le_of_ne (show Valued.v G ≤ 1 from hG)
        intro h
        apply hv
        let e := Units.mk0 G (div_ne_zero (m v).ne_zero (pow_ne_zero 2 (r v).ne_zero))
        refine ⟨r v,e,hG,?_,mul_div_cancel₀ _ (pow_ne_zero 2 (r v).ne_zero) |>.symm⟩
        change Valued.v G⁻¹ ≤ 1
        rw [map_inv₀,h,inv_one]
      have hA : D v a.val ≠ 0 := (map_ne_zero_iff _ (D v).injective).mpr a.ne_zero
      have hR := (r v).ne_zero
      have hM := (m v).ne_zero
      let z := D v j * (s v).val * D v a.val / (r v).val^2
      have hz : z ∈ O v := by
        have h := (htest v (z*G)).mp (by
          intro l hl
          let w := single v (G*l)
          have hw (i : P) (hi : i ≠ v) : w i = 0 := RestrictedProduct.single_eq_of_ne O _ hi
          have hwv : w v = G*l := RestrictedProduct.single_eq_same O _ _
          have hwi : w ∈ I := by
            intro i
            by_cases hi : i = v
            · subst i; rw [hwv]; exact mul_mem hG hl
            · rw [hw i hi]; exact zero_mem _
          have hpw : p ⟨w,hwi⟩ = 0 := by
            funext i
            apply ((hres i.val).2 (proj i.val ⟨w,hwi⟩)).mpr
            change Valued.v (w i.val) < 1
            by_cases hi : i.val = v
            · have hv : v ∈ T := hi ▸ i.property
              subst v
              rw [hwv,map_mul]
              exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (show Valued.v l ≤ 1 from hl)) (hsmall hv)
            · rw [hw _ hi,map_zero]; exact zero_lt_one
          have key := hj ⟨w,hwi⟩ hpw
          change ψ (d j * (U.val * RestrictedProduct.single O v (G*l))) = 1 at key
          rw [← RestrictedProduct.mul_single,← RestrictedProduct.mul_single,hD] at key
          have e : (r v).val^2 / D v a.val * (z*G*l) = D v j*((s v).val*(G*l)) := by
            dsimp only [z]
            field_simp
          dsimp only [f]
          rw [e]
          exact key)
        rwa [show z*G*(r v).val^2/(m v).val = z by dsimp only [G]; field_simp] at h
      have h2i : (2 : K v)⁻¹ ∈ O v := by
        change Valued.v (2 : K v)⁻¹ ≤ 1
        rw [map_inv₀,hval,inv_one]
      change ((s v)⁻¹).val * d (j/(2*t.val)) v ∈ O v
      rw [hD,map_div₀,map_mul,map_ofNat,Units.val_inv_eq_inv_val]
      have hS := (s v).ne_zero
      have ht := (map_ne_zero_iff _ (D v).injective).mpr t.ne_zero
      have h2 := (map_ne_zero_iff _ (D v).injective).mpr htwo
      rw [map_ofNat] at h2
      have heq := he v
      have eq : (s v).val⁻¹ * (D v j / (2 * D v t.val)) = z*(2:K v)⁻¹*((u' v)⁻¹).val := by
        rw [Units.val_inv_eq_inv_val]
        dsimp only [z]
        have hu0 := (u' v).ne_zero
        field_simp at heq ⊢
        linear_combination -D v j * heq
      rw [eq]
      exact mul_mem (mul_mem hz h2i) (hu' v).2
  rw [hZ]
  refine parity (fun v : T => R v.val) (fun v => w v.val) g Z ?_ ?_ ?_
  · intro v
    rw [charSum (hchar v.val) (g v) (hg v) (w v)]
    congr 1
    by_cases e : IsSquare (w v).val
    · rw [(quadraticChar_one_iff_isSquare (w v).ne_zero).mpr e,Int.cast_one]
      rw [if_neg (show v ∉ Z from fun h => (Finset.mem_filter.mp h).2 e)]
    · rw [quadraticChar_neg_one_iff_not_isSquare.mpr e,Int.cast_neg,Int.cast_one]
      rw [if_pos (show v ∈ Z from Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)]
  · have h := hmain (a⁻¹) r hrfin (fun _ => 1) (fun v => by simp [unitAt])
      (fun v => by simp [div_eq_mul_inv,mul_comm]) (fun _ => 1)
      (by
        intro v x z e
        have hz : z = x := Subtype.ext (by simpa using e)
        simp [hz])
    simpa using h
  · refine hmain (b / a) (fun v => r v / y v) ?_ u hu ?_ (fun v => w v.val) (fun v => hw v.val)
    · filter_upwards [hrfin,hyfin] with v hv hw
      rw [hv,hw,div_one]
    · intro v
      rw [Units.val_div_eq_div_val,map_div₀,hy,Units.val_div_eq_div_val,div_pow]
      have ha := (map_ne_zero_iff _ (D v).injective).mpr a.ne_zero
      have h := (y v).ne_zero
      field_simp
