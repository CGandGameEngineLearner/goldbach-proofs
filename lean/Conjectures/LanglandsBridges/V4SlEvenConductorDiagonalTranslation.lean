import Mathlib

import Conjectures.LanglandsBridges.V4SlGlobalCharacterConductorIdele
import Conjectures.LanglandsBridges.V4SlAdelicRationalFourierDuality

open ResearchSupport.Defs.Ramanujan

set_option maxHeartbeats 900000 in
lemma sq421 {F A : Type} [Field F] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (d : F →+* A) (ψ : A → ℂˣ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hp : ∀ a, ψ (d a) = 1) (_hn : ∃ x, ψ x ≠ 1) (hl : IsLocallyConstant ψ)
    (four : ∀ f : A → ℂ, IsLocallyConstant f → (∀ a x, f (x + d a) = f x) →
      ∃! c : F →₀ ℂ, ∀ x, f x = ∑ a ∈ c.support, c a * (ψ (d a * x) : ℂ))
    (hns : ∃ b : F, ¬ IsSquare b) (h2 : ringChar F = 2) :
    ∃ a : Fˣ, ∀ x : A, ψ (d a.val * x^2) = 1 := by
  classical
  have h0 : ψ 0 = 1 := by simpa using hp 0
  have htwo : (2 : A) = 0 := by
    have h : (2 : F) = 0 := by simpa [h2] using (ringChar.Nat.cast_ringChar (R := F))
    simpa [show (2 : F) = 1 + 1 by ring, show (2 : A) = 1 + 1 by ring] using congrArg d h
  have hs (x y : A) : (x+y)^2 = x^2 + y^2 := by rw [add_sq,htwo,zero_mul,zero_mul,add_zero]
  let χ : F → Multiplicative A →* ℂ := fun a =>
    { toFun := fun x => (ψ (d a * x.toAdd) : ℂ)
      map_one' := by simp [h0]
      map_mul' := by intro x y; simp [mul_add,ha] }
  have pick (z : F) : ∃ i : F, ∀ x : A, ψ (d z * x^2) = ψ (d i * x) := by
    let g : Multiplicative A →* ℂ :=
      { toFun := fun x => (ψ (d z * x.toAdd^2) : ℂ)
        map_one' := by simp [h0]
        map_mul' := by intro x y; simp [hs,mul_add,ha] }
    obtain ⟨c,hc,_⟩ := four (fun x => (ψ (d z * x^2) : ℂ))
      ((hl.comp (fun u => (u : ℂ))).comp_continuous (continuous_const.mul (continuous_id.pow 2)))
      (by intro a x; rw [hs,mul_add,← map_pow,← map_mul,ha,hp,mul_one])
    have he : (g : Multiplicative A → ℂ) =
        ∑ i ∈ c.support, c i • (χ i : Multiplicative A → ℂ) := by
      funext x
      rw [Finset.sum_apply]
      exact hc x.toAdd
    have hg : g ∈ Set.range χ := by
      by_contra h
      apply (linearIndependent_monoidHom (Multiplicative A) ℂ).notMem_span_image h
      change (g : Multiplicative A → ℂ) ∈ _
      rw [he]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨χ i, Set.mem_range_self _,rfl⟩)
    obtain ⟨i,hi⟩ := hg
    exact ⟨i, fun x => Units.ext (congrArg (fun f : Multiplicative A →* ℂ =>
      f (Multiplicative.ofAdd x)) hi.symm)⟩
  obtain ⟨b,hb⟩ := hns
  obtain ⟨u,hu⟩ := pick 1
  obtain ⟨v,hv⟩ := pick b
  by_cases hu0 : u = 0
  · exact ⟨1,fun x => by simpa [hu0,h0] using hu x⟩
  have hne : b*u^2-v^2 ≠ 0 := by
    intro h
    apply hb
    refine ⟨v/u,?_⟩
    rw [← sq,div_pow,eq_div_iff (pow_ne_zero 2 hu0)]
    exact sub_eq_zero.mp h
  refine ⟨Units.mk0 _ hne,fun x => ?_⟩
  change ψ (d (b*u^2-v^2) * x^2) = 1
  apply mul_right_cancel (b := ψ (d v ^ 2 * x^2))
  rw [← ha,one_mul,map_sub,map_mul,map_pow,map_pow,sub_mul,sub_add_cancel,mul_assoc,← mul_pow,
    hv,← mul_pow]
  have he := hu (d v*x)
  rw [map_one,one_mul] at he
  rw [he,mul_left_comm]

set_option maxHeartbeats 800000 in
lemma even421 {K : Type} [Field K] (O : ValuationSubring K) [IsDiscreteValuationRing O]
    [Finite (IsLocalRing.ResidueField O)] [CharP K 2] (χ : K → ℂˣ)
    (ha : ∀ x y, χ (x+y) = χ x * χ y) (hs : ∀ x, χ (x^2) = 1) (c : Kˣ)
    (ord : Kˣ →* Multiplicative ℤ) (ho : ∀ x : Kˣ, x.val ∈ O ↔ 0 ≤ (ord x).toAdd)
    (hsur : Function.Surjective ord)
    (hc : ∀ x : K, (∀ t ∈ O, χ (c.val * (x*t)) = 1) ↔ x ∈ O) :
    ∃ b : Kˣ, ∀ x : K, (∀ t ∈ O, χ ((b^2).val * (x*t)) = 1) ↔ x ∈ O := by
  classical
  have : CharP O 2 := O.subtype.charP Subtype.val_injective 2
  have : CharP (IsLocalRing.ResidueField O) 2 :=
    CharP.of_ringHom_of_ne_zero (IsLocalRing.residue O) 2 (by decide)
  obtain ⟨b,hb⟩ := hsur (Multiplicative.ofAdd ((ord c).toAdd / 2))
  let u := b^2 / c
  have hu : -1 ≤ (ord u).toAdd ∧ (ord u).toAdd ≤ 0 := by
    simp [u, pow_two,hb]
    omega
  have hcub : c.val * u.val = (b^2).val := by
    rw [← Units.val_mul,show c*u=b^2 by unfold u;rw [mul_comm,div_mul_cancel]]
  have kill (t : O) (ht : IsLocalRing.residue O t = 0) : u.val * t.val ∈ O := by
    by_cases hz : t.val = 0
    · rw [hz,mul_zero]; exact O.zero_mem
    let w := Units.mk0 t.val hz
    have hw : 0 < (ord w).toAdd := by
      by_contra! h
      have hi : (w⁻¹).val ∈ O := by
        rw [ho,map_inv,toAdd_inv]
        omega
      let y : O := ⟨_,hi⟩
      have hty : t*y = 1 := Subtype.ext w.mul_inv
      have e := congrArg (IsLocalRing.residue O) hty
      rw [map_mul,ht,zero_mul,map_one] at e
      exact zero_ne_one e
    change (u*w).val ∈ O
    rw [ho,map_mul,toAdd_mul]
    omega
  have uo : u.val ∈ O := by
    apply (hc _).mp
    intro t ht
    let z : O := ⟨t,ht⟩
    obtain ⟨a,ha'⟩ := (PerfectRing.bijective_frobenius (R:=IsLocalRing.ResidueField O) (p:=2)).2
      (IsLocalRing.residue O z)
    obtain ⟨l,rfl⟩ := IsLocalRing.residue_surjective a
    dsimp at ha'
    have hkill := kill (z - l^2) (by rw [map_sub,map_pow,ha',sub_self])
    change u.val * (t - l.val^2) ∈ O at hkill
    have h1 := (hc _).mpr hkill 1 O.one_mem
    rw [mul_one] at h1
    rw [show c.val * (u.val * t) = (b.val * l.val)^2 + c.val * (u.val * (t-l.val^2)) by
      rw [← mul_assoc,hcub,← mul_assoc c.val,hcub,show (b^2).val = b.val^2 by simp [pow_two]];ring,
      ha,hs,h1,one_mul]
  have uio : (u⁻¹).val ∈ O := by rw [ho,map_inv,toAdd_inv]; omega
  refine ⟨b,fun x => ?_⟩
  have he (t : K) : (b^2).val * (x*t) = c.val * (u.val*x*t) := by
    rw [← hcub];ring
  simp only [he,hc]
  exact ⟨fun h => by simpa [← mul_assoc] using mul_mem uio h,fun h => mul_mem uo h⟩

lemma diag421 {P : Type} {K : P → Type} [∀ i, Field (K i)]
    (c : ∀ v, (K v)ˣ) (hf : Set.Finite {v | c v ≠ 1}) (n : ℕ) (hn : 2 ≤ n)
    (ho : Odd n ∨ ∀ v, ∃ b : (K v)ˣ, c v = b^2) (U : Set P) :
    ∃ t : ∀ v, Fin n → (K v)ˣ, Set.Finite {v | t v ≠ 1} ∧
      (∀ v, v ∉ U → t v = 1) ∧ (∀ v, ∏ i, t v i = 1) ∧
      ∀ v ∈ U, ∀ i j : Fin n, i.val + 1 = j.val → t v i / t v j = c v := by
  classical
  let s := ∑ i : Fin n, i.val
  have hs : s * 2 = n * (n-1) := by
    unfold s
    rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id_mul_two]
  have aux (v : P) : ∃ a : (K v)ˣ, a^n = c v ^ s := by
    rcases ho with ⟨m,hm⟩|h
    · refine ⟨c v ^ m, ?_⟩
      rw [← pow_mul]
      have he : m * n = s := by
        have h1 : n - 1 = 2*m := by omega
        rw [h1, mul_comm 2, ← mul_assoc, mul_comm n] at hs
        omega
      rw [he]
    · obtain ⟨b,hb⟩ := h v
      refine ⟨b^(n-1),?_⟩
      rw [hb, ← pow_mul, ← pow_mul, mul_comm 2, hs, mul_comm]
  choose a ha using aux
  let t : ∀ v, Fin n → (K v)ˣ := fun v =>
    if v ∈ U ∧ c v ≠ 1 then fun i => a v / c v ^ i.val else 1
  refine ⟨t, hf.subset ?_, ?_, ?_, ?_⟩
  · intro v hv h
    exact hv (by simp [t,h])
  · intro v hv
    simp [t,hv]
  · intro v
    unfold t
    split
    · rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Finset.prod_pow_eq_pow_sum, ha v]
      exact div_self' _
    · simp
  · intro v hv i j hij
    by_cases h : c v = 1
    · simp [t,h]
    · simp only [t, ite_eq_left (And.intro hv h), ← hij, pow_succ]
      rw [div_div_div_cancel_left, mul_div_cancel_left]

lemma ns421 (k F : Type) [Field k] [Finite k] [Field F] [Algebra (RatFunc k) F]
    [FunctionField k F] : ∃ b : F, ¬ IsSquare b := by
  let : Algebra k F := ((algebraMap (RatFunc k) F).comp (algebraMap k (RatFunc k))).toAlgebra
  let : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨v⟩ := GRSingle.Parameter.exists_place k F
  obtain ⟨b,hb⟩ := (GRSingle.Order.curve v k).exists_ord_eq_one
  refine ⟨b,?_⟩
  rintro ⟨x,hx⟩
  rw [hx, ← pow_two, AlgebraicCurve.Place.ord, map_pow, WithZero.log_pow, nsmul_eq_mul] at hb
  norm_num at hb
  omega

lemma dvr421 (k F : Type) [Field k] [Finite k] [Field F] [Algebra (RatFunc k) F]
    [FunctionField k F] (v : Place F) :
    IsDiscreteValuationRing (LocalIntegers v) ∧ Finite (IsLocalRing.ResidueField (LocalIntegers v)) := by
  let K := LocalField v
  have : IsDiscreteValuationRing v.val := v.property
  let w := Valued.v (R := K)
  have hs : Function.Surjective w := by
    intro y
    obtain ⟨x,hx⟩ := v.val.valuation_surjective y
    exact ⟨(↑(WithVal.toVal v.val.valuation x) : K),
      (Valued.valuedCompletion_apply _).trans ((WithVal.valued_toVal _ _).trans hx)⟩
  have top {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (u : Valuation L Γ)
      (hu : Function.Surjective u) : (u : L →*₀ Γ).valueGroup = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨x,hx⟩ := hu y.val
    exact (MonoidWithZeroHom.mem_valueGroup_iff_of_comm _).mpr
      ⟨1,by simp,x,by simpa using hx.symm⟩
  have : w.IsRankOneDiscrete := by
    obtain ⟨γ,hγ,hγ'⟩ := Valuation.IsRankOneDiscrete.exists_generator_lt_one v.val.valuation
    exact ⟨γ,hγ.trans ((top _ v.val.valuation_surjective).trans (top w hs).symm),hγ'⟩
  letI : w.RankOne := Valuation.IsRankOneDiscrete.rankOne w (e:=2) (by norm_num)
  have hc : CompactSpace (LocalIntegers v) := isCompact_iff_compactSpace.mp (C3.GroupModel.compact_localIntegers k v)
  exact (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
    (K:=LocalField v) |>.mp hc).2

set_option maxHeartbeats 2300000 in

theorem Conjectures.LanglandsBridges.V4SlEvenConductorDiagonalTranslation : (by
  classical
  exact
    ∀ (k F : Type) [Field k] [Finite k] [Field F]
      [Algebra (RatFunc k) F] [FunctionField k F],
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let K := fun v : P => v.val.valuation.Completion
    let O := fun v : P => (Valued.v (R := K v)).valuationSubring
    let A := RestrictedProduct K (fun v => (O v : Set (K v))) Filter.cofinite
    ∀ [DecidableEq P] (d : F →+* A) (ψ : A → ℂˣ),
    let single := fun (v : P) (x : K v) => RestrictedProduct.singleAddMonoidHom O v x
    (∀ a w, (d a) w = (↑(WithVal.toVal w.val.valuation a) : K w)) →
    Continuous ψ → (∀ x y, ψ (x+y) = ψ x * ψ y) →
    (∀ a, ψ (d a) = 1) → (∃ x, ψ x ≠ 1) →
    ∃ a : Fˣ,
      let χ := fun x : A => ψ (d a.val * x)
      (ringChar F ≠ 2 → a = 1) ∧ (ringChar F = 2 → ∀ x : A, χ (x^2) = 1) ∧
      IsLocallyConstant χ ∧ (∃ x, χ x ≠ 1) ∧
      ∃ c : ∀ v, (K v)ˣ,
        Set.Finite {v | c v ≠ 1} ∧
        (ringChar F = 2 → ∀ v, ∃ b : (K v)ˣ, c v = b^2) ∧
        (∀ v (x : K v), (∀ t ∈ O v, χ (single v ((c v).val * (x*t))) = 1) ↔ x ∈ O v) ∧
        ∀ n : ℕ, 2 ≤ n → (Odd n ∨ ringChar F = 2) → ∀ U : Set P,
          ∃ t : ∀ v, Fin n → (K v)ˣ,
            Set.Finite {v | t v ≠ 1} ∧ (∀ v, v ∉ U → t v = 1) ∧
            (∀ v, ∏ i, t v i = 1) ∧
            ∀ v ∈ U, ∀ i j : Fin n, i.val + 1 = j.val → t v i / t v j = c v) := by
  classical
  intro k F _ _ _ _ _ P K O A dec d ψ single hd hc ha hp hn
  let : Algebra k F := ((algebraMap (RatFunc k) F).comp (algebraMap k (RatFunc k))).toAlgebra
  let : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Fact (∀ v : P, IsOpen (O v : Set (K v))) := ⟨fun _ => Valued.isOpen_valuationSubring _⟩
  let : IsTopologicalRing A := RestrictedProduct.isTopologicalRing K (B := O)
  obtain ⟨hl,_,four⟩ := Conjectures.LanglandsBridges.V4SlAdelicRationalFourierDuality k F d ψ hd hc ha hp hn
  have hw : ∃ a : Fˣ, (ringChar F ≠ 2 → a = 1) ∧ (ringChar F = 2 → ∀ x : A, ψ (d a.val * x^2) = 1) := by
    by_cases h : ringChar F = 2
    · obtain ⟨a,he⟩ := sq421 d ψ ha hp hn hl four (ns421 k F) h
      exact ⟨a,fun e => (e h).elim,fun _ => he⟩
    · exact ⟨1,fun _ => rfl,fun e => (h e).elim⟩
  obtain ⟨a,h1,h2⟩ := hw
  let χ : A → ℂˣ := fun x => ψ (d a.val * x)
  have hχ (x y : A) : χ (x+y) = χ x * χ y := by unfold χ; rw [mul_add,ha]
  have hne : ∃ x, χ x ≠ 1 := by
    obtain ⟨x,hx⟩ := hn
    refine ⟨d (a⁻¹).val * x,?_⟩
    unfold χ
    rw [← mul_assoc,← map_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,map_one,one_mul]
    exact hx
  obtain ⟨d',hd',_,hc'⟩ := Conjectures.LanglandsBridges.V4SlGlobalCharacterConductorIdele k F
  have he : d' = d := by
    apply RingHom.ext
    intro x
    apply RestrictedProduct.ext
    intro w
    exact (hd' x w).trans (hd x w).symm
  subst d'
  obtain ⟨hl',c,hc0,_,hct⟩ := hc' χ ⟨hc.comp (continuous_const.mul continuous_id),hχ,
    (fun r => by unfold χ; rw [← map_mul,hp]),hne⟩
  refine ⟨a,h1,h2,hl',hne,?_⟩
  have hx (v : P) : ∃ z : (K v)ˣ, (c v = 1 → z = 1) ∧
      (ringChar F = 2 → ∃ b : (K v)ˣ, z = b^2) ∧
      ∀ x : K v, (∀ t ∈ O v, χ (single v (z.val * (x*t))) = 1) ↔ x ∈ O v := by
    by_cases hu : c v = 1
    · exact ⟨c v,id,fun _ => ⟨1,by rw [hu,one_pow]⟩,hct v⟩
    by_cases h : ringChar F = 2
    · obtain ⟨hD,hf⟩ := dvr421 k F v
      let : CharP F 2 := h ▸ (inferInstance : CharP F (ringChar F))
      let : Algebra F (K v) := (embedLocal v).toAlgebra
      let : CharP (K v) 2 := charP_of_injective_algebraMap (algebraMap F (K v)).injective 2
      have hs (x : K v) : χ (single v (x^2)) = 1 := by
        have eq : single v (x^2) = (single v x)^2 := by
          change RestrictedProduct.single O v (x^2) = (RestrictedProduct.single O v x)^2
          rw [sq,sq,← RestrictedProduct.single_mul,RestrictedProduct.single_eq_same]
        rw [eq]
        exact h2 h _
      obtain ⟨b,hb⟩ := even421 (O v) (fun x => χ (single v x))
        (fun x y => by dsimp [single]; rw [map_add,hχ]) hs (c v)
        (GRSingle.Order.order v k) (fun x => (GRSingle.Order.order_integral v k x).symm)
        (GRSingle.Order.order_surjective v k) (hct v)
      exact ⟨b^2,fun e => (hu e).elim,fun _ => ⟨b,rfl⟩,hb⟩
    · exact ⟨c v,id,fun e => (h e).elim,hct v⟩
  choose z hz hsq hzt using hx
  have hz0 : Set.Finite {v | z v ≠ 1} := hc0.subset fun v h e => h (hz v e)
  exact ⟨z,hz0,fun h v => hsq v h,hzt,fun n hn ho U =>
    @diag421 P K (fun i => inferInstanceAs (Field (LocalField i))) z hz0 n hn (ho.imp_right fun h v => hsq v h) U⟩
