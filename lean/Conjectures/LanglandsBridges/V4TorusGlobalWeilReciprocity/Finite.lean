import Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity.Detection

namespace LB4
noncomputable section

variable {F : Type} [Field F] {n p : ℕ} {A : Type} [CommGroup A]

def Forward (p : ℕ) (s : Aut F) (i : ℕ) : Prop :=
  ∀ x : AlgebraicClosure F, IsConst p x → s x = x ^ (p ^ i)

theorem geom_one (F : Type) [Field F] (p : ℕ) : (1 : Aut F) ∈ Geometric p F :=
  fun _ _ => rfl

theorem positive_generator (F : Type) [Field F] (p : ℕ) :
    ∃ s : Aut F, s ∈ Weil p F ∧ ∀ i : ℕ, 0 < i → ∀ g : Aut F, Forward p g i →
      ∃ j < i, Forward p (s⁻¹ * g) j := by
  classical
  by_cases h : ∃ i : ℕ, 0 < i ∧ ∃ g : Aut F, Forward p g i
  · let d := Nat.find h
    obtain ⟨hd,s,hs⟩ := Nat.find_spec h
    refine ⟨s,⟨d,Or.inl hs⟩,fun i hi g hg => ?_⟩
    have hdi : d ≤ i := Nat.find_min' h ⟨hi,g,hg⟩
    refine ⟨i-d,Nat.sub_lt hi hd,fun x hx => ?_⟩
    change s.symm (g x) = _
    apply s.injective
    rw [s.apply_symm_apply,map_pow,hg x hx,hs x hx,← pow_mul,← pow_add,Nat.add_sub_of_le hdi]
  · exact ⟨1,geometric_in_weil (geom_one F p),fun i hi g hg => (h ⟨i,hi,g,hg⟩).elim⟩

variable (a : Action F n) (c : Aut F → Y n → A)
    (hadd : ∀ g ∈ Weil p F, ∀ μ ν, c g (μ + ν) = c g μ * c g ν)
    (hcc : ∀ g ∈ Weil p F, ∀ h ∈ Weil p F, ∀ μ, c (g*h) μ = c g μ * c h (twist a g μ))

include hcc in
theorem geom_finite (J : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F J] [Normal F J]
    (hk : ∀ g ∈ Geometric p F, g ∈ J.fixingSubgroup → ∀ μ, c g μ = 1) :
    (c '' Geometric p F).Finite := by
  classical
  let r : Aut F →* Gal(J/F) := AlgEquiv.restrictNormalHom J
  have same (g h : Aut F) (hg : g ∈ Geometric p F) (hh : h ∈ Geometric p F)
      (he : r g = r h) : c g = c h := by
    have ht : g⁻¹*h ∈ Geometric p F := by
      intro x hx
      change g.symm (h x) = x
      apply g.injective
      rw [g.apply_symm_apply,hg x hx,hh x hx]
    have hj : g⁻¹*h ∈ J.fixingSubgroup := by
      rw [← J.restrictNormalHom_ker]
      change r (g⁻¹*h) = 1
      rw [map_mul,map_inv,he,inv_mul_cancel]
    funext μ
    have e := hcc _ (geometric_in_weil hg) _ (geometric_in_weil ht) μ
    rw [mul_inv_cancel_left,hk _ ht hj,mul_one] at e
    exact e.symm
  let V := r '' Geometric p F
  have select (i : V) : ∃ g ∈ Geometric p F, r g = i.val := i.property
  choose rep hr he using select
  apply (Set.finite_range (fun i => c (rep i))).subset
  rintro _ ⟨g,hg,rfl⟩
  let j : V := ⟨r g,⟨g,hg,rfl⟩⟩
  exact ⟨j,same _ _ (hr j) hg (he j)⟩

include hadd hcc in
theorem finitely_generated_image (J : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F J] [Normal F J]
    (hk : ∀ g ∈ Geometric p F, g ∈ J.fixingSubgroup → ∀ μ, c g μ = 1) :
    ∃ H : Subgroup A, Group.FG H ∧ ∀ g ∈ Weil p F, ∀ μ, c g μ ∈ H := by
  classical
  obtain ⟨s,hs,step⟩ := positive_generator F p
  let T := insert (c s) (c '' Geometric p F)
  have hT : T.Finite := (geom_finite a c hcc J hk).insert _
  let : Finite T := hT
  let b : T × Fin n → A := fun z => z.1.val (dualCoord n z.2)
  let H := Subgroup.closure (Set.range b)
  have fg : Group.FG H := Subgroup.isMulFG_iff_finite.mpr ⟨_,Set.finite_range b,rfl⟩
  have hb (g : Aut F) (hg : g ∈ Weil p F) (ht : c g ∈ T) (μ : Y n) : c g μ ∈ H := by
    let q : A →* A ⧸ H := QuotientGroup.mk' H
    apply (QuotientGroup.eq_one_iff _).mp
    refine dual_trivial (fun ν => q (c g ν)) ?_ ?_ μ
    · intro ν ρ
      rw [hadd _ hg,map_mul]
    · intro i
      apply (QuotientGroup.eq_one_iff _).mpr
      exact Subgroup.subset_closure (show c g (dualCoord n i) ∈ Set.range b from ⟨(⟨c g,ht⟩,i),rfl⟩)
  have hgeom (g : Aut F) (hg : g ∈ Geometric p F) (μ : Y n) : c g μ ∈ H :=
    hb g (geometric_in_weil hg) (Set.mem_insert_of_mem _ ⟨g,hg,rfl⟩) μ
  have forward (i : ℕ) (g : Aut F) (hg : Forward p g i) (μ : Y n) : c g μ ∈ H := by
    induction i using Nat.strong_induction_on generalizing g μ with
    | ind i ih =>
      rcases i.eq_zero_or_pos with h|h
      · subst i
        apply hgeom
        intro x hx
        rw [hg x hx,pow_zero,pow_one]
      obtain ⟨j,hj,he⟩ := step i h g hg
      have e := hcc s hs _ ⟨j,Or.inl he⟩ μ
      rw [mul_inv_cancel_left] at e
      rw [e]
      exact H.mul_mem (hb _ hs (Set.mem_insert _ _) _) (ih j hj _ he _)
  refine ⟨H,fg,fun g hg μ => ?_⟩
  obtain ⟨i,hi|hi⟩ := hg
  · exact forward i _ hi μ
  have e := hcc g ⟨i,Or.inr hi⟩ g⁻¹ ⟨i,Or.inl hi⟩ μ
  rw [mul_inv_cancel] at e
  have h1 := hgeom 1 (geom_one F p) μ
  rw [e] at h1
  exact (H.mul_mem_cancel_right (forward i _ hi _)).mp h1

end
end LB4

namespace LB4
noncomputable section
variable {F : Type} [Field F] {n p : ℕ}
theorem inertia_geometric (p : ℕ) [hp : Fact p.Prime]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (T : ValuationSubring (AlgebraicClosure F)) (s : D T)
    (hs : s ∈ T.inertiaSubgroup F) : s.val ∈ Geometric p F := by
  let : CharP F p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
  intro x hx
  obtain ⟨i,hi,hxi⟩ := hx
  have hp1 := Nat.one_lt_pow hi.ne' hp.out.one_lt
  have hxT : x ∈ T := by
    by_cases h0 : x = 0
    · exact h0.symm ▸ T.zero_mem
    exact (T.valuation_le_one_iff x).mp (value_constant T x hp1 hxi h0).le
  let y : T := ⟨x,hxT⟩
  let φ := MulSemiringAction.toRingAut (D T) (IsLocalRing.ResidueField T)
  have hm : φ s = 1 := hs
  have hr : IsLocalRing.residue T (s • y) = IsLocalRing.residue T y :=
    DFunLike.congr_fun hm (IsLocalRing.residue T y)
  have hlt : T.valuation (s.val x - x) < 1 := by
    rw [← sub_eq_zero,← map_sub,IsLocalRing.residue_eq_zero_iff,T.valuation_lt_one_iff] at hr
    exact hr
  by_contra he
  have hpow : (s.val x - x) ^ (p^i) = s.val x - x := by
    rw [sub_pow_char_pow,← map_pow,hxi]
  exact hlt.ne (value_constant T _ hp1 hpow (sub_ne_zero.mpr he))

theorem forward_inv (s : Aut F) (i : ℕ) (h : Forward p s i) (x : AlgebraicClosure F)
    (hx : IsConst p x) : (s⁻¹) (x ^ (p ^ i)) = x := by
  rw [← h x hx]
  exact s.symm_apply_apply _

theorem const_aut (s : Aut F) {x : AlgebraicClosure F} (hx : IsConst p x) :
    IsConst p (s x) := by
  obtain ⟨i,hi,he⟩ := hx
  exact ⟨i,hi,by rw [← map_pow,he]⟩

theorem weil_mul {g h : Aut F} (hg : g ∈ Weil p F) (hh : h ∈ Weil p F) :
    g*h ∈ Weil p F := by
  have pos (s t : Aut F) (i j : ℕ) (hs : Forward p s i) (ht : Forward p t j) :
      Forward p (s*t) (i+j) := by
    intro x hx
    change s (t x) = _
    rw [ht x hx,map_pow,hs x hx,← pow_mul,← pow_add]
  have diff (s t : Aut F) (i j : ℕ) (hs : Forward p s i) (ht : Forward p t j)
      (hij : i ≤ j) : Forward p (s⁻¹*t) (j-i) := by
    intro x hx
    change s.symm (t x) = _
    apply s.injective
    rw [s.apply_symm_apply,ht x hx,map_pow,hs x hx,← pow_mul,← pow_add,Nat.add_sub_of_le hij]
  have diff' (s t : Aut F) (i j : ℕ) (hs : Forward p s i) (ht : Forward p t j)
      (hji : j ≤ i) : Forward p (s*t⁻¹) (i-j) := by
    intro x hx
    change s ((t⁻¹) x) = _
    rw [hs _ (const_aut _ hx)]
    have htx : ((t⁻¹) x) ^ (p^j) = x := by
      rw [← map_pow,forward_inv t j ht x hx]
    calc
      _ = (((t⁻¹) x)^(p^j))^(p^(i-j)) := by rw [← pow_mul,← pow_add,Nat.add_sub_of_le hji]
      _ = _ := by rw [htx]
  obtain ⟨i,hi|hi⟩ := hg <;> obtain ⟨j,hj|hj⟩ := hh
  · exact ⟨_,Or.inl (pos _ _ _ _ hi hj)⟩
  · rcases le_total j i with hji|hij
    · refine ⟨i-j,Or.inl ?_⟩
      simpa only [inv_inv,Forward] using diff' g h⁻¹ i j hi hj hji
    · refine ⟨j-i,Or.inr ?_⟩
      rw [mul_inv_rev]
      exact diff' h⁻¹ g j i hj hi hij
  · rcases le_total i j with hij|hji
    · refine ⟨j-i,Or.inl ?_⟩
      simpa only [inv_inv,Forward] using diff g⁻¹ h i j hi hj hij
    · refine ⟨i-j,Or.inr ?_⟩
      rw [mul_inv_rev]
      exact diff h g⁻¹ j i hj hi hji
  · refine ⟨j+i,Or.inr ?_⟩
    rw [mul_inv_rev]
    exact pos _ _ _ _ hj hi


end
end LB4

namespace LB4
noncomputable section

variable {F : Type} [Field F] {n p : ℕ} {A : Type} [CommGroup A]

set_option maxHeartbeats 1300000 in
theorem discrete_of_finite (law : FiniteReciprocity) : DiscreteReciprocity := by
  classical
  intro p n _ F _ _ _ L _ _ a W U γ t ht A _ c hL hW hγ hadd hcc hf hi hk
  let : CharP F p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
  obtain ⟨J,hJ,hn,hk⟩ := hk
  obtain ⟨H,hfg,hm⟩ := finitely_generated_image a c hadd hcc J hk
  let b : Aut F → Y n → H := fun g μ =>
    if hg : g ∈ Weil p F then ⟨c g μ,hm g hg μ⟩ else 1
  have be (g : Aut F) (hg : g ∈ Weil p F) (μ : Y n) : (b g μ).val = c g μ := by
    simp [b,hg]
  have ba (g : Aut F) (hg : g ∈ Weil p F) (μ ν : Y n) :
      b g (μ+ν) = b g μ * b g ν := by
    apply Subtype.ext
    rw [Subgroup.coe_mul,be g hg,be g hg,be g hg,hadd _ hg]
  have bc (g : Aut F) (hg : g ∈ Weil p F) (h : Aut F) (hh : h ∈ Weil p F) (μ : Y n) :
      b (g*h) μ = b g μ * b h (twist a g μ) := by
    apply Subtype.ext
    rw [Subgroup.coe_mul,be _ (weil_mul hg hh),be g hg,be h hh]
    exact hcc _ hg _ hh μ
  have bi (v : Place F) (hv : v ∈ U) (s : D (W v)) (hs : s ∈ (W v).inertiaSubgroup F)
      (μ : Y n) : b s.val μ = 1 := by
    apply Subtype.ext
    rw [be _ (geometric_in_weil (inertia_geometric p _ s hs))]
    exact (hi v hv s hs).2 μ
  have bk (g : Aut F) (hg : g ∈ Geometric p F) (hj : g ∈ J.fixingSubgroup)
      (μ : Y n) : b g μ = 1 := by
    apply Subtype.ext
    rw [be _ (geometric_in_weil hg)]
    exact hk _ hg hj μ
  have hw (v : Place F) := (frob_at (p := p) v (W v) (hW v)).2 (γ v) (hγ v)
  let β := fun v => b (γ v).val
  have hβ := fun v => ba _ (hw v)
  have exist := detect_principal L a W U t ht p H β hβ (by
    intro C _ _ φ
    refine law p n F L a W U γ t ht C (fun g μ => φ (b g μ)) hL hW hγ ?_ ?_ ?_ ?_ ?_
    · intro g hg μ ν
      rw [ba g hg,map_mul]
    · intro g hg h hh μ
      exact (congrArg φ (bc g hg h hh μ)).trans (map_mul φ _ _)
    · exact hf
    · exact fun v hv s hs => ⟨(hi v hv s hs).1,fun μ => by rw [bi v hv s hs,map_one]⟩
    · exact ⟨J,hJ,hn,fun g hg hj μ => by rw [bk g hg hj,map_one]⟩)
  obtain ⟨r,hr⟩ := exist
  refine ⟨r,fun x hx d hd => ?_⟩
  have he := congrArg H.subtype (hr x hx d hd)
  rw [H.subtype.map_finprod (support_general β hβ d hd.1),map_one] at he
  exact (finprod_congr (fun v => (be _ (hw v) (d v)).symm)).trans he

end
end LB4

namespace LB4
noncomputable section

def CyclicReciprocity : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (a : Action F n) (W : Prolong F) (U : Set (Place F))
    (γ : ∀ v, D (W v)) (t : ∀ v, K (W v)) (ht : ∀ v, Uniform (W v) (t v))
    (m : ℕ) (_hm : 1 < m) (c : Aut F → Y n → Multiplicative (ZMod m)),
    (∀ g : Aut F, (∀ y : L, g y.val = y.val) → a g = 1) →
    (∀ v, Above v (W v)) → (∀ v, Frob v (W v) (γ v)) →
    (∀ g ∈ Weil p F, ∀ μ ν, c g (μ + ν) = c g μ * c g ν) →
    (∀ g ∈ Weil p F, ∀ h ∈ Weil p F, ∀ μ,
      c (g*h) μ = c g μ * c h (μ.comp (a g).toLinearMap.toAddMonoidHom)) →
    Uᶜ.Finite → (∀ v ∈ U, ∀ s ∈ (W v).inertiaSubgroup F,
      a s.val = 1 ∧ ∀ μ, c s.val μ = 1) →
    (∃ J : IntermediateField F (AlgebraicClosure F), FiniteDimensional F J ∧ Normal F J ∧
      ∀ g ∈ Geometric p F, g ∈ J.fixingSubgroup → ∀ μ, c g μ = 1) →
    ∃ r : ℕ, ∀ x : Adeles L a W, Rational L a W x.val →
      ∀ d : Place F → Y n, AtLevel a W U t ht r x.val d →
        (∏ᶠ v, c (γ v).val (d v)) = 1

/-- A single level for a product of cyclic groups is obtained by taking the
maximum of the levels of each cyclic projection. -/
theorem finite_of_cyclic (law : CyclicReciprocity) : FiniteReciprocity := by
  classical
  intro p n _ F _ _ _ L _ _ a W U γ t ht A _ _ c hL hW hγ hadd hcc hf hi hk
  obtain ⟨I,_,m,hm,⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  let f (i : I) : A →* Multiplicative (ZMod (m i)) :=
    { toFun := fun x => e x i
      map_one' := by rw [map_one];rfl
      map_mul' := fun x y => by rw [map_mul];rfl }
  obtain ⟨J,hJ,hn,hk⟩ := hk
  have proj (i : I) := law p n F L a W U γ t ht (m i) (hm i)
    (fun g μ => f i (c g μ)) hL hW hγ
    (fun g hg μ ν => by rw [hadd g hg,map_mul])
    (fun g hg h hh μ => by rw [hcc g hg h hh,map_mul]) hf
    (fun v hv s hs => ⟨(hi v hv s hs).1,fun μ => by rw [(hi v hv s hs).2 μ,map_one]⟩)
    ⟨J,hJ,hn,fun g hg hj μ => by rw [hk g hg hj,map_one]⟩
  choose r hr using proj
  refine ⟨Finset.univ.sup r, fun x hx d hd => e.injective ?_⟩
  rw [map_one]
  funext i
  let α := fun v => c (γ v).val
  have hα (v : Place F) := hadd _ ((frob_at (p := p) v _ (hW v)).2 _ (hγ v))
  change f i (∏ᶠ v, α v (d v)) = 1
  rw [(f i).map_finprod (support_general α hα d hd.1)]
  exact hr i x hx d (weaker_level a W U t ht _ _ (Finset.le_sup (f := r) (Finset.mem_univ i)) hd)

end
end LB4

set_option maxHeartbeats 1500000 in
theorem LB4.reduce_to_finite (law : LB4.FiniteReciprocity) : (by
  classical
  exact
    ∀ (p l n : ℕ) [Fact p.Prime] [Fact l.Prime]
      (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι : k ≃+* ℂ),
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let E := AlgebraicClosure F
    let G := E ≃ₐ[F] E
    let M := Fin n → ℤ
    let Y := M →+ ℤ
    let consts := fun x : E => ∃ r : ℕ, 0 < r ∧ x ^ (p ^ r) = x
    let geom := {g : G | ∀ x : E, consts x → g x = x}
    let weil := {g : G | ∃ r : ℕ,
      (∀ x : E, consts x → g x = x ^ (p ^ r)) ∨
      (∀ x : E, consts x → (g⁻¹) x = x ^ (p ^ r))}
    ∀ (L : IntermediateField F E) [FiniteDimensional F L] [IsGalois F L]
      (a : G →* (M ≃ₗ[ℤ] M)) (c : G → Y → kˣ) (B : Subalgebra (Padic l) k)
      (W : P → ValuationSubring E),
    let D := fun v : P => (W v).decompositionSubgroup F
    let U := {v : P | ∀ γ ∈ (W v).inertiaSubgroup F,
      a γ.val = 1 ∧ ∀ μ : Y, c γ.val μ = 1}
    let q := fun v : P => Nat.card (IsLocalRing.ResidueField v.val)
    let frob := fun (v : P) (γ : D v) =>
      ∀ x : W v, (W v).valuation ((γ⁻¹).val x.val - x.val ^ (q v)) < 1
    let K := fun v : P => (W v).valuation.Completion
    let j := fun (v : P) (y : E) => (↑(WithVal.toVal (W v).valuation y) : K v)
    let base := fun v : P => closure (Set.range fun t : F => j v (algebraMap F E t))
    let uniform := fun (v : P) (t : K v) => t ∈ base v ∧ t ≠ 0 ∧
      (∀ y ∈ base v, Valued.v (R := K v) y < 1 ↔
        ∃ b ∈ base v, Valued.v (R := K v) b ≤ 1 ∧ y = t * b)
    let X := (v : P) → M → (K v)ˣ
    let integral := fun (v : P) (x : M → (K v)ˣ) =>
      ∀ m : M, Valued.v (R := K v) (x m).val = 1
    let points := fun (v : P) (x : M → (K v)ˣ) =>
      (∀ m m' : M, x (m + m') = x m * x m') ∧
      ∀ (γ : D v) (m : M), ((x m).val, (x (a γ.val m)).val) ∈
        closure (Set.range fun y : L => (j v y.val, j v (γ.val y.val)))
    let rational := fun x : X => ∃ b : M → Lˣ,
      (∀ m m' : M, b (m + m') = b m * b m') ∧
      (∀ (g : G) (m : M), g (b m).val.val = (b (a g m)).val.val) ∧
      ∀ v m, (x v m).val = j v (b m).val.val
    let single := fun (v : P) (μ : Y) (t : K v) (x : X) =>
      (∀ w, w ≠ v → x w = 1) ∧
      ∀ m, (x v m).val = t ^ (μ m)
    p ≠ l →
    (∀ g : G, (∀ y : L, g y.val = y.val) → a g = 1) →
    (∀ v, (W v).comap (algebraMap F E) = v.val) →
    FiniteDimensional (Padic l) B →
    (∀ g ∈ weil, ∀ μ : Y, (c g μ).val ∈ B) →
    (∀ μ : Y, ContinuousOn (fun g => (c g μ).val) geom) →
    (∀ g ∈ weil, ∀ μ ν : Y, c g (μ + ν) = c g μ * c g ν) →
    (∀ g ∈ weil, ∀ h ∈ weil, ∀ μ : Y,
      c (g*h) μ = c g μ * c h (μ.comp (a g).toLinearMap.toAddMonoidHom)) →
    Uᶜ.Finite →
    ∃ A : Subgroup X, (∀ x : X, x ∈ A ↔
      (∀ v, points v (x v)) ∧ Set.Finite {v : P | ¬ integral v (x v)}) ∧
    ∃ H : Subgroup A, (∀ x : A, x ∈ H ↔ rational x.val) ∧
    ∃ χ : (A ⧸ H) →* ℂˣ,
      let f := fun x : A => χ (QuotientGroup.mk' H x)
      (∃ N : ∀ v, Set (K v), (∀ v, IsOpen (N v) ∧ 1 ∈ N v) ∧
        ∀ x : A, (∀ v ∈ U, integral v (x.val v)) →
          (∀ v ∉ U, ∀ m, (x.val v m).val ∈ N v) → f x = 1) ∧
      ∀ v ∈ U, (∃ γ : D v, frob v γ ∧ γ.val ∈ weil) ∧ (∃ t, uniform v t) ∧
        ∀ γ : D v, frob v γ → γ.val ∈ weil ∧
        ∀ μ : Y, (∀ (δ : D v) (m : M), μ (a δ.val m) = μ m) →
        ∀ t, uniform v t →
          (∃ x : A, single v μ t x.val) ∧
          ∀ x : A, single v μ t x.val → (f x).val = ι (c γ.val μ).val) :=
  LB4.reduce_to_discrete (LB4.discrete_of_finite law)

set_option maxHeartbeats 1500000 in
theorem LB4.reduce_to_cyclic (law : LB4.CyclicReciprocity) : (by
  classical
  exact
    ∀ (p l n : ℕ) [Fact p.Prime] [Fact l.Prime]
      (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι : k ≃+* ℂ),
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let E := AlgebraicClosure F
    let G := E ≃ₐ[F] E
    let M := Fin n → ℤ
    let Y := M →+ ℤ
    let consts := fun x : E => ∃ r : ℕ, 0 < r ∧ x ^ (p ^ r) = x
    let geom := {g : G | ∀ x : E, consts x → g x = x}
    let weil := {g : G | ∃ r : ℕ,
      (∀ x : E, consts x → g x = x ^ (p ^ r)) ∨
      (∀ x : E, consts x → (g⁻¹) x = x ^ (p ^ r))}
    ∀ (L : IntermediateField F E) [FiniteDimensional F L] [IsGalois F L]
      (a : G →* (M ≃ₗ[ℤ] M)) (c : G → Y → kˣ) (B : Subalgebra (Padic l) k)
      (W : P → ValuationSubring E),
    let D := fun v : P => (W v).decompositionSubgroup F
    let U := {v : P | ∀ γ ∈ (W v).inertiaSubgroup F,
      a γ.val = 1 ∧ ∀ μ : Y, c γ.val μ = 1}
    let q := fun v : P => Nat.card (IsLocalRing.ResidueField v.val)
    let frob := fun (v : P) (γ : D v) =>
      ∀ x : W v, (W v).valuation ((γ⁻¹).val x.val - x.val ^ (q v)) < 1
    let K := fun v : P => (W v).valuation.Completion
    let j := fun (v : P) (y : E) => (↑(WithVal.toVal (W v).valuation y) : K v)
    let base := fun v : P => closure (Set.range fun t : F => j v (algebraMap F E t))
    let uniform := fun (v : P) (t : K v) => t ∈ base v ∧ t ≠ 0 ∧
      (∀ y ∈ base v, Valued.v (R := K v) y < 1 ↔
        ∃ b ∈ base v, Valued.v (R := K v) b ≤ 1 ∧ y = t * b)
    let X := (v : P) → M → (K v)ˣ
    let integral := fun (v : P) (x : M → (K v)ˣ) =>
      ∀ m : M, Valued.v (R := K v) (x m).val = 1
    let points := fun (v : P) (x : M → (K v)ˣ) =>
      (∀ m m' : M, x (m + m') = x m * x m') ∧
      ∀ (γ : D v) (m : M), ((x m).val, (x (a γ.val m)).val) ∈
        closure (Set.range fun y : L => (j v y.val, j v (γ.val y.val)))
    let rational := fun x : X => ∃ b : M → Lˣ,
      (∀ m m' : M, b (m + m') = b m * b m') ∧
      (∀ (g : G) (m : M), g (b m).val.val = (b (a g m)).val.val) ∧
      ∀ v m, (x v m).val = j v (b m).val.val
    let single := fun (v : P) (μ : Y) (t : K v) (x : X) =>
      (∀ w, w ≠ v → x w = 1) ∧
      ∀ m, (x v m).val = t ^ (μ m)
    p ≠ l →
    (∀ g : G, (∀ y : L, g y.val = y.val) → a g = 1) →
    (∀ v, (W v).comap (algebraMap F E) = v.val) →
    FiniteDimensional (Padic l) B →
    (∀ g ∈ weil, ∀ μ : Y, (c g μ).val ∈ B) →
    (∀ μ : Y, ContinuousOn (fun g => (c g μ).val) geom) →
    (∀ g ∈ weil, ∀ μ ν : Y, c g (μ + ν) = c g μ * c g ν) →
    (∀ g ∈ weil, ∀ h ∈ weil, ∀ μ : Y,
      c (g*h) μ = c g μ * c h (μ.comp (a g).toLinearMap.toAddMonoidHom)) →
    Uᶜ.Finite →
    ∃ A : Subgroup X, (∀ x : X, x ∈ A ↔
      (∀ v, points v (x v)) ∧ Set.Finite {v : P | ¬ integral v (x v)}) ∧
    ∃ H : Subgroup A, (∀ x : A, x ∈ H ↔ rational x.val) ∧
    ∃ χ : (A ⧸ H) →* ℂˣ,
      let f := fun x : A => χ (QuotientGroup.mk' H x)
      (∃ N : ∀ v, Set (K v), (∀ v, IsOpen (N v) ∧ 1 ∈ N v) ∧
        ∀ x : A, (∀ v ∈ U, integral v (x.val v)) →
          (∀ v ∉ U, ∀ m, (x.val v m).val ∈ N v) → f x = 1) ∧
      ∀ v ∈ U, (∃ γ : D v, frob v γ ∧ γ.val ∈ weil) ∧ (∃ t, uniform v t) ∧
        ∀ γ : D v, frob v γ → γ.val ∈ weil ∧
        ∀ μ : Y, (∀ (δ : D v) (m : M), μ (a δ.val m) = μ m) →
        ∀ t, uniform v t →
          (∃ x : A, single v μ t x.val) ∧
          ∀ x : A, single v μ t x.val → (f x).val = ι (c γ.val μ).val) :=
  LB4.reduce_to_finite (LB4.finite_of_cyclic law)
