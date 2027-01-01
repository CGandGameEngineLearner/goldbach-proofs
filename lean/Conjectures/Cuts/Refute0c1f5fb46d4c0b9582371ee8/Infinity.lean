import Mathlib

/- 无穷处的二次特征。先用 Baire 定理排除完备域可数，再用非平方元 1/X
将完备域嵌入平方类群。最后对有限个共轭条件取单位元邻域的交。 -/

noncomputable section
namespace InfChar
open IsDedekindDomain WithZero Filter Topology Uniformity

abbrev k := ZMod 2
abbrev F := RatFunc k
local instance decF : DecidableEq F := Classical.decEq _
abbrev Ainf := (RatFunc.inftyValuation k).valuationSubring.toSubring
abbrev Afin := FunctionField.ringOfIntegers k F
abbrev FinP := HeightOneSpectrum Afin
abbrev InfP := HeightOneSpectrum Ainf
local instance dvr : IsDiscreteValuationRing Ainf :=
  inferInstanceAs (IsDiscreteValuationRing (RatFunc.inftyValuation k).valuationSubring)
local instance frac : IsFractionRing Ainf F :=
  inferInstanceAs (IsFractionRing (RatFunc.inftyValuation k).valuationSubring F)
def wInf : InfP := IsDiscreteValuationRing.maximalIdeal Ainf
theorem infP_subsingleton : Subsingleton InfP :=
  ⟨fun v w => HeightOneSpectrum.ext ((IsLocalRing.eq_maximalIdeal v.isMaximal).trans
    (IsLocalRing.eq_maximalIdeal w.isMaximal).symm)⟩
abbrev K := wInf.adicCompletion F
abbrev A := FiniteAdeleRing Afin F × (∀ w : InfP, w.adicCompletion F)

theorem countable_F : Countable F := by
  let f : Polynomial k × Polynomial k → F := fun p =>
    algebraMap (Polynomial k) F p.1 / algebraMap (Polynomial k) F p.2
  have hf : Function.Surjective f := fun x =>
    RatFunc.induction_on (P := fun x => ∃ a, f a = x) x fun p q _ => ⟨(p,q), rfl⟩
  exact hf.countable

theorem inf_equiv : (wInf.valuation F).IsEquiv (RatFunc.inftyValuation k) :=
  (IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv
    (RatFunc.inftyValuation k).valuationSubring).trans
      (RatFunc.inftyValuation k).isEquiv_valuation_valuationSubring.symm

def sInf : K := ((1 / RatFunc.X : F) : K)

private theorem base_val : wInf.valuation F (1 / RatFunc.X) = exp (-1) := by
  have bound (a : ℤᵐ⁰) (ha : a < 1) : a ≤ exp (-1) := by
    rcases eq_or_ne a 0 with rfl | ha0
    · exact zero_le
    rw [← exp_zero, ← log_lt_iff_lt_exp ha0] at ha
    exact le_exp_of_log_le (by omega)
  refine le_antisymm (bound _ (inf_equiv.lt_one_iff_lt_one.mpr ?_)) ?_
  · rw [RatFunc.inftyValuation.X_inv]
    simp
  · obtain ⟨t, ht⟩ := wInf.valuation_surjective F (exp (-1))
    rw [← ht, inf_equiv.le_iff_le, RatFunc.inftyValuation.X_inv]
    exact bound _ (inf_equiv.lt_one_iff_lt_one.mp (by rw [ht]; simp))

theorem sInf_val : Valued.v sInf = exp (-1) :=
  (wInf.valuedAdicCompletion_eq_valuation' (1 / RatFunc.X : F)).trans base_val

theorem sInf_ne_zero : sInf ≠ 0 :=
  fun h => exp_ne_zero (sInf_val.symm.trans (by rw [h, map_zero]))

open MonoidWithZeroHom.ValueGroup₀ in
theorem not_countable_aux {L : Type} [Field L] [Valued L ℤᵐ⁰] [CompleteSpace L]
    (hs : Function.Surjective (Valued.v : L → ℤᵐ⁰)) : ¬ Countable L := by
  intro hc
  have : Countable ℤᵐ⁰ := inferInstanceAs (Countable (Option ℤ))
  have : Countable (Valued.v (R := L)).ValueGroup₀ˣ :=
    (embedding_strictMono.injective.comp Units.val_injective).countable
  have : (𝓤 L).IsCountablyGenerated := (Valued.hasBasis_uniformity L ℤᵐ⁰).isCountablyGenerated
  obtain ⟨x, y, hy⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun x : L => {x}) (fun _ => isClosed_singleton) (Set.iUnion_of_singleton L)
  have hxy : y = x := interior_subset hy
  subst y
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨t, ht⟩ := hs (embedding γ.val * exp (-1))
  have he : embedding γ.val ≠ 0 := (map_ne_zero _).mpr γ.ne_zero
  have hlt : Valued.v.restrict (x + t - x) < γ.val := by
    rw [add_sub_cancel_left, Valuation.restrict_lt_iff_lt_embedding, ht]
    exact mul_lt_of_lt_one_right (pos_of_ne_zero he) (by simp [← exp_zero])
  have heq : x + t = x := hγ hlt
  have ht0 : t = 0 := add_eq_left.mp heq
  rw [ht0, map_zero] at ht
  exact (mul_ne_zero he exp_ne_zero) ht.symm

section Squares
variable {L : Type} [Field L] [CharP L 2]

omit [CharP L 2] in
private theorem separate {s : L} (hs : ∀ t : L, t ^ 2 ≠ s)
    {x y : L} (h : x ^ 2 = s * y ^ 2) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst y
    simpa using h
  · exact False.elim (hs (x / y) (by rw [div_pow, h, mul_div_cancel_right₀ _ (pow_ne_zero _ hy)]))

-- 若 (1 + s a²)c² = 1 + s b²，则 (1 + c)² = s(b + ac)²，故 c = 1 且 a = b。
private theorem square_injection {s : L} (hs : ∀ t : L, t ^ 2 ≠ s) :
    ∃ f : L → Lˣ ⧸ (powMonoidHom (α := Lˣ) 2).range, Function.Injective f := by
  let u : L → Lˣ := fun b => Units.mk0 (1 + s * b ^ 2) (by
    intro h
    exact one_ne_zero (separate hs (x := 1) (y := b) (by
      rw [one_pow]
      exact CharTwo.add_eq_zero.mp h)).1)
  refine ⟨fun b => ↑(u b), ?_⟩
  intro a b hab
  obtain ⟨c, hc⟩ := MonoidHom.mem_range.mp (QuotientGroup.eq.mp hab)
  have ht : (1 + s * a ^ 2) * (c : L) ^ 2 = 1 + s * b ^ 2 :=
    congrArg Units.val (show u a * c ^ 2 = u b by
      rw [show c ^ 2 = _ from hc, mul_inv_cancel_left])
  have ha : (1 + (c : L)) ^ 2 = s * (b + a * (c : L)) ^ 2 := by
    rw [CharTwo.add_sq, one_pow, CharTwo.add_sq, mul_pow, ← CharTwo.add_eq_zero]
    calc
      _ = (1 + s * a ^ 2) * (c : L) ^ 2 + (1 + s * b ^ 2) := by ring
      _ = 0 := by rw [ht, CharTwo.add_self_eq_zero]
  obtain ⟨h₁, h₂⟩ := separate hs ha
  rw [← CharTwo.add_eq_zero.mp h₁, mul_one] at h₂
  exact (CharTwo.add_eq_zero.mp h₂).symm

end Squares

private theorem sign_character {G : Type} [CommGroup G] (h : ∀ x : G, x ^ 2 = 1)
    {x : G} (hx : x ≠ 1) :
    ∃ χ : G →* ℂˣ, (∀ a, χ a = 1 ∨ χ a = -1) ∧ χ x = -1 := by
  let : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule (fun a =>
    show Additive.ofMul (a.toMul ^ 2) = 0 from ofMul_eq_zero.mpr (h _))
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2)
    (show Additive.ofMul x ≠ 0 from mt ofMul_eq_zero.mp hx)
  let e : ZMod 2 → ℂˣ := fun a => if a = 0 then 1 else -1
  have he : ∀ a b : ZMod 2, e (a + b) = e a * e b := by
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    intro a b
    rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;>
      simp [e, CharTwo.add_self_eq_zero]
  let χ : G →* ℂˣ :=
    { toFun := fun a => e (f (Additive.ofMul a))
      map_one' := by simp [e]
      map_mul' := fun a b => by rw [ofMul_mul, map_add, he] }
  refine ⟨χ, fun a => ?_, ?_⟩
  · change e _ = _ ∨ e _ = _
    unfold e
    split <;> simp
  · change e (f (Additive.ofMul x)) = -1
    simp [hf, e]

private theorem exists_character {L : Type} [Field L] [CharP L 2] (hu : ¬ Countable L)
    {s : L} (hs : ∀ t : L, t ^ 2 ≠ s)
    {D : Type} [Group D] [Countable D] (φ : D →* Lˣ) :
    ∃ χ : Lˣ →* ℂˣ, (∀ a, χ a = 1 ∨ χ a = -1) ∧
      (∀ a, χ (φ a) = 1) ∧ ∃ x, χ x = -1 := by
  let N := (powMonoidHom (α := Lˣ) 2).range
  let q := QuotientGroup.mk' N
  have hns : ¬ Function.Surjective (q.comp φ) := by
    intro h
    have : Countable (Lˣ ⧸ N) := h.countable
    obtain ⟨f, hf⟩ := square_injection hs
    exact hu hf.countable
  obtain ⟨y, hy⟩ := not_forall.mp hns
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
  let M := φ.range ⊔ N
  let r := QuotientGroup.mk' M
  have hx : r x ≠ 1 := by
    intro h
    obtain ⟨_, ⟨a, rfl⟩, b, hb, hmul⟩ :=
      Subgroup.mem_sup.mp ((QuotientGroup.eq_one_iff (N := M) x).mp h)
    apply hy
    refine ⟨a, ?_⟩
    change q (φ a) = q x
    apply (QuotientGroup.eq (s := N)).mpr
    rw [← hmul, inv_mul_cancel_left]
    exact hb
  have hr : ∀ z : Lˣ ⧸ M, z ^ 2 = 1 := by
    intro z
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective M z
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_right ⟨b, rfl⟩)
  obtain ⟨χ, hχ, hneg⟩ := sign_character hr hx
  refine ⟨χ.comp r, fun a => hχ _, fun a => ?_, x, hneg⟩
  have ha : r (φ a) = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left ⟨a, rfl⟩)
  exact (congrArg χ ha).trans (map_one χ)

section Local
variable {D L : Type} [Field D] [Field L] [Algebra D L]
  [TopologicalSpace L] [T2Space L] [IsTopologicalDivisionRing L]

private theorem near_one (hd : DenseRange (algebraMap D L))
    (χ : Lˣ →* ℂˣ) (hχ : ∀ a, χ (Units.map (algebraMap D L).toMonoidHom a) = 1)
    (hn : ∃ x, χ x = -1) (U : Set L) (hU : U ∈ 𝓝 1) :
    ∃ u : Lˣ, (u : L) ∈ U ∧ χ u = -1 := by
  obtain ⟨x, hx⟩ := hn
  have hV : (fun y : L => y / (x : L)) ⁻¹' U ∈ 𝓝 (x : L) :=
    (continuous_id.div_const (x : L)).continuousAt.preimage_mem_nhds
      (by simpa [div_self x.ne_zero] using hU)
  have h0 : ({0} : Set L)ᶜ ∈ 𝓝 (x : L) := isOpen_compl_singleton.mem_nhds x.ne_zero
  obtain ⟨_, ⟨hu, hnz⟩, y, rfl⟩ :=
    mem_closure_iff_nhds.mp (hd (x : L)) _ (inter_mem hV h0)
  have hy : y ≠ 0 := fun h => hnz (by simp [h])
  let a := Units.mk0 y hy
  refine ⟨Units.map (algebraMap D L).toMonoidHom a / x, ?_, ?_⟩
  · rw [Units.val_div_eq_div_val]
    exact hu
  · rw [map_div, hχ, hx]
    simp
end Local

private theorem local_character :
    ∃ χ : Kˣ →* ℂˣ, (∀ a, χ a = 1 ∨ χ a = -1) ∧
      (∀ a, χ (Units.map (algebraMap F K).toMonoidHom a) = 1) ∧
      ∀ U : Set K, U ∈ 𝓝 1 → ∃ u : Kˣ, (u : K) ∈ U ∧ χ u = -1 := by
  have : CharP K 2 := CharP.of_ringHom_of_ne_zero (algebraMap F K) 2 (by decide)
  have : Countable F := countable_F
  have : Countable Fˣ := Units.val_injective.countable
  have surj := wInf.valuedAdicCompletion_surjective F
  have hn : ∀ t : K, t ^ 2 ≠ sInf := by
    intro t ht
    have hs := sInf_val
    rw [← ht, map_pow] at hs
    have h := congrArg WithZero.log hs
    rw [log_pow, log_exp, two_nsmul] at h
    omega
  obtain ⟨χ, hχ, hdiag, hneg⟩ := exists_character (not_countable_aux surj) hn
    (Units.map (algebraMap F K).toMonoidHom)
  exact ⟨χ, hχ, hdiag, near_one (wInf.denseRange_algebraMap F) χ hdiag hneg⟩

def O_A : Subring A :=
  {/- 逐处取整 -/carrier := { a : A | (∀ v : FinP, a.1 v ∈ v.adicCompletionIntegers F) ∧ (∀ w : InfP, a.2 w ∈ w.adicCompletionIntegers F) }
   /- 乘法封闭 -/mul_mem' := fun ha hb => ⟨fun v => Subring.mul_mem _ (ha.1 v) (hb.1 v), fun w => Subring.mul_mem _ (ha.2 w) (hb.2 w)⟩
   /- 乘法单位 -/one_mem' := ⟨fun _ => Subring.one_mem _, fun _ => Subring.one_mem _⟩
   /- 加法封闭 -/add_mem' := fun ha hb => ⟨fun v => Subring.add_mem _ (ha.1 v) (hb.1 v), fun w => Subring.add_mem _ (ha.2 w) (hb.2 w)⟩
   /- 加法单位 -/zero_mem' := ⟨fun _ => Subring.zero_mem _, fun _ => Subring.zero_mem _⟩
   /- 取负封闭 -/neg_mem' := fun ha => ⟨fun v => Subring.neg_mem _ (ha.1 v), fun w => Subring.neg_mem _ (ha.2 w)⟩ }

def diagEmb : F →+* A := RingHom.prod (IsDedekindDomain.FiniteAdeleRing.algebraMap Afin F) (RingHom.pi (fun w : InfP => (algebraMap F (w.adicCompletion F))))

theorem inf_unique (w : InfP) : w = wInf := infP_subsingleton.elim w wInf

def projInf : A →+* K := (Pi.evalRingHom _ wInf).comp (RingHom.snd _ _)

private def component (u : Kˣ) (w : InfP) : (w.adicCompletion F)ˣ :=
  (inf_unique w).symm ▸ u

def embedInf : Kˣ →* Aˣ where
  toFun u :=
    { val := (1, fun w => (component u w).val)
      inv := (1, fun w => (component u w).inv)
      val_inv := Prod.ext (one_mul _) (funext fun w => (component u w).val_inv)
      inv_val := Prod.ext (one_mul _) (funext fun w => (component u w).inv_val) }
  map_one' := by
    apply Units.ext
    refine Prod.ext rfl (funext fun w => ?_)
    cases inf_unique w
    rfl
  map_mul' u v := by
    apply Units.ext
    refine Prod.ext (one_mul _).symm (funext fun w => ?_)
    cases inf_unique w
    rfl

theorem embedInf_fst (u : Kˣ) : (embedInf u).val.1 = 1 := rfl

theorem embedInf_snd (u : Kˣ) : (embedInf u).val.2 wInf = (u : K) := rfl

def χInf : Kˣ →* ℂˣ := local_character.choose

def η : Aˣ →* ℂˣ := χInf.comp (Units.map projInf.toMonoidHom)

theorem η_sign (a : Aˣ) : η a = 1 ∨ η a = -1 := local_character.choose_spec.1 _

theorem η_sq (a : Aˣ) : η (a ^ 2) = 1 := by
  rw [map_pow]
  rcases η_sign a with h | h <;> simp [h]

theorem η_norm (a : Aˣ) : ‖(η a : ℂ)‖ = 1 := by
  rcases η_sign a with h | h <;> simp [h]

theorem η_diag (x : Fˣ) : η (Units.map diagEmb.toMonoidHom x) = 1 :=
  local_character.choose_spec.2.1 x

theorem η_congr {a b : Aˣ} (h : a.val.2 wInf = b.val.2 wInf) : η a = η b :=
  congrArg χInf (Units.ext h : Units.map projInf.toMonoidHom a = Units.map projInf.toMonoidHom b)

theorem η_trivial (a : Aˣ) (h : a.val.2 = 1) : η a = 1 :=
  (η_congr (b := 1) (congrFun h wInf)).trans (map_one η)

theorem η_embedInf (u : Kˣ) : η (embedInf u) = χInf u := by
  exact congrArg χInf (Units.ext (embedInf_snd u) : Units.map projInf.toMonoidHom (embedInf u) = u)

theorem η_near (U : Set K) (hU : U ∈ 𝓝 1) :
    ∃ u : Kˣ, (u : K) ∈ U ∧ η (embedInf u) = -1 := by
  obtain ⟨u, hu, h⟩ := local_character.choose_spec.2.2 U hU
  exact ⟨u, hu, (η_embedInf u).trans h⟩

theorem η_near_units (U : Set Kˣ) (hU : U ∈ 𝓝 1) :
    ∃ u ∈ U, η (embedInf u) = -1 := by
  rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨u, hu, hn⟩ := η_near V hV
  exact ⟨u, hVU hu, hn⟩

theorem η_deep (π : K) (hπ : π ≠ 0) (m : ℕ) :
    ∃ u : Kˣ, (∃ t ∈ wInf.adicCompletionIntegers F, (u : K) = 1 + π ^ m * t) ∧
      η (embedInf u) = -1 := by
  have h0 : π ^ m ≠ 0 := pow_ne_zero m hπ
  have h := (Valued.isOpen_valuationSubring K).preimage
    ((continuous_id.sub continuous_const).div_const (π ^ m) :
      Continuous fun y : K => (y - 1) / π ^ m)
  obtain ⟨u, hu, hn⟩ := η_near _ (h.mem_nhds (by simp))
  refine ⟨u, ⟨((u : K) - 1) / π ^ m, hu, ?_⟩, hn⟩
  rw [mul_div_cancel₀ _ h0, add_sub_cancel]

theorem η_deep_s (m : ℕ) :
    ∃ u : Kˣ, (∃ t ∈ wInf.adicCompletionIntegers F, (u : K) = 1 + sInf ^ m * t) ∧
      η (embedInf u) = -1 :=
  η_deep sInf sInf_ne_zero m

theorem η_small (γ : ℤᵐ⁰) (hγ : γ ≠ 0) :
    ∃ u : Kˣ, Valued.v ((u : K) - 1) < γ ∧ η (embedInf u) = -1 := by
  obtain ⟨r, rfl⟩ := wInf.valuedAdicCompletion_surjective F γ
  have h := (Valued.isOpen_ball K (Valued.v.restrict r)).preimage
    (continuous_id.sub continuous_const : Continuous fun x : K => x - 1)
  obtain ⟨u, hu, hn⟩ := η_near _ (h.mem_nhds (by
    change Valued.v.restrict ((1 : K) - 1) < Valued.v.restrict r
    rw [Valuation.restrict_lt_iff, sub_self, map_zero]
    exact pos_of_ne_zero hγ))
  exact ⟨u, Valued.v.restrict_lt_iff.mp hu, hn⟩

theorem continuous_embedInf : Continuous embedInf := by
  apply Continuous.of_coeHom_comp
  change Continuous (fun u : Kˣ => ((1 : FiniteAdeleRing Afin F), fun w => (component u w).val))
  refine continuous_const.prodMk (continuous_pi fun w => ?_)
  cases inf_unique w
  exact Units.continuous_val

theorem η_not_continuousAt_one : ¬ ContinuousAt η 1 := by
  intro h
  have hc : ContinuousAt (fun u : Kˣ => (η (embedInf u) : ℂ)) 1 :=
    Units.continuous_val.continuousAt.comp
      ((show ContinuousAt η (embedInf 1) by rwa [map_one]).comp continuous_embedInf.continuousAt)
  have hn := hc.preimage_mem_nhds (isOpen_compl_singleton (x := (-1 : ℂ)) |>.mem_nhds
    (by norm_num))
  obtain ⟨u, hu, hneg⟩ := η_near_units _ hn
  exact hu (by simp [hneg])

theorem η_not_continuous : ¬ Continuous η :=
  fun h => η_not_continuousAt_one h.continuousAt

section Conjugation
open Matrix

abbrev GLtwo (R : Type) [CommRing R] := Matrix.GeneralLinearGroup (Fin 2) R
abbrev G := GLtwo A
def K0 : Subgroup G := (Matrix.GeneralLinearGroup.map O_A.subtype).range

private def diagUnit {R : Type} [CommRing R] (u : Rˣ) : GLtwo R :=
  ⟨diagonal fun i => if i = 0 then u.val else 1,
   diagonal fun i => if i = 0 then u.inv else 1,
   by rw [diagonal_mul_diagonal, diagonal_eq_one]; funext i; split_ifs <;> simp,
   by rw [diagonal_mul_diagonal, diagonal_eq_one]; funext i; split_ifs <;> simp⟩

private theorem diagUnit_one {R : Type} [CommRing R] : diagUnit (1 : Rˣ) = 1 := by
  apply Units.ext
  simp [diagUnit]

private theorem diagUnit_det {R : Type} [CommRing R] (u : Rˣ) :
    (diagUnit u).det = u := by
  apply Units.ext
  change (diagUnit u).val.det = _
  simp [diagUnit, det_diagonal]

private theorem diagUnit_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (u : Rˣ) (hu : f u.val = 1) :
    GeneralLinearGroup.map f (diagUnit u) = 1 := by
  apply GeneralLinearGroup.ext
  intro i j
  rw [GeneralLinearGroup.map_apply, Units.val_one, Matrix.one_apply]
  simp [diagUnit, Matrix.diagonal_apply, apply_ite f, hu]

private theorem continuous_diagUnit {R : Type} [CommRing R] [TopologicalSpace R] :
    Continuous (diagUnit (R := R)) := by
  apply Units.continuous_iff.mpr
  constructor
  · exact (continuous_pi fun i : Fin 2 =>
      Units.continuous_val.if_const (i = 0) continuous_const).matrix_diagonal
  · exact (continuous_pi fun i : Fin 2 =>
      Units.continuous_coe_inv.if_const (i = 0) continuous_const).matrix_diagonal

private theorem range_integral {R : Type} [CommRing R] (O : Subring R) {g : GLtwo R}
    (hg : ∀ i j, g.val i j ∈ O) (hi : ∀ i j, g.inv i j ∈ O) :
    g ∈ (GeneralLinearGroup.map O.subtype).range := by
  let a : Matrix (Fin 2) (Fin 2) O := Matrix.of fun i j => ⟨_, hg i j⟩
  let b : Matrix (Fin 2) (Fin 2) O := Matrix.of fun i j => ⟨_, hi i j⟩
  have hm (p q : Matrix (Fin 2) (Fin 2) O)
      (h : p.map O.subtype * q.map O.subtype = 1) : p * q = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_one O.subtype (map_zero _) (map_one _)] at h
    exact Matrix.ext fun i j => Subtype.ext (congrArg (fun M => M i j) h)
  exact ⟨⟨a, b, hm a b g.val_inv, hm b a g.inv_val⟩, Units.ext rfl⟩

abbrev AF := FiniteAdeleRing Afin F
private def firstProj : A →+* AF := RingHom.fst AF (∀ w : InfP, w.adicCompletion F)
private def firstGL : G →* GLtwo AF := GeneralLinearGroup.map firstProj

private theorem first_diag (u : Kˣ) : firstGL (diagUnit (embedInf u)) = 1 :=
  diagUnit_map firstProj (embedInf u) (by rfl)

def FinIdentity (g : G) : Prop :=
  ∀ (i j : Fin 2) (v : FinP), (g.val i j).1 v = if i = j then 1 else 0

def InfIdentity (g : G) : Prop :=
  ∀ i j : Fin 2, Valued.v ((g.val i j).2 wInf - (if i = j then 1 else 0)) < 1

private theorem first_identity {g : G} (h : firstGL g = 1) : FinIdentity g := by
  intro i j v
  have he : (g.val i j).1 = (1 : Matrix (Fin 2) (Fin 2) AF) i j :=
    congrArg (fun x : GLtwo AF => x.val i j) h
  rw [he, Matrix.one_apply]
  split <;> rfl

private theorem good_integral {g : G} (hf : FinIdentity g) (hi : InfIdentity g) :
    ∀ i j, g.val i j ∈ O_A := by
  intro i j
  constructor
  · intro v
    rw [hf i j v]
    split
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  · intro w
    cases inf_unique w
    let S := (wInf.adicCompletionIntegers F).toSubring
    have hh : (g.val i j).2 wInf - (if i = j then 1 else 0) ∈ S := (hi i j).le
    have h1 : (if i = j then 1 else 0 : K) ∈ S := by
      split
      · exact S.one_mem
      · exact S.zero_mem
    change (g.val i j).2 wInf ∈ S
    simpa only [sub_add_cancel] using S.add_mem hh h1

private theorem near_infIdentity {f : Kˣ → G} (hf : Continuous f) (h1 : f 1 = 1) :
    ∀ᶠ u in 𝓝 1, InfIdentity (f u) := by
  unfold InfIdentity
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  let e : Kˣ → K := fun u => ((f u).val i j).2 wInf - (if i = j then 1 else 0)
  have he : Continuous e :=
    ((continuous_apply wInf).comp ((Units.continuous_val.comp hf).matrix_elem i j).snd).sub
      continuous_const
  have hz : e 1 = 0 := by
    dsimp [e]
    rw [h1, Units.val_one, Matrix.one_apply]
    split <;> exact sub_self _
  have hv : ∀ᶠ u in 𝓝 1, Valued.v.restrict (e u) < 1 :=
    ((Valued.isOpen_ball K 1).preimage he).mem_nhds
      (show Valued.v.restrict (e 1) < 1 by rw [hz, map_zero]; exact zero_lt_one)
  exact hv.mono fun _ h => Valued.v.restrict_lt_one_iff.mp h

private def conjugated (a : G) (u : Kˣ) : G := a⁻¹ * diagUnit (embedInf u) * a

private theorem conjugated_continuous (a : G) : Continuous (conjugated a) :=
  (continuous_const.mul (continuous_diagUnit.comp continuous_embedInf)).mul continuous_const

private theorem conjugated_one (a : G) : conjugated a 1 = 1 := by
  simp [conjugated, diagUnit_one]

private theorem conjugated_first (a : G) (u : Kˣ) : firstGL (conjugated a u) = 1 := by
  unfold conjugated
  rw [map_mul, map_mul, map_inv, first_diag, mul_one, inv_mul_cancel]

private theorem near_both {f : Kˣ → G} (hf : Continuous f) (h1 : f 1 = 1) :
    ∀ᶠ u in 𝓝 1, InfIdentity (f u) ∧ InfIdentity ((f u)⁻¹) :=
  (near_infIdentity hf h1).and
    (near_infIdentity (f := fun u => (f u)⁻¹) hf.inv (by simp [h1]))

private theorem in_K0 (g : G) (h : firstGL g = 1)
    (hu : InfIdentity g) (hi : InfIdentity (g⁻¹)) : g ∈ K0 := by
  have hfi : firstGL (g⁻¹) = 1 := by rw [map_inv, h, inv_one]
  exact range_integral O_A (g := g) (good_integral (first_identity h) hu)
    (good_integral (g := g⁻¹) (first_identity hfi) hi)

private theorem near_conjugate (a : G) :
    ∀ᶠ u in 𝓝 (1 : Kˣ), ∃ b : K0, a⁻¹ * diagUnit (embedInf u) * a = b.val ∧
      FinIdentity b.val ∧ InfIdentity b.val := by
  apply (near_both (conjugated_continuous a) (conjugated_one a)).mono
  intro u hu
  have h := conjugated_first a u
  exact ⟨⟨conjugated a u, in_K0 _ h hu.1 hu.2⟩, rfl, first_identity h, hu.1⟩

theorem exists_conjugates (T : Finset G) :
    ∃ h : G, η h.det = -1 ∧ ∀ a ∈ T, ∃ b : K0, a⁻¹ * h * a = b.val ∧
      FinIdentity b.val ∧ InfIdentity b.val := by
  have hall := (eventually_all_finset T).mpr (fun a _ => near_conjugate a)
  obtain ⟨u, hu, hn⟩ := η_near_units _ hall
  exact ⟨diagUnit (embedInf u), by rw [diagUnit_det, hn], hu⟩

theorem exists_conjugates_tau (τ : K0 →* ℂˣ)
    (hτ : ∀ b : K0, FinIdentity b.val → InfIdentity b.val → τ b = 1) (T : Finset G) :
    ∃ h : G, η h.det ≠ 1 ∧ ∀ a ∈ T, ∃ b : K0, a⁻¹ * h * a = b.val ∧ τ b = 1 := by
  obtain ⟨h, hh, hall⟩ := exists_conjugates T
  refine ⟨h, ?_, fun a ha => ?_⟩
  · intro he
    have hc : (-1 : ℂ) = 1 := congrArg Units.val (hh.symm.trans he)
    norm_num at hc
  · obtain ⟨b, hb, h₀, hinf⟩ := hall a ha
    exact ⟨b, hb, hτ b h₀ hinf⟩

end Conjugation

end InfChar
end
