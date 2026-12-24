import Mathlib
open IntermediateField Polynomial WeierstrassCurve
-- Our pole reduction from PlacePoleCubicGenerators adapted to the unrestricted base field.
variable {J F : Type} [Field J] [Field F] [Algebra J F]
private abbrev PV (J F : Type) [Field J] [Field F] [Algebra J F] :=
  {v : Subalgebra J F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}


private lemma all_places (z : F) (hz : ∀ w : PV J F, z ∈ w.1) : IsIntegral J z := by
  by_contra H
  obtain ⟨U,hU,notU⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure J F).toSubring) (x := z) H
  let W : Subalgebra J F := {
    U.toSubring with
    algebraMap_mem' := fun q => hU ((integralClosure J F).algebraMap_mem q) }
  have hn : W ≠ ⊤ := fun e => notU (show z ∈ W from e.symm ▸ Algebra.mem_top)
  exact notU (hz ⟨W,hn,U.mem_or_inv_mem⟩)

private lemma int_place (v : PV J F) : (algebraicClosure J F).toSubalgebra ≤ v.1 := by
  let u := ValuationSubring.ofSubring v.1.toSubring v.2.2
  have : IsIntegrallyClosedIn u.toSubring F := inferInstanceAs (IsIntegrallyClosedIn u F)
  exact (Subring.integralClosure_le_iff (R := J) (T := u.toSubring)).mpr v.1.algebraMap_mem

private lemma const_place (v : PV J F) (ρ : v.1 →ₐ[J] J)
    (z : F) (hz : ∀ w : PV J F, z ∈ w.1) : ∃ q : J, z = algebraMap J F q := by
  let a : v.1 := ⟨z,hz v⟩
  let q := ρ a
  refine ⟨q, ?_⟩
  by_contra h
  have hi : (z - algebraMap J F q)⁻¹ ∈ algebraicClosure J F :=
    (algebraicClosure J F).inv_mem ((algebraicClosure J F).sub_mem (all_places z hz)
      ((algebraicClosure J F).algebraMap_mem q))
  let b : v.1 := ⟨_, int_place v hi⟩
  have e : (a - algebraMap J v.1 q) * b = 1 := by
    apply Subtype.ext
    exact mul_inv_cancel₀ (sub_ne_zero.mpr h)
  have p := congrArg ρ e
  rw [map_mul,map_sub,ρ.commutes,Algebra.algebraMap_self_apply,show ρ a = q from rfl,
      sub_self,zero_mul,map_one] at p
  exact zero_ne_one p

private def Outside (v : PV J F) (z : F) : Prop := ∀ w : PV J F, w ≠ v → z ∈ w.1

private lemma field_full [Algebra (RatFunc J) F] [IsScalarTower J (RatFunc J) F]
    [FiniteDimensional (RatFunc J) F] (v : PV J F) (x : F) (hx : Transcendental J x)
    (hxout : Outside v x) (K : IntermediateField J F)
    (H : ∀ z : F, Outside v z → z ∈ K) : K = ⊤ := by
  have d : Algebra.trdeg J F = 1 := by
    have : Algebra.IsAlgebraic (Polynomial J) (RatFunc J) :=
      IsLocalization.isAlgebraic _ (nonZeroDivisors (Polynomial J))
    rw [← trdeg_add_eq J (RatFunc J) (A := F), trdeg_eq_zero (R := RatFunc J) (A := F), add_zero,
        ← trdeg_add_eq J (Polynomial J) (A := RatFunc J), Polynomial.trdeg_of_isDomain,
        trdeg_eq_zero, add_zero]
  have hi : AlgebraicIndependent J (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hx
  let R := Algebra.adjoin J (Set.range (fun _ : Unit => x))
  have ha : Algebra.IsAlgebraic R F :=
    (hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [d])).isAlgebraic
  have le (w : PV J F) (hw : w ≠ v) : R ≤ w.1 := by
    apply Algebra.adjoin_le
    rintro _ ⟨_,rfl⟩
    exact hxout w hw
  refine top_unique (fun z _ => ?_)
  have hz : IsAlgebraic R z := ha.isAlgebraic z
  obtain ⟨r,hr,hi'⟩ := hz.exists_integral_multiple
  have kr : (r:F) ∈ K := H r (fun w hw => le w hw r.2)
  have kz : (r:F) * z ∈ K := by
    apply H
    intro w hw
    let U := ValuationSubring.ofSubring w.1.toSubring w.2.2
    have : IsIntegrallyClosedIn U.toSubring F := inferInstanceAs (IsIntegrallyClosedIn U F)
    exact (Subring.integralClosure_le_iff (R := R) (T := U.toSubring)).mpr
      (fun a => le w hw a.2) (show r • z ∈ (integralClosure R F).toSubring from hi')
  have hn : (r:F) ≠ 0 := fun h => hr (Subtype.ext h)
  simpa only [mul_div_cancel_left₀ _ hn] using K.div_mem kz kr


private lemma bounded (v : PV J F) (t : F) (ht : t ∉ v.1) (z : F) (hz : Outside v z) :
    ∃ n : ℕ, z / t^n ∈ v.1 := by
  have ht0 : t ≠ 0 := fun h => ht (h ▸ v.1.zero_mem)
  have hinv := (v.2.2 t).resolve_left ht
  have inc (x : F) (hx : x ∈ v.1) : ∃ n : ℕ, x / t^n ∈ v.1 := ⟨0,by simpa using hx⟩
  let W := Algebra.adjoin J (insert t (v.1 : Set F))
  have inc' (a : F) (h : a ∈ v.1) : a ∈ W := Algebra.subset_adjoin (Set.mem_insert_of_mem _ h)
  have hzW : z ∈ W := by
    by_cases h : W = ⊤
    · rw [h]; exact Algebra.mem_top
    let w : PV J F := ⟨W,h,fun a => (v.2.2 a).imp (inc' _) (inc' _)⟩
    have tw : t ∈ w.1 := Algebra.subset_adjoin (Set.mem_insert _ _)
    exact hz w (fun e => ht (e ▸ tw))
  clear hz
  induction hzW using Algebra.adjoin_induction with
  | mem a ha =>
      rcases Set.mem_insert_iff.mp ha with rfl|h
      · exact ⟨1,by rw [pow_one,div_self ht0];exact v.1.one_mem⟩
      exact inc a h
  | algebraMap q => exact inc _ (v.1.algebraMap_mem q)
  | mul x y _ _ hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      exact ⟨a+b, by rw [pow_add,← div_mul_div_comm];exact v.1.mul_mem ha hb⟩
  | add x y _ _ hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      refine ⟨a+b,?_⟩
      have e : (x+y) / t^(a+b) = x/t^a * (t⁻¹)^b + y/t^b * (t⁻¹)^a := by
        rw [pow_add,inv_pow,inv_pow]
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
      rw [e]
      exact v.1.add_mem (v.1.mul_mem ha (v.1.pow_mem hinv _))
        (v.1.mul_mem hb (v.1.pow_mem hinv _))


variable {v : PV J F} {t x y : F} {n m : ℕ} {a b : J}
private lemma res_zero (ρ : v.1 →ₐ[J] J) (z : v.1) :
    ρ z = 0 ↔ ((z:F) = 0 ∨ (z:F)⁻¹ ∉ v.1) := by
  constructor
  · intro h
    by_cases he : (z:F) = 0
    · exact Or.inl he
    right
    intro hinv
    let w : v.1 := ⟨_,hinv⟩
    have e : z*w = 1 := Subtype.ext (mul_inv_cancel₀ he)
    have p := congrArg ρ e
    rw [map_mul,h,zero_mul,map_one] at p
    exact zero_ne_one p
  · rintro (h|h)
    · rw [show z = 0 from Subtype.ext h,map_zero]
    by_contra hn
    let q := algebraMap J F (ρ z)
    have hq : q ≠ 0 := (map_ne_zero_iff _ (algebraMap J F).injective).mpr hn
    have iq : q⁻¹ ∈ v.1 := by
      unfold q
      rw [← map_inv₀]
      exact v.1.algebraMap_mem _
    let w : v.1 := z - algebraMap J v.1 (ρ z)
    have eq : (w:F) = (z:F) - q := rfl
    have hw : ρ w = 0 := by simp [w]
    have hnz : (z:F) ≠ 0 := fun e => hn (by rw [show z = 0 from Subtype.ext e,map_zero])
    have hnw : (w:F) ≠ 0 := by
      intro he
      have e := sub_eq_zero.mp (eq.symm.trans he)
      apply h
      rw [e]
      exact iq
    rcases v.2.2 ((z:F) / (w:F)) with hr|hr
    · have iw : (w:F)⁻¹ ∈ v.1 := by
        have e : (w:F)⁻¹ = ((z:F)/(w:F) - 1) * q⁻¹ := by
          field_simp
          rw [eq]
          ring
        rw [e]
        exact v.1.mul_mem (v.1.sub_mem hr v.1.one_mem) iq
      let a : v.1 := ⟨_,iw⟩
      have e : w*a = 1 := Subtype.ext (mul_inv_cancel₀ hnw)
      have p := congrArg ρ e
      rw [map_mul,hw,zero_mul,map_one] at p
      exact zero_ne_one p
    · rw [inv_div] at hr
      apply h
      have e : (z:F)⁻¹ = (1 - (w:F)/(z:F))*q⁻¹ := by
        field_simp
        rw [eq]
        ring
      rw [e]
      exact v.1.mul_mem (v.1.sub_mem v.1.one_mem hr) iq


private def Lead (ρ : v.1 →ₐ[J] J) (t : F) (n : ℕ) (x : F) (a : J) : Prop :=
  Outside v x ∧ ∃ z : v.1, (z:F) = x / t^n ∧ ρ z = a

private def Pole (v : PV J F) (t : F) (n : ℕ) (x : F) : Prop :=
  Outside v x ∧ x / t^n ∈ v.1 ∧ (x = t^n ∨ (x / t^n - 1)⁻¹ ∉ v.1)

variable {ρ : v.1 →ₐ[J] J}

private lemma pole_iff (ρ : v.1 →ₐ[J] J) (ht : t ≠ 0) :
    Pole v t n x ↔ Lead ρ t n x 1 := by
  constructor
  · rintro ⟨h,g,e⟩
    let z : v.1 := ⟨_,g⟩
    refine ⟨h,z,rfl,?_⟩
    have hh : ρ (z-1) = 0 := by
      apply (res_zero ρ _).mpr
      change x/t^n - 1 = 0 ∨ (x/t^n - 1)⁻¹ ∉ v.1
      exact e.imp_left (fun h' => sub_eq_zero.mpr ((div_eq_one_iff_eq (pow_ne_zero n ht)).mpr h'))
    simpa using sub_eq_zero.mp ((map_sub ρ z 1).symm.trans hh)
  · rintro ⟨h,z,hz,e⟩
    refine ⟨h,hz ▸ z.2,?_⟩
    have H := (res_zero ρ (z-1)).mp (by simp [e])
    change (z:F) - 1 = 0 ∨ ((z:F) - 1)⁻¹ ∉ v.1 at H
    rw [hz] at H
    exact H.imp_left (fun h' => (div_eq_one_iff_eq (pow_ne_zero n ht)).mp (sub_eq_zero.mp h'))

private lemma Lead.prod (hx : Lead ρ t n x a) (hy : Lead ρ t m y b) :
    Lead ρ t (n+m) (x*y) (a*b) := by
  obtain ⟨h,z,hz,hz'⟩ := hx
  obtain ⟨g,w,hw,hw'⟩ := hy
  refine ⟨fun u hu => u.1.mul_mem (h u hu) (g u hu),z*w,?_,by rw [map_mul,hz',hw']⟩
  change (z:F) * (w:F) = _
  rw [hz,hw,pow_add,div_mul_div_comm]

private lemma Lead.scale (hx : Lead ρ t n x a) (b : J) :
    Lead ρ t n (algebraMap J F b * x) (b*a) := by
  obtain ⟨h,z,hz,hz'⟩ := hx
  refine ⟨fun u hu => u.1.mul_mem (u.1.algebraMap_mem _) (h u hu),algebraMap J v.1 b*z,?_,
    by rw [map_mul,ρ.commutes,hz',Algebra.algebraMap_self_apply]⟩
  change algebraMap J F b * (z:F) = _
  rw [hz,mul_div_assoc]


private def Bound (v : PV J F) (t : F) (n : ℕ) (x : F) : Prop :=
  Outside v x ∧ x/t^n ∈ v.1

private def Parameter (v : PV J F) (t : F) : Prop :=
  t ∉ v.1 ∧ ∀ z : F, z ∈ v.1 → z⁻¹ ∉ v.1 → z*t ∈ v.1

private lemma Parameter.nz (ht : Parameter v t) : t ≠ 0 := fun e => ht.1 (e ▸ v.1.zero_mem)

private lemma Bound.coeff (ρ : v.1 →ₐ[J] J) (h : Bound v t n x) :
    ∃ a : J, Lead ρ t n x a := ⟨_,h.1,⟨_,h.2⟩,rfl,rfl⟩

private lemma Lead.lower (ht : Parameter v t) (h : Lead ρ t (n+1) x 0) :
    Bound v t n x := by
  obtain ⟨g,z,hz,h0⟩ := h
  refine ⟨g,?_⟩
  have e : x / t^n = (z:F)*t := by
    rw [hz,pow_succ]
    have hn := ht.nz
    field_simp
  rw [e]
  rcases (res_zero ρ z).mp h0 with e'|i
  · rw [e',zero_mul]
    exact v.1.zero_mem
  exact ht.2 _ z.2 i

private lemma Lead.cancel (ht : Parameter v t) (hx : Lead ρ t (n+1) x a)
    (hy : Lead ρ t (n+1) y a) : Bound v t n (x-y) := by
  obtain ⟨g,z,hz,hz'⟩ := hx
  obtain ⟨h,w,hw,hw'⟩ := hy
  apply Lead.lower (ρ := ρ) ht
  refine ⟨fun u hu => u.1.sub_mem (g u hu) (h u hu),z-w,?_,by rw [map_sub,hz',hw',sub_self]⟩
  change (z:F) - (w:F) = _
  rw [hz,hw,sub_div]

private lemma Bound.reduce (ht : Parameter v t) (hx : Bound v t (n+1) x)
    (hy : Lead ρ t (n+1) y 1) : ∃ q : J, Bound v t n (x-algebraMap J F q*y) := by
  obtain ⟨q,hq⟩ := hx.coeff ρ
  exact ⟨q,hq.cancel ht (by simpa using hy.scale q)⟩


private lemma trans_x (ht : Parameter v t) (hx : Lead ρ t 1 x 1) : Transcendental J x := by
  intro h
  have hxv : x ∈ v.1 := int_place v h.isIntegral
  let i : v.1 := ⟨t⁻¹,(v.2.2 t).resolve_left ht.1⟩
  have hi : ρ i = 0 := (res_zero ρ i).mpr (.inr (by change (t⁻¹)⁻¹ ∉ v.1; simpa using ht.1))
  obtain ⟨_,z,hz,hz'⟩ := hx
  have e : z = (⟨x,hxv⟩ : v.1)*i^1 := by
    apply Subtype.ext
    change (z:F) = x*(t⁻¹)^1
    rw [hz,inv_pow,div_eq_mul_inv]
  rw [e,map_mul,map_pow,hi,zero_pow (by decide : 1 ≠ 0),mul_zero] at hz'
  exact zero_ne_one hz'

private lemma Lead.monicMul (hx : Lead ρ t n x 1) (hy : Lead ρ t m y 1) :
    Lead ρ t (n+m) (x*y) 1 := by simpa using hx.prod hy



private lemma generates (ht : Parameter v t) (hx : Lead ρ t 1 x 1)
    (z : F) (hz : Outside v z) : z ∈ IntermediateField.adjoin J ({x} : Set F) := by
  let K := IntermediateField.adjoin J ({x} : Set F)
  have xk : x ∈ K := IntermediateField.subset_adjoin J _ (by simp)
  have gen (i : ℕ) : ∃ w ∈ K, Lead ρ t (i+1) w 1 := by
    induction i with
    | zero => exact ⟨x,xk,hx⟩
    | succ i ih =>
      obtain ⟨a,ha,ga⟩ := ih
      exact ⟨a*x,K.mul_mem ha xk,ga.monicMul hx⟩
  have aux (i : ℕ) (w : F) (hw : Bound v t i w) : w ∈ K := by
    induction i generalizing w with
    | zero =>
      have reg (u : PV J F) : w ∈ u.1 := by
        by_cases hu : u = v
        · subst u; simpa using hw.2
        exact hw.1 u hu
      obtain ⟨q,rfl⟩ := const_place v ρ w reg
      exact K.algebraMap_mem q
    | succ i ih =>
      obtain ⟨p,hp,lp⟩ := gen i
      obtain ⟨q,hq⟩ := hw.reduce ht lp
      exact sub_add_cancel w (algebraMap J F q * p) ▸
        K.add_mem (ih _ hq) (K.mul_mem (K.algebraMap_mem q) hp)
  obtain ⟨i,hi⟩ := bounded v t ht.1 z hz
  exact aux i z ⟨hz,hi⟩

private abbrev shortModel {k : Type} [Field k] (a b : k) : WeierstrassCurve k :=
  ⟨0, 0, 0, a, b⟩

private lemma universalPt {k : Type} [Field k] (a b : k) :
    let E := (shortModel a b).toAffine
    ∃ x y : E.FunctionField, Transcendental k x ∧
        y^2 = x^3 + algebraMap k E.FunctionField a*x + algebraMap k E.FunctionField b := by
  intro W
  let R := W.CoordinateRing
  let x := algebraMap k[X] R Polynomial.X
  let y : R := AdjoinRoot.root W.polynomial
  have ht : Transcendental k x := by
    apply transcendental_iff_injective.mpr
    have eq : ⇑(aeval (R := k) x) = ⇑(algebraMap k[X] R) := by
      funext p
      unfold x
      rw [aeval_algebraMap_apply, aeval_X_left]
      rfl
    rw [eq]
    exact FaithfulSMul.algebraMap_injective _ _
  have he : y^2 = x^3 + algebraMap k R a * x + algebraMap k R b := by
    have h := AdjoinRoot.mk_self (f := W.polynomial)
    change y^2 = (AdjoinRoot.of W.polynomial X)^3 + AdjoinRoot.of W.polynomial (C a) *
        AdjoinRoot.of W.polynomial X + AdjoinRoot.of W.polynomial (C b)
    apply sub_eq_zero.mp
    change AdjoinRoot.mk W.polynomial
      (X^2 + C (C (0 : k) * X + C (0 : k)) * X - C (X^3 + C (0 : k) * X^2 + C a * X + C b)) = 0 at h
    rw [map_sub, map_add, map_pow, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C] at h
    simp only [map_zero, zero_mul, add_zero, map_add, map_mul, map_pow] at h
    exact h
  refine ⟨algebraMap R W.FunctionField x, algebraMap R W.FunctionField y, ?_, ?_⟩
  · apply transcendental_iff_injective.mpr
    intro p q h
    rw [aeval_algebraMap_apply W.FunctionField x p, aeval_algebraMap_apply W.FunctionField x q] at h
    exact transcendental_iff_injective.mp ht (IsFractionRing.injective R W.FunctionField h)
  · simpa only [map_pow, map_add, map_mul, ← IsScalarTower.algebraMap_apply]
      using congrArg (algebraMap R W.FunctionField) he

private lemma model_delta {k : Type} [Field k] (a b : k) :
    (shortModel a b).Δ = -16 * (4*a^3 + 27*b^2) := by
  simp [Δ, b₂, b₄, b₆, b₈]
  ring

theorem Conjectures.CenterManuscripts.FieldPoleSimpleEmbedding : (by
  classical
  exact let V := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let R := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : V K F | Nonempty (↥v.1 →ₐ[K] K)}; let genus := fun (K F : Type) [Field K] [Field F] [Algebra K F] => let A := Submodule.span K {f : V K F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span K {f : V K F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; Module.finrank K (A ⧸ B.comap A.subtype); let localParam := fun {K F : Type} [Field K] [Field F] [Algebra K F] (v : V K F) (t : F) => t ∉ v.1 ∧ ∀ z : F, z ∈ v.1 → z⁻¹ ∉ v.1 → z*t ∈ v.1; let pole := fun {K F : Type} [Field K] [Field F] [Algebra K F] (v : V K F) (t : F) (n : ℕ) (x : F) => (∀ w : V K F, w ≠ v → x ∈ w.1) ∧ x / t^n ∈ v.1 ∧ (x = t^n ∨ (x / t^n - 1)⁻¹ ∉ v.1); ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F], ∀ v ∈ R K F, ∀ t : F, localParam v t → (∃ x : F, pole v t 1 x) → let L := AlgebraicClosure K; ∃ (E : WeierstrassCurve L) (_e : E.IsElliptic) (i : F →+* E.toAffine.FunctionField), ∀ z : K, i (algebraMap K F z) = algebraMap L E.toAffine.FunctionField (algebraMap K L z)) := by

  classical
  intro V R genus localParam pole J F _ _ _ _ _ _ _ v hv t ht hp
  obtain ⟨ρ⟩ := (show Nonempty (v.1 →ₐ[J] J) from hv)
  obtain ⟨x,hx⟩ := hp
  change Parameter v t at ht
  have gx : Lead (v := v) ρ t 1 x 1 := (pole_iff ρ ht.nz).mp hx
  have tr := trans_x ht gx
  have gen := field_full v x tr gx.1 _ (generates ht gx)
  let φ : RatFunc J ≃ₐ[J] F := (RatFunc.algEquivOfTranscendental x tr).trans
    ((IntermediateField.equivOfEq gen).trans (IntermediateField.topEquiv (F := J) (E := F)))
  let L := AlgebraicClosure J
  let E := shortModel (1 : L) 0
  have hE : E.IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero, model_delta]
    norm_num
  obtain ⟨u,_,hu,_⟩ := universalPt (1 : L) 0
  letI : Algebra J E.toAffine.FunctionField := ((algebraMap L E.toAffine.FunctionField).comp (algebraMap J L)).toAlgebra
  have htu : Transcendental J u := by
    rintro ⟨p,hp,hz⟩
    apply hu
    refine ⟨p.map (algebraMap J L), ?_, ?_⟩
    · exact fun h0 => hp ((Polynomial.map_injective _ (algebraMap J L).injective) (h0.trans (Polynomial.map_zero _).symm))
    · rw [aeval_def,eval₂_map]
      exact hz
  let ψ : RatFunc J →ₐ[J] E.toAffine.FunctionField :=
    IsFractionRing.liftAlgHom (transcendental_iff_injective.mp htu)
  let i := ψ.comp φ.symm.toAlgHom
  exact ⟨E,hE,i.toRingHom,fun c => i.commutes c⟩
