import Conjectures.CenterManuscripts.ModelMarkedDegrees.PlaneAux

-- 59069df5ee / PointedBirationalCubic
section



/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
Finitely Generated Subrings, §4, GFRIEND-Eunha-Yuju @ 53bd725dcc.
OurProof L-center-manuscripts-pointed-birational-cubic.

References in CGandGameEngineLearner/goldbach-proofs:
* @yuukiyuri-code, PlaneHighDecision, commit
  37e20861c068f83707d14ab8ba7bf8b13e16d30b. We use clear_denom and
  SimplePole.double_root and retain the isomorphism in the method of
  PlaneHighDecision.ModelMap.inverse_model.
* @carl-joseph-lee, FieldPoleCubicEmbedding, commit
  db762cb543b7040bd37c846a2612417d66cd2760. We use the singular slope
  idea of CubicOver.short. The smooth case uses the original curve.
  For a singular model we compute an integral change of variables using
  b₂, c₄ and c₆, and recover both original coordinates from one slope. -/

namespace BiCubic
open Conjectures.CenterManuscripts.PlaneHighAux
open WeierstrassCurve Polynomial
variable {K F : Type} [Field K] [Field F] [Algebra K F]

lemma model (E : Affine K) (x y : F) (hx : Transcendental K x)
    (he : E.polynomial.eval₂ (aeval (R := K) x).toRingHom y = 0)
    (span : ∀ z : F, ∃ p q r : K[X], aeval x r ≠ 0 ∧
      z * aeval x r = aeval x p + aeval x q * y) :
    Nonempty (F ≃ₐ[K] E.FunctionField) := by
  let ev : E.CoordinateRing →ₐ[K] F := AdjoinRoot.liftAlgHom E.polynomial (aeval x) y he
  have evP (p : K[X]) : ev (algebraMap K[X] E.CoordinateRing p) = aeval x p :=
    AdjoinRoot.liftAlgHom_of _ _ _ _ _
  have inj : Function.Injective ev := by
    apply (injective_iff_map_eq_zero ev).mpr
    intro b hb
    by_contra hn
    obtain ⟨d,hd,r,hr⟩ := clear_denom E b hn
    exact hx ⟨d,hd,by rw [← evP,hr,map_mul,hb,zero_mul]⟩
  let evF : E.FunctionField →ₐ[K] F := IsFractionRing.liftAlgHom inj
  have lift (b : E.CoordinateRing) :
      evF (algebraMap E.CoordinateRing E.FunctionField b) = ev b :=
    IsFractionRing.lift_algebraMap (g := ev.toRingHom) inj b
  have mem (p : K[X]) : aeval x p ∈ evF.fieldRange :=
    ⟨_, (lift (algebraMap K[X] E.CoordinateRing p)).trans (evP p)⟩
  have my : y ∈ evF.fieldRange :=
    ⟨_, (lift (AdjoinRoot.root E.polynomial)).trans (AdjoinRoot.liftAlgHom_root _ _ _ _)⟩
  have onto : evF.fieldRange = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨p,q,r,hr,hz⟩ := span z
    rw [(eq_div_iff hr).mpr hz]
    exact evF.fieldRange.div_mem
      (evF.fieldRange.add_mem (mem p) (evF.fieldRange.mul_mem (mem q) my)) (mem r)
  exact ⟨(AlgEquiv.ofBijective evF ⟨evF.injective,AlgHom.fieldRange_eq_top.mp onto⟩).symm⟩
end BiCubic

open Conjectures.CenterManuscripts.PlaneHighAux
open WeierstrassCurve Polynomial

theorem Conjectures.CenterManuscripts.PointedBirationalCubic : (by
  classical
  exact ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F], ∀ x y : F, (Transcendental K x ∧ (∀ z : F, ∃ p q r : Polynomial K, Polynomial.aeval x r ≠ 0 ∧ z * Polynomial.aeval x r = Polynomial.aeval x p + Polynomial.aeval x q * y) ∧ ∃ a b c d e : K, y^2 + algebraMap K F a*x*y + algebraMap K F b*y = x^3 + algebraMap K F c*x^2 + algebraMap K F d*x + algebraMap K F e) → (Nonempty (F ≃ₐ[K] RatFunc K) ∨ ∃ E : WeierstrassCurve K, E.IsElliptic ∧ Nonempty (F ≃ₐ[K] E.toAffine.FunctionField))) := by
  intro K F _ _ _ _ _ _ _ x y h
  obtain ⟨hx,span,a,b,c,d,e,hxy⟩ := h
  let _ : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let E : WeierstrassCurve K := ⟨a,c,b,d,e⟩
  by_cases hd : E.Δ = 0
  · left
    let f := algebraMap K F
    let u := 36*x + f (3*E.b₂)
    let v := 108*(2*y + f a*x + f b)
    let p := -27*E.c₄
    let q := -54*E.c₆
    have discr : 4*p^3 + 27*q^2 = 0 := by
      have e0 := E.c_relation
      rw [hd,mul_zero] at e0
      unfold p q
      linear_combination 78732 * e0
    have rel : v^2 = u^3 + f p * u + f q := by
      simp only [u,v,p,q,E,c₄,c₆,b₂,b₄,b₆,f,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat]
      linear_combination 46656 * hxy
    obtain ⟨r,pr,qr⟩ := SimplePole.double_root p q discr
    rw [pr,qr,map_mul,map_mul,map_neg,map_pow,map_pow,map_ofNat,map_ofNat] at rel
    have xform : x = (u - f (3*E.b₂))/f 36 := by
      simp only [u,map_ofNat]
      apply (eq_div_iff (by norm_num : (36 : F) ≠ 0)).mpr
      ring
    have nz : u - f r ≠ 0 := by
      intro h0
      have hux := sub_eq_zero.mp h0
      apply hx
      rw [xform,hux,div_eq_mul_inv,← map_inv₀]
      exact ((isAlgebraic_algebraMap r).sub (isAlgebraic_algebraMap _)).mul
        (isAlgebraic_algebraMap _)
    let t := v / (u - f r)
    have ut : u = t^2 - f (2*r) := by
      dsimp only [t]
      rw [map_mul,map_ofNat]
      field_simp
      linear_combination -rel
    have ht : Transcendental K t := by
      intro h
      apply hx
      rw [xform,ut,div_eq_mul_inv,← map_inv₀]
      exact (((h.pow 2).sub (isAlgebraic_algebraMap _)).sub
        (isAlgebraic_algebraMap _)).mul (isAlgebraic_algebraMap _)
    let S := IntermediateField.adjoin K ({t} : Set F)
    have mt : t ∈ S := IntermediateField.mem_adjoin_simple_self K t
    have mu : u ∈ S := by rw [ut]; exact S.sub_mem (pow_mem mt 2) (S.algebraMap_mem _)
    have mx : x ∈ S := by
      rw [xform]
      exact S.div_mem (S.sub_mem mu (S.algebraMap_mem _)) (S.algebraMap_mem _)
    have mv : v ∈ S := by
      rw [show v = t * (u - f r) from (div_mul_cancel₀ _ nz).symm]
      exact S.mul_mem mt (S.sub_mem mu (S.algebraMap_mem _))
    have my : y ∈ S := by
      have ey : y = (v / f 108 - f a * x - f b) / f 2 := by
        simp only [v,map_ofNat]
        ring
      rw [ey]
      exact S.div_mem (S.sub_mem (S.sub_mem (S.div_mem mv (S.algebraMap_mem _))
        (S.mul_mem (S.algebraMap_mem _) mx)) (S.algebraMap_mem _)) (S.algebraMap_mem _)
    have ms (s : K[X]) : aeval x s ∈ S := by
      have le : Algebra.adjoin K ({x} : Set F) ≤ S.toSubalgebra :=
        Algebra.adjoin_le (Set.singleton_subset_iff.mpr mx)
      rw [Algebra.adjoin_singleton_eq_range_aeval] at le
      exact le ⟨s,rfl⟩
    have top : S = ⊤ := by
      apply top_unique
      intro z _
      obtain ⟨l,m,n,hn,hz⟩ := span z
      rw [(eq_div_iff hn).mpr hz]
      exact S.div_mem (S.add_mem (ms l) (S.mul_mem (ms m) my)) (ms n)
    exact ⟨((RatFunc.algEquivOfTranscendental t ht).trans
      ((IntermediateField.equivOfEq top).trans IntermediateField.topEquiv)).symm⟩
  · right
    refine ⟨E, ⟨isUnit_iff_ne_zero.mpr hd⟩, BiCubic.model E.toAffine x y hx ?_ span⟩
    simp only [E,Affine.polynomial,eval₂_sub,eval₂_add,eval₂_pow,eval₂_mul,
      eval₂_C,eval₂_X,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_add,map_mul,
      map_pow,aeval_X,aeval_C]
    linear_combination hxy

end

-- 59069df5ee / PointedBirationalSimple
section

open IntermediateField Polynomial WeierstrassCurve
-- Adapted from fyyyaug, FieldPoleSimpleEmbedding (goldbach-proofs 4188f82107).
-- Reuse the pole reduction and retain the field equivalence before extending scalars.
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

theorem Conjectures.CenterManuscripts.PointedBirationalSimple : (by
  classical
  exact let V := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let R := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : V K F | Nonempty (↥v.1 →ₐ[K] K)}; let genus := fun (K F : Type) [Field K] [Field F] [Algebra K F] => let A := Submodule.span K {f : V K F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span K {f : V K F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; Module.finrank K (A ⧸ B.comap A.subtype); let localParam := fun {K F : Type} [Field K] [Field F] [Algebra K F] (v : V K F) (t : F) => t ∉ v.1 ∧ ∀ z : F, z ∈ v.1 → z⁻¹ ∉ v.1 → z*t ∈ v.1; let pole := fun {K F : Type} [Field K] [Field F] [Algebra K F] (v : V K F) (t : F) (n : ℕ) (x : F) => (∀ w : V K F, w ≠ v → x ∈ w.1) ∧ x / t^n ∈ v.1 ∧ (x = t^n ∨ (x / t^n - 1)⁻¹ ∉ v.1); ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F], ∀ v ∈ R K F, ∀ t : F, localParam v t → (∃ x : F, pole v t 1 x) → Nonempty (F ≃ₐ[K] RatFunc K)) := by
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
  exact ⟨φ.symm⟩

end

-- 59069df5ee / PointedBirationalTransport
section


theorem Conjectures.CenterManuscripts.PointedBirationalTransport : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Sm := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => ∀ u ∈ Z a p, ∃ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0; let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); let Hi := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∀ E : WeierstrassCurve L, ∀ [e : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] f = 0 → IsAlgebraic L x ∧ IsAlgebraic L y; let Bir := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) (E : WeierstrassCurve K) => let F := E.toAffine.FunctionField; ∃ x y : F, MvPolynomial.aeval ![x,y] (H a p) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y) ∧ IntermediateField.adjoin K ({x,y} : Set F) = ⊤; let Gen := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) (F : Type) [Field F] [Algebra K F] => ∃ x y : F, MvPolynomial.aeval ![x,y] (H a p) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y) ∧ IntermediateField.adjoin K ({x,y} : Set F) = ⊤; ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → ∀ (F : Type) [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F], Gen a p F → (Nonempty (F ≃ₐ[K] RatFunc K) ∨ ∃ E : WeierstrassCurve K, E.IsElliptic ∧ Nonempty (F ≃ₐ[K] E.toAffine.FunctionField)) → Par a p ∨ ∃ E : WeierstrassCurve K, E.IsElliptic ∧ Bir a p E) := by
  classical
  intro A P pol valid val Z H Abs Sm Par Hi Bir Gen K _ _ a l hl p hp F _ _ _ _ _
  rintro ⟨x,y,hxy,htr,hgen⟩ (⟨e⟩ | ⟨E,hE,⟨e⟩⟩)
  · left
    obtain ⟨e⟩ := e
    let L := AlgebraicClosure K
    have ht : Transcendental K (RatFunc.X : RatFunc L) :=
      (Algebra.IsAlgebraic.transcendental_iff K L).mpr RatFunc.transcendental_X
    let j : RatFunc K →ₐ[K] RatFunc L :=
      IsFractionRing.liftAlgHom (transcendental_iff_injective.mp ht)
    let f := j.comp e.toAlgHom
    refine ⟨f x, f y, ?_, ?_⟩
    · have hmap : (MvPolynomial.aeval ![f x,f y]).toRingHom.comp
          (MvPolynomial.map (algebraMap K L)) =
          f.toRingHom.comp (MvPolynomial.aeval ![x,y]).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro z
          simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
            MvPolynomial.map_C,MvPolynomial.aeval_C]
          exact (f.commutes z).symm
        · intro i
          fin_cases i <;> simp
      exact (DFunLike.congr_fun hmap (H a p)).trans ((congrArg f hxy).trans (map_zero f))
    · rintro ⟨hx,hy⟩
      exact htr ⟨(isAlgebraic_algHom_iff f f.injective).mp (hx.restrictScalars K),
        (isAlgebraic_algHom_iff f f.injective).mp (hy.restrictScalars K)⟩
  · right
    refine ⟨E,hE,e x,e y,?_,?_,?_⟩
    · have hmap : (MvPolynomial.aeval ![e x,e y] : MvPolynomial (Fin 2) K →ₐ[K] _) =
          e.toAlgHom.comp (MvPolynomial.aeval ![x,y]) := by
        ext i
        fin_cases i <;> simp
      rw [hmap,AlgHom.comp_apply,hxy,map_zero]
    · rintro ⟨hx,hy⟩
      exact htr ⟨(isAlgebraic_algHom_iff e.toAlgHom e.injective).mp hx,
        (isAlgebraic_algHom_iff e.toAlgHom e.injective).mp hy⟩
    · have he := IntermediateField.adjoin_map K ({x,y} : Set F) e.toAlgHom
      rw [hgen,Set.image_insert_eq,Set.image_singleton] at he
      change IntermediateField.adjoin K ({e.toAlgHom x,e.toAlgHom y} : Set _) = ⊤
      rw [← he]
      apply top_unique
      intro z _
      exact ⟨e.symm z,trivial,e.apply_symm_apply z⟩

end

noncomputable section
namespace PlaneG0
open MvPolynomial
section
variable {K L : Type} [Field K] [Field L] [Algebra K L]

lemma plane_kernel (p : MvPolynomial (Fin 2) K) (v : Fin 2 → L)
    (hi : Irreducible p) (hp : aeval v p = 0) (hv : ∃ i, Transcendental K (v i))
    (q : MvPolynomial (Fin 2) K) (hq : aeval v q = 0) : p ∣ q := by
  let A := MvPolynomial (Fin 2) K
  let I := Ideal.span ({p} : Set A)
  have : I.IsPrime := (Ideal.span_singleton_prime hi.ne_zero).mpr hi.prime
  let π := Ideal.Quotient.mk I
  let f : (A ⧸ I) →ₐ[K] L := Ideal.Quotient.liftₐ I (aeval v) (by
    intro a ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul,hp,zero_mul])
  have eq (a : A) : f (π a) = aeval v a := rfl
  by_contra h
  have hq0 : π q ≠ 0 := fun hh => h (Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp hh))
  let J := Ideal.span ({π q} : Set (A ⧸ I))
  have small : Module.Finite K ((A ⧸ I) ⧸ J) := by
    apply (Module.finite_iff_krullDimLE_zero (R := K) (A := ((A ⧸ I) ⧸ J))).mpr
    rw [Ring.krullDimLE_iff,Nat.cast_zero]
    have a := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_of_ne_zero hi.ne_zero)
    have b := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_of_ne_zero hq0)
    have hd : ringKrullDim A = 2 := by
      unfold A
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDimZero_iff_ringKrullDim_eq_zero.mp (inferInstance : Ring.KrullDimLE 0 K)]
      norm_num [Nat.card_eq_fintype_card]
    have cancel : ∀ x y : WithBot ℕ∞, x + 1 ≤ y + 1 → x ≤ y :=
      fun _ _ => (WithBot.add_le_add_iff_right' (c := 1) (show (1 : WithBot ℕ∞) ≠ ⊥ from @WithBot.coe_ne_bot ℕ∞ 1)
        (fun e => ENat.one_ne_top (WithBot.coe_injective e))).mp
    apply cancel
    apply cancel
    exact (add_le_add b le_rfl).trans (a.trans (by rw [hd]; norm_num))
  let g : ((A ⧸ I) ⧸ J) →ₐ[K] L := Ideal.Quotient.liftₐ J f (by
    intro a ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul,eq,hq,zero_mul])
  obtain ⟨i,hi'⟩ := hv
  have halg : IsAlgebraic K (Ideal.Quotient.mk J (π (X i))) :=
    isAlgebraic_iff_isIntegral.mpr (Algebra.IsIntegral.isIntegral _)
  apply hi'
  rw [← aeval_X (R := K) v i]
  exact halg.algHom g
end
end PlaneG0
end

/- OurProof L-center-manuscripts-pointed-chart-encode, based on Taoyu Zhu,
Hilbert's Tenth Problem in Two Variables: Number Fields and Finitely Generated
Subrings, §4 (GFRIEND-Eunha-Yuju @ 53bd725dcc).

The chart construction below uses rational expressions on the common
function field. We use PlaneG0.plane_kernel from PlaneGenusZeroOpen, by
@yuukiyuri-code in CGandGameEngineLearner/goldbach-proofs,
sub_0774c5ee39de81dccbc1bb65bfd015b2, commit
a92c3a156e93000e947211a7903dc45f3e3749e4. Its PlaneG0.rational_irred
also suggests the same unit-reflection argument over a general field. -/

namespace PT25
open MvPolynomial
abbrev M (K : Type) [Field K] := MvPolynomial (Fin 2) K
abbrev Pt (K : Type) := Fin 2 → K
variable {K : Type} [Field K]

structure Chart (K : Type) [Field K] where
  num : Fin 2 → M K
  den : M K

namespace Chart
variable {F : Type} [Field F] [Algebra K F]

def good (c : Chart K) (z : Pt F) : Prop := aeval z c.den ≠ 0
noncomputable def act (c : Chart K) (z : Pt F) : Pt F :=
  fun i => aeval z (c.num i) / aeval z c.den

lemma realize (x y : Pt F) (h : IntermediateField.adjoin K (Set.range x) = ⊤) :
    ∃ c : Chart K, c.good x ∧ c.act x = y := by
  have pick (i : Fin 2) : ∃ p q : M K, aeval x q ≠ 0 ∧ aeval x p = y i * aeval x q := by
    by_cases hy : y i = 0
    · exact ⟨0,1,by simp,by simp [hy]⟩
    obtain ⟨p,q,hpq⟩ := (IntermediateField.mem_adjoin_range_iff K x (y i)).mp
      (by rw [h]; trivial)
    have hq : aeval x q ≠ 0 := fun he => hy (by simpa [he] using hpq)
    exact ⟨p,q,hq,((eq_div_iff hq).mp hpq).symm⟩
  choose p q hq hp using pick
  let c : Chart K := ⟨![p 0 * q 1, p 1 * q 0],q 0 * q 1⟩
  have hn : aeval x c.den ≠ 0 := by
    change aeval x (q 0 * q 1) ≠ 0
    rw [map_mul]
    exact mul_ne_zero (hq 0) (hq 1)
  refine ⟨c,hn,funext fun i => (div_eq_iff hn).mpr ?_⟩
  fin_cases i <;> simp [c,hp] <;> ring

/-- Clear denominators uniformly for any field where the chart is defined. -/
lemma pull (c : Chart K) (r : M K) :
    ∃ p q : M K, ∀ {T : Type} [Field T] [Algebra K T] (z : Pt T), c.good z →
      aeval z q ≠ 0 ∧ aeval z p = aeval z q * aeval (c.act z) r := by
  induction r using MvPolynomial.induction_on with
  | C b =>
    refine ⟨C b,1,?_⟩
    intro T _ _ z _
    simp
  | add r t hr ht =>
    obtain ⟨p,q,hp⟩ := hr
    obtain ⟨s,v,hs⟩ := ht
    refine ⟨p*v+q*s,q*v,?_⟩
    intro T _ _ z hz
    obtain ⟨hq,he⟩ := hp z hz
    obtain ⟨hv,hf⟩ := hs z hz
    rw [map_mul,map_add,map_mul,map_mul,map_add,he,hf]
    exact ⟨mul_ne_zero hq hv,by ring⟩
  | mul_X r i hr =>
    obtain ⟨p,q,hp⟩ := hr
    refine ⟨p*c.num i,q*c.den,?_⟩
    intro T _ _ z hz
    obtain ⟨hq,he⟩ := hp z hz
    rw [map_mul,map_mul,map_mul,aeval_X,he]
    have hn : aeval z c.den ≠ 0 := hz
    refine ⟨mul_ne_zero hq hn,?_⟩
    simp only [act]
    field_simp

def both (c d : Chart K) (z : Pt F) : Prop := c.good z ∧ d.good (c.act z)

lemma shrink (c d : Chart K) :
    ∃ C : Chart K, ∀ {T : Type} [Field T] [Algebra K T] (z : Pt T),
      (C.good z ↔ c.both d z) ∧ (C.good z → C.act z = c.act z) := by
  obtain ⟨p,q,hp⟩ := c.pull d.den
  refine ⟨⟨fun i => c.num i * p,c.den * p⟩,?_⟩
  intro T _ _ z
  simp only [good, both, map_mul, ne_eq, mul_eq_zero, not_or]
  constructor
  · refine ⟨fun ⟨h,h'⟩ => ⟨h,?_⟩,fun ⟨h,h'⟩ => ⟨h,?_⟩⟩
    · intro hz
      exact h' (by rw [(hp z h).2,hz,mul_zero])
    · rw [(hp z h).2]
      exact mul_ne_zero (hp z h).1 h'
  · rintro ⟨_,hn⟩
    funext i
    simp only [act,map_mul]
    exact mul_div_mul_right _ _ hn

lemma transport (c d : Chart K) (f g : M K) (x : Pt F)
    (ker : ∀ r : M K, aeval x r = 0 → f ∣ r)
    (hx : c.both d x) (hg : aeval (c.act x) g = 0) (he : d.act (c.act x) = x)
    {T : Type} [Field T] [Algebra K T] (z : Pt T)
    (hf : aeval z f = 0) (hz : c.both d z) :
    aeval (c.act z) g = 0 ∧ d.act (c.act z) = z := by
  have transfer (r : M K) (hr : aeval x r = 0) : aeval z r = 0 := by
    obtain ⟨t,ht⟩ := ker r hr
    rw [ht,map_mul,hf,zero_mul]
  constructor
  · obtain ⟨p,q,hp⟩ := c.pull g
    have h := transfer p (by rw [(hp x hx.1).2,hg,mul_zero])
    rw [(hp z hz.1).2] at h
    exact (mul_eq_zero.mp h).resolve_left (hp z hz.1).1
  · funext i
    obtain ⟨p,q,hp⟩ := c.pull (d.num i)
    obtain ⟨s,v,hs⟩ := c.pull d.den
    have hh : aeval (c.act x) (d.num i) = x i * aeval (c.act x) d.den :=
      (div_eq_iff hx.2).mp (congrFun he i)
    have h := transfer (p*v - X i * s * q) (by
      rw [map_sub,map_mul,map_mul,map_mul,aeval_X,(hp x hx.1).2,(hs x hx.1).2,hh]
      ring)
    apply (div_eq_iff hz.2).mpr
    rw [map_sub,map_mul,map_mul,map_mul,aeval_X,(hp z hz.1).2,(hs z hz.1).2] at h
    apply mul_left_cancel₀ (mul_ne_zero (hp z hz.1).1 (hs z hz.1).1)
    linear_combination h

end Chart

lemma point {F : Type} [Field F] [Algebra K F] {T : Type} [Field T] [Algebra K T]
    [IsAlgClosed T] (x : Pt F) (f : M K) (c : Chart K) (hf : aeval x f = 0)
    (hc : c.good x) : ∃ z : Pt T, aeval z f = 0 ∧ c.good z := by
  by_contra! h
  let I := Ideal.span ({f} : Set (M K))
  have hr : c.den ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := T)]
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    exact not_not.mp (h z (hz f (Ideal.subset_span (by simp))))
  obtain ⟨n,hn⟩ := hr
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp hn
  have he := congrArg (aeval x) hd
  rw [map_pow,map_mul,hf,zero_mul] at he
  exact pow_ne_zero _ hc he



lemma reflect_irred (f : M K)
    (hi : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f)) :
    Irreducible f := by
  let j := algebraMap K (AlgebraicClosure K)
  have reflect (p : M K) (hp : IsUnit (MvPolynomial.map j p)) : IsUnit p := by
    obtain ⟨h₁,h₂⟩ := isUnit_iff_totalDegree_of_isReduced.mp hp
    rw [coeff_map,isUnit_iff_ne_zero,map_ne_zero_iff _ j.injective] at h₁
    rw [totalDegree_eq_zero_iff_eq_C,coeff_map,← map_C] at h₂
    exact isUnit_iff_eq_C_of_isReduced.mpr
      ⟨_,isUnit_iff_ne_zero.mpr h₁,map_injective j j.injective h₂⟩
  refine ⟨fun hu => hi.not_isUnit (hu.map _), fun a b he => ?_⟩
  rw [he,map_mul] at hi
  exact (hi.isUnit_or_isUnit rfl).imp (reflect a) (reflect b)

lemma inverse {F : Type} [Field F] [Algebra K F]
    {T : Type} [Field T] [Algebra K T] [IsAlgClosed T]
    (x y : Pt F) (f g : M K)
    (gh : IntermediateField.adjoin K (Set.range x) = ⊤)
    (gh' : IntermediateField.adjoin K (Set.range y) = ⊤)
    (hf : aeval x f = 0) (hg : aeval y g = 0)
    (ker : ∀ r : M K, aeval x r = 0 → f ∣ r)
    (ker' : ∀ r : M K, aeval y r = 0 → g ∣ r) :
    ∃ C D : Chart K,
      (∃ z : Pt T, aeval z f = 0 ∧ C.good z) ∧
      (∃ z : Pt T, aeval z g = 0 ∧ D.good z) ∧
      (∀ z : Pt T, aeval z f = 0 → C.good z →
        aeval (C.act z) g = 0 ∧ D.good (C.act z) ∧ D.act (C.act z) = z) ∧
      (∀ z : Pt T, aeval z g = 0 → D.good z →
        aeval (D.act z) f = 0 ∧ C.good (D.act z) ∧ C.act (D.act z) = z) := by
  obtain ⟨c,hc,hxy⟩ := Chart.realize x y gh
  obtain ⟨d,hd,hyx⟩ := Chart.realize y x gh'
  obtain ⟨C,hC⟩ := c.shrink d
  obtain ⟨D,hD⟩ := d.shrink c
  have hx : c.both d x := ⟨hc,by rw [hxy]; exact hd⟩
  have hy : d.both c y := ⟨hd,by rw [hyx]; exact hc⟩
  refine ⟨C,D,point x f C hf ((hC x).1.mpr hx),point y g D hg ((hD y).1.mpr hy),?_,?_⟩
  · intro z hz h
    rw [(hC z).2 h]
    have k := (hC z).1.mp h
    obtain ⟨ha,hb⟩ := c.transport d f g x ker hx (by rwa [hxy]) (by rwa [hxy]) z hz k
    have hv := (hD (c.act z)).1.mpr ⟨k.2,by rw [hb]; exact k.1⟩
    exact ⟨ha,hv,((hD _).2 hv).trans hb⟩
  · intro z hz h
    rw [(hD z).2 h]
    have k := (hD z).1.mp h
    obtain ⟨ha,hb⟩ := d.transport c g f y ker' hy (by rwa [hyx]) (by rwa [hyx]) z hz k
    have hv := (hC (d.act z)).1.mpr ⟨k.2,by rw [hb]; exact k.1⟩
    exact ⟨ha,hv,((hC _).2 hv).trans hb⟩

end PT25

/- PointedChartEncode. Source of the problem and encodings:
Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and Finitely
Generated Subrings, classification.tex at
https://github.com/GFRIEND-Eunha-Yuju/hilbert-tenth-number-fields/blob/53bd725dcc2d7542041b494db76d216d131f391c/paper/sections/classification.tex
The sparse induction adapts our earlier local ontoH proof for field systems. Coefficient
surjectivity is proved directly by division by X using only Mathlib. -/

namespace PT25
open MvPolynomial
noncomputable section

abbrev A := List ℚ
abbrev P := List (A × ℕ × ℕ)
abbrev T := A × A × A × A × A

def pol (v : A) := (v.zipIdx.map (fun t =>
    Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum

variable {K : Type} [Field K] [NumberField K]

def val (a : K) (v : A) := Polynomial.aeval a (pol v)

def H (a : K) (p : P) :=
  let h : MvPolynomial (Fin 2) K := (p.map (fun t =>
    MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum
  h

def curve (a : K) (t : T) :=
  (⟨val a t.1,val a t.2.1,val a t.2.2.1,val a t.2.2.2.1,val a t.2.2.2.2⟩ : WeierstrassCurve K)

private lemma pol_cons (c : ℚ) (l : A) :
    pol (c::l) = Polynomial.C c + pol l * Polynomial.X := by
  simp only [pol,List.zipIdx_cons',List.map_cons,List.map_map,List.sum_cons,pow_zero,mul_one]
  congr 1
  generalize l.zipIdx = z
  induction z with
  | nil => simp
  | cons t z ih =>
    simp only [List.map_cons,List.sum_cons,ih,add_mul]
    congr 1
    change Polynomial.C t.1 * Polynomial.X ^ (t.2 + 1) = _
    rw [pow_succ,mul_assoc]

private lemma ontoPol (p : Polynomial ℚ) : ∃ l, pol l = p := by
  by_cases h : p = 0
  · exact ⟨[], by simp [pol,h]⟩
  obtain ⟨l,hl⟩ := ontoPol p.divX
  exact ⟨p.coeff 0 :: l, by rw [pol_cons,hl,add_comm,Polynomial.divX_mul_X_add]⟩
termination_by p.degree
decreasing_by exact Polynomial.degree_divX_lt h

private lemma valOnto (a : K) (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤)
    (x : K) : ∃ v, val a v = x := by
  have h : x ∈ Algebra.adjoin ℚ ({a} : Set K) := by simp [ha]
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨p,hp⟩ := h
  obtain ⟨l,rfl⟩ := ontoPol p
  exact ⟨l,hp⟩

lemma enc (a : K) (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤)
    (p : MvPolynomial (Fin 2) K) : ∃ q : P, H a q = p := by
  induction p using MvPolynomial.induction_on with
  | C x =>
    obtain ⟨v,hv⟩ := valOnto a ha x
    exact ⟨[(v,0,0)],by simp [H,hv]⟩
  | add p q hp hq =>
    obtain ⟨u,rfl⟩ := hp
    obtain ⟨v,rfl⟩ := hq
    exact ⟨u ++ v,by simp [H]⟩
  | mul_X p i hp =>
    obtain ⟨u,rfl⟩ := hp
    fin_cases i
    · change ∃ v, H a v = H a u * X 0
      refine ⟨u.map (fun t => (t.1,t.2.1+1,t.2.2)),?_⟩
      induction u with
      | nil => simp [H]
      | cons t u ih =>
        unfold H at *
        simp only [List.map_cons,List.sum_cons,add_mul,ih,pow_succ]
        ring
    · change ∃ v, H a v = H a u * X 1
      refine ⟨u.map (fun t => (t.1,t.2.1,t.2.2+1)),?_⟩
      induction u with
      | nil => simp [H]
      | cons t u ih =>
        unfold H at *
        simp only [List.map_cons,List.sum_cons,add_mul,ih,pow_succ]
        ring

lemma encCurve (a : K) (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤)
    (E : WeierstrassCurve K) : ∃ t : T, curve a t = E := by
  obtain ⟨a₁,a₂,a₃,a₄,a₆⟩ := E
  obtain ⟨u₁,rfl⟩ := valOnto a ha a₁
  obtain ⟨u₂,rfl⟩ := valOnto a ha a₂
  obtain ⟨u₃,rfl⟩ := valOnto a ha a₃
  obtain ⟨u₄,rfl⟩ := valOnto a ha a₄
  obtain ⟨u₆,rfl⟩ := valOnto a ha a₆
  exact ⟨(u₁,u₂,u₃,u₄,u₆),rfl⟩

end
end PT25

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and Finitely
Generated Subrings, §4, GFRIEND-Eunha-Yuju/hilbert-tenth-number-fields @ 53bd725dcc.
PointedChartEncode. This coordinate construction uses Mathlib's definition of
WeierstrassCurve.Affine.CoordinateRing as an AdjoinRoot and its fraction field. -/

namespace PT25
open MvPolynomial
variable {K : Type} [Field K]

private noncomputable def plane (K : Type) [Field K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (Polynomial K) :=
  ((renameEquiv K (Equiv.swap (0 : Fin 2) 1)).trans
    (MvPolynomial.finSuccEquiv K 1)).trans (Polynomial.mapAlgEquiv (uniqueAlgEquiv K (Fin 1)))

private lemma planeX : plane K (X 0) = Polynomial.C Polynomial.X := by
  simp only [plane, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, Equiv.swap_apply_left]
  rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, finSuccEquiv_X_succ]
  simp

private lemma planeY : plane K (X 1) = Polynomial.X := by
  simp [plane, finSuccEquiv_X_zero]

private lemma planeC (a : K) : plane K (C a) = Polynomial.C (Polynomial.C a) :=
  (plane K).commutes a

private lemma gen {L : Type} [Field L] [Algebra K L] (y : Fin 2 → L)
    (r : MvPolynomial (Fin 2) K) :
    aeval y r ∈ IntermediateField.adjoin K (Set.range y) := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact IntermediateField.algebraMap_mem _ _
  | add p q hp hq =>
    rw [map_add]
    exact IntermediateField.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact IntermediateField.mul_mem _ hp (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))

theorem ecdata [NumberField K] (E : WeierstrassCurve K) (_hE : E.IsElliptic) :
    let F := E.toAffine.FunctionField
    ∃ (g : MvPolynomial (Fin 2) K) (y : Fin 2 → F),
      IntermediateField.adjoin K (Set.range y) = ⊤ ∧ aeval y g = 0 ∧
      (∀ r : MvPolynomial (Fin 2) K, aeval y r = 0 → g ∣ r) ∧
      ∀ z : Fin 2 → AlgebraicClosure K, aeval z g = 0 ↔
        (E.map (algebraMap K (AlgebraicClosure K))).toAffine.Equation (z 0) (z 1) := by
  intro F
  let R := E.toAffine.CoordinateRing
  let p := E.toAffine.polynomial
  let g : MvPolynomial (Fin 2) K := X 1 ^ 2 + (C E.a₁ * X 0 + C E.a₃) * X 1 -
    (X 0 ^ 3 + C E.a₂ * X 0 ^ 2 + C E.a₄ * X 0 + C E.a₆)
  have hg : plane K g = p := by
    dsimp only [g, p, WeierstrassCurve.Affine.polynomial]
    simp only [map_sub, map_add, map_mul, map_pow, planeX, planeY, planeC]
  let φ : MvPolynomial (Fin 2) K →ₐ[K] R :=
    ((AdjoinRoot.mkₐ p).restrictScalars K).comp (plane K).toAlgHom
  let ψ : MvPolynomial (Fin 2) K →ₐ[K] F := (IsScalarTower.toAlgHom K R F).comp φ
  let y : Fin 2 → F := fun i => ψ (X i)
  have hy : aeval y = ψ := by
    ext i
    exact aeval_X y i
  have ev (r : MvPolynomial (Fin 2) K) :
      aeval y r = algebraMap R F (AdjoinRoot.mk p (plane K r)) := by
    rw [hy]
    rfl
  refine ⟨g, y, ?_, ?_, ?_, ?_⟩
  · have hm (a : R) : algebraMap R F a ∈ IntermediateField.adjoin K (Set.range y) := by
      obtain ⟨q,hq⟩ := AdjoinRoot.mk_surjective (g := p) a
      obtain ⟨r, rfl⟩ := (plane K).surjective q
      rw [← hq, ← ev]
      exact gen y r
    apply top_unique
    intro x _
    obtain ⟨a,b,_,h⟩ := IsFractionRing.div_surjective R x
    rw [← h]
    exact IntermediateField.div_mem _ (hm a) (hm b)
  · rw [ev, hg, AdjoinRoot.mk_self, map_zero]
  · intro r hr
    rw [ev, ← map_zero (algebraMap R F)] at hr
    have hdiv := AdjoinRoot.mk_eq_zero.mp (IsFractionRing.injective R F hr)
    obtain ⟨q,hq⟩ := hdiv
    obtain ⟨s, rfl⟩ := (plane K).surjective q
    exact ⟨s, (plane K).injective (by rw [map_mul, hg, hq])⟩
  · intro z
    dsimp only [g]
    rw [WeierstrassCurve.Affine.equation_iff']
    simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, add_mul, add_assoc]
    rfl

end PT25

namespace PT25
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] [NumberField K]

abbrev B := P × P × P

def vec {L : Type} (z : L × L) : Pt L := ![z.1,z.2]

lemma recover {L : Type} (z : Pt L) : vec (z 0,z 1) = z := by
  funext i
  fin_cases i <;> rfl

lemma vec_inj {L : Type} : Function.Injective (vec (L := L)) := by
  intro a b h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

def evP (a : K) (p : P) (z : AlgebraicClosure K × AlgebraicClosure K) :=
  eval (vec z) (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p))

lemma evP_eq (a : K) (p : P) (z : AlgebraicClosure K × AlgebraicClosure K) :
    evP a p z = aeval (vec z) (H a p) := by
  unfold evP
  rw [eval_map]
  rfl

def loc (a : K) (r : B) (z : AlgebraicClosure K × AlgebraicClosure K) :=
  evP a r.2.2 z ≠ 0

def actP (a : K) (r : B) (z : AlgebraicClosure K × AlgebraicClosure K) :=
  (evP a r.1 z / evP a r.2.2 z, evP a r.2.1 z / evP a r.2.2 z)

lemma encChart (a : K) (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) (C : Chart K) :
    ∃ r : B, ∀ z : AlgebraicClosure K × AlgebraicClosure K,
      (loc a r z ↔ C.good (vec z)) ∧ vec (actP a r z) = C.act (vec z) := by
  obtain ⟨u,hu⟩ := enc a ha (C.num 0)
  obtain ⟨v,hv⟩ := enc a ha (C.num 1)
  obtain ⟨w,hw⟩ := enc a ha C.den
  refine ⟨⟨u,v,w⟩,?_⟩
  intro z
  constructor
  · simp only [loc,evP_eq,hw,Chart.good]
  · simp only [actP,evP_eq,hu,hv,hw]
    exact recover (C.act (vec z))

omit [NumberField K] in
lemma identify {F : Type} [Field F] [Algebra K F] (x y : F) (f : M K)
    (hi : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f))
    (hf : aeval ![x,y] f = 0)
    (ht : ¬ (IsAlgebraic K x ∧ IsAlgebraic K y))
    (gh : IntermediateField.adjoin K ({x,y} : Set F) = ⊤) :
    IntermediateField.adjoin K (Set.range ![x,y]) = ⊤ ∧
      (∀ r : M K, aeval ![x,y] r = 0 → f ∣ r) := by
  have ran : Set.range ![x,y] = ({x,y} : Set F) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (rfl|h)
      · exact ⟨0,rfl⟩
      · obtain rfl := Set.mem_singleton_iff.mp h
        exact ⟨1,rfl⟩
  refine ⟨by rwa [ran],PlaneG0.plane_kernel f ![x,y] (reflect_irred f hi) hf ?_⟩
  by_contra! h
  exact ht ⟨not_not.mp (h 0),not_not.mp (h 1)⟩

end
end PT25
