import Conjectures.LanglandsBridges.DanusAdjointExteriorCoefficients
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Eval.Degree

private theorem frobEvalAux {Z P U : Type} [Group Z] [Group P] [Fintype P]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (π : Z →* P) (α : MulAut Z) (a : MulAut P)
    (R : Z → Module.End ℂ U) (L D : Module.End ℂ U)
    (hs : Function.Surjective π) (ha : ∀ z, π (α z) = a (π z))
    (hm : ∀ x y v, R (x*y) v = R x (R y v))
    (ho : ∀ v, R 1 v = v) (hinv : ∀ v, D (L v) = v)
    (hc : ∀ z v, L (R z v) = R (α z) (L v)) :
    let W : Submodule ℂ (P → U) := ⨅ z : Z, ⨅ p : P,
      LinearMap.ker ((LinearMap.proj (R := ℂ) (φ := fun _ : P => U) (π z * p)) -
        (R z).comp (LinearMap.proj p))
    let H := ⨅ z : π.ker, LinearMap.ker (R z.val - 1)
    ∃ (e : W ≃ₗ[ℂ] H) (F : W ≃ₗ[ℂ] W),
      (∀ f : W, (e f).val = f.val 1) ∧
      (∀ (f : W) p, (F f).val (a p) = L (f.val p)) ∧
      (∀ f : W, (e (F f)).val = L (e f).val) ∧
      (∀ f : W, (e (F.symm f)).val = D (e f).val) := by
  classical
  intro W H
  have mem (f : P → U) : f ∈ W ↔ ∀ z p, f (π z * p) = R z (f p) := by
    unfold W
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    rfl
  have fix (v : U) : v ∈ H ↔ ∀ z : Z, π z = 1 → R z v = v := by
    unfold H
    rw [Submodule.mem_iInf]
    constructor
    · intro h z hz
      have e := LinearMap.mem_ker.mp (h ⟨z, MonoidHom.mem_ker.mpr hz⟩)
      change R z v - v = 0 at e
      exact sub_eq_zero.mp e
    · intro h z
      apply LinearMap.mem_ker.mpr
      change R z.val v - v = 0
      exact sub_eq_zero.mpr (h _ (MonoidHom.mem_ker.mp z.property))
  have atOne (f : W) (z : Z) : f.val (π z) = R z (f.val 1) := by
    simpa only [mul_one] using (mem f.val).mp f.property z 1
  let ev : W →ₗ[ℂ] H :=
    { toFun := fun f => ⟨f.val 1, (fix _).mpr (fun z hz => by rw [← atOne, hz])⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have evinj : Function.Injective ev := by
    intro f g h
    have he : f.val 1 = g.val 1 := congrArg Subtype.val h
    apply Subtype.ext
    funext p
    obtain ⟨z, rfl⟩ := hs p
    rw [atOne, atOne, he]
  have evsur : Function.Surjective ev := by
    intro v
    choose lift hlift using hs
    let f : P → U := fun p => R (lift p) v.val
    have fe (z : Z) : f (π z) = R z v.val := by
      let y := z⁻¹ * lift (π z)
      have hy : π y = 1 := by unfold y; rw [map_mul, map_inv, hlift, inv_mul_cancel]
      have he : z * y = lift (π z) := mul_inv_cancel_left _ _
      change R (lift (π z)) v.val = R z v.val
      rw [← he, hm, (fix v.val).mp v.property y hy]
    have fw : f ∈ W := by
      apply (mem f).mpr
      intro z p
      obtain ⟨w, rfl⟩ : ∃ w, π w = p := ⟨lift p, hlift p⟩
      rw [← map_mul, fe, fe, hm]
    refine ⟨⟨f, fw⟩, Subtype.ext ?_⟩
    change f 1 = v.val
    simpa only [map_one, ho] using fe 1
  let e := LinearEquiv.ofBijective ev ⟨evinj, evsur⟩
  have ee (f : W) : (e f).val = f.val 1 := rfl
  let G (f : W) (p : P) := L (f.val (a.symm p))
  have ge (f : W) (p : P) : G f (a p) = L (f.val p) := by
    simp only [G, a.symm_apply_apply]
  have gw (f : W) : G f ∈ W := by
    apply (mem _).mpr
    intro z p
    obtain ⟨x, rfl⟩ := α.surjective z
    obtain ⟨y, rfl⟩ := a.surjective p
    rw [ha, ← map_mul, ge, ge, (mem f.val).mp f.property x y, hc]
  let act : W →ₗ[ℂ] W :=
    { toFun := fun f => ⟨G f, gw f⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        funext p
        exact map_add L (f.val (a.symm p)) (g.val (a.symm p))
      map_smul' := by
        intro c f
        apply Subtype.ext
        funext p
        exact map_smul L c (f.val (a.symm p)) }
  have ginj : Function.Injective act := by
    intro f g h
    apply Subtype.ext
    funext p
    have h' : G f (a p) = G g (a p) := congrFun (congrArg Subtype.val h) (a p)
    rw [ge, ge] at h'
    exact (show Function.LeftInverse D L from hinv).injective h'
  let F := LinearEquiv.ofBijective act ⟨ginj, LinearMap.surjective_of_injective ginj⟩
  have ef (f : W) : (e (F f)).val = L (e f).val := by
    change G f 1 = L (f.val 1)
    simpa only [map_one] using ge f 1
  refine ⟨e, F, ee, ge, ef, ?_⟩
  intro f
  have he := ef (F.symm f)
  rw [F.apply_symm_apply] at he
  rw [he, hinv]

theorem frobEval (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (φ : V ≃ₗ[ℂ] V) (Z P : Type) [Group Z] [Group P] [Fintype P]
    (π : Z →* P) (α : MulAut Z) (a : MulAut P) (ρ : Z →* Module.End ℂ V) :
    let E := fun j : ℕ => ↥(⋀[ℂ]^j V)
    let R := fun (j : ℕ) (z : Z) => exteriorPower.map j (ρ z)
    let W : (j : ℕ) → Submodule ℂ (P → E j) := fun j => ⨅ z : Z, ⨅ p : P,
      LinearMap.ker ((LinearMap.proj (R := ℂ) (φ := fun _ : P => E j) (π z * p)) -
        (R j z).comp (LinearMap.proj p))
    let H := fun j : ℕ => ⨅ z : π.ker, LinearMap.ker (R j z.val - 1)
    Function.Surjective π → (∀ z, π (α z) = a (π z)) →
    (∀ z v, φ (ρ z v) = ρ (α z) (φ v)) →
    ∃ (e : ∀ j, W j ≃ₗ[ℂ] H j) (F : ∀ j, W j ≃ₗ[ℂ] W j),
      (∀ j (f : W j), (e j f).val = f.val 1) ∧
      (∀ j (f : W j) p, (F j f).val (a p) = exteriorPower.map j φ.toLinearMap (f.val p)) ∧
      ∀ inv : Bool,
        let T := if inv then φ.symm.toLinearMap else φ.toLinearMap
        let S := fun j => if inv then (F j).symm.toLinearMap else (F j).toLinearMap
        ∀ j (f : W j), (e j (S j f)).val = exteriorPower.map j T (e j f).val := by
  classical
  intro E R W H hs ha hc
  let L := fun (j : ℕ) => exteriorPower.map j φ.toLinearMap
  let D := fun (j : ℕ) => exteriorPower.map j φ.symm.toLinearMap
  have hm (j : ℕ) (x y : Z) (v : E j) : R j (x*y) v = R j x (R j y v) := by
    unfold R
    rw [map_mul]
    change exteriorPower.map j ((ρ x).comp (ρ y)) v = _
    rw [exteriorPower.map_comp, LinearMap.comp_apply]
  have ho (j : ℕ) (v : E j) : R j 1 v = v := by
    unfold R
    rw [map_one]
    change exteriorPower.map j (LinearMap.id : V →ₗ[ℂ] V) v = v
    rw [exteriorPower.map_id, LinearMap.id_apply]
  have hinv (j : ℕ) (v : E j) : D j (L j v) = v := by
    have h : φ.symm.toLinearMap.comp φ.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => φ.symm_apply_apply x
    unfold D L
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, h, exteriorPower.map_id,
      LinearMap.id_apply]
  have hcom (j : ℕ) (z : Z) (v : E j) : L j (R j z v) = R j (α z) (L j v) := by
    have h : φ.toLinearMap.comp (ρ z) = (ρ (α z)).comp φ.toLinearMap :=
      LinearMap.ext (hc z)
    unfold L R
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, h, exteriorPower.map_comp,
      LinearMap.comp_apply]
  choose e F h using fun j => frobEvalAux π α a (R j) (L j) (D j) hs ha
    (hm j) (ho j) (hinv j) (hcom j)
  refine ⟨e, F, fun j => (h j).1, fun j => (h j).2.1, ?_⟩
  intro inv
  cases inv with
  | false => exact fun j => (h j).2.2.1
  | true => exact fun j => (h j).2.2.2

theorem frobWedge (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Z P : Type) [Group Z] [Group P] (π : Z →* P) (ρ : Z →* Module.End ℂ V)
    (hs : Submodule.span ℂ {v : V | ∀ z, π z = 1 → ∃ b : ℂ, ρ z v = b • v} = ⊤)
    (j : ℕ) : Submodule.span ℂ {v : ↥(⋀[ℂ]^j V) |
      ∀ z : π.ker, ∃ b : ℂ, exteriorPower.map j (ρ z.val) v = b • v} = ⊤ := by
  classical
  apply top_unique
  rw [← exteriorPower.ιMulti_span_of_span ℂ j V hs]
  apply Submodule.span_mono
  rintro _ ⟨a, ha, rfl⟩
  intro z
  have hv (i : Fin j) : ∃ b : ℂ, ρ z.val (a i) = b • a i := by
    have hi : ∀ u, π u = 1 → ∃ b : ℂ, ρ u (a i) = b • a i :=
      ha (Set.mem_range_self i)
    exact hi z.val (MonoidHom.mem_ker.mp z.property)
  let c := fun i => (hv i).choose
  have he : (ρ z.val) ∘ a = fun i => c i • a i := funext fun i => (hv i).choose_spec
  refine ⟨∏ i, c i, ?_⟩
  rw [exteriorPower.map_apply_ιMulti, he, AlternatingMap.map_smul_univ]

theorem frobTrace (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Z : Type) [Group Z] (R : Z →* Module.End ℂ V) (T : Module.End ℂ V)
    (H : Submodule ℂ V) (hH : ∀ v, v ∈ H ↔ ∀ z, R z v = v)
    (hspan : Submodule.span ℂ {v : V | ∀ z, ∃ b : ℂ, R z v = b • v} = ⊤)
    (hT : ∀ z, ∃ w, ∀ v, T (R w v) = R (z⁻¹ * w) (T v))
    (h : ∀ v ∈ H, T v ∈ H) :
    LinearMap.trace ℂ H (T.restrict h) = LinearMap.trace ℂ V T := by
  classical
  -- Extend the restriction to V using a retraction onto H.
  obtain ⟨P, hP⟩ := H.subtype.exists_leftInverse_of_injective H.ker_subtype
  let Q := (T.restrict h).comp P
  have hQ : Q.comp H.subtype = T.restrict h := by
    rw [show Q = (T.restrict h).comp P from rfl, LinearMap.comp_assoc, hP, LinearMap.comp_id]
  calc
    LinearMap.trace ℂ H (T.restrict h) = LinearMap.trace ℂ H (Q.comp H.subtype) :=
      congrArg (LinearMap.trace ℂ H) hQ.symm
    _ = LinearMap.trace ℂ V (H.subtype.comp Q) := LinearMap.trace_comp_comm' _ _
    _ = LinearMap.trace ℂ V T := by
      let b := Module.Basis.ofSpan hspan.ge
      let := FiniteDimensional.fintypeBasisIndex b
      have hb : ∀ i, ∀ z, ∃ a : ℂ, R z (b i) = a • b i :=
        fun i => Module.Basis.ofSpan_subset hspan.ge ⟨i, rfl⟩
      let χ := fun i z => (hb i z).choose
      have hχ (i) (z : Z) : R z (b i) = χ i z • b i := (hb i z).choose_spec
      rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b]
      unfold Matrix.trace
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
      change b.coord i (H.subtype (Q (b i))) = b.coord i (T (b i))
      by_cases hi : b i ∈ H
      · have eq : Q (b i) = T.restrict h ⟨b i, hi⟩ := DFunLike.congr_fun hQ ⟨b i, hi⟩
        rw [eq]
        rfl
      -- Both diagonal entries vanish at a nontrivial weight.
      obtain ⟨z, hz⟩ := not_forall.mp (mt (hH (b i)).mpr hi)
      have hn : χ i z ≠ 1 := by
        intro e
        exact hz (by rw [hχ, e, one_smul])
      have hc (u : Z) (v : V) : b.coord i (R u v) = χ i u * b.coord i v := by
        have hm : (b.coord i).comp (R u) = χ i u • b.coord i := by
          apply b.ext
          intro j
          rw [LinearMap.comp_apply, hχ, map_smul, LinearMap.smul_apply]
          by_cases he : j = i
          · rw [he]
          · simp only [Module.Basis.coord_apply, Module.Basis.repr_self_apply, ite_eq_right he,
              smul_zero]
        exact DFunLike.congr_fun hm v
      have kill (x : ℂ) (hx : χ i z * x = x) : x = 0 := by
        by_contra hne
        exact hn (mul_right_cancel₀ hne (hx.trans (one_mul x).symm))
      refine (kill _ ?_).trans (kill _ ?_).symm
      · rw [← hc]
        exact congrArg (b.coord i) ((hH _).mp (Q (b i)).property z)
      · obtain ⟨w, hw⟩ := hT z⁻¹
        have hne : χ i w ≠ 0 := by
          intro e
          have hm : R w⁻¹ (R w (b i)) = b i := by
            rw [← mul_apply_eq_comp (R w⁻¹) (R w), ← map_mul, inv_mul_cancel, map_one,
              one_apply_eq_self]
          rw [hχ i w, e, zero_smul, map_zero] at hm
          exact b.ne_zero i hm.symm
        have e := congrArg (b.coord i) (hw (b i))
        rw [inv_inv, map_mul, mul_apply_eq_comp, hc, hc, hχ i w, map_smul,
          map_smul, smul_eq_mul] at e
        apply mul_left_cancel₀ hne
        rw [mul_left_comm]
        exact e.symm

theorem frobPairing {V : Type} [AddCommGroup V] [Module ℂ V] {Z P : Type} [Group Z] [Group P]
    (π : Z →* P) (α : MulAut Z) (a : MulAut P) (ρ : Z →* Module.End ℂ V)
    (φ : V ≃ₗ[ℂ] V) (ha : ∀ z, π (α z) = a (π z))
    (hl : ∀ z, π z = 1 → ∃ w, π w = 1 ∧ ρ z = ρ (w * (α w)⁻¹))
    (hc : ∀ z v, φ (ρ z v) = ρ (α z) (φ v)) (inv : Bool) :
    let T := if inv then φ.symm.toLinearMap else φ.toLinearMap
    ∀ z : π.ker, ∃ w : π.ker, T.comp (ρ w.val) = (ρ (z⁻¹ * w : π.ker).val).comp T := by
  intro T z
  cases inv with
  | false =>
    obtain ⟨w,hw,hz⟩ := hl z.val (MonoidHom.mem_ker.mp z.property)
    refine ⟨⟨w,MonoidHom.mem_ker.mpr hw⟩,?_⟩
    have he : ρ (z.val⁻¹ * w) = ρ (α w) := by
      have h : ρ z.val * ρ (α w) = ρ w := by
        rw [hz, ← map_mul, inv_mul_cancel_right]
      rw [map_mul, ← h, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    change φ.toLinearMap.comp (ρ w) = (ρ (z.val⁻¹ * w)).comp φ.toLinearMap
    rw [he]
    exact LinearMap.ext (hc w)
  | true =>
    obtain ⟨w,hw,hz⟩ := hl (z.val⁻¹) (by rw [map_inv,MonoidHom.mem_ker.mp z.property, inv_one])
    have hk : π (α w) = 1 := by rw [ha,hw,map_one]
    refine ⟨⟨α w,MonoidHom.mem_ker.mpr hk⟩,?_⟩
    have he : ρ (z.val⁻¹ * α w) = ρ w := by
      rw [map_mul,hz,← map_mul, inv_mul_cancel_right]
    change φ.symm.toLinearMap.comp (ρ (α w)) = (ρ (z.val⁻¹ * α w)).comp φ.symm.toLinearMap
    rw [he]
    refine LinearMap.ext fun x => φ.injective ?_
    change φ (φ.symm (ρ (α w) x)) = φ (ρ w (φ.symm x))
    rw [φ.apply_symm_apply,hc,φ.apply_symm_apply]

theorem frobSum (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) :
    (∑ j ∈ Finset.range (Module.finrank ℂ V + 1),
      (-1 : ℂ)^j * LinearMap.trace ℂ (⋀[ℂ]^j V) (exteriorPower.map j T)) =
      LinearMap.det (1 - T) := by
  classical
  calc
    _ = ∑ j ∈ Finset.range (Module.finrank ℂ V + 1),
          T.charpoly.coeff (Module.finrank ℂ V - j) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hle : j ≤ Module.finrank ℂ V := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact (Conjectures.LanglandsBridges.DanusAdjointExteriorCoefficients ℂ V T T
        (LinearEquiv.refl ℂ V) (fun _ => rfl) j hle).2.symm
    _ = ∑ j ∈ Finset.range (Module.finrank ℂ V + 1), T.charpoly.coeff j := by
      exact Finset.sum_range_reflect (fun j => T.charpoly.coeff j) (Module.finrank ℂ V + 1)
    _ = T.charpoly.eval 1 := by
      rw [Polynomial.eval_eq_sum_range, LinearMap.charpoly_natDegree]
      simp only [one_pow, mul_one]
    _ = LinearMap.det (1 - T) := by
      rw [LinearMap.eval_charpoly, map_one]

theorem frobNonzero (q m : ℕ) (M : Type) [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (B : Fin m → M ≃ₗ[ℂ] M)
    (D : (Fin m → M) ≃ₗ[ℂ] (Fin m → M))
    (hq : 1 < q) (hm : 0 < m)
    (hd : ∀ x i, ((D ^ m) x) i = (q : ℂ)^m • B i (x i))
    (hb : ∀ i v (b : ℂ), v ≠ 0 → B i v = b • v → ‖b‖ = 1)
    (inv : Bool) :
    let φ := D.dualMap
    let T := if inv then φ.symm.toLinearMap else φ.toLinearMap
    LinearMap.det (1 - T) ≠ 0 := by
  intro φ T
  have hq' : 1 < ‖(q : ℂ) ^ m‖ := by
    rw [norm_pow, RCLike.norm_natCast]
    exact one_lt_pow₀ (by exact_mod_cast hq) hm.ne'
  have hne : (q : ℂ) ^ m ≠ 0 := by
    intro h
    rw [h, norm_zero] at hq'
    exact (not_lt_of_ge zero_le_one) hq'
  have hs : Function.Surjective ((1 : Module.End ℂ (Fin m → M)) -
      D.toLinearMap : Module.End ℂ (Fin m → M)) := by
    apply LinearMap.injective_iff_surjective.mp
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have he : D x = x := (sub_eq_zero.mp (show x - D x = 0 from hx)).symm
    have hp : (D ^ m) x = x := by
      rw [pow_apply_eq_iterate]
      exact Function.iterate_fixed he m
    funext i
    change x i = 0
    by_contra hi
    have hd' := hd x i
    rw [hp] at hd'
    have hbi : B i (x i) = ((q : ℂ) ^ m)⁻¹ • x i := by
      calc
        B i (x i) = ((q : ℂ) ^ m)⁻¹ • ((q : ℂ) ^ m • B i (x i)) :=
          (inv_smul_smul₀ hne _).symm
        _ = _ := congrArg (fun v => ((q : ℂ) ^ m)⁻¹ • v) hd'.symm
    have hnorm := hb i (x i) _ hi hbi
    rw [norm_inv, inv_eq_one] at hnorm
    exact hq'.ne hnorm.symm
  intro hdet
  apply (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet)
  rw [LinearMap.ker_eq_bot']
  intro f hf
  have ht : T f = f := (sub_eq_zero.mp (show f - T f = 0 from hf)).symm
  have hφ : φ f = f := by
    dsimp only [T] at ht
    split at ht
    · change φ.symm f = f at ht
      exact (congrArg φ ht).symm.trans (φ.apply_symm_apply f)
    · exact ht
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := hs x
  change f (y - D y) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (congrArg (fun g : Module.Dual ℂ (Fin m → M) => g y) hφ).symm

set_option maxHeartbeats 1200000 in
theorem Conjectures.LanglandsBridges.V3TraceRegularSpectralFrobenius : (by
  classical
  exact
    ∀ (q m : ℕ) (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
      (B : Fin m → M ≃ₗ[ℂ] M)
      (D : (Fin m → M) ≃ₗ[ℂ] (Fin m → M))
      (Z P : Type) [Group Z] [Group P] [Fintype P]
      (π : Z →* P) (α : MulAut Z) (a : MulAut P),
    let V := Module.Dual ℂ (Fin m → M)
    let φ : V ≃ₗ[ℂ] V := D.dualMap
    ∀ ρ : Z →* Module.End ℂ V,
    let E := fun j : ℕ => ↥(⋀[ℂ]^j V)
    let R := fun (j : ℕ) (z : Z) => exteriorPower.map j (ρ z)
    let W : (j : ℕ) → Submodule ℂ (P → E j) := fun j => ⨅ z : Z, ⨅ p : P,
      LinearMap.ker ((LinearMap.proj (R := ℂ) (φ := fun _ : P => E j) (π z * p)) -
        (R j z).comp (LinearMap.proj p))
    let H := fun j : ℕ => ⨅ z : π.ker, LinearMap.ker (R j z.val - 1)
    1 < q → 0 < m →
    (∀ x i, ((D ^ m) x) i = (q : ℂ)^m • B i (x i)) →
    (∀ i v (b : ℂ), v ≠ 0 → B i v = b • v → ‖b‖ = 1) →
    Function.Surjective π → (∀ z, π (α z) = a (π z)) →
    (∀ z, π z = 1 → ∃ w, π w = 1 ∧ ρ z = ρ (w * (α w)⁻¹)) →
    (∀ z v, φ (ρ z v) = ρ (α z) (φ v)) →
    Submodule.span ℂ {v : V | ∀ z, π z = 1 → ∃ b : ℂ, ρ z v = b • v} = ⊤ →
    ∃ (e : ∀ j, W j ≃ₗ[ℂ] H j) (F : ∀ j, W j ≃ₗ[ℂ] W j),
      (∀ j (f : W j), (e j f).val = f.val 1) ∧
      (∀ j (f : W j) p, (F j f).val (a p) = exteriorPower.map j φ.toLinearMap (f.val p)) ∧
      ∀ inv : Bool,
        let T := if inv then φ.symm.toLinearMap else φ.toLinearMap
        let S := fun j => if inv then (F j).symm.toLinearMap else (F j).toLinearMap
        (∀ j, LinearMap.trace ℂ (W j) (S j) =
          LinearMap.trace ℂ (E j) (exteriorPower.map j T)) ∧
        (∑ j ∈ Finset.range (Module.finrank ℂ V + 1),
          (-1 : ℂ)^j * LinearMap.trace ℂ (W j) (S j)) = LinearMap.det (1 - T) ∧
        LinearMap.det (1 - T) ≠ 0) := by
  classical
  intro q m M _ _ _ B D Z P _ _ _ π α a V φ ρ E R W H hq hm hd hb hs ha hl hc hspan
  obtain ⟨e,F,he,hF,heq⟩ := frobEval V φ Z P π α a ρ hs ha hc
  refine ⟨e,F,he,hF,?_⟩
  intro inv T S
  have ht (j : ℕ) : LinearMap.trace ℂ (W j) (S j) =
      LinearMap.trace ℂ (E j) (exteriorPower.map j T) := by
    let G : π.ker →* Module.End ℂ (E j) := {
      toFun := fun z => R j z.val
      map_one' := by
        change exteriorPower.map j (ρ 1) = _
        rw [map_one]
        change exteriorPower.map j (LinearMap.id : V →ₗ[ℂ] V) = LinearMap.id
        rw [exteriorPower.map_id]
      map_mul' := by
        intro x y
        change exteriorPower.map j (ρ (x.val * y.val)) = _
        rw [map_mul]
        change exteriorPower.map j ((ρ x.val).comp (ρ y.val)) =
          (exteriorPower.map j (ρ x.val)).comp (exteriorPower.map j (ρ y.val))
        rw [exteriorPower.map_comp]
    }
    have hf (v : E j) : v ∈ H j ↔ ∀ z, G z v = v := by
      simp only [H,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
      rfl
    have hstep (z : π.ker) : ∃ w : π.ker, ∀ v, exteriorPower.map j T (G w v) =
        G (z⁻¹ * w) (exteriorPower.map j T v) := by
      obtain ⟨w,hw⟩ := frobPairing π α a ρ φ ha hl hc inv z
      refine ⟨w,fun v => ?_⟩
      change exteriorPower.map j T (exteriorPower.map j (ρ w.val) v) =
        exteriorPower.map j (ρ (z⁻¹ * w : π.ker).val) (exteriorPower.map j T v)
      rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, hw,
        exteriorPower.map_comp, LinearMap.comp_apply]
    have hpres (v : E j) (hv : v ∈ H j) : exteriorPower.map j T v ∈ H j := by
      obtain ⟨w,hw⟩ := (e j).surjective ⟨v,hv⟩
      have h := heq inv j w
      rw [hw] at h
      exact h ▸ (e j (S j w)).property
    have hconj : (e j).conj (S j) = (exteriorPower.map j T).restrict hpres := by
      refine LinearMap.ext fun x => Subtype.ext ?_
      have h := heq inv j ((e j).symm x)
      rw [LinearEquiv.apply_symm_apply] at h
      exact h
    have eq : LinearMap.trace ℂ (H j) ((e j).conj (S j)) = LinearMap.trace ℂ (W j) (S j) :=
      LinearMap.trace_conj' (R := ℂ) (M := ↥(W j)) (N := ↥(H j)) (S j) (e j)
    rw [← eq, hconj]
    exact frobTrace (E j) π.ker G _ (H j) hf (frobWedge V Z P π ρ hspan j) hstep hpres
  refine ⟨ht,?_,frobNonzero q m M B D hq hm hd hb inv⟩
  simp only [ht]
  exact frobSum V T
