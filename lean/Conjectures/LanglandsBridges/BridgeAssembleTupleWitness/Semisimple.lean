import Mathlib

namespace SemTrace

variable (k : Type) {R : Type} (M N : Type) [Field k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]

noncomputable def tr (a : R) : k :=
  LinearMap.trace k M (Algebra.lsmul k k M a)

theorem tr_iso (e : M ≃ₗ[R] N) (a : R) : tr k M a = tr k N a := by
  unfold tr
  rw [← LinearMap.trace_conj' _ (e.restrictScalars k)]
  apply congrArg (LinearMap.trace k N)
  ext x
  change e (a • e.symm x) = a • x
  rw [map_smul,e.apply_symm_apply]

variable [FiniteDimensional k M] [FiniteDimensional k N]

theorem tr_sum (a : R) : tr k (M × N) a = tr k M a + tr k N a :=
  LinearMap.trace_prodMap' (Algebra.lsmul k k M a) (Algebra.lsmul k k N a)

theorem tr_dim : tr k M (1 : R) = (Module.finrank k M : k) := by
  unfold tr
  rw [map_one]
  exact LinearMap.trace_id k M

variable [CharZero k] [IsSemisimpleRing R]

omit [FiniteDimensional k N] in
theorem extract (h : ∀ a : R, tr k M a = tr k N a) (P : Submodule R M) [hP : IsSimpleModule R P] :
    ∃ Q : Submodule R N, Nonempty (P ≃ₗ[R] Q) := by
  have : Nontrivial P := IsSimpleModule.nontrivial R P
  obtain ⟨x,hx⟩ := exists_ne (0 : P)
  let f := LinearMap.toSpanSingleton R P x
  have sf : Function.Surjective f :=
    (isSimpleModule_iff_toSpanSingleton_surjective.mp hP).2 x hx
  obtain ⟨s,hs⟩ := IsSemisimpleModule.lifting_property f sf LinearMap.id
  let a := s x
  have ax : a • x = x := LinearMap.congr_fun hs x
  have aa : a*a = a := by
    have e := congrArg s ax
    rw [map_smul] at e
    exact e
  have nz : Algebra.lsmul k k N a ≠ 0 := by
    intro z
    have hm : tr k M a = 0 := by rw [h]; unfold tr; rw [z,map_zero]
    have idm : IsIdempotentElem (Algebra.lsmul k k M a) := by
      unfold IsIdempotentElem
      rw [← map_mul,aa]
    have ez := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero idm hm
    apply hx
    rw [← ax]
    exact Subtype.ext (LinearMap.congr_fun ez x.val)
  obtain ⟨y,hy⟩ := not_forall.mp (mt LinearMap.ext_iff.mpr nz)
  let g := (LinearMap.toSpanSingleton R N y).comp s
  have gn : g ≠ 0 := fun gz => hy (LinearMap.congr_fun gz x)
  exact ⟨LinearMap.range g,⟨LinearEquiv.ofInjective g (LinearMap.injective_of_ne_zero gn)⟩⟩

theorem equiv (h : ∀ a : R, tr k M a = tr k N a) : Nonempty (M ≃ₗ[R] N) := by
  suffices result : ∀ d, Module.finrank k M ≤ d → Nonempty (M ≃ₗ[R] N) from result _ le_rfl
  intro d
  induction d generalizing M N with
  | zero =>
    intro hd
    have md : Module.finrank k M = 0 := Nat.eq_zero_of_le_zero hd
    have nd : Module.finrank k N = 0 := by
      have t := h 1
      rw [tr_dim,tr_dim,md,Nat.cast_zero] at t
      exact Nat.cast_eq_zero.mp t.symm
    have : Subsingleton M := (Module.finrank_eq_zero_iff_of_free k M).mp md
    have : Subsingleton N := (Module.finrank_eq_zero_iff_of_free k N).mp nd
    exact ⟨LinearEquiv.ofSubsingleton M N⟩
  | succ d ih =>
    intro hd
    cases subsingleton_or_nontrivial M with
    | inl hm => exact ih M N h (by rw [(Module.finrank_eq_zero_iff_of_free k M).mpr hm]; exact Nat.zero_le _)
    | inr hm =>
      obtain ⟨P,sp⟩ := IsSemisimpleModule.exists_simple_submodule R M
      obtain ⟨Q,⟨e⟩⟩ := extract k M N h P
      obtain ⟨U,pu⟩ := exists_isCompl P
      obtain ⟨V,qv⟩ := exists_isCompl Q
      have : FiniteDimensional k P := Module.Finite.of_injective (P.subtype.restrictScalars k) P.subtype_injective
      have : FiniteDimensional k U := Module.Finite.of_injective (U.subtype.restrictScalars k) U.subtype_injective
      have : FiniteDimensional k Q := Module.Finite.of_injective (Q.subtype.restrictScalars k) Q.subtype_injective
      have : FiniteDimensional k V := Module.Finite.of_injective (V.subtype.restrictScalars k) V.subtype_injective
      let f := P.prodEquivOfIsCompl U pu
      let g := Q.prodEquivOfIsCompl V qv
      have te (a : R) : tr k U a = tr k V a := by
        have eq := h a
        rw [← tr_iso k _ _ f,← tr_iso k _ _ g,tr_sum,tr_sum,tr_iso k _ _ e] at eq
        exact add_left_cancel eq
      have fd : Module.finrank k U ≤ d := by
        have : Nontrivial P := IsSimpleModule.nontrivial R P
        have p := Module.finrank_pos (R := k) (M := P)
        rw [← (f.restrictScalars k).finrank_eq,Module.finrank_prod] at hd
        omega
      obtain ⟨u⟩ := ih U V te fd
      exact ⟨f.symm.trans ((e.prodCongr u).trans g)⟩

end SemTrace
namespace SemTrace

variable {k R V W : Type} [Field k] [CharZero k] [Ring R] [Algebra k R]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]

theorem conjugate [IsSemisimpleRing R]
    (ρ : R →ₐ[k] Module.End k V) (σ : R →ₐ[k] Module.End k W)
    (h : ∀ a, LinearMap.trace k V (ρ a) = LinearMap.trace k W (σ a)) :
    ∃ e : V ≃ₗ[k] W, ∀ a x, e (ρ a x) = σ a (e x) := by
  let : Module R V := Module.compHom V ρ.toRingHom
  let : Module R W := Module.compHom W σ.toRingHom
  have : IsScalarTower k R V := IsScalarTower.of_algebraMap_smul (by
    intro a x
    change ρ (algebraMap k R a) x = a • x
    rw [ρ.commutes]
    rfl)
  have : IsScalarTower k R W := IsScalarTower.of_algebraMap_smul (by
    intro a x
    change σ (algebraMap k R a) x = a • x
    rw [σ.commutes]
    rfl)
  obtain ⟨e⟩ := equiv k V W (R := R) h
  exact ⟨e.restrictScalars k,fun a x => e.map_smul a x⟩

theorem matrixConjugate [IsSemisimpleRing R] {n : ℕ}
    (ρ σ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (h : ∀ a, (ρ a).trace = (σ a).trace) :
    ∃ g : (Matrix (Fin n) (Fin n) k)ˣ, ∀ a, g.val * ρ a * (↑(g⁻¹) : Matrix (Fin n) (Fin n) k) = σ a := by
  obtain ⟨e,he⟩ := conjugate (Matrix.toLinAlgEquiv'.toAlgHom.comp ρ)
    (Matrix.toLinAlgEquiv'.toAlgHom.comp σ) (by
      intro a
      change LinearMap.trace k _ (Matrix.toLin' (ρ a)) = LinearMap.trace k _ (Matrix.toLin' (σ a))
      rw [Matrix.trace_toLin'_eq,Matrix.trace_toLin'_eq,h])
  let g : (Matrix (Fin n) (Fin n) k)ˣ := {
    val := LinearMap.toMatrix' e.toLinearMap
    inv := LinearMap.toMatrix' e.symm.toLinearMap
    val_inv := by
      rw [← LinearMap.toMatrix'_comp]
      have eq : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext (fun x => e.apply_symm_apply x)
      rw [eq,LinearMap.toMatrix'_id]
    inv_val := by
      rw [← LinearMap.toMatrix'_comp]
      have eq : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
        LinearMap.ext (fun x => e.symm_apply_apply x)
      rw [eq,LinearMap.toMatrix'_id]
  }
  refine ⟨g,fun a => ?_⟩
  have eq : g.val * ρ a = σ a * g.val := by
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    unfold g
    dsimp only
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
    exact he a x
  rw [eq,mul_assoc,Units.mul_inv, mul_one]

omit [CharZero k] in
theorem semisimple (ρ : R →ₐ[k] Module.End k V) (inj : Function.Injective ρ)
    (split : ∀ U : Submodule k V, (∀ r x, x ∈ U → ρ r x ∈ U) →
      ∃ W : Submodule k V, (∀ r x, x ∈ W → ρ r x ∈ W) ∧ IsCompl U W) :
    IsSemisimpleRing R := by
  let : Module R V := Module.compHom V ρ.toRingHom
  have : IsScalarTower k R V := IsScalarTower.of_algebraMap_smul (by
    intro a x
    change ρ (algebraMap k R a) x = a • x
    rw [ρ.commutes]
    rfl)
  have : IsSemisimpleModule R V := by
    refine { exists_isCompl := ?_ }
    intro U
    obtain ⟨W,sw,hi⟩ := split (U.restrictScalars k) (fun r x hx => U.smul_mem r hx)
    let Q : Submodule R V := Submodule.ofLinearComb (W : Set V) ⟨0,W.zero_mem⟩ (by
      intro x hx y hy a b
      exact W.add_mem (sw a x hx) (sw b y hy))
    refine ⟨Q,?_⟩
    rw [isCompl_iff,disjoint_iff,codisjoint_iff]
    constructor
    · apply Submodule.restrictScalars_injective k R V
      rw [Submodule.restrictScalars_inf]
      exact hi.inf_eq_bot
    · apply Submodule.restrictScalars_injective k R V
      rw [Submodule.restrictScalars_sup]
      exact hi.sup_eq_top
  let b := Module.finBasis k V
  let f := LinearMap.pi (fun i => LinearMap.toSpanSingleton R V (b i))
  apply IsSemisimpleModule.of_injective f
  intro x y h
  exact inj (b.ext fun i => congrFun h i)

end SemTrace
namespace SemTrace

open MvPolynomial

theorem closed_of_split (k : Type) [Field k] [CharZero k] (n m : ℕ) :
    let M := Matrix (Fin n) (Fin n) k
    ∀ A : Fin m → M,
    let conj := fun (g : Mˣ) (i : Fin m) => g.val * A i * (↑(g⁻¹) : M)
    let ev := fun (B : Fin m → M) (f : MvPolynomial (Fin m × Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => B t.1 t.2.1 t.2.2) f
    let stable := fun W : Submodule k (Fin n → k) =>
      ∀ i, ∀ x ∈ W, Matrix.mulVec (A i) x ∈ W
    (∀ W, stable W → ∃ U, stable U ∧ IsCompl W U) →
    ∀ B : Fin m → M, (∀ f, (∀ g : Mˣ, ev (conj g) f = 0) → ev B f = 0) →
      ∃ g : Mˣ, conj g = B := by
  classical
  intro M A conj ev stable split B hb
  let R := Algebra.adjoin k (Set.range fun i => (A i,B i))
  let ρ : R →ₐ[k] M := (AlgHom.fst k M M).comp R.val
  let σ : R →ₐ[k] M := (AlgHom.snd k M M).comp R.val
  let P := MvPolynomial (Fin m × Fin n × Fin n) k
  let evM (Y : Fin m → M) : Matrix (Fin n) (Fin n) P →+* M :=
    (MvPolynomial.eval (fun t : Fin m × Fin n × Fin n => Y t.1 t.2.1 t.2.2)).mapMatrix
  have pol (a : M × M) (ha : a ∈ R) :
      ∃ p : Matrix (Fin n) (Fin n) P, evM B p = a.2 ∧
        ∀ g : Mˣ, evM (conj g) p = g.val * a.1 * (↑(g⁻¹) : M) := by
    unfold R at ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      let p : Matrix (Fin n) (Fin n) P := Matrix.of (fun r s => X (i,r,s))
      have he (Y : Fin m → M) : evM Y p = Y i := by
        ext r s
        change ev Y (X (i,r,s)) = Y i r s
        simp [ev]
      exact ⟨p,he B,fun g => he (conj g)⟩
    | algebraMap c =>
      let d := algebraMap k M c
      let p : Matrix (Fin n) (Fin n) P := d.map MvPolynomial.C
      have he (Y : Fin m → M) : evM Y p = d := by
        ext r s
        change ev Y (C (d r s)) = d r s
        simp [ev]
      refine ⟨p,he B,fun g => ?_⟩
      change evM (conj g) p = g.val * d * (↑(g⁻¹) : M)
      rw [he,show g.val * d = d * g.val from (Algebra.commutes c g.val).symm,mul_assoc,
        Units.mul_inv,mul_one]
    | add x y _ _ hx hy =>
      obtain ⟨p,pb,hp⟩ := hx
      obtain ⟨q,qb,hq⟩ := hy
      refine ⟨p+q,by rw [map_add,pb,qb]; rfl,fun g => ?_⟩
      rw [map_add,hp,hq,Prod.fst_add,mul_add,add_mul]
    | mul x y _ _ hx hy =>
      obtain ⟨p,pb,hp⟩ := hx
      obtain ⟨q,qb,hq⟩ := hy
      refine ⟨p*q,by rw [map_mul,pb,qb]; rfl,fun g => ?_⟩
      rw [map_mul,hp,hq,Prod.fst_mul,← mul_assoc,← mul_assoc,← mul_assoc,mul_assoc _ _ g.val,
        Units.inv_mul,mul_one,mul_assoc]
  have inj : Function.Injective ρ := by
    intro a b eq
    obtain ⟨p,pb,hp⟩ := pol a.val a.property
    obtain ⟨q,qb,hq⟩ := pol b.val b.property
    change a.val.1 = b.val.1 at eq
    apply Subtype.ext
    exact Prod.ext eq (by
      rw [← pb,← qb]
      ext i j
      apply sub_eq_zero.mp
      change ev B (p i j) - ev B (q i j) = 0
      unfold ev
      rw [← map_sub]
      apply hb
      intro g
      unfold ev
      rw [map_sub]
      change evM (conj g) p i j - evM (conj g) q i j = 0
      rw [hp,hq,eq,sub_self])
  have tr (a : R) : (ρ a).trace = (σ a).trace := by
    obtain ⟨p,pb,hp⟩ := pol a.val a.property
    have calcTr (Y : Fin m → M) : ev Y p.trace = (evM Y p).trace := by
      simp [Matrix.trace,ev,evM]
      rfl
    have e : ev B (p.trace - C a.val.1.trace) = 0 := by
      apply hb
      intro g
      have h : ev (conj g) (p.trace - C a.val.1.trace) =
          (evM (conj g) p).trace - a.val.1.trace := by
        rw [← calcTr]; simp [ev]
      rw [h,hp,Matrix.trace_mul_comm,← mul_assoc,Units.inv_mul,one_mul,sub_self]
    have hh : ev B (p.trace - C a.val.1.trace) = a.val.2.trace - a.val.1.trace := by
      rw [← pb,← calcTr]
      simp [ev]
    rw [hh,sub_eq_zero] at e
    exact e.symm
  have ss : IsSemisimpleRing R := by
    apply semisimple (Matrix.toLinAlgEquiv'.toAlgHom.comp ρ)
      (Matrix.toLinAlgEquiv'.injective.comp inj)
    intro W sw
    have aw : stable W := fun i x hx =>
      sw ⟨(A i,B i),Algebra.subset_adjoin (Set.mem_range_self i)⟩ x hx
    obtain ⟨U,su,co⟩ := split W aw
    refine ⟨U,?_,co⟩
    intro a
    change ∀ x ∈ U, a.val.1.mulVec x ∈ U
    refine Algebra.adjoin_induction
      (p := fun b _ => ∀ x ∈ U, b.1.mulVec x ∈ U) ?_ ?_ ?_ ?_ a.property
    · rintro _ ⟨i,rfl⟩
      exact su i
    · intro c x hx
      change (algebraMap k M c).mulVec x ∈ U
      rw [Algebra.algebraMap_eq_smul_one,Matrix.smul_mulVec,Matrix.one_mulVec]
      exact U.smul_mem c hx
    · intro a b _ _ ha hb' x hx
      rw [Prod.fst_add,Matrix.add_mulVec]
      exact U.add_mem (ha _ hx) (hb' _ hx)
    · intro a b _ _ ha hb' x hx
      rw [Prod.fst_mul,← Matrix.mulVec_mulVec]
      exact ha _ (hb' _ hx)
  obtain ⟨g,hg⟩ := matrixConjugate ρ σ tr
  exact ⟨g,funext fun i => hg ⟨(A i,B i),Algebra.subset_adjoin (Set.mem_range_self i)⟩⟩

end SemTrace
