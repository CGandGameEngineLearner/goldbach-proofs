import Mathlib
import Conjectures.LanglandsBridges.V24Part7ClassicalConjugacyAndExchange
import Conjectures.LanglandsBridges.V24Part7CuspidalSumWithAllMatrixTests
open Conjectures.LanglandsBridges Module
set_option maxHeartbeats 7200000 in

theorem Conjectures.LanglandsBridges.V4SoPrimaryExcursionArms : (by
  classical
  exact
    ∀ (k Γ I Y A V : Type) [Field k] [CharZero k] [IsAlgClosed k]
      [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
      [Group Γ] [TopologicalSpace Γ] [CommRing A] [Algebra k A] [FiniteDimensional k A]
      [AddCommGroup V] [Module k V] (n : ℕ),
    let M := Matrix (Fin (2*n)) (Fin (2*n)) k
    let X := A →ₐ[k] k
    ∀ (B w : M) (σ : Γ →* M) (r : X → Γ →* M) (F : Y → Γ)
      (gen : I → A) (test : Y → A) (τ : A ≃ₐ[k] A)
      (R : A →ₐ[k] Module.End k V) (E : Module.End k V)
      (K : Submodule k V) (L : Module.Dual k V) (f : V),
    let proper := fun P : M => IsUnit P ∧ P.transpose * B * P = B ∧ P.det = 1
    let so := fun s t : Γ → M => ∃ P, proper P ∧ ∀ g, P * s g = t g * P
    let flip := fun s : Γ → M => fun g => w * s g * w
    let par := fun s : Γ →* M =>
      let stable := fun U : Submodule k (Fin (2*n) → k) => ∀ g x, x ∈ U → (s g).mulVec x ∈ U
      Continuous s ∧ (∀ g, (s g).transpose * B * s g = B) ∧
      ∀ U, stable U → ∃ U', stable U' ∧ IsCompl U U'
    let degree := Module.finrank k A
    let primary := fun (χ : X) (e : A) => e*e = e ∧
      (∀ η : X, η e = if η = χ then 1 else 0) ∧
      ∀ a : A, (a - algebraMap k A (χ a)) ^ degree * e = 0
    2 ≤ n → IsUnit B → B.transpose = B → w*w = 1 → w.det = -1 → w.transpose * B * w = B →
    par σ → (∀ χ, par (r χ)) → Dense {x : Γ | ∃ y g, x = g * F y * g⁻¹} →
    Algebra.adjoin k (Set.range gen) = ⊤ →
    (∀ χ η, so (r χ) (r η) → ∀ i, χ (gen i) = η (gen i)) →
    (∀ χ y, χ (test y) = (r χ (F y)).trace) →
    Function.Involutive τ → (∀ χ : X, so (r (χ.comp τ.toAlgHom)) (flip (r χ))) →
    Function.Involutive E → (∀ a x, E (R a x) = R (τ a) (E x)) →
    (∀ a x, x ∈ K → R a x ∈ K) → (∀ x ∈ K, E x ∈ K) → (∀ x, L (E x) = L x) →
    f ∈ K → L f ≠ 0 →
    (∀ y, ∃ m : ℕ, 0 < m ∧ ((R (test y) - (σ (F y)).trace • (1 : Module.End k V)) ^ m) f = 0) →
    ∃ (χ : X) (e : A), so (r χ) σ ∧ primary χ e ∧ primary (χ.comp τ.toAlgHom) (τ e) ∧
      (∀ η : X, (∀ y, η (test y) = (σ (F y)).trace) ↔ η = χ ∨ η = χ.comp τ.toAlgHom) ∧
      ((τ e = e ∧ R e f = f) ∨ (e * τ e = 0 ∧ R e f + R (τ e) f = f)) ∧
      ∃ h : V, (h = R e f ∨ h = R e (E f)) ∧ h ∈ K ∧ L h ≠ 0 ∧ R e h = h ∧
        ∀ a : A, ((R a - χ a • (1 : Module.End k V)) ^ degree) h = 0) := by
  classical
  intro k Γ I Y A V _ _ _ _ _ _ _ _ _ _ _ _ _ n M X B w σ r F gen test τ R E K L f proper so flip par degree primary
  intro hn hb hbt hw hwd hwb ps pr hd hgen hsep ht hi htr he her hk hke hl hf hlf hy
  have kk (x : k) : algebraMap k k x = x := rfl
  letI : Fintype X := Fintype.ofFinite (A →ₐ[k] k)
  have qt (P : Ideal A) (hp : P.IsMaximal) : ∃ χ : X, ∀ x, χ x = 0 ↔ x ∈ P := by
    letI := Ideal.Quotient.field P
    let j : A ⧸ P →ₐ[k] k := IsAlgClosed.lift
    refine ⟨j.comp (Ideal.Quotient.mkₐ k P),fun x => ?_⟩
    exact (map_eq_zero_iff j j.injective).trans Ideal.Quotient.eq_zero_iff_mem
  haveI : IsArtinianRing A := IsArtinianRing.of_finite k A
  have nil (a : A) (h : ∀ χ : X, χ a = 0) : IsNilpotent a := by
    rw [← mem_nilradical, IsArtinianRing.nilradical_eq_iInf, Submodule.mem_iInf]
    intro p
    obtain ⟨χ,q⟩ := qt p.asIdeal p.isMaximal
    exact (q a).mp (h χ)
  have idem (a b : A) (ha : a*a=a) (hb' : b*b=b) (h : ∀ χ : X, χ a = χ b) : a = b :=
    eq_of_isNilpotent_sub_of_isIdempotentElem ha hb' (nil _ fun χ => by rw [map_sub,h,sub_self])
  let ev : A →+* (X → k) := Pi.ringHom fun χ => χ.toRingHom
  have split (χ : X) : ∃ e : A, e*e = e ∧ ∀ η : X, η e = if η = χ then 1 else 0 := by
    let d := fun η : X => if η = χ then (1 : k) else 0
    have sep (η : X) : ∃ a : A, χ a = 1 ∧ (η ≠ χ → η a = 0) := by
      by_cases eq : η = χ
      · exact ⟨1,map_one _,fun ne => (ne eq).elim⟩
      obtain ⟨a,ha⟩ : ∃ a, χ a ≠ η a := by
        by_contra! ha
        exact eq (AlgHom.ext fun a => (ha a).symm)
      refine ⟨(χ a - η a)⁻¹ • (a - algebraMap k A (η a)), ?_,fun _ => ?_⟩
      · rw [map_smul,map_sub,AlgHom.commutes,kk,smul_eq_mul,inv_mul_cancel₀ (sub_ne_zero.mpr ha)]
      · rw [map_smul,map_sub,AlgHom.commutes,kk,sub_self,smul_zero]
    choose a h₁ h₂ using sep
    have dr : d ∈ ev.range := by
      refine ⟨∏ η, a η,?_⟩
      funext η
      change η (∏ ξ, a ξ) = d η
      rw [map_prod]
      by_cases h : η = χ
      · simp [h,d,h₁]
      simp only [d,if_neg h]
      exact Finset.prod_eq_zero (Finset.mem_univ η) (h₂ η h)
    obtain ⟨e,p,q⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent ev
      (fun a ha => nil _ fun χ => congrFun (RingHom.mem_ker.mp ha) χ) d dr (by
        unfold IsIdempotentElem
        funext η
        simp [d])
    exact ⟨e,p,fun η => congrFun q η⟩
  choose e ei ed using split
  have pe (χ : X) : primary χ (e χ) := by
    refine ⟨ei χ,ed χ,?_⟩
    intro a
    let t := a - algebraMap k A (χ a)
    have p : IsNilpotent (t * e χ) := by
      apply nil
      intro η
      by_cases eq : η = χ
      · rw [eq, map_mul, show χ t = 0 by unfold t; rw [map_sub,AlgHom.commutes,kk,sub_self],zero_mul]
      · simp [ed,eq]
    obtain ⟨m,hm⟩ := p
    have hh : (t * e χ) ^ (m+1) = 0 := by rw [pow_succ,hm,zero_mul]
    rw [mul_pow,IsIdempotentElem.pow_succ_eq m (ei χ)] at hh
    have hx := End.ker_pow_le_ker_pow_finrank (Algebra.lmul k A t) (m+1) (x := e χ)
    simp only [LinearMap.mem_ker,← map_pow] at hx
    exact hx hh
  let good := fun χ : X => ∀ y, χ (test y) = (σ (F y)).trace
  have detec (b : A) (ib : b*b=b) (nz : R b f ≠ 0) : ∃ χ : X, good χ ∧ χ b = 1 := by
    let H : Ideal A := ⟨⟨⟨{a | R a (R b f) = 0},by
      intro a c ha hc
      change R (a+c) _ = 0
      rw [map_add,LinearMap.add_apply]
      exact (congrArg₂ (· + ·) ha hc).trans (zero_add _)⟩,by
      change R 0 _ = 0
      rw [map_zero,LinearMap.zero_apply]⟩,by
        intro r a ha
        change R (r*a) _ = 0
        rw [map_mul,End.mul_apply,show R a (R b f) = 0 from ha,map_zero]⟩
    have ht' : H ≠ ⊤ := by
      intro h
      have hh : R 1 (R b f) = 0 := show (1 : A) ∈ H from h.symm ▸ Submodule.mem_top
      rw [map_one,End.one_apply] at hh
      exact nz hh
    obtain ⟨P,p,hp⟩ := Ideal.exists_le_maximal H ht'
    obtain ⟨χ,q⟩ := qt P p
    refine ⟨χ,?_,?_⟩
    · intro y
      obtain ⟨m,hm,h⟩ := hy y
      let u := test y - algebraMap k A (σ (F y)).trace
      have hq : χ (u^m) = 0 := by
        apply (q _).mpr
        apply hp
        change R (u^m) (R b f) = 0
        rw [← End.mul_apply,← map_mul,mul_comm,map_mul,End.mul_apply,map_pow]
        unfold u
        rw [map_sub,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,h,map_zero]
      rw [map_pow] at hq
      have ht := eq_zero_of_pow_eq_zero hq
      unfold u at ht
      rw [map_sub,AlgHom.commutes,kk,sub_eq_zero] at ht
      exact ht
    · have hq : χ (b-1) = 0 := by
        apply (q _).mpr
        apply hp
        change R (b-1) (R b f) = 0
        rw [← End.mul_apply,← map_mul,sub_mul,ib,one_mul,sub_self,map_zero,LinearMap.zero_apply]
      rwa [map_sub,map_one,sub_eq_zero] at hq
  let s : X → X := fun χ => χ.comp τ.toAlgHom
  have si (χ : X) : s (s χ) = χ := AlgHom.ext fun x => congrArg χ (hi x)
  have trans (a b c : Γ → M) (p : so a b) (q : so b c) : so a c := by
    obtain ⟨u,⟨hu,bu,du⟩,iu⟩ := p
    obtain ⟨v,⟨hv,bv,dv⟩,iv⟩ := q
    refine ⟨v*u,⟨hv.mul hu,?_,by rw [Matrix.det_mul,du,dv,mul_one]⟩,fun g => ?_⟩
    · rw [Matrix.transpose_mul, mul_assoc,mul_assoc,← mul_assoc B,← mul_assoc v.transpose,← mul_assoc v.transpose,bv,← mul_assoc,bu]
    · rw [mul_assoc,iu,← mul_assoc,iv,mul_assoc]
  have rev (a b : Γ → M) (p : so a b) : so b a := by
    obtain ⟨u,⟨hu,bu,du⟩,iu⟩ := p
    obtain ⟨v,hv,vu⟩ := isUnit_iff_exists.mp hu
    refine ⟨v,⟨isUnit_iff_exists.mpr ⟨u,vu,hv⟩,?_,?_⟩,fun g => ?_⟩
    · have t := congrArg (fun x : M => v.transpose * x * v) bu
      rw [← mul_assoc,← mul_assoc,← Matrix.transpose_mul,hv,Matrix.transpose_one,one_mul,mul_assoc,hv,mul_one] at t
      exact t.symm
    · have t := congrArg Matrix.det hv
      rwa [Matrix.det_mul,du,one_mul,Matrix.det_one] at t
    · apply hu.mul_right_inj.mp
      rw [← mul_assoc,hv,one_mul,← mul_assoc,iu,mul_assoc,hv,mul_one]
  have arms (χ : X) (p : good χ) : so (r χ) σ ∨ so (r (s χ)) σ := by
    have tr : (fun g => (r χ g).trace) = (fun g => (σ g).trace) := by
      refine Continuous.ext_on hd (pr χ).1.matrix_trace ps.1.matrix_trace ?_
      rintro _ ⟨y,g,rfl⟩
      simp only [map_mul]
      rw [Matrix.trace_mul_cycle,Matrix.trace_mul_cycle (σ g) (σ (F y)) (σ g⁻¹),
        ← map_mul (r χ) g⁻¹ g, ← map_mul σ g⁻¹ g,inv_mul_cancel,map_one,map_one,one_mul,one_mul,← ht,p y]
    obtain ⟨u,hu,iu⟩ := CuspidalSteps.matrix_equiv CuspidalSteps.trace_equiv (r χ) σ
      (pr χ).2.2 ps.2.2 (congrFun tr)
    have h := (V24Part7ClassicalConjugacyAndExchange.1 k Γ (Fin (2*n)) false B 1 (r χ) σ u hb hbt
      (fun g => by simpa using (pr χ).2.1 g) (fun g => by simpa using ps.2.1 g) ⟨hu,iu⟩).2.2.2 rfl
      (by rw [Fintype.card_fin]; exact even_two_mul n) (by rw [Fintype.card_fin]; omega) w hw hwd hwb
    rcases h with ⟨v,⟨bv,dv⟩,hv,iv⟩ | ⟨v,⟨bv,dv⟩,hv,iv⟩
    · exact .inl ⟨v,⟨hv,bv,dv rfl⟩,iv⟩
    · exact .inr (trans _ _ _ (htr χ) ⟨v,⟨hv,bv,dv rfl⟩,iv⟩)
  have traceEq (a b : Γ → M) (p : so a b) (g : Γ) : (a g).trace = (b g).trace := by
    obtain ⟨u,⟨hu,_⟩,iu⟩ := p
    obtain ⟨v,hv,vu⟩ := isUnit_iff_exists.mp hu
    simpa only [← mul_assoc,vu,one_mul] using (show (v * (u * a g)).trace = (b g).trace by
      rw [iu,← mul_assoc,Matrix.trace_mul_cycle,hv,one_mul])
  obtain ⟨ξ,hξ,_⟩ := detec 1 (one_mul _) (by simpa using show f ≠ 0 from fun h => hlf (h ▸ map_zero L))
  obtain ⟨χ,hχ⟩ : ∃ χ : X, so (r χ) σ := (arms ξ hξ).elim (fun h => ⟨ξ,h⟩) (fun h => ⟨s ξ,h⟩)
  have uniq (η : X) (h : so (r η) σ) : η = χ := by
    apply AlgHom.ext_of_adjoin_eq_top hgen
    rintro _ ⟨i,rfl⟩
    exact hsep η χ (trans _ _ _ h (rev _ _ hχ)) i
  have pair (η : X) : good η ↔ η = χ ∨ η = s χ := by
    constructor
    · intro p
      rcases arms η p with h|h
      · exact .inl (uniq η h)
      · exact .inr ((si η).symm.trans (congrArg s (uniq _ h)))
    · rintro (rfl|rfl) y
      · rw [ht,traceEq _ _ hχ]
      · rw [ht,traceEq _ _ (htr χ)]
        unfold flip
        rw [Matrix.trace_mul_cycle,hw,one_mul,traceEq _ _ hχ]
  have te : τ (e χ) = e (s χ) := by
    refine idem _ _ (by rw [← map_mul,ei]) (ei _) ?_
    intro η
    change (s η) (e χ) = _
    rw [ed,ed]
    have iff : s η = χ ↔ η = s χ :=
      ⟨fun h => (si η).symm.trans (congrArg s h),fun h => (congrArg s h).trans (si _)⟩
    simp only [iff]
  have cover (a : A) (ha : a*a=a) (h : χ a = 1) (h' : s χ a = 1) : R a f = f := by
    by_contra hn'
    have hz : R (1-a) f ≠ 0 := by
      rw [map_sub,map_one,LinearMap.sub_apply,End.one_apply]
      exact sub_ne_zero.mpr (Ne.symm hn')
    obtain ⟨η,p,t⟩ := detec (1-a) (by rw [sub_mul,one_mul,mul_sub,mul_one,ha,sub_self,sub_zero]) hz
    have v : η a = 1 := by rcases (pair η).mp p with rfl|rfl <;> assumption
    rw [map_sub,map_one,v,sub_self] at t
    exact zero_ne_one t
  have dec : (τ (e χ) = e χ ∧ R (e χ) f = f) ∨
      (e χ * τ (e χ) = 0 ∧ R (e χ) f + R (τ (e χ)) f = f) := by
    rw [te]
    by_cases eq : s χ = χ
    · left
      rw [eq]
      exact ⟨rfl,cover _ (ei _) (by simp [ed]) (by simp [eq,ed])⟩
    have ze : e χ * e (s χ) = 0 := by
      refine idem _ _ (by rw [mul_mul_mul_comm,ei,ei]) (zero_mul _) ?_
      intro η
      by_cases h : η = χ
      · simp [h,ed,Ne.symm eq]
      · simp [ed,h]
    right
    refine ⟨ze,?_⟩
    have h := cover (e χ + e (s χ)) (by
      rw [add_mul,mul_add,mul_add,ei,ei,ze,mul_comm (e (s χ)) (e χ),ze,add_zero,zero_add])
      (by simp [ed,Ne.symm eq]) (by simp [ed,eq])
    rwa [map_add,LinearMap.add_apply] at h
  refine ⟨χ,e χ,hχ,pe χ,te.symm ▸ pe (s χ),pair,dec,?_⟩
  have choosev : ∃ v : V, (v=f ∨ v=E f) ∧ v ∈ K ∧ L (R (e χ) v) ≠ 0 := by
    by_cases nz : L (R (e χ) f) ≠ 0
    · exact ⟨f,Or.inl rfl,hf,nz⟩
    push Not at nz
    rcases dec with h|h
    · exact (hlf (h.2 ▸ nz)).elim
    refine ⟨E f,Or.inr rfl,hke _ hf,?_⟩
    have t := congrArg L h.2
    rw [map_add,nz,zero_add] at t
    rw [← hl (R _ _),her,he,t]
    exact hlf
  obtain ⟨v,hv,hvk,nz⟩ := choosev
  refine ⟨R (e χ) v,hv.imp (congrArg _) (congrArg _),hk _ _ hvk,nz,?_,?_⟩
  · rw [← End.mul_apply,← map_mul,ei]
  intro a
  have z := congrArg R ((pe χ).2.2 a)
  rw [map_mul,map_pow,map_sub,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,map_zero] at z
  rw [← End.mul_apply,z,LinearMap.zero_apply]
