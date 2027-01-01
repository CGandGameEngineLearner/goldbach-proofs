import Mathlib

theorem Conjectures.LanglandsBridges.V4SpCyclicPeriodAlgebraAndSpectrum : (by
  classical
  exact
    ∀ (M A R Y : Type) [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
      [CommGroup A] [CommRing R] [Algebra ℂ R]
      (Γ K : Subgroup M) (d : M →* A) (S : Finset A)
      (C : Submodule ℂ (M → ℂ)) (f : M → ℂ)
      (act : R →ₐ[ℂ] Module.End ℂ (M → ℂ)) (a : Y → R) (c : Y → ℂ) (N : Y → ℕ),
    let Z := Subgroup.center M
    let shift := fun (z : ↥Z) (h : M → ℂ) (m : M) => h (m*z.val)
    let V := Submodule.span ℂ (Set.range fun z : ↥Z => shift z f)
    let W := Submodule.span ℂ (Set.range fun r : R => act r f)
    let supports := fun (χ : R →ₐ[ℂ] ℂ) => ∀ r, act r f = 0 → χ r = 0
    IsOpen (K : Set M) → Γ ≤ d.ker → (∀ k ∈ K, d k = 1) →
    (∀ m, ∃ z : ↥Z, d (m*z.val) ∈ S) →
    (∀ h ∈ C, ∀ γ ∈ Γ, ∀ m, h (γ*m) = h m) →
    (∀ h ∈ C, ∀ k ∈ K, ∀ m, h (m*k) = h m) →
    (∀ b ∈ S, ∃ D : Set M, IsCompact D ∧ ∀ h ∈ C, ∀ m, d m = b → h m ≠ 0 →
      ∃ γ ∈ Γ, ∃ t ∈ D, m = γ*t) →
    f ∈ C → f ≠ 0 → FiniteDimensional ℂ V →
    (∀ r, ∀ h ∈ C, act r h ∈ C) →
    (∀ z : ↥Z, ∃ r : R, ∀ h ∈ C, act r h = shift z h) →
    (∀ y, 0 < N y ∧ act ((a y - algebraMap ℂ R (c y)) ^ N y) f = 0) →
    ∃ (J : Ideal R) (F : Finset M) (T : Finset ↥Z),
      (∀ r, r ∈ J ↔ act r f = 0) ∧ J ≠ ⊤ ∧
      (∀ m ∈ F, d m ∈ S) ∧ T.card = Module.finrank ℂ V ∧
      (∀ h ∈ W, (∀ m ∈ F, ∀ z ∈ T, h (m*z.val) = 0) → h = 0) ∧
      FiniteDimensional ℂ W ∧ FiniteDimensional ℂ (R ⧸ J) ∧ Algebra.FiniteType ℂ (R ⧸ J) ∧
      Module.finrank ℂ (R ⧸ J) = Module.finrank ℂ W ∧
      Module.finrank ℂ W ≤ F.card * Module.finrank ℂ V ∧
      (∃ χ : R →ₐ[ℂ] ℂ, supports χ) ∧
      ∀ χ : R →ₐ[ℂ] ℂ, supports χ →
        (∀ y, χ (a y) = c y) ∧
        ∃ (r : R) (ω : ↥Z →* ℂˣ),
          let g := act r f
          g ≠ 0 ∧ g ∈ C ∧ (∀ b : R, act b g = χ b • g) ∧
          (∀ z : ↥Z, shift z g = (ω z : ℂ) • g) ∧
          IsOpen (ω.ker : Set ↥Z) ∧ (∀ z : ↥Z, z.val ∈ K → ω z = 1)) := by
  classical
  intro M A R Y _ _ _ _ _ _ Γ K d S C f act a c N Z shift V W supports
    ho hΓ hK hS hleft hright hcompact hf hn hV hact hshift hpow
  have cover (b : S) : ∃ F : Finset M, (∀ x ∈ F, d x ∈ S) ∧
      ∀ h ∈ C, ∀ m, d m = b.val → h m ≠ 0 → ∃ x ∈ F, h m = h x := by
    obtain ⟨D,hD,hs⟩ := hcompact _ b.property
    let U := fun t : M => {x : M | t⁻¹ * x ∈ K}
    have hu (t : M) : IsOpen (U t) := ho.preimage (continuous_const.mul continuous_id)
    obtain ⟨s,hs'⟩ := hD.elim_finite_subcover U hu (by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x,show x⁻¹ * x ∈ K by simp⟩)
    refine ⟨s.filter fun x => d x ∈ S,fun _ h => (Finset.mem_filter.mp h).2,?_⟩
    intro h hh m hm hne
    obtain ⟨γ,hγ,t,ht,rfl⟩ := hs h hh m hm hne
    obtain ⟨x,hx,htx⟩ := Set.mem_iUnion₂.mp (hs' ht)
    have e : x * (x⁻¹ * t) = t := mul_inv_cancel_left x t
    have eq : d γ = 1 := hΓ hγ
    have eq' : d t = d x := by
      calc
        _ = d (x * (x⁻¹ * t)) := congrArg d e.symm
        _ = _ := by rw [map_mul,hK _ htx,mul_one]
    rw [map_mul,eq,one_mul,eq'] at hm
    refine ⟨x,Finset.mem_filter.mpr ⟨hx,hm.symm ▸ b.property⟩,?_⟩
    rw [hleft _ hh _ hγ]
    simpa only [e] using hright h hh _ htx x
  choose F' hF' hdetect using cover
  let F := Finset.univ.biUnion F'
  have hF (x : M) (hx : x ∈ F) : d x ∈ S := by
    obtain ⟨b,_,h⟩ := Finset.mem_biUnion.mp hx
    exact hF' b _ h
  let φ : R →ₗ[ℂ] (M → ℂ) :=
    { toFun := fun r => act r f
      map_add' := fun r s => by rw [map_add,LinearMap.add_apply]
      map_smul' := fun c r => by rw [map_smul]; rfl }
  have wr : W = LinearMap.range φ := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨r,rfl⟩
      exact ⟨r,rfl⟩
    · rintro _ ⟨r,rfl⟩
      exact Submodule.subset_span ⟨r,rfl⟩
  let J : Ideal R := by
    refine { carrier := {r | act r f = 0}, zero_mem' := by simp, add_mem' := ?_, smul_mem' := ?_ }
    · intro r s hr hs
      change act (r+s) f = 0
      rw [map_add,LinearMap.add_apply,show act r f = 0 from hr,show act s f = 0 from hs,add_zero]
    · intro r s hs
      change act (r*s) f = 0
      rw [map_mul,Module.End.mul_apply,show act s f = 0 from hs,map_zero]
  have nj : J ≠ ⊤ := by
    intro e
    have h : (1 : R) ∈ J := by rw [e]; exact Submodule.mem_top
    change act 1 f = 0 at h
    rw [map_one,one_apply_eq_self] at h
    exact hn h
  choose u hu using hshift
  have comm (r : R) (z : Z) : shift z (act r f) = act r (shift z f) := by
    rw [← hu z _ (hact r f hf),← hu z _ hf,← Module.End.mul_apply,← Module.End.mul_apply,
      ← map_mul,← map_mul,mul_comm]
  let v := fun z : Z => shift z f
  obtain ⟨ι,p,hp,sp,li⟩ := exists_linearIndependent' ℂ v
  have sv : Submodule.span ℂ (Set.range (v ∘ p)) = V := sp
  have fd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (v ∘ p))) := by rw [sv]; exact hV
  let eqv := (Module.Basis.span li).indexEquiv (Module.finBasis ℂ _)
  letI : Fintype ι := Fintype.ofEquiv _ eqv.symm
  let T := Finset.univ.image p
  have ct : T.card = Module.finrank ℂ V := by
    rw [← sv,Module.finrank_eq_card_basis (Module.Basis.span li),Finset.card_image_of_injective _ hp,Finset.card_univ]
  have hspan : Submodule.span ℂ (v '' (T : Set Z)) = V := by
    simpa only [T,Finset.coe_image,Finset.coe_univ,Set.image_univ,Set.range_comp] using sv
  have detect (h : M → ℂ) (hh : h ∈ W)
      (hz : ∀ m ∈ F, ∀ z ∈ T, h (m*z.val) = 0) : h = 0 := by
    rw [wr] at hh
    obtain ⟨r,rfl⟩ := hh
    have hz' : ∀ m ∈ F, ∀ z : Z, act r f (m*z.val) = 0 := by
      intro m hm z
      change shift z (act r f) m = 0
      rw [comm]
      have hx : shift z f ∈ Submodule.span ℂ ((fun z : Z => shift z f) '' (T : Set Z)) := by
        rw [hspan]
        exact Submodule.subset_span ⟨z,rfl⟩
      generalize shift z f = w at hx ⊢
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨v,hv,rfl⟩ := hx
        rw [← comm]
        exact hz m hm v hv
      | zero => simp
      | add x y _ _ hx hy => rw [map_add,Pi.add_apply,hx,hy,zero_add]
      | smul c x _ hx => rw [map_smul,Pi.smul_apply,hx,smul_zero]
    funext m
    change act r f m = 0
    obtain ⟨z,hz⟩ := hS m
    let b : S := ⟨_,hz⟩
    have hc := hact (u z⁻¹) _ (hact r _ hf)
    rw [hu _ _ (hact r _ hf)] at hc
    by_contra h
    have ee : shift z⁻¹ (act r f) (m*z.val) = act r f m := by
      change act r f (m*z.val*z.val⁻¹) = _
      rw [mul_inv_cancel_right]
    obtain ⟨x,hx,eq⟩ := hdetect b _ hc _ rfl (by rw [ee]; exact h)
    exact h (ee.symm.trans (eq.trans (hz' x (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,hx⟩) z⁻¹)))
  let ev : W →ₗ[ℂ] (F × T → ℂ) :=
    { toFun := fun h p => h.val (p.1.val * p.2.val.val)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro h he
    exact Subtype.ext (detect _ h.property fun m hm z hz => congrFun he (⟨m,hm⟩,⟨z,hz⟩))
  have fw := Module.Finite.of_injective ev inj
  have dim : Module.finrank ℂ W ≤ F.card * Module.finrank ℂ V := by
    simpa [Module.finrank_pi,ct] using LinearMap.finrank_le_finrank_of_injective inj
  let ψ : (R ⧸ J) →ₗ[ℂ] W := (J.restrictScalars ℂ).liftQ
    (φ.codRestrict W (fun r => by rw [wr]; exact ⟨r,rfl⟩))
    (fun r hr => LinearMap.mem_ker.mpr (Subtype.ext hr))
  have bij : Function.Bijective ψ := by
    constructor
    · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
      intro x hx
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (show act r f = 0 from congrArg Subtype.val hx)
    · intro x
      have hx := wr.le x.property
      obtain ⟨r,hr⟩ := hx
      exact ⟨Ideal.Quotient.mk J r,Subtype.ext hr⟩
  have fq := Module.Finite.of_injective ψ bij.1
  refine ⟨J,F,T,fun _ => Iff.rfl,nj,hF,ct,detect,fw,fq,inferInstance,
    (LinearEquiv.ofBijective ψ bij).finrank_eq,dim,?_,?_⟩
  · obtain ⟨D,hD,hJD⟩ := Ideal.exists_le_maximal J nj
    let qd := Ideal.Quotient.liftₐ J (Ideal.Quotient.mkₐ ℂ D) (fun r hr => Ideal.Quotient.eq_zero_iff_mem.mpr (hJD hr))
    have hsur : Function.Surjective qd := by
      intro x
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨Ideal.Quotient.mk J r,rfl⟩
    have fdD := Module.Finite.of_surjective qd.toLinearMap hsur
    letI := Ideal.Quotient.field D
    let φ' : R ⧸ D →ₐ[ℂ] ℂ := IsAlgClosed.lift
    refine ⟨φ'.comp (Ideal.Quotient.mkₐ ℂ D),fun r hr => ?_⟩
    change φ' (Ideal.Quotient.mk D r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hJD (show r ∈ J from hr)),map_zero]
  · intro χ hχ
    constructor
    · intro y
      have h := hχ _ (hpow y).2
      rw [map_pow,map_sub,χ.commutes] at h
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
    let Q := R ⧸ J
    let q := Ideal.Quotient.mkₐ ℂ J
    let ξ : Q →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ J χ (fun r hr => hχ r hr)
    let I := RingHom.ker ξ.toRingHom
    haveI := IsArtinianRing.of_finite ℂ Q
    haveI : I.IsPrime := by
      constructor
      · intro e
        have h : (1 : Q) ∈ I := by rw [e]; exact Submodule.mem_top
        change ξ 1 = 0 at h
        exact one_ne_zero ((map_one ξ).symm.trans h)
      · intro a b h
        change ξ (a*b) = 0 at h
        rw [map_mul] at h
        exact mul_eq_zero.mp h
    have ha : IsAssociatedPrime I Q := by
      apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes Q Q
      apply IsArtinianRing.mem_minimalPrimes
      rw [Module.annihilator_eq_bot.mpr (by infer_instance)]
      exact bot_le
    obtain ⟨hi,x,hx⟩ := isAssociatedPrime_iff.mp ha
    have ann (b : Q) : b ∈ I ↔ b * x = 0 := by
      rw [hx]
      rw [Submodule.mem_colon_singleton]
      simp
    have nx : x ≠ 0 := fun h => hi.one_notMem ((ann 1).mpr (by rw [h,mul_zero]))
    obtain ⟨r,hr⟩ := Ideal.Quotient.mkₐ_surjective ℂ J x
    let g := act r f
    have ng : g ≠ 0 := by
      intro h
      apply nx
      rw [← hr]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (show r ∈ J from h)
    have eg (b : R) : act b g = χ b • g := by
      have hb : q (b - algebraMap ℂ R (χ b)) ∈ I := by
        change χ (b - algebraMap ℂ R (χ b)) = 0
        rw [map_sub,χ.commutes]; exact sub_self _
      have h := (ann _).mp hb
      rw [← hr] at h
      have hh : (b - algebraMap ℂ R (χ b)) * r ∈ J := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        change q (_ * r) = 0
        rw [map_mul]
        exact h
      change act ((b - algebraMap ℂ R (χ b)) * r) f = 0 at hh
      rw [map_mul,Module.End.mul_apply,map_sub,act.commutes,Algebra.algebraMap_eq_smul_one,
        LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self] at hh
      exact sub_eq_zero.mp hh
    have cg : g ∈ C := hact r _ hf
    let eig := fun z : Z => χ (u z)
    have es (z : Z) : shift z g = eig z • g := by rw [← hu z _ cg]; exact eg _
    have si : ∀ {a b : ℂ}, a • g = b • g → a = b := fun {_ _} h => smul_left_injective ℂ ng h
    let ω := MonoidHom.toHomUnits (show Z →* ℂ from
      { toFun := eig
        map_one' := si (by rw [← es,one_smul]; funext m; exact congrArg g (mul_one m))
        map_mul' := fun z t => si (by
          rw [← es,mul_comm (eig z),mul_smul,← es z]
          funext m
          change g (m*(z.val*t.val)) = eig t * g (m*z.val)
          rw [← mul_assoc]
          exact congrFun (es t) (m*z.val)) })
    have ok (z : Z) (hz : z.val ∈ K) : ω z = 1 := by
      apply Units.ext
      change eig z = 1
      apply si
      rw [← es,one_smul]
      exact funext (hright g cg _ hz)
    refine ⟨r,ω,ng,cg,eg,es,?_,ok⟩
    apply ω.ker.isOpen_of_mem_nhds (g := 1)
    exact Filter.mem_of_superset ((ho.preimage (continuous_subtype_val : Continuous (Subtype.val : Z → M))).mem_nhds
      (show (1 : Z).val ∈ K from K.one_mem)) (fun z hz => ok z hz)
