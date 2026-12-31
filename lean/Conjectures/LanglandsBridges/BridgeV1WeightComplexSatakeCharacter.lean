import Mathlib

lemma anti252 {k C Λ : Type} [Field k] [AddCommGroup C] [Module k C]
    (d : Module.End k C) (B : Λ → Module.End k C) (g : Λ → k)
    (hb : (Function.support B).Finite) (h : ∀ l, d * B l = -(B l * d)) :
    d * (∑ᶠ l, g l • B l) = -((∑ᶠ l, g l • B l) * d) := by
  classical
  have hf : Function.support (fun l => g l • B l) ⊆ hb.toFinset := by
    intro l hl
    apply hb.mem_toFinset.mpr
    change B l ≠ 0
    intro he
    exact hl (by simp [he])
  rw [finsum_eq_sum_of_support_subset _ hf,Finset.mul_sum,Finset.sum_mul,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun l _ => by rw [mul_smul_comm,smul_mul_assoc,h,smul_neg])



lemma sec252 {k C Y : Type} [Field k] [AddCommGroup C] [Module k C]
    [AddCommGroup Y] [Module k Y] (d : Module.End k C) (q : C →ₗ[k] Y)
    (hq : ∀ y, ∃ u, d u = 0 ∧ q u = y) :
    ∃ s : Y →ₗ[k] C, d.comp s = 0 ∧ q.comp s = LinearMap.id := by
  let p := q.comp (LinearMap.ker d).subtype
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨u,hu,he⟩ := hq y
    exact ⟨⟨u,LinearMap.mem_ker.mpr hu⟩,he⟩
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  refine ⟨(LinearMap.ker d).subtype.comp s,?_,hs⟩
  ext y
  exact LinearMap.mem_ker.mp (s y).property



private lemma hom252 {k C : Type} [Field k] [AddCommGroup C] [Module k C]
    (d T : Module.End k C) (hd : d*d = 0) (h : d*T = -(T*d))
    (ht : ∀ u, d u = 0 → ∃ t, d t = T u) :
    ∃ H : Module.End k C, T = d * H - H * d := by
  obtain ⟨q,hq⟩ := d.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr d.surjective_rangeRestrict)
  obtain ⟨p,hp⟩ := q.exists_extend
  have hpd (u : C) : d (p (d u)) = d u := by
    have he : p (d u) = q (d.rangeRestrict u) := LinearMap.congr_fun hp (d.rangeRestrict u)
    rw [he]
    exact congrArg Subtype.val (LinearMap.congr_fun hq (d.rangeRestrict u))
  have hpT (u : C) (hu : d u = 0) : d (p (T u)) = T u := by
    obtain ⟨t,ht'⟩ := ht u hu
    rw [← ht',hpd]
  have hd' (u : C) : d (d u) = 0 := LinearMap.congr_fun hd u
  have h' (u : C) : d (T u) = -T (d u) := LinearMap.congr_fun h u
  let H₀ : Module.End k C := p * T
  let R := T - (d * H₀ - H₀ * d)
  have hr (u : C) (hu : d u = 0) : R u = 0 := by
    simp only [R,H₀,LinearMap.sub_apply,mul_apply_eq_comp,hpT u hu,hu,
      map_zero,sub_zero,sub_self]
  have hs (u : C) : d (R u) = 0 := by
    simp only [R,H₀,LinearMap.sub_apply,mul_apply_eq_comp,map_sub,h',hd',hpT (d u) (hd' u)]
    abel
  have he (u : C) : R (p (d u)) = R u := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hr _ (by rw [map_sub,hpd,sub_self])
  refine ⟨H₀ - R * p,?_⟩
  apply LinearMap.ext
  intro u
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,map_sub,hs,he]
  simp only [R,LinearMap.sub_apply,mul_apply_eq_comp]
  abel




lemma tr252 {k C Y Λ J : Type} [Field k] [AddCommGroup C] [Module k C] [FiniteDimensional k C]
    [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y] [AddCommGroup Λ] [Group J]
    (ι : k ≃+* ℂ) (d : Module.End k C) (B : Λ → Module.End k C)
    (a : Λ → ℂ) (z : J → Multiplicative Λ →* ℂˣ)
    (ht : ∀ l, ι (LinearMap.trace k C (B l)) = a l)
    (hb : (Function.support B).Finite) (x : J) (P : Module.End k Y)
    (s : Y →ₗ[k] C) (r : C →ₗ[k] Y) (H : Module.End k C)
    (hrs : r.comp s = P)
    (he : (∑ᶠ l, (ι.symm (z x (Multiplicative.ofAdd l) : ℂ)) • B l) =
      s.comp r + (d * H - H * d)) :
    (Function.support a).Finite ∧ ι (LinearMap.trace k Y P) =
      ∑ᶠ l, a l * (z x (Multiplicative.ofAdd l) : ℂ) := by
  classical
  have ha : Function.support a ⊆ Function.support B := by
    intro l hl
    change B l ≠ 0
    intro heq
    apply hl
    rw [← ht l,heq,map_zero,map_zero]
  refine ⟨hb.subset ha,?_⟩
  have hs : Function.support (fun l => ι.symm (z x (Multiplicative.ofAdd l) : ℂ) • B l) ⊆
      (↑hb.toFinset : Set Λ) := by
    intro l hl
    apply hb.mem_toFinset.mpr
    intro h
    apply hl
    change B l = 0 at h
    simp only [h,smul_zero]
  have hz : Function.support (fun l => a l * (z x (Multiplicative.ofAdd l) : ℂ)) ⊆
      (↑hb.toFinset : Set Λ) := by
    intro l hl
    apply hb.mem_toFinset.mpr
    apply ha
    intro h
    apply hl
    simp only [h,zero_mul]
  rw [finsum_eq_sum_of_support_subset _ hs] at he
  have hc := congrArg (LinearMap.trace k C) he
  rw [map_add,map_sub,LinearMap.trace_mul_comm k d H,sub_self,add_zero,
    LinearMap.trace_comp_comm' r s,hrs] at hc
  rw [finsum_eq_sum_of_support_subset _ hz,← hc,map_sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [map_smul,smul_eq_mul,map_mul,RingEquiv.apply_symm_apply,ht,mul_comm]

theorem Conjectures.LanglandsBridges.BridgeV1WeightComplexSatakeCharacter : (by
  classical
  exact
    ∀ (k C Y Λ J : Type) [Field k] [AddCommGroup C] [Module k C] [FiniteDimensional k C]
      [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y] [AddCommGroup Λ] [Group J]
      (ι : k ≃+* ℂ) (d : Module.End k C) (B : Λ → Module.End k C)
      (a : Λ → ℂ) (X : Set J) (z : J → Multiplicative Λ →* ℂˣ)
      (ρ : Representation k J Y),
    let twist := fun x => ∑ᶠ l, (ι.symm (z x (Multiplicative.ofAdd l) : ℂ)) • B l
    d * d = 0 →
    (Function.support B).Finite →
    (∀ l, d * B l = -(B l * d)) →
    (∀ l, ι (LinearMap.trace k C (B l)) = a l) →
    (∀ x ∈ X, ∃ q : C →ₗ[k] Y,
      (∀ y, ∃ u, d u = 0 ∧ q u = y) ∧
      (∀ u, d u = 0 → (q u = 0 ↔ ∃ t, d t = u)) ∧
      ∀ u, d u = 0 → q (twist x u) = ρ x (q u)) →
    (Function.support a).Finite ∧
    ∀ x ∈ X,
      (∃ (s : Y →ₗ[k] C) (r : C →ₗ[k] Y) (H : Module.End k C),
        d.comp s = 0 ∧ r.comp d = 0 ∧ r.comp s = ρ x ∧
        twist x = s.comp r + (d * H - H * d)) ∧
      ι (LinearMap.trace k Y (ρ x)) =
        ∑ᶠ l, a l * (z x (Multiplicative.ofAdd l) : ℂ)) := by
  classical
  intro k C Y Λ J _ _ _ _ _ _ _ _ _ ι d B a X z ρ twist hd hb hanti ht hq
  constructor
  · apply hb.subset
    intro l hl h
    exact hl (by change a l = 0;rw [←ht];simp [show B l = 0 from h])
  intro x hx
  obtain ⟨q,hsur,hker,hint⟩ := hq x hx
  obtain ⟨s,hds,hqs⟩ := sec252 d q hsur
  let r := (ρ x).comp q
  have hrd : r.comp d = 0 := by
    ext u
    have hz : d (d u) = 0 := DFunLike.congr_fun hd u
    have hz' := (hker _ hz).mpr ⟨u,rfl⟩
    simp [r,hz']
  have hrs : r.comp s = ρ x := by
    unfold r
    rw [LinearMap.comp_assoc,hqs,LinearMap.comp_id]
  have htw : d * twist x = -(twist x * d) := anti252 d B _ hb hanti
  have hh : d * (twist x - s.comp r) = -((twist x - s.comp r) * d) := by
    have h₁ : d * s.comp r = 0 := by
      change d.comp (s.comp r) = 0
      rw [←LinearMap.comp_assoc,hds,LinearMap.zero_comp]
    have h₂ : s.comp r * d = 0 := by
      change (s.comp r).comp d = 0
      rw [LinearMap.comp_assoc,hrd,LinearMap.comp_zero]
    rw [mul_sub,sub_mul,h₁,h₂,sub_zero,sub_zero,htw]
  have hz : ∀ u, d u = 0 → ∃ t, d t = (twist x - s.comp r) u := by
    intro u hu
    apply (hker _ _).mp
    · have hq' : q (s (r u)) = r u := DFunLike.congr_fun hqs (r u)
      simp only [LinearMap.sub_apply,LinearMap.comp_apply,map_sub,hq',hint u hu]
      exact sub_self _
    · change (d * (twist x - s.comp r)) u = 0
      rw [hh]
      simp [hu]
  obtain ⟨H,hH⟩ := hom252 d _ hd hh hz
  have he : twist x = s.comp r + (d * H - H * d) := by rw [←hH]; abel
  exact ⟨⟨s,r,H,hds,hrd,hrs,he⟩,(tr252 ι d B a z ht hb x _ s r H hrs he).2⟩
