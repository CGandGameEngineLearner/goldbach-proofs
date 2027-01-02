import Conjectures.Liuxiv.ShapiroInducedTorusH1

noncomputable section
namespace Liuxiv.InducedKernelDescent

variable {K L I : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (H : ClosedSubgroup (L ≃ₐ[K] L)) [Finite I] [MulAction H I]

def act (g : H) (b : I → Lˣ) (i : I) : Lˣ :=
  Units.map g.val.toAlgHom.toMonoidHom (b (g⁻¹ • i))

private lemma finite_quotient_of_isOpen_compact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (N : Subgroup G) (hN : IsOpen (N : Set G)) :
    Finite (G ⧸ N) := by
  classical
  have hopen : ∀ q : G ⧸ N, IsOpen (QuotientGroup.mk ⁻¹' ({q} : Set (G ⧸ N))) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      have hset : QuotientGroup.mk ⁻¹' ({(g : G ⧸ N)} : Set (G ⧸ N)) =
          (fun x : G => g⁻¹ * x) ⁻¹' (N : Set G) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, QuotientGroup.eq, SetLike.mem_coe]
        exact ⟨fun h => by simpa using N.inv_mem h, fun h => by simpa using N.inv_mem h⟩
      rw [hset]
      exact hN.preimage (continuous_const.mul continuous_id)
  have hcov : (Set.univ : Set G) ⊆ ⋃ q : G ⧸ N, QuotientGroup.mk ⁻¹' ({q} : Set (G ⧸ N)) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨(x : G ⧸ N), rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopen hcov
  have hsurj : ∀ q : G ⧸ N, q ∈ s := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      have hg := hs (Set.mem_univ g)
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff] at hg
      rcases hg with ⟨q', hq', heq⟩
      rwa [heq]
  exact Finite.of_injective (fun q : G ⧸ N => (⟨q, hsurj q⟩ : s))
    (fun _ _ h => congrArg Subtype.val h)

private lemma hilbert90_stabilizer {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (S : Subgroup (L ≃ₐ[K] L)) (hS_closed : IsClosed (S : Set (L ≃ₐ[K] L)))
    (c : S → Lˣ) (hc : IsLocallyConstant c)
    (hlaw : ∀ g h : S, c (g * h) = c g * Units.map g.val.toAlgHom.toMonoidHom (c h)) :
    ∃ x : Lˣ, ∀ g : S, x = c g * Units.map g.val.toAlgHom.toMonoidHom x := by
  classical
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_closed.isCompact
  have hc1 : c 1 = 1 := by
    have h1 := hlaw 1 1
    rw [mul_one] at h1
    have hmap : Units.map (1 : S).val.toAlgHom.toMonoidHom (c 1) = c 1 := by
      apply Units.ext; rfl
    rw [hmap] at h1
    exact mul_left_cancel (a := c 1) (by rw [mul_one]; exact h1.symm)
  let K₀ : Subgroup S := {
    carrier := {s : S | c s = 1}
    mul_mem' := fun {a b} ha hb => by
      change c (a * b) = 1
      rw [hlaw, ha, hb, map_one, mul_one]
    one_mem' := hc1
    inv_mem' := fun {a} ha => by
      change c a⁻¹ = 1
      have h1 := hlaw a a⁻¹
      rw [mul_inv_cancel, hc1, ha, one_mul] at h1
      have hinj : Function.Injective (Units.map a.val.toAlgHom.toMonoidHom) := by
        intro u v huv
        apply Units.ext
        exact a.val.injective (congrArg Units.val huv)
      exact hinj (h1.symm.trans (map_one _).symm)
  }
  have hK₀_open : IsOpen (K₀ : Set S) := hc {1}
  have : Finite (S ⧸ K₀) := finite_quotient_of_isOpen_compact K₀ hK₀_open
  let _ : Fintype (S ⧸ K₀) := Fintype.ofFinite (S ⧸ K₀)
  let U : Subgroup S := ⨅ q : S ⧸ K₀, K₀.map (MulAut.conj (Quotient.out q)).toMonoidHom
  have hU_le : U ≤ K₀ := by
    let q1 : S ⧸ K₀ := ((1 : S) : S ⧸ K₀)
    have hq : U ≤ K₀.map (MulAut.conj (Quotient.out q1)).toMonoidHom := iInf_le _ q1
    intro u hu
    have hmem := hq hu
    rcases hmem with ⟨k, hk, heq⟩
    have h1 : Quotient.out q1 ∈ K₀ := by
      have hmk : ((Quotient.out q1 : S) : S ⧸ K₀) = ((1 : S) : S ⧸ K₀) := Quotient.out_eq q1
      have hrel : (Quotient.out q1)⁻¹ * (1 : S) ∈ K₀ := QuotientGroup.eq.mp hmk
      rw [mul_one] at hrel
      simpa using K₀.inv_mem hrel
    have : u = Quotient.out q1 * k * (Quotient.out q1)⁻¹ := heq.symm
    rw [this]
    exact K₀.mul_mem (K₀.mul_mem h1 hk) (K₀.inv_mem h1)
  have hU_normal : U.Normal := by
    constructor
    intro u hu g
    rw [Subgroup.mem_iInf]
    intro q
    let r := Quotient.out q
    let r' := g⁻¹ * r
    let q' : S ⧸ K₀ := (r' : S ⧸ K₀)
    have hsame : (Quotient.out q')⁻¹ * r' ∈ K₀ :=
      QuotientGroup.leftRel_apply.mp (Quotient.exact (Quotient.out_eq q'))
    have hu' := (Subgroup.mem_iInf.mp hu) q'
    rcases hu' with ⟨k, hk, hku⟩
    let w := (Quotient.out q')⁻¹ * r'
    have hgu : g * u * g⁻¹ = r * (w⁻¹ * k * w) * r⁻¹ := by
      have hr' : r' = Quotient.out q' * w := (mul_inv_cancel_left (Quotient.out q') r').symm
      have hr : r = g * (Quotient.out q' * w) := by
        rw [← hr']; simp [r']
      rw [← hku]
      change g * (Quotient.out q' * k * (Quotient.out q')⁻¹) * g⁻¹ = _
      rw [hr]
      simp [mul_assoc]
    exact ⟨w⁻¹ * k * w, K₀.mul_mem (K₀.mul_mem (K₀.inv_mem hsame) hk) hsame, hgu.symm⟩
  have hU_open : IsOpen (U : Set S) := by
    have hset : (U : Set S) = ⋂ q : S ⧸ K₀,
        ((fun x : S => (Quotient.out q)⁻¹ * x * Quotient.out q) ⁻¹' (K₀ : Set S)) := by
      ext x
      simp only [U, Subgroup.coe_iInf, Set.mem_iInter, SetLike.mem_coe, Subgroup.mem_map,
        Set.mem_preimage]
      constructor
      · intro hx q
        rcases hx q with ⟨k, hk, hkx⟩
        have : (Quotient.out q)⁻¹ * x * Quotient.out q = k := by
          rw [← hkx]; change (Quotient.out q)⁻¹ * (Quotient.out q * k * (Quotient.out q)⁻¹) *
            Quotient.out q = k
          simp [mul_assoc]
        rwa [this]
      · intro hx q
        refine ⟨(Quotient.out q)⁻¹ * x * Quotient.out q, hx q, ?_⟩
        change Quotient.out q * ((Quotient.out q)⁻¹ * x * Quotient.out q) * (Quotient.out q)⁻¹ = x
        simp [mul_assoc]
    rw [hset]
    refine isOpen_iInter_of_finite fun q => ?_
    exact hK₀_open.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have : Finite (S ⧸ U) := finite_quotient_of_isOpen_compact U hU_open
  let _ : Fintype (S ⧸ U) := Fintype.ofFinite (S ⧸ U)
  have hU_closed : IsClosed (U : Set S) := Subgroup.isClosed_of_isOpen U hU_open
  let UgalSub : Subgroup (L ≃ₐ[K] L) := U.map S.subtype
  have hUgal_closed : IsClosed (UgalSub : Set (L ≃ₐ[K] L)) := by
    have hcomp : IsCompact (U : Set S) := hU_closed.isCompact
    have himg : IsCompact (S.subtype '' (U : Set S)) := hcomp.image continuous_subtype_val
    exact himg.isClosed
  let Ugal : ClosedSubgroup (L ≃ₐ[K] L) := ⟨UgalSub, hUgal_closed⟩
  let E : IntermediateField K L := IntermediateField.fixedField Ugal.toSubgroup
  have hfix : E.fixingSubgroup = Ugal.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField Ugal
  have hc_inv_U : ∀ s : S, ∀ u ∈ U, c (s * u) = c s := by
    intro s u hu
    rw [hlaw, hU_le hu, map_one, mul_one]
  have hc_well : ∀ a b : S, (a : S ⧸ U) = (b : S ⧸ U) → c a = c b := by
    intro a b hab
    have hrel : a⁻¹ * b ∈ U := QuotientGroup.eq.mp hab
    have hb : b = a * (a⁻¹ * b) := (mul_inv_cancel_left a b).symm
    rw [hb, hc_inv_U a (a⁻¹ * b) hrel]
  let cQ : (S ⧸ U) → Lˣ := Quotient.lift c (fun a b hab =>
    hc_well a b (Quotient.sound hab))
  let σ : (S ⧸ U) → (E →* L) := Quotient.lift
    (fun s : S => s.val.toAlgHom.toMonoidHom.comp E.val.toMonoidHom) (by
      intro a b hab
      have hrel : a⁻¹ * b ∈ U := QuotientGroup.leftRel_apply.mp hab
      ext x
      have hx : ∀ g ∈ Ugal.toSubgroup, g x.val = x.val := fun g hg => x.2 ⟨g, hg⟩
      have hmem : (a⁻¹ * b).val ∈ Ugal.toSubgroup := ⟨a⁻¹ * b, hrel, rfl⟩
      have h1 := hx (a⁻¹ * b).val hmem
      change a.val x.val = b.val x.val
      have h2 := congrArg a.val h1
      simpa [AlgEquiv.mul_apply] using h2.symm)
  have hσ_inj : Function.Injective σ := by
    intro q₁ q₂ hq
    induction q₁ using QuotientGroup.induction_on with
    | H a =>
      induction q₂ using QuotientGroup.induction_on with
      | H b =>
        apply QuotientGroup.eq.mpr
        have hmem_fix : (a⁻¹ * b).val ∈ E.fixingSubgroup := by
          intro x
          have hxe := congrFun (congrArg DFunLike.coe hq) x
          change a.val x.val = b.val x.val at hxe
          change a.val⁻¹ (b.val x.val) = x.val
          rw [← hxe]
          exact a.val.symm_apply_apply x.val
        rw [hfix] at hmem_fix
        rcases hmem_fix with ⟨u, hu, heq⟩
        have hsub : u = a⁻¹ * b := Subtype.ext heq
        rwa [← hsub]
  have hlin : LinearIndependent L (fun q : S ⧸ U => (σ q : E → L)) :=
    (linearIndependent_monoidHom E L).comp σ hσ_inj
  have hsum_ne : (∑ q : S ⧸ U, ((cQ q : Lˣ) : L) • (σ q : E → L)) ≠ 0 := by
    intro hzero
    have hcoeff := Fintype.linearIndependent_iff.mp hlin (fun q => ((cQ q : Lˣ) : L)) hzero
    exact (cQ ((1 : S) : S ⧸ U)).ne_zero (hcoeff ((1 : S) : S ⧸ U))
  have ha_ex : ∃ a : E, (∑ q : S ⧸ U, ((cQ q : Lˣ) : L) * σ q a) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hsum_ne
    ext a
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hall a
  rcases ha_ex with ⟨a, ha_ne⟩
  let y : L := ∑ q : S ⧸ U, ((cQ q : Lˣ) : L) * σ q a
  let x : Lˣ := Units.mk0 y ha_ne
  refine ⟨x, fun g => ?_⟩
  apply Units.ext
  change y = ((c g : Lˣ) : L) * g.val y
  have hgy : ((c g : Lˣ) : L) * g.val y =
      ∑ q : S ⧸ U, ((c g : Lˣ) : L) * (g.val ((cQ q : Lˣ) : L) * g.val (σ q a)) := by
    simp only [y, map_sum, map_mul, Finset.mul_sum]
  rw [hgy]
  let leftMul (s : S) : (S ⧸ U) → (S ⧸ U) :=
    Quotient.lift (fun r : S => ((s * r : S) : S ⧸ U)) (by
      intro r₁ r₂ hr
      apply Quotient.sound
      apply QuotientGroup.leftRel_apply.mpr
      have hrel : r₁⁻¹ * r₂ ∈ U := QuotientGroup.leftRel_apply.mp hr
      have heq : (s * r₁)⁻¹ * (s * r₂) = r₁⁻¹ * r₂ := by
        rw [mul_inv_rev, mul_assoc, ← mul_assoc s⁻¹ s, inv_mul_cancel, one_mul]
      rwa [heq])
  let perm : Equiv.Perm (S ⧸ U) := {
    toFun := leftMul g
    invFun := leftMul g⁻¹
    left_inv := fun q => by
      induction q using QuotientGroup.induction_on with
      | H r =>
        change (((g⁻¹ * (g * r) : S) : S ⧸ U)) = (r : S ⧸ U)
        rw [inv_mul_cancel_left]
    right_inv := fun q => by
      induction q using QuotientGroup.induction_on with
      | H r =>
        change (((g * (g⁻¹ * r) : S) : S ⧸ U)) = (r : S ⧸ U)
        rw [mul_inv_cancel_left]
  }
  have hterm : ∀ q : S ⧸ U,
      ((c g : Lˣ) : L) * (g.val ((cQ q : Lˣ) : L) * g.val (σ q a)) =
      ((cQ (perm q) : Lˣ) : L) * σ (perm q) a := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H r =>
      change ((c g : Lˣ) : L) * (g.val ((c r : Lˣ) : L) * g.val (r.val a.val)) =
        ((c (g * r) : Lˣ) : L) * (g * r).val a.val
      rw [← mul_assoc, hlaw g r]
      simp [AlgEquiv.mul_apply]
  simp_rw [hterm]
  exact (Fintype.sum_equiv perm (fun q => ((cQ (perm q) : Lˣ) : L) * σ (perm q) a)
    (fun q => ((cQ q : Lˣ) : L) * σ q a) (fun _ => rfl)).symm

theorem induced (hi : ∀ i : I, IsLocallyConstant (fun g : H => g • i))
    (c : H → I → Lˣ) (hc : IsLocallyConstant c)
    (law : ∀ g h, c (g * h) = c g * act H g (c h)) :
    ∃ b : I → Lˣ, ∀ g, b = c g * act H g b := by
  classical
  have _ : Finite I := inferInstance
  have hrep : ∀ i : I, ∃ x : Lˣ, ∀ s : MulAction.stabilizer H i,
      x = c s.1 i * Units.map s.1.val.toAlgHom.toMonoidHom x := by
    intro i
    let stabH : Subgroup H := MulAction.stabilizer H i
    have hstab_closed_H : IsClosed (stabH : Set H) := by
      have hcompl : IsOpen ((stabH : Set H)ᶜ) := hi i ({i}ᶜ)
      exact isOpen_compl_iff.mp hcompl
    have : CompactSpace H := isCompact_iff_compactSpace.mp H.isClosed'.isCompact
    let S : Subgroup (L ≃ₐ[K] L) := stabH.map H.toSubgroup.subtype
    have hS_closed : IsClosed (S : Set (L ≃ₐ[K] L)) :=
      (hstab_closed_H.isCompact.image continuous_subtype_val).isClosed
    let toStab : S → stabH := fun s =>
      ⟨⟨s.1, by rcases s.2 with ⟨h, _, heq⟩; rw [← heq]; exact h.2⟩, by
        rcases s.2 with ⟨h, hh, heq⟩
        have hsub : (⟨s.1, by rw [← heq]; exact h.2⟩ : H) = h := Subtype.ext heq.symm
        rwa [hsub]⟩
    have htoStab_cont : Continuous toStab := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact continuous_subtype_val
    let cS : S → Lˣ := fun s => c (toStab s).1 i
    have hcS : IsLocallyConstant cS :=
      (hc.comp_continuous (continuous_subtype_val.comp htoStab_cont)).comp (fun f => f i)
    have hlawS : ∀ g h : S, cS (g * h) = cS g * Units.map g.val.toAlgHom.toMonoidHom (cS h) := by
      intro g h
      have hmul : (toStab (g * h)).1 = (toStab g).1 * (toStab h).1 := Subtype.ext rfl
      have hstab_g : ((toStab g).1)⁻¹ • i = i := inv_smul_eq_iff.mpr (toStab g).2.symm
      change c (toStab (g * h)).1 i = c (toStab g).1 i * Units.map g.val.toAlgHom.toMonoidHom
        (c (toStab h).1 i)
      rw [hmul, law]
      change c (toStab g).1 i * Units.map g.val.toAlgHom.toMonoidHom
        (c (toStab h).1 (((toStab g).1)⁻¹ • i)) = _
      rw [hstab_g]
    obtain ⟨x, hx⟩ := hilbert90_stabilizer S hS_closed cS hcS hlawS
    refine ⟨x, fun s => ?_⟩
    exact hx ⟨s.1.1, ⟨s.1, s.2, rfl⟩⟩
  let orbEquiv : Setoid I := MulAction.orbitRel H I
  let rep : Quotient orbEquiv → I := Quotient.out
  have hrep_x : ∀ q : Quotient orbEquiv, ∃ x : Lˣ, ∀ s : MulAction.stabilizer H (rep q),
      x = c s.1 (rep q) * Units.map s.1.val.toAlgHom.toMonoidHom x := fun q => hrep (rep q)
  choose x0 hx0 using hrep_x
  have htrans : ∀ i : I, ∃ g : H, g • rep (Quotient.mk orbEquiv i) = i := by
    intro i
    have hrel : orbEquiv.r (rep (Quotient.mk orbEquiv i)) i :=
      Quotient.exact (Quotient.out_eq (Quotient.mk orbEquiv i))
    rcases hrel with ⟨g, hg⟩
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  choose gi hgi using htrans
  let b : I → Lˣ := fun i =>
    c (gi i) i * Units.map (gi i).val.toAlgHom.toMonoidHom (x0 (Quotient.mk orbEquiv i))
  have hb_formula : ∀ (q : Quotient orbEquiv) (g : H),
      b (g • rep q) = c g (g • rep q) * Units.map g.val.toAlgHom.toMonoidHom (x0 q) := by
    intro q g
    have hq_eq : Quotient.mk orbEquiv (g • rep q) = q := by
      have hrel : orbEquiv.r (g • rep q) (rep q) := ⟨g, rfl⟩
      exact (Quotient.sound hrel).trans (Quotient.out_eq q)
    let g1 := gi (g • rep q)
    have hg1 : g1 • rep q = g • rep q := by
      have := hgi (g • rep q)
      rwa [hq_eq] at this
    let s : MulAction.stabilizer H (rep q) := ⟨g⁻¹ * g1, by
      show (g⁻¹ * g1) • rep q = rep q
      rw [mul_smul, hg1, inv_smul_smul]⟩
    have hg1_eq : g1 = g * s.1 := (mul_inv_cancel_left g g1).symm
    have hstep := hx0 q s
    show c g1 (g • rep q) * Units.map g1.val.toAlgHom.toMonoidHom
      (x0 (Quotient.mk orbEquiv (g • rep q))) =
      c g (g • rep q) * Units.map g.val.toAlgHom.toMonoidHom (x0 q)
    rw [hq_eq, hg1_eq, law]
    change c g (g • rep q) * Units.map g.val.toAlgHom.toMonoidHom (c s.1 (g⁻¹ • (g • rep q))) *
      Units.map (g * s.1).val.toAlgHom.toMonoidHom (x0 q) = _
    rw [inv_smul_smul, mul_assoc]
    congr 1
    have hmap_mul : Units.map (g * s.1).val.toAlgHom.toMonoidHom (x0 q) =
        Units.map g.val.toAlgHom.toMonoidHom (Units.map s.1.val.toAlgHom.toMonoidHom (x0 q)) := by
      apply Units.ext
      rfl
    rw [hmap_mul, ← map_mul, ← hstep]
  refine ⟨b, fun g => ?_⟩
  ext i
  let q := Quotient.mk orbEquiv (g⁻¹ • i)
  let h := gi (g⁻¹ • i)
  have hh : h • rep q = g⁻¹ • i := hgi (g⁻¹ • i)
  have hi_eq : (g * h) • rep q = i := by rw [mul_smul, hh, smul_inv_smul]
  have h1 := hb_formula q (g * h)
  have h2 := hb_formula q h
  rw [hi_eq] at h1
  rw [hh] at h2
  change (b i : L) = ((c g i * Units.map g.val.toAlgHom.toMonoidHom (b (g⁻¹ • i)) : Lˣ) : L)
  congr 1
  rw [h1, h2, law, map_mul]
  change c g i * Units.map g.val.toAlgHom.toMonoidHom (c h (g⁻¹ • i)) *
    Units.map (g * h).val.toAlgHom.toMonoidHom (x0 q) =
    c g i * (Units.map g.val.toAlgHom.toMonoidHom (c h (g⁻¹ • i)) *
      Units.map g.val.toAlgHom.toMonoidHom (Units.map h.val.toAlgHom.toMonoidHom (x0 q)))
  have hmap_mul : Units.map (g * h).val.toAlgHom.toMonoidHom (x0 q) =
      Units.map g.val.toAlgHom.toMonoidHom (Units.map h.val.toAlgHom.toMonoidHom (x0 q)) := by
    apply Units.ext; rfl
  rw [hmap_mul, mul_assoc]

variable {E M : Type} [Group E] [Group M]
    (α : H →* MulAut E) (β : H →* MulAut M) (j : (I → Lˣ) →* E) (p : E →* M)

theorem lift (hi : ∀ i : I, IsLocallyConstant (fun g : H => g • i))
    (ha : ∀ e, IsLocallyConstant (fun g : H => α g e))
    (inj : Function.Injective j) (sur : Function.Surjective p) (ker : p.ker = j.range)
    (central : ∀ b e, j b * e = e * j b)
    (ej : ∀ g b, α g (j b) = j (act H g b)) (ep : ∀ g e, p (α g e) = β g (p e))
    (x y : H → E) (hx : IsLocallyConstant x) (hy : IsLocallyConstant y)
    (cx : ∀ g h, x (g * h) = x g * α g (x h))
    (cy : ∀ g h, y (g * h) = y g * α g (y h))
    (m : M) (hm : ∀ g, m * p (x g) = p (y g) * β g m) :
    ∃ e : E, p e = m ∧ (∀ g, e * x g = y g * α g e) ∧
      ∀ z : E, (p z = m ∧ ∀ g, z * x g = y g * α g z) ↔
        ∃! b : I → Lˣ, (∀ g, act H g b = b) ∧ z = j b * e := by
  classical
  rcases sur m with ⟨e₀, he₀⟩
  have hmem : ∀ g : H, y g * α g e₀ * (e₀ * x g)⁻¹ ∈ j.range := by
    intro g
    rw [← ker, MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_mul, ep, he₀, ← hm g,
      mul_inv_cancel]
  choose c hc_eq using hmem
  have hc_lc : IsLocallyConstant c := by
    have hprod : IsLocallyConstant (fun g : H => y g * α g e₀ * (e₀ * x g)⁻¹) := by
      have h1 := hy.prodMk (ha e₀)
      have h2 := h1.prodMk hx
      exact h2.comp (fun t => t.1.1 * t.1.2 * (e₀ * t.2)⁻¹)
    rw [IsLocallyConstant.iff_eventually_eq] at hprod ⊢
    intro g
    filter_upwards [hprod g] with g' hg'
    exact inj ((hc_eq g').trans (hg'.trans (hc_eq g).symm))
  have hc_law : ∀ g h : H, c (g * h) = c g * act H g (c h) := by
    intro g h
    apply inj
    rw [map_mul, ← ej g (c h), hc_eq (g * h), hc_eq g, hc_eq h, cy g h, cx g h]
    have hα : α g (y h * α h e₀ * (e₀ * x h)⁻¹) =
        α g (y h) * α (g * h) e₀ * (α g (x h))⁻¹ * (α g e₀)⁻¹ := by
      simp only [map_mul, map_inv, mul_inv_rev, MulAut.mul_apply, mul_assoc]
    have hcomm : α g e₀ * (e₀ * x g)⁻¹ * α g (j (c h)) =
        α g (j (c h)) * (α g e₀ * (e₀ * x g)⁻¹) := by
      rw [ej g (c h), central]
    calc y g * α g (y h) * α (g * h) e₀ * (e₀ * (x g * α g (x h)))⁻¹
        = y g * (α g (y h) * α (g * h) e₀ * (α g (x h))⁻¹ * (α g e₀)⁻¹) *
            (α g e₀ * (e₀ * x g)⁻¹) := by
          simp [mul_inv_rev, mul_assoc]
      _ = y g * α g (y h * α h e₀ * (e₀ * x h)⁻¹) * (α g e₀ * (e₀ * x g)⁻¹) := by
          rw [hα]
      _ = y g * (α g (j (c h)) * (α g e₀ * (e₀ * x g)⁻¹)) := by
          rw [← hc_eq h, mul_assoc]
      _ = y g * (α g e₀ * (e₀ * x g)⁻¹ * α g (j (c h))) := by
          rw [hcomm]
      _ = y g * α g e₀ * (e₀ * x g)⁻¹ * α g (y h * α h e₀ * (e₀ * x h)⁻¹) := by
          rw [hc_eq h]; simp [mul_assoc]
  obtain ⟨b, hb⟩ := induced H hi c hc_lc hc_law
  let e : E := j b * e₀
  have hpe : p e = m := by
    have hpj : p (j b) = 1 := by
      rw [← MonoidHom.mem_ker, ker]
      exact ⟨b, rfl⟩
    simp [e, map_mul, hpj, he₀]
  have he_eq : ∀ g : H, e * x g = y g * α g e := by
    intro g
    have hjb : j b = j (c g) * α g (j b) := by
      have := congrArg j (hb g)
      simpa [map_mul, ej] using this
    calc e * x g
        = j (c g) * α g (j b) * (e₀ * x g) := by
          change (j b * e₀) * x g = _
          conv_lhs => rw [hjb]
          rw [mul_assoc]
      _ = j (c g) * (e₀ * x g) * α g (j b) := by
          rw [mul_assoc, ej, central (act H g b) (e₀ * x g), ← mul_assoc]
      _ = y g * α g e₀ * α g (j b) := by
          rw [hc_eq g, inv_mul_cancel_right]
      _ = y g * (α g (j b) * α g e₀) := by
          rw [mul_assoc, ej, central]
      _ = y g * α g e := by
          change _ = y g * α g (j b * e₀)
          rw [map_mul]
  refine ⟨e, hpe, he_eq, fun z => ?_⟩
  constructor
  · rintro ⟨hpz, hz⟩
    have hmem_z : z * e⁻¹ ∈ j.range := by
      rw [← ker, MonoidHom.mem_ker, map_mul, map_inv, hpz, hpe, mul_inv_cancel]
    rcases hmem_z with ⟨b', hb'⟩
    have hz_eq : z = j b' * e := by rw [hb', inv_mul_cancel_right]
    have hb'_inv : ∀ g : H, act H g b' = b' := by
      intro g
      apply inj
      rw [← ej g b']
      have h1 : j b' * y g * α g e = y g * α g (j b') * α g e := by
        calc j b' * y g * α g e
            = j b' * (e * x g) := by rw [mul_assoc, ← he_eq g]
          _ = z * x g := (mul_assoc (j b') e (x g)).symm.trans (congrArg (· * x g) hz_eq.symm)
          _ = y g * α g z := hz g
          _ = y g * α g (j b') * α g e := by rw [hz_eq, map_mul, ← mul_assoc]
      have h2 : j b' * y g = y g * α g (j b') := mul_right_cancel h1
      rw [central] at h2
      exact (mul_left_cancel h2).symm
    refine ⟨b', ⟨hb'_inv, hz_eq⟩, ?_⟩
    rintro b'' ⟨_, hzb''⟩
    apply inj
    exact mul_right_cancel (b := e) (hzb''.symm.trans hz_eq)
  · rintro ⟨b', ⟨hb'_inv, rfl⟩, _⟩
    have hpj : p (j b') = 1 := by
      rw [← MonoidHom.mem_ker, ker]
      exact ⟨b', rfl⟩
    refine ⟨by simp [map_mul, hpj, hpe], fun g => ?_⟩
    calc j b' * e * x g
        = j b' * (y g * α g e) := by rw [mul_assoc, he_eq g]
      _ = y g * j b' * α g e := by rw [← mul_assoc, central]
      _ = y g * α g (j b') * α g e := by rw [ej g b', hb'_inv g]
      _ = y g * α g (j b' * e) := by rw [mul_assoc, ← map_mul]

end Liuxiv.InducedKernelDescent
