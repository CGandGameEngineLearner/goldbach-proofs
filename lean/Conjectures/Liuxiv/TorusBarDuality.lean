import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Conjectures.Liuxiv.LatticeCharacterExtension

noncomputable section
namespace Liuxiv.TorusBarDuality

variable {G : Type} [Group G] (A : Rep.{0} ℤ G) (k : Type) [Field k]

abbrev chars := Rep.of (Representation.linHom A.ρ (Representation.trivial ℤ G (Additive kˣ)))

private def addHomToLinear {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [mM : Module ℤ M] [mN : Module ℤ N] (f : M →+ N) : M →ₗ[ℤ] N where
  toFun := f
  map_add' := f.map_add
  map_smul' n x := by
    have hM : mM = AddCommGroup.toIntModule M := Subsingleton.elim _ _
    have hN : mN = AddCommGroup.toIntModule N := Subsingleton.elim _ _
    subst hM; subst hN
    exact f.map_zsmul n x

private def addEquivToLinear {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℤ M] [Module ℤ N] (e : M ≃+ N) : M ≃ₗ[ℤ] N :=
  LinearEquiv.ofLinearMap (addHomToLinear e.toAddMonoidHom) (addHomToLinear e.symm.toAddMonoidHom)
    (by ext x; exact e.apply_symm_apply x)
    (by ext x; exact e.symm_apply_apply x)

private def evalCocycle (L : Rep.{0} ℤ G) (c : G → (L →ₗ[ℤ] Additive kˣ)) :
    (G →₀ L) →ₗ[ℤ] Additive kˣ :=
  Finsupp.lsum ℤ c

private lemma evalCocycle_single (L : Rep.{0} ℤ G) (c : G → (L →ₗ[ℤ] Additive kˣ))
    (g : G) (a : L) :
    evalCocycle k L c (Finsupp.single g a) = c g a := by
  simp [evalCocycle, Finsupp.sum_single_index]

private lemma evalCocycle_apply (L : Rep.{0} ℤ G) (c : G → (L →ₗ[ℤ] Additive kˣ))
    (z : G →₀ L) :
    evalCocycle k L c z = z.sum (fun g a => c g a) := rfl

private lemma evalCocycle_d₂₁_single (L : Rep.{0} ℤ G) (c : G → (L →ₗ[ℤ] Additive kˣ))
    (g h : G) (a : L) :
    evalCocycle k L c (groupHomology.d₂₁ L (Finsupp.single (g, h) a)) =
      (groupCohomology.d₁₂ (chars L k) c (g, h)) a := by
  rw [groupHomology.d₂₁_single, map_add, map_sub, evalCocycle_single, evalCocycle_single,
    evalCocycle_single]
  rfl

private lemma mem_cocycles₁_iff_eval_d₂₁ (L : Rep.{0} ℤ G) (c : G → (L →ₗ[ℤ] Additive kˣ)) :
    c ∈ groupCohomology.cocycles₁ (chars L k) ↔
      ∀ x : G × G →₀ L, evalCocycle k L c (groupHomology.d₂₁ L x) = 0 := by
  constructor
  · intro hc x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | single p a =>
      rcases p with ⟨g, h⟩
      rw [evalCocycle_d₂₁_single]
      have h0 : groupCohomology.d₁₂ (chars L k) c = 0 := hc
      rw [h0]
      rfl
  · intro h
    change groupCohomology.d₁₂ (chars L k) c = 0
    funext ⟨g, h'⟩
    apply LinearMap.ext
    intro a
    exact (evalCocycle_d₂₁_single k L c g h' a).symm.trans (h (Finsupp.single (g, h') a))

private lemma evalCocycle_d₀₁ (L : Rep.{0} ℤ G) (f : L →ₗ[ℤ] Additive kˣ) (z : G →₀ L) :
    evalCocycle k L (groupCohomology.d₀₁ (chars L k) f) z =
      f (groupHomology.d₁₀ L z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single g a =>
    rw [groupHomology.d₁₀_single, evalCocycle_single, map_sub]
    rfl

private lemma extend_addHom_to_units [IsAlgClosed k] {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] (i : M →+ N) (hi : Function.Injective i)
    (f : M →+ Additive kˣ) :
    ∃ F : N →+ Additive kˣ, F.comp i = f := by
  let χ : (Multiplicative M) →* kˣ := MonoidHom.toAdditive.symm f
  let j : (Multiplicative M) →* (Multiplicative N) := MonoidHom.toAdditive.symm i
  have hj : Function.Injective j := fun x y h =>
    Multiplicative.toAdd.injective (hi (congrArg Multiplicative.toAdd h))
  have hker : j.ker ≤ χ.ker := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    have hx1 : x = 1 := hj (hx.trans (map_one j).symm)
    rw [hx1, map_one]
  obtain ⟨ψ, hψ⟩ := (Liuxiv.LatticeCharacterExtension.factor_iff j χ).mp hker
  refine ⟨MonoidHom.toAdditive ψ, ?_⟩
  ext m
  have h := hψ (Multiplicative.ofAdd m)
  exact congrArg Units.val h.symm

theorem pairing [IsAlgClosed k] (L : Rep.{0} ℤ G) :
    ∃! e : groupCohomology.H1 (chars L k) ≃ₗ[ℤ]
        (groupHomology.H1 L →ₗ[ℤ] Additive kˣ),
      ∀ (c : groupCohomology.cocycles₁ (chars L k)) (z : groupHomology.cycles₁ L),
        e (groupCohomology.H1π (chars L k) c) (groupHomology.H1π L z) =
          z.val.sum (fun g a => (c.val g) a) := by
  classical
  have hwell_z : ∀ (c : groupCohomology.cocycles₁ (chars L k)),
      ∀ z : groupHomology.cycles₁ L, groupHomology.H1π L z = 0 →
        evalCocycle k L c.val z.val = 0 := by
    intro c z hz
    rw [groupHomology.H1π_eq_zero_iff] at hz
    rcases hz with ⟨x, hx⟩
    rw [← hx]
    exact (mem_cocycles₁_iff_eval_d₂₁ k L c.val).mp c.2 x
  have hsurj_z : Function.Surjective (groupHomology.H1π L) := fun x =>
    groupHomology.H1_induction_on x fun z => ⟨z, rfl⟩
  let piZ : groupHomology.cycles₁ L →+ groupHomology.H1 L :=
    (groupHomology.H1π L).hom.toAddMonoidHom
  let qZ : (groupHomology.cycles₁ L ⧸ piZ.ker) ≃+ groupHomology.H1 L :=
    QuotientAddGroup.quotientKerEquivOfSurjective piZ hsurj_z
  let pairFn (c : groupCohomology.cocycles₁ (chars L k)) :
      groupHomology.H1 L →ₗ[ℤ] Additive kˣ :=
    addHomToLinear
      ((QuotientAddGroup.lift piZ.ker
        ((evalCocycle k L c.val).toAddMonoidHom.comp (groupHomology.cycles₁ L).subtype.toAddMonoidHom)
        (fun z hz => hwell_z c z hz)).comp qZ.symm.toAddMonoidHom)
  have hpairFn : ∀ (c : groupCohomology.cocycles₁ (chars L k)) (z : groupHomology.cycles₁ L),
      pairFn c (groupHomology.H1π L z) = evalCocycle k L c.val z.val := by
    intro c z
    have hq : qZ.symm (groupHomology.H1π L z) = QuotientAddGroup.mk z :=
      qZ.symm_apply_eq.mpr rfl
    dsimp only [pairFn, addHomToLinear]
    change ((QuotientAddGroup.lift piZ.ker
      ((evalCocycle k L c.val).toAddMonoidHom.comp (groupHomology.cycles₁ L).subtype.toAddMonoidHom)
      (fun w hw => hwell_z c w hw)).comp qZ.symm.toAddMonoidHom) (groupHomology.H1π L z) = _
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hq]
    rfl
  let toHom : groupCohomology.cocycles₁ (chars L k) →+
      (groupHomology.H1 L →ₗ[ℤ] Additive kˣ) :=
    { toFun := pairFn
      map_zero' := by
        apply LinearMap.ext
        intro x
        refine groupHomology.H1_induction_on x fun z => ?_
        rw [hpairFn, evalCocycle_apply, Finsupp.sum]
        exact Finset.sum_eq_zero fun _ _ => rfl
      map_add' := fun c₁ c₂ => by
        apply LinearMap.ext
        intro x
        refine groupHomology.H1_induction_on x fun z => ?_
        rw [LinearMap.add_apply, hpairFn (c₁ + c₂), hpairFn c₁, hpairFn c₂]
        simp only [evalCocycle_apply, Submodule.coe_add, Pi.add_apply, LinearMap.add_apply,
          Finsupp.sum]
        exact Finset.sum_add_distrib }
  have hker_eq : ∀ c : groupCohomology.cocycles₁ (chars L k),
      toHom c = 0 ↔ groupCohomology.H1π (chars L k) c = 0 := by
    intro c
    rw [groupCohomology.H1π_eq_zero_iff]
    constructor
    · intro hc0
      have hvan : ∀ z : G →₀ L, groupHomology.d₁₀ L z = 0 → evalCocycle k L c.val z = 0 := by
        intro z hz
        have h1 := congrArg (fun φ => φ (groupHomology.H1π L ⟨z, hz⟩)) hc0
        rw [show toHom c = pairFn c from rfl, hpairFn] at h1
        exact h1
      let d10 : (G →₀ L) →+ L := (groupHomology.d₁₀ L).hom.toAddMonoidHom
      let r : (G →₀ L) →+ d10.range := d10.rangeRestrict
      have hr_surj : Function.Surjective r := AddMonoidHom.rangeRestrict_surjective d10
      let qR : ((G →₀ L) ⧸ r.ker) ≃+ d10.range :=
        QuotientAddGroup.quotientKerEquivOfSurjective r hr_surj
      let g₀ : d10.range →+ Additive kˣ :=
        (QuotientAddGroup.lift r.ker (evalCocycle k L c.val).toAddMonoidHom (fun z hz => by
          apply hvan z
          exact congrArg Subtype.val (AddMonoidHom.mem_ker.mp hz))).comp qR.symm.toAddMonoidHom
      have hg₀ : ∀ z : G →₀ L, g₀ (r z) = evalCocycle k L c.val z := by
        intro z
        have hq : qR.symm (r z) = QuotientAddGroup.mk z := qR.symm_apply_eq.mpr rfl
        dsimp only [g₀]
        rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hq]
        rfl
      obtain ⟨fAdd, hfAdd⟩ := extend_addHom_to_units k d10.range.subtype Subtype.val_injective g₀
      let f : L →ₗ[ℤ] Additive kˣ := addHomToLinear fAdd
      refine ⟨f, ?_⟩
      funext g
      apply LinearMap.ext
      intro a
      have h1 := evalCocycle_d₀₁ k L f (Finsupp.single g a)
      have h2 : f (groupHomology.d₁₀ L (Finsupp.single g a)) =
          evalCocycle k L c.val (Finsupp.single g a) := by
        have h3 := congrArg (fun φ => φ (r (Finsupp.single g a))) hfAdd
        exact h3.trans (hg₀ (Finsupp.single g a))
      rw [evalCocycle_single] at h1 h2
      exact h1.trans h2
    · rintro ⟨f, hf⟩
      apply LinearMap.ext
      intro x
      refine groupHomology.H1_induction_on x fun z => ?_
      change pairFn c (groupHomology.H1π L z) = 0
      rw [hpairFn]
      have hval : c.val = groupCohomology.d₀₁ (chars L k) f := hf.symm
      rw [hval, evalCocycle_d₀₁]
      have hz0 : groupHomology.d₁₀ L z.val = 0 := z.2
      rw [hz0, map_zero]
  have hsurj_toHom : Function.Surjective toHom := by
    intro ψ
    let psi1 : groupHomology.cycles₁ L →+ Additive kˣ := ψ.toAddMonoidHom.comp piZ
    obtain ⟨psiTilde, hpsi⟩ := extend_addHom_to_units k
      (groupHomology.cycles₁ L).subtype.toAddMonoidHom Subtype.val_injective psi1
    let psiLin : (G →₀ L) →ₗ[ℤ] Additive kˣ := addHomToLinear psiTilde
    let cfun : G → (L →ₗ[ℤ] Additive kˣ) := fun g =>
      addHomToLinear (psiTilde.comp (Finsupp.singleAddHom g))
    have heval : evalCocycle k L cfun = psiLin := by
      apply LinearMap.ext
      intro z
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | single g a =>
        rw [evalCocycle_single]
        rfl
    have hc_mem : cfun ∈ groupCohomology.cocycles₁ (chars L k) := by
      rw [mem_cocycles₁_iff_eval_d₂₁, heval]
      intro x
      have hmem : groupHomology.d₂₁ L x ∈ groupHomology.cycles₁ L :=
        groupHomology.d₂₁_apply_mem_cycles₁ x
      have h1 := congrArg (fun φ => φ ⟨groupHomology.d₂₁ L x, hmem⟩) hpsi
      change psiLin (groupHomology.d₂₁ L x) = ψ (groupHomology.H1π L ⟨groupHomology.d₂₁ L x, hmem⟩) at h1
      rw [h1]
      have h0 : groupHomology.H1π L ⟨groupHomology.d₂₁ L x, hmem⟩ = 0 :=
        (groupHomology.H1π_eq_zero_iff _).mpr ⟨x, rfl⟩
      rw [h0, map_zero]
    refine ⟨⟨cfun, hc_mem⟩, ?_⟩
    apply LinearMap.ext
    intro x
    refine groupHomology.H1_induction_on x fun z => ?_
    change pairFn ⟨cfun, hc_mem⟩ (groupHomology.H1π L z) = ψ (groupHomology.H1π L z)
    rw [hpairFn, heval]
    exact congrArg (fun φ => φ z) hpsi
  let piC : groupCohomology.cocycles₁ (chars L k) →+ groupCohomology.H1 (chars L k) :=
    (groupCohomology.H1π (chars L k)).hom.toAddMonoidHom
  have hsurj_c : Function.Surjective piC := fun x =>
    groupCohomology.H1_induction_on x fun c => ⟨c, rfl⟩
  let qC : (groupCohomology.cocycles₁ (chars L k) ⧸ piC.ker) ≃+
      groupCohomology.H1 (chars L k) :=
    QuotientAddGroup.quotientKerEquivOfSurjective piC hsurj_c
  let eAdd : groupCohomology.H1 (chars L k) →+
      (groupHomology.H1 L →ₗ[ℤ] Additive kˣ) :=
    (QuotientAddGroup.lift piC.ker toHom (fun c hc => (hker_eq c).mpr hc)).comp
      qC.symm.toAddMonoidHom
  have heAdd : ∀ (c : groupCohomology.cocycles₁ (chars L k)),
      eAdd (groupCohomology.H1π (chars L k) c) = toHom c := by
    intro c
    have hq : qC.symm (groupCohomology.H1π (chars L k) c) = QuotientAddGroup.mk c :=
      qC.symm_apply_eq.mpr rfl
    dsimp only [eAdd]
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hq]
    rfl
  let eHom : groupCohomology.H1 (chars L k) →ₗ[ℤ] (groupHomology.H1 L →ₗ[ℤ] Additive kˣ) :=
    addHomToLinear eAdd
  have he_bij : Function.Bijective eHom := by
    constructor
    · intro x y hxy
      refine groupCohomology.H1_induction_on x (fun c₁ =>
        groupCohomology.H1_induction_on y (fun c₂ h => ?_)) hxy
      change eAdd (groupCohomology.H1π (chars L k) c₁) =
        eAdd (groupCohomology.H1π (chars L k) c₂) at h
      rw [heAdd, heAdd] at h
      have hdiff : toHom (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
      have h0 := (hker_eq (c₁ - c₂)).mp hdiff
      rwa [map_sub, sub_eq_zero] at h0
    · intro ψ
      rcases hsurj_toHom ψ with ⟨c, rfl⟩
      exact ⟨groupCohomology.H1π (chars L k) c, heAdd c⟩
  let e := LinearEquiv.ofBijective eHom he_bij
  refine ⟨e, fun c z => ?_, fun e' he' => ?_⟩
  · change eAdd (groupCohomology.H1π (chars L k) c) (groupHomology.H1π L z) = _
    rw [heAdd]
    exact hpairFn c z
  · apply LinearEquiv.ext
    intro x
    apply LinearMap.ext
    intro y
    refine groupCohomology.H1_induction_on x fun c =>
      groupHomology.H1_induction_on y fun z => ?_
    rw [he' c z]
    change _ = eAdd (groupCohomology.H1π (chars L k) c) (groupHomology.H1π L z)
    rw [heAdd]
    exact (hpairFn c z).symm

theorem finiteComparison [Finite G] [Module.Finite ℤ A] [CharZero k] [IsAlgClosed k] :
    Finite (groupHomology.H1 A) ∧ Finite (groupCohomology.H1 (chars A k)) ∧
    (∀ x : groupHomology.H1 A, Nat.card G • x = 0) ∧
    Nat.card (groupCohomology.H1 (chars A k)) = Nat.card (groupHomology.H1 A) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have hkill : ∀ x : groupHomology.H1 A, Nat.card G • x = 0 := by
    intro x
    refine groupHomology.H1_induction_on x fun z => ?_
    rw [← map_nsmul, groupHomology.H1π_eq_zero_iff]
    let w : G × G →₀ A := ∑ h : G, ∑ g : G, Finsupp.single (g, h) (z.val g)
    refine ⟨w, ?_⟩
    have hd₂₁ : groupHomology.d₂₁ A w =
        ∑ h : G, ∑ g : G,
          (Finsupp.single h (A.ρ g⁻¹ (z.val g)) - Finsupp.single (g * h) (z.val g) +
            Finsupp.single g (z.val g)) := by
      dsimp only [w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun g _ => groupHomology.d₂₁_single (g, h) (z.val g)
    rw [hd₂₁]
    have hsplit : (∑ h : G, ∑ g : G,
        (Finsupp.single h (A.ρ g⁻¹ (z.val g)) - Finsupp.single (g * h) (z.val g) +
          Finsupp.single g (z.val g))) =
        (∑ h : G, ∑ g : G, Finsupp.single h (A.ρ g⁻¹ (z.val g))) -
        (∑ h : G, ∑ g : G, Finsupp.single (g * h) (z.val g)) +
        (∑ h : G, ∑ g : G, Finsupp.single g (z.val g)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsplit]
    have hterm2 : (∑ h : G, ∑ g : G, Finsupp.single (g * h) (z.val g)) =
        ∑ h : G, ∑ g : G, Finsupp.single h (z.val g) := by
      rw [Finset.sum_comm]
      have hshift : ∀ g : G, (∑ h : G, Finsupp.single (g * h) (z.val g)) =
          ∑ h : G, Finsupp.single h (z.val g) := fun g =>
        Equiv.sum_comp (Equiv.mulLeft g) (fun h => Finsupp.single h (z.val g))
      simp_rw [hshift]
      rw [Finset.sum_comm]
    rw [hterm2, ← Finset.sum_sub_distrib]
    have hzero : (∑ h : G, ((∑ g : G, Finsupp.single h (A.ρ g⁻¹ (z.val g))) -
        (∑ g : G, Finsupp.single h (z.val g)))) = 0 := by
      refine Finset.sum_eq_zero fun h _ => ?_
      rw [← Finset.sum_sub_distrib]
      have h1 : (∑ g : G, (Finsupp.single h (A.ρ g⁻¹ (z.val g)) - Finsupp.single h (z.val g))) =
          Finsupp.single h (∑ g : G, (A.ρ g⁻¹ (z.val g) - z.val g)) := by
        simp only [← Finsupp.single_sub]
        exact (map_sum (Finsupp.singleAddHom h) _ _).symm
      rw [h1]
      have hz0 : groupHomology.d₁₀ A z.val = 0 := z.2
      have hsum : (∑ g : G, (A.ρ g⁻¹ (z.val g) - z.val g)) = groupHomology.d₁₀ A z.val := by
        have hdecomp : z.val = ∑ g : G, Finsupp.single g (z.val g) :=
          (Finsupp.sum_single z.val).symm.trans (Finsupp.sum_fintype _ _ fun _ => Finsupp.single_zero _)
        conv_rhs => rw [hdecomp]
        rw [map_sum]
        exact Finset.sum_congr rfl fun g _ => (groupHomology.d₁₀_single (A := A) g (z.val g)).symm
      rw [hsum, hz0, Finsupp.single_zero]
    rw [hzero, zero_add]
    have hterm3 : (∑ g : G, Finsupp.single g (z.val g)) = z.val :=
      ((Finsupp.sum_single z.val).symm.trans (Finsupp.sum_fintype _ _ fun _ => Finsupp.single_zero _)).symm
    simp_rw [hterm3, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
    rfl
  have hfin_G_A : Module.Finite ℤ (G →₀ A) := by
    have hpi : Module.Finite ℤ (G → A) := by
      have h1 : @Module.Finite ℤ (G → A) _ _ (Pi.module G (fun _ => (A : Type)) ℤ) :=
        Module.Finite.pi
      have heq : (inferInstance : Module ℤ (G → A)) = Pi.module G (fun _ => (A : Type)) ℤ :=
        Subsingleton.elim _ _
      convert h1
    exact Module.Finite.equiv (addEquivToLinear (Finsupp.addEquivFunOnFinite (M := A) (ι := G)).symm)
  have hfin_cyc : Module.Finite ℤ (groupHomology.cycles₁ A) := by
    let cycSub : Submodule ℤ (G →₀ A) := (groupHomology.cycles₁ A).toAddSubgroup.toIntSubmodule
    have hfg : cycSub.FG := IsNoetherian.noetherian cycSub
    have hfin1 : Module.Finite ℤ cycSub := Module.Finite.iff_fg.mpr hfg
    let eCyc : cycSub ≃+ groupHomology.cycles₁ A :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    exact Module.Finite.equiv (addEquivToLinear eCyc)
  have hsurj : Function.Surjective (addHomToLinear (groupHomology.H1π A).hom.toAddMonoidHom) :=
    fun x => groupHomology.H1_induction_on x fun z => ⟨z, rfl⟩
  have hfin_mod : Module.Finite ℤ (groupHomology.H1 A) :=
    Module.Finite.of_surjective _ hsurj
  have hfin_H1 : Finite (groupHomology.H1 A) := by
    obtain ⟨S, hS⟩ := hfin_mod.fg_top
    have hmpos : 0 < Nat.card G := Nat.card_pos
    let f : (S → Fin (Nat.card G)) → groupHomology.H1 A :=
      fun c => ∑ s : S, (c s : ℕ) • (s : groupHomology.H1 A)
    have hf_surj : Function.Surjective f := by
      intro x
      have hx : x ∈ Submodule.span ℤ (S : Set (groupHomology.H1 A)) := by
        rw [hS]
        trivial
      rw [Submodule.mem_span_finset] at hx
      rcases hx with ⟨a, _, ha⟩
      refine ⟨fun s => ⟨(a s.1 % (Nat.card G : ℤ)).toNat, ?_⟩, ?_⟩
      · have hmod := Int.emod_lt_of_pos (a s.1) (Int.natCast_pos.mpr hmpos)
        have hnn := Int.emod_nonneg (a s.1) (Int.natCast_ne_zero.mpr hmpos.ne')
        omega
      · dsimp only [f]
        rw [← ha, ← Finset.sum_attach S]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hdiv : a s.1 = (Nat.card G : ℤ) * (a s.1 / (Nat.card G : ℤ)) +
            (a s.1 % (Nat.card G : ℤ)) := (Int.mul_ediv_add_emod _ _).symm
        have hnn : 0 ≤ a s.1 % (Nat.card G : ℤ) :=
          Int.emod_nonneg (a s.1) (Int.natCast_ne_zero.mpr hmpos.ne')
        have hcast : ((a s.1 % (Nat.card G : ℤ)).toNat : ℤ) = a s.1 % (Nat.card G : ℤ) :=
          Int.toNat_of_nonneg hnn
        have hzero_term : ((Nat.card G : ℤ) * (a s.1 / (Nat.card G : ℤ))) • (s : groupHomology.H1 A) = 0 := by
          rw [mul_comm, mul_zsmul, natCast_zsmul, hkill s.1, zsmul_zero]
        have hsplit_s : a s.1 • (s : groupHomology.H1 A) =
            (a s.1 % (Nat.card G : ℤ)) • (s : groupHomology.H1 A) := by
          conv_lhs => rw [hdiv]
          rw [add_zsmul, hzero_term, zero_add]
        have hmod_eq : (a s.1 % (Nat.card G : ℤ)).toNat • (s : groupHomology.H1 A) =
            (a s.1 % (Nat.card G : ℤ)) • (s : groupHomology.H1 A) := by
          rw [← natCast_zsmul, hcast]
        have hM : (groupHomology.H1 A).isModule = AddCommGroup.toIntModule (groupHomology.H1 A) :=
          Subsingleton.elim _ _
        have hsmul_eq : @HSMul.hSMul ℤ (groupHomology.H1 A) (groupHomology.H1 A)
            (@instHSMul ℤ (groupHomology.H1 A) DistribMulAction.toDistribSMul.toSMul)
            (a s.1) s.1 = a s.1 • (s : groupHomology.H1 A) := by
          exact congrFun (congrFun (congrArg (fun (m : Module ℤ (groupHomology.H1 A)) =>
            @HSMul.hSMul ℤ (groupHomology.H1 A) (groupHomology.H1 A)
              (@instHSMul ℤ (groupHomology.H1 A) m.toDistribMulAction.toDistribSMul.toSMul)) hM)
            (a s.1)) s.1
        rw [hsmul_eq]
        exact hmod_eq.trans hsplit_s.symm
    exact Finite.of_surjective f hf_surj
  obtain ⟨e, _, _⟩ := pairing k A
  let eMul : (groupHomology.H1 A →ₗ[ℤ] Additive kˣ) ≃ (Multiplicative (groupHomology.H1 A) →* kˣ) :=
    { toFun := fun φ => MonoidHom.toAdditive.symm φ.toAddMonoidHom
      invFun := fun ψ => addHomToLinear (MonoidHom.toAdditive ψ)
      left_inv := fun φ => by apply LinearMap.ext; intro x; rfl
      right_inv := fun ψ => by ext x; rfl }
  have hfin_dual : Finite (Multiplicative (groupHomology.H1 A) →* kˣ) := by
    have : NeZero (Monoid.exponent (Multiplicative (groupHomology.H1 A))) :=
      ⟨Monoid.exponent_ne_zero_of_finite⟩
    have e2 := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
      (Multiplicative (groupHomology.H1 A)) k).some
    exact Finite.of_equiv _ e2.symm.toEquiv
  have hfin_cohom : Finite (groupCohomology.H1 (chars A k)) :=
    Finite.of_equiv _ (e.toEquiv.trans eMul).symm
  have hcard : Nat.card (groupCohomology.H1 (chars A k)) = Nat.card (groupHomology.H1 A) := by
    rw [Nat.card_congr (e.toEquiv.trans eMul)]
    have : NeZero (Monoid.exponent (Multiplicative (groupHomology.H1 A))) :=
      ⟨Monoid.exponent_ne_zero_of_finite⟩
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
    rfl
  exact ⟨hfin_H1, hfin_cohom, hkill, hcard⟩

end Liuxiv.TorusBarDuality
