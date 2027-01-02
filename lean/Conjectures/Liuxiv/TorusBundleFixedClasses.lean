import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section
namespace Liuxiv.TorusBundleFixedClasses

variable {G M C : Type} [Group G] [CommGroup M] [CommGroup C]
    [TopologicalSpace M] [TopologicalSpace C] [IsTopologicalGroup M] [IsTopologicalGroup C]
    (α : G →* MulAut M) (β : G →* MulAut C) (q : M →* C)

def fixed {X : Type} [CommGroup X] (γ : G →* MulAut X) : Subgroup X :=
  ⨅ g : G, MonoidHom.eqLocus (γ g).toMonoidHom (MonoidHom.id X)

private theorem mem_fixed_iff {X : Type} [CommGroup X] (γ : G →* MulAut X) (x : X) :
    x ∈ fixed γ ↔ ∀ g : G, γ g x = x := by
  simp only [fixed, Subgroup.mem_iInf]
  rfl

private def bundleSubgroup : Subgroup (M × (G → q.ker)) where
  carrier := { p | ∀ g : G, (p.2 g).val = p.1 / α g p.1 }
  one_mem' g := by
    simp only [Prod.snd_one, Pi.one_apply, OneMemClass.coe_one, Prod.fst_one, map_one, div_self']
  mul_mem' {x y} hx hy g := by
    simp only [Prod.snd_mul, Pi.mul_apply, Subgroup.coe_mul, Prod.fst_mul, map_mul,
      hx g, hy g, mul_div_mul_comm]
  inv_mem' {x} hx g := by
    simp only [Prod.snd_inv, Pi.inv_apply, Subgroup.coe_inv, Prod.fst_inv, map_inv,
      hx g, inv_div, div_inv_eq_mul]
    rw [div_eq_mul_inv, mul_comm]

private def kerIncl (eqv : ∀ g m, q (α g m) = β g (q m)) :
    q.ker →* bundleSubgroup α q where
  toFun r :=
    ⟨(r.val, fun g => ⟨r.val / α g r.val, by
      rw [MonoidHom.mem_ker, map_div, eqv, r.property, map_one, div_self']⟩),
      fun _ => rfl⟩
  map_one' := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext g
      apply Subtype.ext
      simp only [OneMemClass.coe_one, map_one, div_self', Prod.snd_one, Pi.one_apply]
  map_mul' r s := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext g
      apply Subtype.ext
      simp only [Subgroup.coe_mul, map_mul, mul_div_mul_comm, Prod.snd_mul, Pi.mul_apply]

private def projFixed (eqv : ∀ g m, q (α g m) = β g (q m)) :
    bundleSubgroup α q →* fixed β where
  toFun x :=
    ⟨q x.val.1, (mem_fixed_iff β (q x.val.1)).mpr fun g => by
      have h1 : q (x.val.1 / α g x.val.1) = 1 := by
        rw [← x.property g]
        exact (x.val.2 g).property
      rw [map_div, eqv, div_eq_one] at h1
      exact h1.symm⟩
  map_one' := Subtype.ext (map_one q)
  map_mul' x y := Subtype.ext (map_mul q x.val.1 y.val.1)

omit [TopologicalSpace M] [TopologicalSpace C] [IsTopologicalGroup M] [IsTopologicalGroup C] in
private theorem projFixed_surj (hs : Function.Surjective q)
    (eqv : ∀ g m, q (α g m) = β g (q m)) :
    Function.Surjective (projFixed α β q eqv) := by
  intro c
  obtain ⟨a, ha⟩ := hs c.val
  have hfix := (mem_fixed_iff β c.val).mp c.property
  refine ⟨⟨(a, fun g => ⟨a / α g a, by
    rw [MonoidHom.mem_ker, map_div, eqv, ha, hfix g, div_self']⟩), fun _ => rfl⟩, ?_⟩
  exact Subtype.ext ha

omit [TopologicalSpace M] [TopologicalSpace C] [IsTopologicalGroup M] [IsTopologicalGroup C] in
private theorem projFixed_ker (eqv : ∀ g m, q (α g m) = β g (q m)) :
    (projFixed α β q eqv).ker = (kerIncl α β q eqv).range := by
  ext x
  constructor
  · intro hx
    have hq : q x.val.1 = 1 := congrArg Subtype.val hx
    refine ⟨⟨x.val.1, hq⟩, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext g
      apply Subtype.ext
      exact (x.property g).symm
  · rintro ⟨r, rfl⟩
    apply Subtype.ext
    exact r.property

omit [IsTopologicalGroup M] [IsTopologicalGroup C] in
private theorem projFixed_continuous (hc : Continuous q)
    (eqv : ∀ g m, q (α g m) = β g (q m)) :
    Continuous (projFixed α β q eqv) :=
  Continuous.subtype_mk (hc.comp (continuous_fst.comp continuous_subtype_val)) _

omit [TopologicalSpace C] [IsTopologicalGroup M] [IsTopologicalGroup C] in
private theorem discrete_ker_open_nhd [DiscreteTopology q.ker] (r : q.ker) :
    ∃ O : Set M, IsOpen O ∧ r.val ∈ O ∧ ∀ m ∈ O, m ∈ q.ker → m = r.val := by
  have hopen : IsOpen ({r} : Set q.ker) := isOpen_discrete {r}
  rw [isOpen_induced_iff] at hopen
  obtain ⟨O, hO, hEq⟩ := hopen
  refine ⟨O, hO, ?_, ?_⟩
  · have hr : r ∈ Subtype.val ⁻¹' O := by rw [hEq]; exact Set.mem_singleton r
    exact hr
  · intro m hm hker
    have hmem : (⟨m, hker⟩ : q.ker) ∈ Subtype.val ⁻¹' O := hm
    rw [hEq, Set.mem_singleton_iff] at hmem
    exact congrArg Subtype.val hmem

omit [IsTopologicalGroup C] in
private theorem projFixed_isOpenMap [Fintype G] [DiscreteTopology q.ker]
    (hm : ∀ g, Continuous (α g)) (ho : IsOpenMap q)
    (eqv : ∀ g m, q (α g m) = β g (q m)) :
    IsOpenMap (projFixed α β q eqv) := by
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro c ⟨x, hxU, rfl⟩
  rw [isOpen_induced_iff] at hU
  obtain ⟨Wprod, hWprod, hUeq⟩ := hU
  have hxWprod : x.val ∈ Wprod := by
    change x ∈ Subtype.val ⁻¹' Wprod
    rw [hUeq]
    exact hxU
  obtain ⟨W, V, hW, hV, hxW, hxV, hWV⟩ := isOpen_prod_iff.mp hWprod x.val.1 x.val.2 hxWprod
  have hOg : ∀ g : G, ∃ O : Set M, IsOpen O ∧ (x.val.2 g).val ∈ O ∧
      ∀ m ∈ O, m ∈ q.ker → m = (x.val.2 g).val := fun g =>
    discrete_ker_open_nhd q (x.val.2 g)
  choose O hOopen hOmem hOuniq using hOg
  let f : G → M → M := fun g m => m / α g m
  have hfcont : ∀ g, Continuous (f g) := fun g => continuous_id.div' (hm g)
  let W' : Set M := W ∩ ⋂ g : G, f g ⁻¹' O g
  have hW'open : IsOpen W' :=
    hW.inter (isOpen_iInter_of_finite fun g => (hOopen g).preimage (hfcont g))
  have hxW' : x.val.1 ∈ W' := ⟨hxW, Set.mem_iInter.mpr fun g => by
    show x.val.1 / α g x.val.1 ∈ O g
    rw [← x.property g]
    exact hOmem g⟩
  let S : Set (fixed β) := Subtype.val ⁻¹' (q '' W')
  refine ⟨S, ?_, (ho W' hW'open).preimage continuous_subtype_val, ⟨x.val.1, hxW', rfl⟩⟩
  rintro y ⟨m, hmW', hqm⟩
  have hmy : ∀ g : G, (x.val.2 g).val = m / α g m := by
    intro g
    have hmker : m / α g m ∈ q.ker := by
      rw [MonoidHom.mem_ker, map_div, eqv, hqm, (mem_fixed_iff β y.val).mp y.property g, div_self']
    have hmO : m / α g m ∈ O g := Set.mem_iInter.mp hmW'.2 g
    exact (hOuniq g (m / α g m) hmO hmker).symm
  let yP : bundleSubgroup α q := ⟨(m, x.val.2), hmy⟩
  have hyU : yP ∈ U := by
    rw [← hUeq]
    exact hWV ⟨hmW'.1, hxV⟩
  exact ⟨yP, hyU, Subtype.ext hqm⟩

private def fixedIncl (eqv : ∀ g m, q (α g m) = β g (q m)) :
    fixed α →* fixed β where
  toFun a :=
    ⟨q a.val, (mem_fixed_iff β (q a.val)).mpr fun g => by
      rw [← eqv, (mem_fixed_iff α a.val).mp a.property g]⟩
  map_one' := Subtype.ext (map_one q)
  map_mul' a b := Subtype.ext (map_mul q a.val b.val)

omit [IsTopologicalGroup C] in
private theorem fixedIncl_isOpenMap [Fintype G] [DiscreteTopology q.ker]
    (hm : ∀ g, Continuous (α g)) (ho : IsOpenMap q)
    (eqv : ∀ g m, q (α g m) = β g (q m)) :
    IsOpenMap (fixedIncl α β q eqv) := by
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro c ⟨a, haU, rfl⟩
  rw [isOpen_induced_iff] at hU
  obtain ⟨W, hW, hUeq⟩ := hU
  have haW : a.val ∈ W := by
    change a ∈ Subtype.val ⁻¹' W
    rw [hUeq]
    exact haU
  obtain ⟨O, hOopen, hO1, hOuniq⟩ := discrete_ker_open_nhd q 1
  let f : G → M → M := fun g m => m / α g m
  have hfcont : ∀ g, Continuous (f g) := fun g => continuous_id.div' (hm g)
  let W' : Set M := W ∩ ⋂ g : G, f g ⁻¹' O
  have hW'open : IsOpen W' :=
    hW.inter (isOpen_iInter_of_finite fun g => (hOopen).preimage (hfcont g))
  have haW' : a.val ∈ W' := ⟨haW, Set.mem_iInter.mpr fun g => by
    show a.val / α g a.val ∈ O
    rw [(mem_fixed_iff α a.val).mp a.property g, div_self']
    exact hO1⟩
  let S : Set (fixed β) := Subtype.val ⁻¹' (q '' W')
  refine ⟨S, ?_, (ho W' hW'open).preimage continuous_subtype_val, ⟨a.val, haW', rfl⟩⟩
  rintro y ⟨m, hmW', hqm⟩
  have hmfix : m ∈ fixed α := (mem_fixed_iff α m).mpr fun g => by
    have hmker : m / α g m ∈ q.ker := by
      rw [MonoidHom.mem_ker, map_div, eqv, hqm, (mem_fixed_iff β y.val).mp y.property g, div_self']
    have hmO : m / α g m ∈ O := Set.mem_iInter.mp hmW'.2 g
    have h1 : m / α g m = 1 := hOuniq (m / α g m) hmO hmker
    exact (div_eq_one.mp h1).symm
  let mA : fixed α := ⟨m, hmfix⟩
  have hmU : mA ∈ U := by
    rw [← hUeq]
    exact hmW'.1
  exact ⟨mA, hmU, Subtype.ext hqm⟩

private theorem norm_mem_fixed [Fintype G] {X : Type} [CommGroup X]
    (γ : G →* MulAut X) (x : X) : (∏ g : G, γ g x) ∈ fixed γ :=
  (mem_fixed_iff γ _).mpr fun h => by
    rw [map_prod]
    have hmul : ∀ g : G, γ h (γ g x) = γ (h * g) x := fun g => by
      rw [map_mul, MulAut.mul_apply]
    simp_rw [hmul]
    exact Fintype.prod_equiv (Equiv.mulLeft h) _ _ fun _ => rfl

private def normFixed [Fintype G] {X : Type} [CommGroup X] (γ : G →* MulAut X) :
    X →* fixed γ where
  toFun x := ⟨∏ g : G, γ g x, norm_mem_fixed γ x⟩
  map_one' := Subtype.ext (by simp only [map_one, Finset.prod_const_one, OneMemClass.coe_one])
  map_mul' x y := Subtype.ext (by
    simp only [map_mul, Finset.prod_mul_distrib, Subgroup.coe_mul])

theorem bundles [Fintype G] [DiscreteTopology q.ker]
    (hm : ∀ g, Continuous (α g)) (hc : Continuous q)
    (ho : IsOpenMap q) (hs : Function.Surjective q)
    (eqv : ∀ g m, q (α g m) = β g (q m)) :
    ∃ (P : Subgroup (M × (G → q.ker))) (i : q.ker →* P),
      (∀ a : M, ∀ c : G → q.ker, (a,c) ∈ P ↔ ∀ g, (c g).val = a / α g a) ∧
      (∀ x : P, ∀ g h, (x.val.2 (g*h)).val =
        (x.val.2 g).val * α g (x.val.2 h).val) ∧
      (∀ r, (i r).val.1 = r.val) ∧
      ∃ e : (P ⧸ i.range) ≃ₜ* (fixed β),
        (∀ x : P, (e (QuotientGroup.mk' i.range x)).val = q x.val.1) ∧
        (∃ j : fixed α →* fixed β, (∀ a, (j a).val = q a.val) ∧
          IsOpenMap j ∧ IsOpen (j.range : Set (fixed β)) ∧
          ∀ x : P, e (QuotientGroup.mk' i.range x) ∈ j.range ↔
            ∃ r : q.ker, ∀ g, (x.val.2 g).val = r.val / α g r.val) ∧
        ∃ (N : C →* fixed β) (ν : M →* (P ⧸ i.range)),
          (∀ c, (N c).val = ∏ g : G, β g c) ∧ (∀ a, e (ν a) = N (q a)) ∧
          (∀ a, ∃ x : P, x.val.1 = ∏ g : G, α g a ∧ x.val.2 = 1 ∧
            ν a = QuotientGroup.mk' i.range x) ∧
          ∃ d : ((P ⧸ i.range) ⧸ ν.range) ≃ₜ* ((fixed β) ⧸ N.range),
            ∀ b, d (QuotientGroup.mk' ν.range b) = QuotientGroup.mk' N.range (e b) := by
  let P := bundleSubgroup α q
  let i := kerIncl α β q eqv
  let φ := projFixed α β q eqv
  have hker : φ.ker = i.range := projFixed_ker α β q eqv
  have hsurj : Function.Surjective φ := projFixed_surj α β q hs eqv
  have hcont : Continuous φ := projFixed_continuous α β q hc eqv
  have hopen : IsOpenMap φ := projFixed_isOpenMap α β q hm ho eqv
  let eMul : (P ⧸ i.range) ≃* fixed β :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
  have he_mk : ∀ x : P, eMul (QuotientGroup.mk' i.range x) = φ x := fun _ => rfl
  have he_cont : Continuous eMul := by
    rw [(QuotientGroup.isQuotientMap_mk i.range).continuous_iff]
    exact hcont
  have he_open : IsOpenMap eMul := by
    intro U hU
    have hpre : IsOpen (QuotientGroup.mk' i.range ⁻¹' U) :=
      hU.preimage continuous_quot_mk
    have himg : eMul '' U = φ '' (QuotientGroup.mk' i.range ⁻¹' U) := by
      ext y
      constructor
      · rintro ⟨b, hbU, rfl⟩
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective i.range b
        exact ⟨x, hbU, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨QuotientGroup.mk' i.range x, hx, rfl⟩
    rw [himg]
    exact hopen _ hpre
  let e : (P ⧸ i.range) ≃ₜ* fixed β :=
    { eMul with
      continuous_toFun := he_cont
      continuous_invFun := continuous_def.mpr fun U hU => by
        convert he_open U hU
        ext y
        simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨fun hy => ⟨eMul.symm y, hy, eMul.apply_symm_apply y⟩,
          fun ⟨b, hb, hby⟩ => by
            subst hby
            change eMul.invFun (eMul.toFun b) ∈ U
            rw [eMul.left_inv b]
            exact hb⟩ }
  refine ⟨P, i, fun _ _ => Iff.rfl, ?_, fun _ => rfl, e, fun _ => rfl, ?_, ?_⟩
  · intro x g h
    rw [x.property (g * h), x.property g, x.property h, map_mul, MulAut.mul_apply, map_div,
      div_mul_div_cancel]
  · let j := fixedIncl α β q eqv
    have hjopen : IsOpenMap j := fixedIncl_isOpenMap α β q hm ho eqv
    have hjrange : IsOpen (j.range : Set (fixed β)) := by
      have hset : (j.range : Set (fixed β)) = j '' Set.univ := by
        ext y; simp only [SetLike.mem_coe, MonoidHom.mem_range, Set.mem_image, Set.mem_univ,
          true_and]
      rw [hset]
      exact hjopen Set.univ isOpen_univ
    refine ⟨j, fun _ => rfl, hjopen, hjrange, fun x => ?_⟩
    constructor
    · rintro ⟨a, ha⟩
      have hqa : q a.val = q x.val.1 := congrArg Subtype.val ha
      let r : q.ker := ⟨x.val.1 / a.val, by
        rw [MonoidHom.mem_ker, map_div, hqa, div_self']⟩
      refine ⟨r, fun g => ?_⟩
      rw [x.property g]
      change x.val.1 / α g x.val.1 = (x.val.1 / a.val) / α g (x.val.1 / a.val)
      rw [map_div, (mem_fixed_iff α a.val).mp a.property g, div_div_div_cancel_right]
    · rintro ⟨r, hr⟩
      have hafix : x.val.1 / r.val ∈ fixed α := (mem_fixed_iff α _).mpr fun g => by
        rw [map_div]
        have h1 : x.val.1 / α g x.val.1 = r.val / α g r.val := by
          rw [← x.property g, hr g]
        rw [div_eq_div_iff_mul_eq_mul] at h1 ⊢
        simpa [mul_comm, mul_left_comm, mul_assoc] using h1.symm
      refine ⟨⟨x.val.1 / r.val, hafix⟩, Subtype.ext ?_⟩
      change q (x.val.1 / r.val) = q x.val.1
      rw [map_div, r.property, div_one]
  · let N : C →* fixed β := normFixed β
    let νLift : M →* P :=
      { toFun := fun a =>
          ⟨(∏ g : G, α g a, 1), fun h => by
            simp only [Pi.one_apply, OneMemClass.coe_one]
            rw [(mem_fixed_iff α _).mp (norm_mem_fixed α a) h, div_self']⟩
        map_one' := Subtype.ext (Prod.ext (by simp only [map_one, Finset.prod_const_one]; rfl) rfl)
        map_mul' := fun a b => Subtype.ext (Prod.ext (by
          simp only [map_mul, Finset.prod_mul_distrib]; rfl) (by
          change (1 : G → q.ker) = 1 * 1
          exact (mul_one _).symm)) }
    let ν : M →* (P ⧸ i.range) := (QuotientGroup.mk' i.range).comp νLift
    have heν : ∀ a : M, e (ν a) = N (q a) := fun a => by
      apply Subtype.ext
      change q (∏ g : G, α g a) = ∏ g : G, β g (q a)
      rw [map_prod]
      exact Finset.prod_congr rfl fun g _ => eqv g a
    have hmapRange : ν.range.map e.toMonoidHom = N.range := by
      ext y
      simp only [Subgroup.mem_map, MonoidHom.mem_range]
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨q a, (heν a).symm⟩
      · rintro ⟨c, rfl⟩
        obtain ⟨a, rfl⟩ := hs c
        exact ⟨ν a, ⟨a, rfl⟩, heν a⟩
    let ψ : (P ⧸ i.range) →* ((fixed β) ⧸ N.range) :=
      (QuotientGroup.mk' N.range).comp e.toMonoidHom
    have hψker : ν.range = ψ.ker := by
      ext b
      simp only [ψ, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      rw [← hmapRange]
      constructor
      · intro hb; exact ⟨b, hb, rfl⟩
      · rintro ⟨b', hb', heq⟩
        exact (e.injective heq) ▸ hb'
    let dMul : ((P ⧸ i.range) ⧸ ν.range) ≃* ((fixed β) ⧸ N.range) :=
      (QuotientGroup.quotientMulEquivOfEq hψker).trans
        (QuotientGroup.quotientKerEquivOfSurjective ψ
          ((QuotientGroup.mk'_surjective N.range).comp e.surjective))
    have hd_mk : ∀ b : P ⧸ i.range,
        dMul (QuotientGroup.mk' ν.range b) = QuotientGroup.mk' N.range (e b) := fun _ => rfl
    have hd_cont : Continuous dMul := by
      rw [(QuotientGroup.isQuotientMap_mk ν.range).continuous_iff]
      exact continuous_quot_mk.comp e.continuous
    have hd_open : IsOpenMap dMul := by
      intro U hU
      have hpre : IsOpen (QuotientGroup.mk' ν.range ⁻¹' U) :=
        hU.preimage continuous_quot_mk
      have himg : dMul '' U = (QuotientGroup.mk' N.range ∘ e) '' (QuotientGroup.mk' ν.range ⁻¹' U) := by
        ext y
        constructor
        · rintro ⟨q1, hq1, rfl⟩
          obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective ν.range q1
          exact ⟨b, hq1, rfl⟩
        · rintro ⟨b, hb, rfl⟩
          exact ⟨QuotientGroup.mk' ν.range b, hb, rfl⟩
      rw [himg, Set.image_comp]
      exact QuotientGroup.isOpenMap_coe _ (e.isOpenMap _ hpre)
    let d : ((P ⧸ i.range) ⧸ ν.range) ≃ₜ* ((fixed β) ⧸ N.range) :=
      { dMul with
        continuous_toFun := hd_cont
        continuous_invFun := continuous_def.mpr fun U hU => by
          convert hd_open U hU
          ext y
          simp only [Set.mem_preimage, Set.mem_image]
          exact ⟨fun hy => ⟨dMul.symm y, hy, dMul.apply_symm_apply y⟩,
            fun ⟨b, hb, hby⟩ => by
              subst hby
              change dMul.invFun (dMul.toFun b) ∈ U
              rw [dMul.left_inv b]
              exact hb⟩ }
    refine ⟨N, ν, fun _ => rfl, heν, fun a => ⟨νLift a, rfl, rfl, rfl⟩, d, hd_mk⟩

end Liuxiv.TorusBundleFixedClasses
