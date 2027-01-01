import Mathlib

import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere
import Conjectures.GeneralizedRamanujan.CuspidalPeriodLattice.Bounds
import Conjectures.GeneralizedRamanujan.PureInnerClassFiniteness.Lattices

open Filter ResearchSupport.Defs.Ramanujan

lemma finite414 {k F A : Type} [Field k] [Finite k] [Field F] [Algebra (RatFunc k) F]
    [CommRing A] [TopologicalSpace A] (d : F →+* A) (ψ : A → ℂˣ)
    (hc : Continuous ψ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hd : ∀ a, ψ (d a) = 1) : IsLocallyConstant ψ := by
  classical
  let : Fintype k := Fintype.ofFinite k
  let n := Fintype.card k
  have : NeZero n := ⟨Fintype.card_pos.ne'⟩
  have hz : (n : A) = 0 := by
    rw [← map_natCast d, ← map_natCast (algebraMap (RatFunc k) F),
      ← map_natCast (algebraMap k (RatFunc k)), show (n : k) = 0 from Nat.cast_card_eq_zero k,
      map_zero, map_zero, map_zero]
  have hpow (x : A) (m : ℕ) : ψ x ^ m = ψ (m • x) := by
    induction m with
    | zero => rw [pow_zero, zero_smul, ← map_zero d, hd]
    | succ m ih => rw [pow_succ, ih, succ_nsmul, ha]
  have hm (x : A) : ψ x ∈ rootsOfUnity n ℂ := by
    rw [mem_rootsOfUnity, hpow, nsmul_eq_mul, hz, zero_mul, ← map_zero d, hd]
  let r : A → rootsOfUnity n ℂ := fun x => ⟨ψ x,hm x⟩
  have hr : IsLocallyConstant r := (IsLocallyConstant.iff_continuous r).mpr (hc.subtype_mk hm)
  exact hr.comp (fun z => z.val)

set_option maxHeartbeats 1400000 in
lemma sep414 : (by
  classical
  exact
    ∀ (k F : Type) [Field k] [Finite k] [Field F]
      [Algebra (RatFunc k) F] [FunctionField k F],
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let K := fun v : P => v.val.valuation.Completion
    let O := fun v : P => (Valued.v (R := K v)).valuationSubring
    let A := RestrictedProduct K (fun v => (O v : Set (K v))) Filter.cofinite
    ∀ [DecidableEq P],
    ∀ (d : F →+* A) (ψ : A → ℂˣ),
      (∀ a w, (d a) w = (↑(WithVal.toVal w.val.valuation a) : K w)) →
      Continuous ψ → (∀ x y, ψ (x+y) = ψ x * ψ y) →
      (∀ a, ψ (d a) = 1) → (∃ x, ψ x ≠ 1) →
      (∀ w : P, Dense {x : A | ∃ b ∈ d.toAddMonoidHom.range, ∃ t,
          x = b + RestrictedProduct.singleAddMonoidHom O w t}) →
      IsLocallyConstant ψ ∧ ∀ x : A, (∀ y : A, ψ (y*x) = 1) → x = 0) := by
  classical
  intro k F _ _ _ _ _ P K O A _ d ψ _ hc ha hd hn dense
  refine ⟨finite414 (k:=k) d ψ hc ha hd, ?_⟩
  intro x hx
  apply RestrictedProduct.ext
  intro w
  change x w = 0
  by_contra hw
  have ht (t : K w) : ψ (RestrictedProduct.singleAddMonoidHom O w t) = 1 := by
    have h := hx (RestrictedProduct.single O w (t / x w))
    rw [← RestrictedProduct.single_mul, div_mul_cancel₀ _ hw] at h
    exact h
  have he : Set.EqOn ψ (fun _ => 1) {z : A | ∃ b ∈ d.toAddMonoidHom.range, ∃ t,
      z = b + RestrictedProduct.singleAddMonoidHom O w t} := by
    rintro z ⟨b,⟨a,rfl⟩,t,rfl⟩
    change ψ (d a + RestrictedProduct.singleAddMonoidHom O w t) = 1
    rw [ha,hd,ht,one_mul]
  obtain ⟨z,hz⟩ := hn
  exact hz (he.closure hc continuous_const (dense w z))

open Filter in
set_option maxHeartbeats 900000 in
lemma tail417 {F : Type} [Field F] :
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let K := fun v : P => v.val.valuation.Completion
    let O := fun v : P => (Valued.v (R := K v)).valuationSubring
    let A := RestrictedProduct K (fun v => (O v : Set (K v))) Filter.cofinite
    ∀ [DecidableEq P],
    let single := fun (v : P) (x : K v) => RestrictedProduct.singleAddMonoidHom O v x
    ∀ (C : Set A) (ψ : A → ℂˣ), IsCompact C → IsLocallyConstant ψ → ψ 0 = 1 →
    ∀ᶠ v : P in Filter.cofinite, (∀ x ∈ C, x v ∈ O v) ∧ (∀ t ∈ O v, ψ (single v t) = 1) := by
  intro P K O A _ single C ψ hC hψ h0
  have ho : ∀ v : P, IsOpen (O v : Set (K v)) := fun _ => Valued.isOpen_valuationSubring _
  let U := fun x : A => {y : A | ∀ v : P, x v ∈ O v → y v ∈ O v}
  have hu : ∀ x : A, IsOpen (U x) := fun x =>
    RestrictedProduct.isOpen_forall_imp_mem ho (p:=fun v => x v ∈ O v)
  have hc : C ⊆ ⋃ x : A, U x := fun x _ => Set.mem_iUnion.mpr ⟨x,fun _ h => h⟩
  obtain ⟨s,hs⟩ := hC.elim_finite_subcover U hu hc
  have hleft : ∀ᶠ v in cofinite, ∀ x ∈ s, x v ∈ O v :=
    (eventually_all_finset s).mpr fun x _ => x.2
  let B := ∀ v : P, O v
  let j : B → A := RestrictedProduct.structureMap K (fun v => (O v : Set (K v))) cofinite
  have hj : Continuous j := (RestrictedProduct.isOpenEmbedding_structureMap ho).continuous
  have hopen : IsOpen {y : B | ψ (j y) = 1} := (hψ.isOpen_fiber 1).preimage hj
  obtain ⟨T,u,hT,ht⟩ := isOpen_pi_iff.mp hopen 0 (show ψ (j 0) = 1 from h0)
  have hright : ∀ᶠ v : P in cofinite, v ∉ T :=
    eventually_cofinite.mpr (by simpa using T.finite_toSet)
  filter_upwards [hleft,hright] with v hv hn
  constructor
  · intro x hx
    obtain ⟨y,hy,hyx⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact hyx v (hv y hy)
  · intro t htv
    have hm : ∀ w, single v t w ∈ O w := by
      intro w
      dsimp only [single]
      rw [RestrictedProduct.singleAddMonoidHom_apply]
      by_cases e : w = v
      · subst w
        rw [RestrictedProduct.single_eq_same]
        exact htv
      · rw [RestrictedProduct.single_eq_of_ne O t e]
        exact (O w).zero_mem
    let y : B := fun w => ⟨single v t w, hm w⟩
    have hy : y ∈ (T : Set P).pi u := by
      intro w hw
      have he : w ≠ v := by rintro rfl; exact hn hw
      have hz : y w = (0 : B) w :=
        Subtype.ext (RestrictedProduct.single_eq_of_ne O t he)
      rw [hz]
      exact (hT w hw).2
    exact ht hy

lemma fin417 {ι A F : Type} [Field F] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (d : F →+* A) (ψ : A → ℂˣ) (hl : IsLocallyConstant ψ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hp : ∀ a, ψ (d a) = 1) (hs : ∀ x : A, (∀ y : A, ψ (y*x) = 1) → x = 0)
    (C : Set A) (hc : IsCompact C) (hr : ∀ x, ∃ a, x - d a ∈ C)
    (U : AddSubgroup A) (hu : IsOpen (U : Set A)) (x : ι → A)
    (hk : ∀ i, ∀ y ∈ C, ψ (y*x i) = 1) (hd : ∀ i j, x i - x j ∈ U → i = j) :
    Finite ι := by
  classical
  have hz : ψ 0 = 1 := by simpa using hp 0
  let T := (fun p : A × A => p.1 * p.2) ⁻¹' {t : A | ψ t = 1}
  have ho : IsOpen T := (hl.isOpen_fiber 1).preimage continuous_mul
  have ht : C ×ˢ ({0} : Set A) ⊆ T := by
    rintro ⟨c,u⟩ ⟨_,hu⟩
    change u = 0 at hu
    change ψ (c*u) = 1
    rw [hu,mul_zero,hz]
  obtain ⟨_,P,_,hP,hCU,h0,hTU⟩ := generalized_tube_lemma hc isCompact_singleton ho ht
  let R := P ∩ (U : Set A)
  have hR : IsOpen R := hP.inter hu
  have neigh (z : A) : ∃ V : Set A, IsOpen V ∧ z ∈ V ∧ ∀ a ∈ V, ∀ b ∈ V, a-b ∈ R := by
    have huv : ({z} : Set A) ×ˢ ({z} : Set A) ⊆ (fun p : A × A => p.1 - p.2) ⁻¹' R := by
      rintro ⟨a,b⟩ ⟨ha,hb⟩
      change a = z at ha
      change b = z at hb
      change a-b ∈ R
      rw [ha,hb,sub_self]
      exact ⟨h0 rfl,U.zero_mem⟩
    obtain ⟨V,W,hV,hW,hv,hw,hs⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_singleton (hR.preimage continuous_sub) huv
    exact ⟨V ∩ W,hV.inter hW,⟨hv rfl,hw rfl⟩,fun a ha b hb => hs (a:=(a,b)) ⟨ha.1,hb.2⟩⟩
  choose V hV hv hdiff using neigh
  obtain ⟨s,hsub⟩ := hc.elim_finite_subcover V hV
    (fun t _ => Set.mem_iUnion.mpr ⟨t,hv t⟩)
  choose f hf using fun a : ι => hr (x a)
  have pick (a : ι) : ∃ i : s, x a - d (f a) ∈ V i.val := by
    obtain ⟨i,hi,hm⟩ := Set.mem_iUnion₂.mp (hsub (hf a))
    exact ⟨⟨i,hi⟩,hm⟩
  choose j hj using pick
  apply Finite.of_injective j
  intro a b he
  have hm := hj a
  rw [he] at hm
  have hv := hdiff _ _ hm _ (hj b)
  let q := d (f a - f b)
  have eq : (x a-d (f a)) - (x b-d (f b)) = x a-x b-q := by
    simp only [q,map_sub]
    ring
  rw [eq] at hv
  have hy (y : A) (h : y ∈ C) : ψ (y*q) = 1 := by
    have h1 : ψ (y*(x a-x b-q)) = 1 :=
      hTU (a:=(y,x a-x b-q)) ⟨hCU h,hv.1⟩
    have h2 : y * (x a-x b-q) + y*q + y*x b = y*x a := by ring
    have h3 := congrArg ψ h2
    rwa [ha,ha,hk b y h,hk a y h,h1,one_mul,mul_one] at h3
  have hq := hs q (by
    intro y
    obtain ⟨t,ht⟩ := hr y
    have hdt : ψ (d t * q) = 1 := by rw [show q = d (f a-f b) from rfl,← map_mul,hp]
    have hh := hy _ ht
    rw [show y*q = (y-d t)*q+d t*q by ring,ha,hh,hdt,one_mul])
  apply hd
  rw [hq,sub_zero] at hv
  exact hv.2

lemma cont417 {F : Type} [Field F] :
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let K := fun v : P => v.val.valuation.Completion
    let O := fun v : P => (Valued.v (R := K v)).valuationSubring
    let A := RestrictedProduct K (fun v => (O v : Set (K v))) Filter.cofinite
    ∀ [DecidableEq P],
    let single := fun (v : P) (x : K v) => RestrictedProduct.singleAddMonoidHom O v x
    ∀ v : P, Continuous (single v) := by
  intro P K O A dec single v
  let S := ({v} : Set P)ᶜ
  have hs : Filter.cofinite ≤ Filter.principal S := by
    simp [Filter.le_principal_iff,Filter.mem_cofinite,S]
  let f : K v → RestrictedProduct K (fun i => (O i : Set (K i))) (Filter.principal S) :=
    fun x => ⟨Pi.single v x,Filter.eventually_principal.mpr (by
      intro i hi
      have h : i ≠ v := hi
      rw [Pi.single_eq_of_ne h]
      exact (O i).zero_mem)⟩
  have hf : Continuous f := by
    apply RestrictedProduct.continuous_rng_of_principal_iff_forall.mpr
    intro i
    change Continuous (fun x : K v => Pi.single v x i)
    by_cases h : i = v
    · subst i
      simp only [Pi.single_eq_same]
      exact continuous_id
    · simp only [Pi.single_eq_of_ne h]
      exact continuous_const
  exact (RestrictedProduct.continuous_inclusion hs).comp hf

private lemma auxLoc417 {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    [Valued K Γ] [(Valued.v (R := K)).IsRankOneDiscrete]
    (χ : K → ℂˣ) (hl : IsLocallyConstant χ) (ha : ∀ x y, χ (x+y) = χ x * χ y)
    (hn : ∃ t, χ t ≠ 1) :
    let O := (Valued.v (R := K)).valuationSubring
    ∃ c : Kˣ, ∀ x : K, (∀ t ∈ O, χ (x*t) = 1) ↔ ∃ y ∈ O, x = c.val * y := by
  intro O
  let w := Valued.v (R := K)
  have hz : χ 0 = 1 := by
    apply mul_left_cancel (a := χ 0)
    rw [← ha,add_zero,mul_one]
  let P (x : K) := ∀ t ∈ O, χ (x*t) = 1
  have small : ∃ x : K, x ≠ 0 ∧ P x := by
    obtain ⟨γ,hγ⟩ := Valued.mem_nhds_zero.mp ((hl.isOpen_fiber 1).mem_nhds hz)
    obtain ⟨r,hr⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective (w : K →*₀ Γ) γ.val
    change w.restrict r = γ.val at hr
    obtain ⟨u,hu,hu'⟩ := Valuation.IsNontrivial.exists_lt_one (v := w)
    have hr0 : r ≠ 0 := fun he => γ.ne_zero (by rw [← hr,he,map_zero])
    refine ⟨r*u,mul_ne_zero hr0 hu,fun t ht => hγ ?_⟩
    change w.restrict (r*u*t) < γ.val
    rw [← hr, w.restrict_lt_iff, map_mul, map_mul]
    apply lt_of_le_of_lt (mul_le_of_le_one_right zero_le
      ((w.mem_valuationSubring_iff t).mp ht))
    exact mul_lt_of_lt_one_right (w.pos_iff.mpr hr0) hu'
  obtain ⟨b,hb⟩ := hn
  have hb0 : b ≠ 0 := fun h => hb (h ▸ hz)
  have bound (x : K) (hx : P x) : x / b ∈ O := by
    by_cases h : x = 0
    · simp [h]
    rcases O.mem_or_inv_mem (x / b) with h'|h'
    · exact h'
    exact (hb (by have he := hx _ h'; rwa [inv_div,mul_div_cancel₀ _ h] at he)).elim
  let I : Ideal O := by
    refine ⟨⟨⟨{a : O | P (b*a.val)},?_⟩,?_⟩,?_⟩
    · intro x y hx hy t ht
      change χ (b * (x.val+y.val) * t) = 1
      rw [mul_add,add_mul,ha,hx t ht,hy t ht,one_mul]
    · intro t ht
      change χ (b * 0 * t) = 1
      rw [mul_zero,zero_mul,hz]
    · intro c x hx t ht
      change χ (b * (c.val*x.val) * t) = 1
      rw [show b * (c.val*x.val) * t = b*x.val*(c.val*t) by ring]
      exact hx _ (O.mul_mem _ _ c.property ht)
  have : IsPrincipalIdealRing O := w.valuationSubring_isPrincipalIdealRing
  let a := Submodule.IsPrincipal.generator I
  have hdiv (x : K) (hx : P x) : ∃ y ∈ O, x = b*a.val*y := by
    let u : O := ⟨x/b,bound x hx⟩
    have hu : u ∈ I := by
      change P (b * (x/b))
      rwa [mul_div_cancel₀ _ hb0]
    obtain ⟨y,hy⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp hu
    have he : x/b = y.val*a.val := congrArg Subtype.val hy
    exact ⟨y.val,y.property,by rw [(div_eq_iff hb0).mp he]; ring⟩
  have hne : b*a.val ≠ 0 := by
    obtain ⟨x,hx,hx'⟩ := small
    obtain ⟨y,_,hy⟩ := hdiv x hx'
    intro h
    exact hx (by rw [hy,h,zero_mul])
  refine ⟨Units.mk0 _ hne, fun x => ⟨hdiv x,?_⟩⟩
  rintro ⟨y,hy,rfl⟩ t ht
  have ha' : P (b*a.val) := Submodule.IsPrincipal.generator_mem I
  change χ (b*a.val*y*t) = 1
  rw [mul_assoc]
  exact ha' _ (O.mul_mem _ _ hy ht)

lemma loc417 {F : Type} [Field F] (v : {v : ValuationSubring F // IsDiscreteValuationRing v}) :
    let K := v.val.valuation.Completion
    let O := (Valued.v (R := K)).valuationSubring
    ∀ χ : K → ℂˣ, IsLocallyConstant χ → (∀ x y, χ (x+y) = χ x * χ y) → (∃ t, χ t ≠ 1) →
    ∃ c : Kˣ, ∀ x : K, (∀ t ∈ O, χ (x*t) = 1) ↔ ∃ y ∈ O, x = c.val * y := by
  intro K O
  have : IsDiscreteValuationRing v.val := v.property
  let w := Valued.v (R := K)
  have hs : Function.Surjective w := by
    intro y
    obtain ⟨x,hx⟩ := v.val.valuation_surjective y
    exact ⟨(↑(WithVal.toVal v.val.valuation x) : K),
      (Valued.valuedCompletion_apply _).trans ((WithVal.valued_toVal _ _).trans hx)⟩
  have top {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (u : Valuation L Γ)
      (hu : Function.Surjective u) : (u : L →*₀ Γ).valueGroup = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨x,hx⟩ := hu y.val
    exact (MonoidWithZeroHom.mem_valueGroup_iff_of_comm _).mpr
      ⟨1,by simp,x,by simpa using hx.symm⟩
  have : w.IsRankOneDiscrete := by
    obtain ⟨γ,hγ,hγ'⟩ := Valuation.IsRankOneDiscrete.exists_generator_lt_one v.val.valuation
    exact ⟨γ,hγ.trans ((top _ v.val.valuation_surjective).trans (top w hs).symm),hγ'⟩
  exact auxLoc417

set_option maxHeartbeats 2100000 in

theorem Conjectures.LanglandsBridges.V4SlGlobalCharacterConductorIdele : (by
  classical
  exact
    ∀ (k F : Type) [Field k] [Finite k] [Field F]
      [Algebra (RatFunc k) F] [FunctionField k F],
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let K := fun v : P => v.val.valuation.Completion
    let O := fun v : P => (Valued.v (R := K v)).valuationSubring
    let A := RestrictedProduct K (fun v => (O v : Set (K v))) Filter.cofinite
    ∀ [DecidableEq P],
    let single := fun (v : P) (x : K v) => RestrictedProduct.singleAddMonoidHom O v x
    let good := fun (d : F →+* A) (ψ : A → ℂˣ) =>
      Continuous ψ ∧ (∀ x y, ψ (x + y) = ψ x * ψ y) ∧
      (∀ a, ψ (d a) = 1) ∧ ∃ x, ψ x ≠ 1
    ∃ d : F →+* A,
      (∀ a w, (d a) w = (↑(WithVal.toVal w.val.valuation a) : K w)) ∧
      (∃ ψ, good d ψ) ∧
      ∀ ψ, good d ψ → IsLocallyConstant ψ ∧
        ∃ c : ∀ v, (K v)ˣ,
          Set.Finite {v | c v ≠ 1} ∧
          (∀ v (x : K v), (∀ t ∈ O v, ψ (single v (x*t)) = 1) ↔
            ∃ y ∈ O v, x = (c v).val * y) ∧
          (∀ v (x : K v), (∀ t ∈ O v, ψ (single v ((c v).val * (x*t))) = 1) ↔
            x ∈ O v)) := by
  classical
  intro k F _ _ _ _ _ P K O A dec single good
  let : DecidableEq (Place F) := dec
  let : Algebra k F := ((algebraMap (RatFunc k) F).comp (algebraMap k (RatFunc k))).toAlgebra
  let : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Fact (∀ w : P, IsOpen (O w : Set (K w))) := ⟨fun _ => Valued.isOpen_valuationSubring _⟩
  let : IsTopologicalRing A := inferInstanceAs (IsTopologicalRing (Adeles F))
  let d : F →+* A := globalDiagonal k
  obtain ⟨v₀⟩ := GRSingle.Parameter.exists_place k F
  obtain ⟨χ,hχ,ha,hp,_,hx⟩ := existsGlobalCharacter k v₀
  obtain ⟨t,ht⟩ := hx v₀
  refine ⟨d, fun _ _ => rfl, ⟨χ,hχ,ha,hp,_,ht⟩, ?_⟩
  rintro ψ ⟨hc,ha,hp,hn⟩
  obtain ⟨hl,hs⟩ := sep414 k F d ψ (fun _ _ => rfl) hc ha hp hn
    (fun w => adelicStrongApproximation w k)
  refine ⟨hl, ?_⟩
  obtain ⟨C,hC,hr⟩ := GRPeriods.additive_compact_cover (F := F) k
  let R (v : P) (x : K v) := ∀ t ∈ O v, ψ (single v (x*t)) = 1
  let B := {v : P | (∀ x ∈ C, x v ∈ O v) ∧ ∃ x : K v, R v x ∧ x ∉ O v}
  have hB : B.Finite := by
    choose x hx hx' using fun i : B => i.property.2
    let X (i : B) : A := single i.val (x i)
    let U : AddSubgroup A := integralAdeles F
    have hu : IsOpen (U : Set A) :=
      RestrictedProduct.isOpen_forall_mem (R := K) (A := fun w => (O w : Set (K w)))
        (fun _ => Valued.isOpen_valuationSubring _)
    apply Set.finite_coe_iff.mp
    apply fin417 d ψ hl ha hp hs C hC hr U hu X
    · intro i y hy
      change ψ (y * RestrictedProduct.single O i.val (x i)) = 1
      rw [← RestrictedProduct.mul_single, mul_comm]
      exact hx i (y i.val) (i.property.1 y hy)
    · intro i j h
      apply Subtype.ext
      by_contra he
      have hv : (X i) i.val - (X j) i.val ∈ O i.val := h i.val
      rw [show X i i.val = x i from RestrictedProduct.single_eq_same O _ _,
          show X j i.val = 0 from RestrictedProduct.single_eq_of_ne O _ he, sub_zero] at hv
      exact hx' i hv
  let E (v : P) := ∀ x, R v x ↔ x ∈ O v
  have ht : ∀ᶠ v in cofinite, E v := by
    have h₀ : ψ 0 = 1 := by simpa using hp 0
    have hh : ∀ᶠ v : P in cofinite, v ∉ B := by
      rw [eventually_cofinite]
      simpa using hB
    filter_upwards [tail417 (F := F) C ψ hC hl h₀, hh] with v hv he
    exact fun x => ⟨fun h => Classical.byContradiction fun h' => he ⟨hv.1,x,h,h'⟩,
      fun h t ht => hv.2 _ (mul_mem h ht)⟩
  have hw (v : P) : ∃ c : (K v)ˣ, (E v → c = 1) ∧ ∀ x, R v x ↔ ∃ y ∈ O v, x = c.val * y := by
    by_cases he : E v
    · exact ⟨1,fun _ => rfl,fun x => by simpa using he x⟩
    obtain ⟨c,hc⟩ := loc417 v (fun t => ψ (single v t))
      (hl.comp_continuous (cont417 (F := F) v))
      (fun x y => by dsimp [single]; rw [map_add,ha])
      (globalCharacterEverywhere v k ψ hc ha hp hn)
    exact ⟨c,fun h => (he h).elim,hc⟩
  choose c h1 h2 using hw
  refine ⟨c, (eventually_cofinite.mp ht).subset (fun v hv he => hv (h1 v he)), h2, ?_⟩
  intro v x
  simp only [← mul_assoc]
  change R v ((c v).val * x) ↔ _
  rw [h2]
  exact ⟨fun ⟨y,hy,h⟩ => (mul_left_cancel₀ (c v).ne_zero h).symm ▸ hy, fun h => ⟨x,h,rfl⟩⟩
