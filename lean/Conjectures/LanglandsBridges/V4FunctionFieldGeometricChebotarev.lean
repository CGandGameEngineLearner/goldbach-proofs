import Mathlib
import Conjectures.GeneralizedRamanujan.GeometricFrobeniusLift

namespace GeomCheb4
open IsLocalRing
open ResearchSupport.Defs.Ramanujan.C3.FrobWork

variable {F : Type} [Field F]

theorem periodic_val {L : Type} [Field L] (A : ValuationSubring L) {x : L}
    (hx : x ≠ 0) {m : ℕ} (hm : 1 < m) (he : x ^ m = x) : A.valuation x = 1 := by
  have hpow : x ^ (m - 1) = 1 := by
    apply mul_right_cancel₀ hx
    rw [←pow_succ, Nat.sub_add_cancel hm.le, he,one_mul]
  apply (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_ne_zero_of_lt hm)).mp
  rw [←map_pow,hpow,map_one]

theorem size (k F : Type) [Field k] [Finite k] [Field F]
    [Algebra (RatFunc k) F] [FunctionField k F]
    (v : {V : ValuationSubring F // IsDiscreteValuationRing V}) :
    ∃ n : ℕ, 0 < n ∧ Nat.card (ResidueField v.val) = Nat.card k ^ n := by
  classical
  let _ := Fintype.ofFinite k
  let _ := residue_finite F k v
  let _ := Fintype.ofFinite (ResidueField v.val)
  let ι : k →+* F := (algebraMap (RatFunc k) F).comp (algebraMap k (RatFunc k))
  have hm (x : k) : ι x ∈ v.val := by
    by_cases hx : x = 0
    · rw [hx,map_zero]; exact v.val.zero_mem
    apply (v.val.valuation_le_one_iff _).mp
    refine (periodic_val v.val ((map_ne_zero_iff ι ι.injective).mpr hx)
      (Fintype.one_lt_card (α:=k)) ?_).le
    rw [←map_pow,FiniteField.pow_card]
  let _ : Algebra k (ResidueField v.val) :=
    ((residue v.val).comp (ι.codRestrict v.val hm)).toAlgebra
  refine ⟨Module.finrank k (ResidueField v.val),Module.finrank_pos,?_⟩
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank

theorem degree (k F : Type) [Field k] [Finite k] [Field F] [Algebra (RatFunc k) F]
    (A : ValuationSubring (AlgebraicClosure F)) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (qv : ℕ) (hf : ∀ x ∈ A, A.valuation ((σ x) ^ qv - x) < 1)
    (x : AlgebraicClosure F) (hx : ∃ r : ℕ, 0 < r ∧ x ^ (Nat.card k ^ r) = x) :
    (σ x) ^ qv = x := by
  classical
  let _ := Fintype.ofFinite k
  let p := ringChar k
  have hp : p = ringChar (AlgebraicClosure F) := by
    dsimp [p]
    rw [←Algebra.ringChar_eq F (AlgebraicClosure F),←Algebra.ringChar_eq (RatFunc k) F,
      ←Algebra.ringChar_eq k (RatFunc k)]
  haveI : CharP (AlgebraicClosure F) p := hp.symm ▸ ringChar.charP _
  obtain ⟨d,hd,hc⟩ := FiniteField.card k p
  haveI : Fact p.Prime := ⟨hd⟩
  obtain ⟨r,hr,hx⟩ := hx
  rw [Nat.card_eq_fintype_card,hc,←pow_mul] at hx
  have hm : 1 < p ^ (d.val*r) := one_lt_pow₀ hd.one_lt (Nat.mul_pos d.pos hr).ne'
  have hmem : x ∈ A := by
    by_cases hx0 : x = 0
    · rw [hx0]; exact A.zero_mem
    exact (A.valuation_le_one_iff _).mp (periodic_val A hx0 hm hx).le
  apply sub_eq_zero.mp
  by_contra hn
  apply (hf x hmem).ne
  apply periodic_val A hn hm
  rw [sub_pow_char_pow (p:=p),pow_right_comm,←map_pow,hx]
end GeomCheb4

namespace GeomCheb4
open IsLocalRing
open ResearchSupport.Defs.Ramanujan.C3.FrobWork

theorem lift (k F : Type) [Field k] [Finite k] [Field F]
    [Algebra (RatFunc k) F] [FunctionField k F]
    (v : {V : ValuationSubring F // IsDiscreteValuationRing V})
    (A : ValuationSubring (AlgebraicClosure F))
    (ha : A.comap (algebraMap F (AlgebraicClosure F)) = v.val) :
    ∃ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      (∀ x, τ x ∈ A ↔ x ∈ A) ∧
      ∀ x ∈ A, A.valuation ((τ x) ^ Nat.card (ResidueField v.val) - x) < 1 := by
  classical
  have hp : (ringChar F).Prime := by
    rw [← Algebra.ringChar_eq (RatFunc k) F, ← Algebra.ringChar_eq k (RatFunc k)]
    exact (CharP.char_is_prime_or_zero k (ringChar k)).resolve_right
      (CharP.ringChar_ne_zero_of_finite k)
  let _ := residue_finite F k v
  let _ := Fintype.ofFinite (ResidueField v.val)
  let q := Nat.card (ResidueField v.val)
  have hq : q ≠ 0 := Nat.card_pos.ne'
  obtain ⟨φ, hφ, fix⟩ := make_phi (v:=v) (A:=A) ha hp
  obtain ⟨σ,hσ⟩ := by_compact A φ
    (simultaneous_all A φ (fun _ hx => (hx.map φ).ne_zero) fix (fraction_all A))
  have hmem (x : AlgebraicClosure F) : σ x ∈ A ↔ x ∈ A := by
    constructor
    · intro h
      by_contra hn
      have hx : x ≠ 0 := by rintro rfl; exact hn A.zero_mem
      have hi := A.inv_mem_nonunits_iff.mpr (Or.inr hn)
      let u : A := ⟨x⁻¹,(A.mem_or_inv_mem x).resolve_left hn⟩
      have hr : residue A u = 0 := (residue_eq_zero_iff _).mpr
        ((A.valuation_lt_one_iff u).mpr (A.mem_nonunits_iff.mp hi))
      obtain ⟨z,hz,he⟩ := hσ u
      have hu : IsUnit z := by
        refine isUnit_iff_exists_inv.mpr ⟨⟨σ x,h⟩,Subtype.ext ?_⟩
        change z.val * σ x = 1
        rw [hz,←map_mul,show u.val * x = 1 from inv_mul_cancel₀ hx,map_one]
      exact (residue_ne_zero_iff_isUnit z).mpr hu (by
        rw [he,hφ,hr,zero_pow hq])
    · intro h
      obtain ⟨z,hz,_⟩ := hσ ⟨x,h⟩
      exact (show z.val = σ x from hz) ▸ z.property
  have hinv (x : AlgebraicClosure F) : σ.symm x ∈ A ↔ x ∈ A := by
    simpa only [σ.apply_symm_apply] using (hmem (σ.symm x)).symm
  refine ⟨σ.symm, hinv, ?_⟩
  intro x hx
  let u : A := ⟨σ.symm x,(hinv x).mpr hx⟩
  obtain ⟨z,hz,he⟩ := hσ u
  have hzx : z.val = x := hz.trans (σ.apply_symm_apply x)
  have hz' : A.valuation ((u ^ q - z : A) : AlgebraicClosure F) < 1 := by
    rw [← A.valuation_lt_one_iff, ← residue_eq_zero_iff, map_sub, map_pow, he, hφ]
    exact sub_self _
  change A.valuation (σ.symm x ^ q - z.val) < 1 at hz'
  rwa [hzx] at hz'

theorem first (k F : Type) [Field k] [Finite k] [Field F]
    [Algebra (RatFunc k) F] [FunctionField k F]
    (v : {V : ValuationSubring F // IsDiscreteValuationRing V}) :
    let E := AlgebraicClosure F
    let above := fun T : ValuationSubring E => T.comap (algebraMap F E) = v.val
    let geom := fun (T : ValuationSubring E) (s : E ≃ₐ[F] E) =>
      (∀ x, s x ∈ T ↔ x ∈ T) ∧ ∀ x ∈ T, T.valuation ((s x) ^ Nat.card (ResidueField v.val) - x) < 1
    ∃ n : ℕ, 0 < n ∧ Nat.card (ResidueField v.val) = Nat.card k ^ n ∧
      (∃ T, above T) ∧ (∀ T, above T → ∃ s, geom T s) ∧
      ∀ s, (∃ T, above T ∧ geom T s) → ∀ x : E,
        (∃ r : ℕ, 0 < r ∧ x ^ (Nat.card k ^ r) = x) → (s x) ^ (Nat.card k ^ n) = x := by
  intro E above geom
  obtain ⟨n,hn,hv⟩ := size k F v
  refine ⟨n,hn,hv,above_exists v,lift k F v,?_⟩
  rintro s ⟨T,_,_,hg⟩ x hx
  rw [←hv]
  exact degree k F T s _ hg x hx
end GeomCheb4

namespace GeomCheb4
open MulAction

theorem surj_of_meets {H : Type} [Group H] [Finite H] (P : Submonoid H)
    (hmeet : ∀ g : H, ∃ a : H, a * g * a⁻¹ ∈ P) : ∀ g : H, g ∈ P := by
  classical
  let _ := Fintype.ofFinite H
  let S : Subgroup H := {
    __ := P
    inv_mem' := by
      intro g hg
      have hi : g⁻¹ = g ^ (orderOf g - 1) := by
        suffices g⁻¹ * g = g ^ (orderOf g - 1) * g from mul_right_cancel this
        rw [inv_mul_cancel,←pow_succ,Nat.sub_add_cancel (orderOf_pos g),pow_orderOf_eq_one]
      rw [hi]
      exact P.pow_mem hg _ }
  let X := H ⧸ S
  let _ := Fintype.ofFinite X
  let _ := fun g : H => Fintype.ofFinite (fixedBy X g)
  let Ω := orbitRel.Quotient H X
  let _ : Subsingleton Ω := (pretransitive_iff_subsingleton_quotient H X).mp
    (inferInstance : IsPretransitive H X)
  let _ : Unique Ω := uniqueOfSubsingleton (Quotient.mk'' (QuotientGroup.mk (1:H) : X))
  let _ := Fintype.ofFinite Ω
  have hp (g : H) : 1 ≤ Fintype.card (fixedBy X g) := by
    obtain ⟨a,ha⟩ := hmeet g
    apply Fintype.card_pos_iff.mpr
    refine ⟨⟨(QuotientGroup.mk a⁻¹ : X), ?_⟩⟩
    change (QuotientGroup.mk (g * a⁻¹) : H ⧸ S) = QuotientGroup.mk a⁻¹
    symm
    apply QuotientGroup.eq.mpr
    rw [inv_inv,←mul_assoc]
    exact ha
  have hc := sum_card_fixedBy_eq_card_orbits_mul_card_group H X
  have hω : Fintype.card Ω = 1 := Fintype.card_unique
  rw [hω,one_mul] at hc
  have hle : Fintype.card (fixedBy X (1 : H)) ≤ 1 := by
    by_contra! h
    have hl : (∑ _g : H, (1:ℕ)) < ∑ g : H, Fintype.card (fixedBy X g) :=
      Finset.sum_lt_sum (fun g _ => hp g) ⟨1,Finset.mem_univ _,h⟩
    rw [hc,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at hl
    exact (lt_irrefl _) hl
  let _ : Subsingleton (fixedBy X (1 : H)) := Fintype.card_le_one_iff_subsingleton.mp hle
  have sub (x y : X) : x = y :=
    congrArg Subtype.val (Subsingleton.elim
      (⟨x,one_smul H x⟩ : fixedBy X (1:H)) ⟨y,one_smul H y⟩)
  intro g
  have hh := QuotientGroup.eq.mp (sub (QuotientGroup.mk 1) (QuotientGroup.mk g))
  rw [inv_one,one_mul] at hh
  exact hh
end GeomCheb4

namespace GeomCheb4

theorem realize {G H : Type} [Group G] [Group H] [Finite H] (π : G →* H)
    (P : Submonoid G) (S : Set G) (hS : S ⊆ P)
    (hmeet : ∀ g : H, ∃ a : H, ∃ s ∈ S, π s = a * g * a⁻¹) (g : H) :
    ∃ s ∈ S, ∃ a ∈ P, π (a * s * a⁻¹) = g := by
  have hall : ∀ x : H, x ∈ P.map π := by
    apply surj_of_meets
    intro h
    obtain ⟨a,s,hs,he⟩ := hmeet h
    exact ⟨a,s,hS hs,he⟩
  obtain ⟨b,s,hs,he⟩ := hmeet g
  obtain ⟨a,ha,ea⟩ := hall b⁻¹
  refine ⟨s,hs,a,ha,?_⟩
  rw [map_mul,map_mul,map_inv,ea,he,inv_inv,mul_assoc b g,inv_mul_cancel_left,inv_mul_cancel_right]

end GeomCheb4

namespace GeomCheb4
open scoped Topology

theorem denseCrit {F : Type} [Field F]
    (P : Submonoid (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (S : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (hS : S ⊆ P)
    (hmeet : ∀ (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L]
      [IsGalois F L] [Algebra L (AlgebraicClosure F)] [IsScalarTower F L (AlgebraicClosure F)],
      ∀ g : L ≃ₐ[F] L, ∃ a : L ≃ₐ[F] L, ∃ s ∈ S,
        s.restrictNormal L = a * g * a⁻¹) :
    Dense {t | ∃ s ∈ S, ∃ a ∈ P, t = a * s * a⁻¹} := by
  classical
  let E := AlgebraicClosure F
  let G := E ≃ₐ[F] E
  intro σ
  rw [mem_closure_iff]
  intro U ho hσ
  let V := {t : G | σ * t ∈ U}
  have hv : V ∈ 𝓝 (1 : G) := (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
    (ho.mem_nhds (by simpa using hσ))
  obtain ⟨D,hfd,hn,hDV⟩ := (krullTopology_mem_nhds_one_iff_of_normal F E V).mp hv
  let L := separableClosure F D
  let ι : L →ₐ[F] E := D.val.comp L.val
  let _ : Algebra L E := ι.toAlgebra
  let _ : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq (fun x => (ι.commutes x).symm)
  let π : G →* (L ≃ₐ[F] L) := AlgEquiv.restrictNormalHom L
  have hm : ∀ g : L ≃ₐ[F] L, ∃ a : L ≃ₐ[F] L, ∃ s ∈ S,
      π s = a * g * a⁻¹ := hmeet L
  obtain ⟨s,hs,a,ha,he⟩ := realize π P S hS hm (π σ)
  let t := a * s * a⁻¹
  let u := σ⁻¹ * t
  have hu : π u = 1 := by
    rw [show u = σ⁻¹ * (a*s*a⁻¹) from rfl, map_mul, map_inv, he,inv_mul_cancel]
  have heq : u.toAlgHom.comp D.val = D.val := by
    apply IsPurelyInseparable.injective_restrictDomain L D F E
    apply AlgHom.ext
    intro x
    change u (algebraMap L E x) = algebraMap L E x
    rw [←u.restrictNormal_commutes L x]
    change algebraMap L E (π u x) = _
    rw [hu]; rfl
  have hd : u ∈ D.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    exact fun x hx => DFunLike.congr_fun heq ⟨x,hx⟩
  have h : σ * (σ⁻¹ * t) ∈ U := hDV hd
  rw [mul_inv_cancel_left] at h
  exact ⟨t,h,s,hs,a,ha,rfl⟩
end GeomCheb4

namespace GeomCheb4
open IsLocalRing

theorem restrictGeom {F L E : Type} [Field F] [Field L] [Field E] [Algebra F L]
    [Algebra F E] [Normal F L] [Algebra L E] [IsScalarTower F L E]
    (v : ValuationSubring F) (A : ValuationSubring E)
    (ha : A.comap (algebraMap F E) = v)
    (s : E ≃ₐ[F] E) (q : ℕ)
    (hst : ∀ x : E, s x ∈ A ↔ x ∈ A)
    (hg : ∀ x ∈ A, A.valuation ((s x) ^ q - x) < 1) :
    ∃ T : ValuationSubring L, T.comap (algebraMap F L) = v ∧
      (∀ x : L, s.restrictNormal L x ∈ T ↔ x ∈ T) ∧
      ∀ x ∈ T, T.valuation ((s.restrictNormal L x) ^ q - x) < 1 := by
  let j := algebraMap L E
  let T := A.comap j
  refine ⟨T,?_,?_,?_⟩
  · rw [←ha]
    ext x
    change j (algebraMap F L x) ∈ A ↔ algebraMap F E x ∈ A
    rw [IsScalarTower.algebraMap_apply F L E]
  · intro x
    change algebraMap L E (s.restrictNormal L x) ∈ A ↔ j x ∈ A
    rw [s.restrictNormal_commutes L]
    exact hst (j x)
  · intro x hx
    let u := (s.restrictNormal L x) ^ q - x
    have hu : A.valuation (j u) < 1 := by
      simp only [j, u, map_sub, map_pow, s.restrictNormal_commutes L]
      exact hg (j x) hx
    rw [←A.mem_nonunits_iff,A.mem_nonunits_iff_or] at hu
    rw [←T.mem_nonunits_iff,T.mem_nonunits_iff_or]
    rcases hu with h | h
    · exact Or.inl ((map_eq_zero_iff j j.injective).mp h)
    · right
      change j (u⁻¹) ∉ A
      rwa [map_inv₀]
end GeomCheb4

namespace GeomCheb4

set_option maxHeartbeats 1200000 in
theorem fullOfFinite : (by
  classical
  exact
    ∀ (k F : Type) [Field k] [Finite k] [Field F]
      [Algebra (RatFunc k) F] [FunctionField k F],
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let q := Nat.card k
    let size := fun v : P => Nat.card (IsLocalRing.ResidueField v.val)
    let above := fun (L : Type) [Field L] [Algebra F L]
      (v : P) (T : ValuationSubring L) =>
      T.comap (algebraMap F L) = v.val
    let stable := fun (L : Type) [Field L] [Algebra F L]
      (T : ValuationSubring L) (s : L ≃ₐ[F] L) =>
      (∀ x : L, s x ∈ T ↔ x ∈ T)
    let geom := fun (L : Type) [Field L] [Algebra F L]
      (v : P) (T : ValuationSubring L) (s : L ≃ₐ[F] L) =>
      stable L T s ∧ ∀ x ∈ T, T.valuation ((s x) ^ size v - x) < 1
    let E := AlgebraicClosure F
    let G := E ≃ₐ[F] E
    let isConstElt := fun x : E => ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x
    let deg := fun (s : G) (n : ℕ) =>
      ∀ x : E, isConstElt x → (s x) ^ (q ^ n) = x
    let isLift := fun (v : P) (s : G) =>
      ∃ T : ValuationSubring E, above E v T ∧ geom E v T s
    (∀ (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
      (g : L ≃ₐ[F] L) (B : Finset P) (N : ℕ),
      ∃ v : P, v ∉ B ∧ (∃ n : ℕ, N < n ∧ size v = q ^ n) ∧
        (∀ T : ValuationSubring L, above L v T →
          IsDiscreteValuationRing T ∧
          (∀ s : L ≃ₐ[F] L, stable L T s →
            (∀ x ∈ T, T.valuation (s x - x) < 1) → s = 1) ∧
          (∃ a : L ≃ₐ[F] L, ∀ s : L ≃ₐ[F] L,
            geom L v T s ↔ s = a * g * a⁻¹)) ∧
        (∀ s : L ≃ₐ[F] L,
          (∃ T : ValuationSubring L, above L v T ∧ geom L v T s) ↔
          ∃ a : L ≃ₐ[F] L, s = a * g * a⁻¹)) →
    (∀ v : P, ∃ n : ℕ, 0 < n ∧ size v = q ^ n ∧
      (∃ T : ValuationSubring E, above E v T) ∧
      (∀ T : ValuationSubring E, above E v T → ∃ s : G, geom E v T s) ∧
      (∀ s : G, isLift v s → deg s n)) ∧
    (∀ (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
      (g : L ≃ₐ[F] L) (B : Finset P) (N : ℕ),
      ∃ v : P, v ∉ B ∧ (∃ n : ℕ, N < n ∧ size v = q ^ n) ∧
        (∀ T : ValuationSubring L, above L v T →
          IsDiscreteValuationRing T ∧
          (∀ s : L ≃ₐ[F] L, stable L T s →
            (∀ x ∈ T, T.valuation (s x - x) < 1) → s = 1) ∧
          (∃ a : L ≃ₐ[F] L, ∀ s : L ≃ₐ[F] L,
            geom L v T s ↔ s = a * g * a⁻¹)) ∧
        (∀ s : L ≃ₐ[F] L,
          (∃ T : ValuationSubring L, above L v T ∧ geom L v T s) ↔
          ∃ a : L ≃ₐ[F] L, s = a * g * a⁻¹)) ∧
    (∀ (B : Finset P) (N : ℕ) (fr : P → G), (∀ v, isLift v (fr v)) →
      Dense {s : G | ∃ v : P, v ∉ B ∧ (∃ n : ℕ, N < n ∧ size v = q ^ n) ∧
        ∃ a : G, (∃ j : ℕ, deg a j) ∧ s = a * fr v * a⁻¹})) := by
  classical
  intro k F _ _ _ _ _ P q size above stable geom E G isConstElt deg isLift hfin
  have hlocal := GeomCheb4.first k F
  refine ⟨hlocal,hfin,?_⟩
  intro B N fr hfr
  let W : Submonoid G := {
    carrier := {a : G | ∃ j : ℕ, deg a j}
    one_mem' := by
      refine ⟨0,fun x _ => ?_⟩
      change x ^ (q ^ 0) = x
      rw [pow_zero,pow_one]
    mul_mem' := by
      rintro a b ⟨n,hn⟩ ⟨m,hm⟩
      refine ⟨n+m,fun x hx => ?_⟩
      have hx' : isConstElt (b x) := by
        obtain ⟨u,hu,hux⟩ := hx
        exact ⟨u,hu,by rw [←map_pow,hux]⟩
      change (a (b x)) ^ (q ^ (n+m)) = x
      rw [pow_add,pow_mul,hn _ hx',hm _ hx] }
  let S : Set G := {s | ∃ v : P, v ∉ B ∧ (∃ n : ℕ, N < n ∧ size v = q ^ n) ∧ s = fr v}
  have hS : S ⊆ (W : Set G) := by
    rintro _ ⟨v,_,_,rfl⟩
    obtain ⟨n,_,_,_,_,hdeg⟩ := hlocal v
    exact ⟨n,hdeg _ (hfr v)⟩
  have hd : Dense {t : G | ∃ s ∈ S, ∃ a ∈ W, t = a * s * a⁻¹} := by
    apply GeomCheb4.denseCrit W S hS
    intro L _ _ _ _ _ _ g
    obtain ⟨v,hv,hn,_,hc⟩ := hfin L g B N
    obtain ⟨T,ht,hs,hg⟩ := hfr v
    obtain ⟨a,ha⟩ := (hc ((fr v).restrictNormal L)).mp
      (GeomCheb4.restrictGeom (L:=L) v.val T ht (fr v) (size v) hs hg)
    exact ⟨a,fr v,⟨v,hv,hn,rfl⟩,ha⟩
  apply hd.mono
  rintro t ⟨s,⟨v,hv,hn,rfl⟩,a,ha,rfl⟩
  exact ⟨v,hv,hn,a,ha,rfl⟩
end GeomCheb4

namespace GeomCheb4
open IsLocalRing IsDedekindDomain
variable {K R : Type} [Field K] [CommRing R] [IsDomain R] [Algebra R K]
  (A : ValuationSubring K) (h : ∀ x : R, algebraMap R K x ∈ A)

noncomputable def reduce : R →+* ResidueField A :=
  (residue A).comp ((algebraMap R K).codRestrict A h)

noncomputable def center : Ideal R := RingHom.ker (reduce A h)

theorem mem_center (x : R) :
    x ∈ center A h ↔ algebraMap R K x ∈ A.nonunits := by
  change residue A (⟨algebraMap R K x, h x⟩ : A) = 0 ↔ _
  rw [residue_eq_zero_iff, A.valuation_lt_one_iff,A.mem_nonunits_iff]

theorem inv_mem_of_not_mem {x : R} (hx : x ∉ center A h) : (algebraMap R K x)⁻¹ ∈ A := by
  rw [mem_center,A.mem_nonunits_iff_or] at hx
  exact not_not.mp (fun hi => hx (Or.inr hi))

variable [IsFractionRing R K]

theorem center_ne_bot (ha : A ≠ ⊤) : center A h ≠ ⊥ := by
  intro heq
  apply ha
  apply top_unique
  intro z _
  obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective R z
  rw [div_eq_mul_inv]
  exact mul_mem (h x) (inv_mem_of_not_mem A h (x:=y) (by rw [heq,Ideal.mem_bot]; exact mem_nonZeroDivisors_iff_ne_zero.mp hy))

variable [IsDedekindDomain R]

noncomputable def point (ha : A ≠ ⊤) : HeightOneSpectrum R :=
  ⟨center A h, RingHom.ker_isPrime _, center_ne_bot A h ha⟩

theorem center_spec (ha : A ≠ ⊤) :
    (point A h ha).valuationSubringAtPrime K = A := by
  apply ValuationSubring.eq_of_le_of_ne_top _ _ ha
  rintro z ⟨a,s,hs,rfl⟩
  exact mul_mem (h a) (inv_mem_of_not_mem A h (x:=s) hs)

include h in
theorem isDVR (ha : A ≠ ⊤) : IsDiscreteValuationRing A := by
  rw [←center_spec A h ha]
  let v := point A h ha
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R v.ne_bot
    (v.valuationSubringAtPrime K)

theorem center_inj (ha : A ≠ ⊤) (B : ValuationSubring K)
    (h' : ∀ x : R, algebraMap R K x ∈ B) (hb : B ≠ ⊤)
    (he : center A h = center B h') : A = B := by
  have hp : point A h ha = point B h' hb := by ext x; exact Iff.of_eq (congrArg (x ∈ ·) he)
  rw [←center_spec A h ha,←center_spec B h' hb,hp]

end GeomCheb4

namespace GeomCheb4
open scoped Pointwise
variable {A K R L : Type} [CommRing A] [CommRing R] [Field K] [Field L]
  [Algebra A K] [Algebra R L] [IsFractionRing A K] [IsFractionRing R L]
  [Algebra A R] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A R L]
  [IsIntegrallyClosed A] [IsIntegralClosure R A L] [IsDomain R] [IsDedekindDomain R]
  [FiniteDimensional K L] [IsGalois K L]

theorem orbit (T U : ValuationSubring L) (hT : ∀ x : R, algebraMap R L x ∈ T)
    (hU : ∀ x : R, algebraMap R L x ∈ U) (ht : T ≠ ⊤) (hu : U ≠ ⊤)
    (he : (center T hT).under A = (center U hU).under A) :
    ∃ σ : L ≃ₐ[K] L, ∀ x : L, σ x ∈ U ↔ x ∈ T := by
  let : Algebra.IsInvariant A R (R ≃ₐ[A] R) := Algebra.isInvariant_of_isGalois' A K L R
  let : Finite (R ≃ₐ[A] R) := Finite.of_surjective (galRestrict A K L R) (galRestrict A K L R).surjective
  let : (center T hT).IsPrime := RingHom.ker_isPrime _
  let : (center U hU).IsPrime := RingHom.ker_isPrime _
  obtain ⟨s,hs⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A R (R ≃ₐ[A] R) (center T hT) (center U hU) he
  let σ := (galRestrict A K L R).symm s
  have e (x : R) : σ (algebraMap R L x) = algebraMap R L (s x) :=
    galRestrict_symm_algebraMap_apply (A:=A) (L:=L) (K:=K) s x
  let V := U.comap σ.toRingEquiv.toRingHom
  have hv : V ≠ ⊤ := by
    intro h
    apply hu
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := σ.surjective y
    change x ∈ V
    rw [h]
    trivial
  have hV (x : R) : algebraMap R L x ∈ V := by
    change σ (algebraMap R L x) ∈ U
    rw [e]
    exact hU _
  have ev : center V hV = center T hT := by
    ext x
    have eq : algebraMap R L x ∈ V.nonunits ↔ algebraMap R L (s x) ∈ U.nonunits := by
      rw [←e, V.mem_nonunits_iff_or,U.mem_nonunits_iff_or, map_eq_zero_iff σ σ.injective,←map_inv₀ σ]
      rfl
    rw [mem_center, eq, ←mem_center U hU, hs]
    change s • x ∈ s • center T hT ↔ _
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,inv_smul_smul]
  have hh := center_inj V hV hv T hT ht ev
  refine ⟨σ, fun x => ?_⟩
  change x ∈ V ↔ _
  rw [hh]

end GeomCheb4

namespace GeomCheb4

variable {F L : Type} [Field F] [Field L] [Algebra F L]
    (v : ValuationSubring F) (T : ValuationSubring L)
    (h : T.comap (algebraMap F L) = v)

include h in
theorem not_top [IsDiscreteValuationRing v] : T ≠ ⊤ := by
  intro ht
  have hv : v = ⊤ := by
    rw [← h,ht]
    ext x
    exact iff_of_true (ValuationSubring.mem_top _) (ValuationSubring.mem_top _)
  clear h
  subst v
  exact IsDiscreteValuationRing.not_isField (⊤ : ValuationSubring F) (Field.toIsField (⊤ : ValuationSubring F))

include h in
theorem contains_closure [Algebra v L] [IsScalarTower v F L] :
    ∀ y : integralClosure v L, algebraMap (integralClosure v L) L y ∈ T := by
  have hm (x : v) : algebraMap v L x ∈ T := by
    rw [IsScalarTower.algebraMap_apply v F L, ←ValuationSubring.mem_comap,h]
    exact x.property
  let : Algebra v T := ((algebraMap v L).codRestrict T hm).toAlgebra
  let : IsScalarTower v T L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro y
  have hy : IsIntegral v y.val := y.property
  obtain ⟨x,hx⟩ := (isIntegrallyClosed_iff L).mp (inferInstance : IsIntegrallyClosed T)
    (hy.tower_top : IsIntegral T y.val)
  change y.val ∈ T
  rw [← hx]
  exact x.property

include h in
theorem extend [IsDiscreteValuationRing v] [FiniteDimensional F L] [IsGalois F L]
    (U : ValuationSubring L) (hu : U.comap (algebraMap F L) = v) :
    IsDiscreteValuationRing T ∧ ∃ σ : L ≃ₐ[F] L, ∀ x : L, σ x ∈ U ↔ x ∈ T := by
  let : Algebra v L := ((algebraMap F L).comp (algebraMap v F)).toAlgebra
  let : IsScalarTower v F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let R := integralClosure v L
  let : IsFractionRing R L := integralClosure.isFractionRing_of_finite_extension F L
  let : IsDedekindDomain R := integralClosure.isDedekindDomain v F L
  have hT := contains_closure v T h
  have hU := contains_closure v U hu
  have nt := not_top v T h
  have nu := not_top v U hu
  refine ⟨isDVR T hT nt, orbit (A:=v) T U hT hU nt nu ?_⟩
  ext y
  change algebraMap v (integralClosure v L) y ∈ center T hT ↔
    algebraMap v (integralClosure v L) y ∈ center U hU
  rw [mem_center,mem_center,← IsScalarTower.algebraMap_apply, T.mem_nonunits_iff_or,
    U.mem_nonunits_iff_or, IsScalarTower.algebraMap_apply v F L, ←map_inv₀ (algebraMap F L)]
  simp only [←ValuationSubring.mem_comap (f:=algebraMap F L),h,hu]

end GeomCheb4

namespace GeomCheb4

open Polynomial Filter

theorem almost {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    (hfin : ∀ x : F, ∀ᶠ v : {v : ValuationSubring F // IsDiscreteValuationRing v}
      in Filter.cofinite, x ∈ v.val)
    (z : L) :
    ∀ᶠ v : {v : ValuationSubring F // IsDiscreteValuationRing v} in Filter.cofinite,
      ∀ W : ValuationSubring L,
        W.comap (algebraMap F L) = v.val → z ∈ W := by
  classical
  have hi : IsIntegral F z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  obtain ⟨f, hf, hz⟩ := hi
  have hall : ∀ᶠ v : {v : ValuationSubring F // IsDiscreteValuationRing v}
      in Filter.cofinite, ∀ n ∈ f.support, f.coeff n ∈ v.val :=
    (Filter.eventually_all_finset f.support).mpr fun n _ => hfin (f.coeff n)
  refine hall.mono ?_
  intro v hv W hw
  have hl : f.map (algebraMap F L) ∈
      Polynomial.lifts (algebraMap W L) := by
    apply (Polynomial.lifts_iff_coeff_lifts _).mpr
    intro n
    rw [Polynomial.coeff_map]
    have hm : algebraMap F L (f.coeff n) ∈ W := by
      rw [← ValuationSubring.mem_comap, hw]
      by_cases hn : n ∈ f.support
      · exact hv n hn
      · rw [Polynomial.notMem_support_iff.mp hn]
        exact v.val.zero_mem
    exact ⟨⟨_, hm⟩, rfl⟩
  obtain ⟨q, he, _, hq⟩ := Polynomial.lifts_and_degree_eq_and_monic hl (hf.map _)
  apply W.mem_of_valuation_le_one
  apply (ValuationRing.integers W L).isIntegral_iff_v_le_one.mp
  refine ⟨q, hq, ?_⟩
  rw [← Polynomial.eval_map, he, Polynomial.eval_map]
  exact hz


theorem inject_outside {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    (hfin : ∀ x : F, ∀ᶠ v : {v : ValuationSubring F // IsDiscreteValuationRing v}
      in Filter.cofinite, x ∈ v.val) :
    ∀ᶠ v : {v : ValuationSubring F // IsDiscreteValuationRing v} in Filter.cofinite,
      ∀ s t : L ≃ₐ[F] L, ∀ T : ValuationSubring L, T.comap (algebraMap F L) = v.val →
        (∀ x ∈ T, T.valuation (s x - t x) < 1) → s = t := by
  classical
  apply Filter.eventually_all.mpr
  intro s
  apply Filter.eventually_all.mpr
  intro t
  by_cases h : s = t
  · exact Filter.Eventually.of_forall fun _ _ _ _ => h
  obtain ⟨x,hx⟩ : ∃ x, s x ≠ t x := by
    by_contra! he
    exact h (AlgEquiv.ext he)
  filter_upwards [almost hfin x, almost hfin (s x - t x)⁻¹] with v hy hz
  intro T ht hw
  have hbad := hw x (hy T ht)
  rw [←T.mem_nonunits_iff,T.mem_nonunits_iff_or] at hbad
  exact (hbad.resolve_left (sub_ne_zero.mpr hx) (hz T ht)).elim

end GeomCheb4

namespace GeomCheb4
variable {F L : Type} [Field F] [Field L] [Algebra F L]

theorem transport (T U : ValuationSubring L) (a g : L ≃ₐ[F] L) (q : ℕ)
    (ha : ∀ x, a x ∈ U ↔ x ∈ T)
    (hg : (∀ x, g x ∈ T ↔ x ∈ T) ∧ ∀ x ∈ T, T.valuation ((g x) ^ q - x) < 1) :
    (∀ x, (a*g*a⁻¹) x ∈ U ↔ x ∈ U) ∧ ∀ x ∈ U, U.valuation (((a*g*a⁻¹) x) ^ q - x) < 1 := by
  have he (y : L) : (a*g*a⁻¹) (a y) = a (g y) := by
    change a (g (a.symm (a y))) = _
    rw [a.symm_apply_apply]
  constructor
  · intro x
    obtain ⟨y,rfl⟩ := a.surjective x
    rw [he,ha,ha,hg.1]
  · intro x hx
    obtain ⟨y,rfl⟩ := a.surjective x
    rw [he,←map_pow, ←map_sub, ←U.mem_nonunits_iff, U.mem_nonunits_iff_or,
      map_eq_zero_iff a a.injective, ←map_inv₀ a, ha, ←T.mem_nonunits_iff_or, T.mem_nonunits_iff]
    exact hg.2 y ((ha _).mp hx)

theorem uniqueAt (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F]
    (T : ValuationSubring L) (s t : L ≃ₐ[F] L) (n : ℕ)
    (hs : ∀ x ∈ T, T.valuation ((s x) ^ (Nat.card k ^ n) - x) < 1)
    (ht : ∀ x ∈ T, T.valuation ((t x) ^ (Nat.card k ^ n) - x) < 1) :
    ∀ x ∈ T, T.valuation (s x - t x) < 1 := by
  classical
  let _ := Fintype.ofFinite k
  let p := ringChar k
  have hp : p = ringChar L := by
    dsimp [p]
    rw [←Algebra.ringChar_eq F L, ←Algebra.ringChar_eq (RatFunc k) F,
      ←Algebra.ringChar_eq k (RatFunc k)]
  haveI : CharP L p := hp.symm ▸ ringChar.charP _
  obtain ⟨d,hd,hc⟩ := FiniteField.card k p
  haveI : Fact p.Prime := ⟨hd⟩
  intro x hx
  have h := T.valuation.map_sub_lt (hs x hx) (ht x hx)
  have cancel (u v : L) : (u-x)-(v-x) = u-v := by abel
  rw [cancel,Nat.card_eq_fintype_card,hc,←pow_mul,←sub_pow_char_pow (p:=p),
      map_pow] at h
  by_contra! H
  exact (not_lt_of_ge (one_le_pow₀ H)) h

end GeomCheb4

namespace GeomCheb4

set_option maxHeartbeats 1700000 in
theorem fullOfLarge : (by
  classical
  exact
    ∀ (k F : Type) [Field k] [Finite k] [Field F]
      [Algebra (RatFunc k) F] [FunctionField k F],
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let q := Nat.card k
    let size := fun v : P => Nat.card (IsLocalRing.ResidueField v.val)
    let above := fun (L : Type) [Field L] [Algebra F L]
      (v : P) (T : ValuationSubring L) =>
      T.comap (algebraMap F L) = v.val
    let stable := fun (L : Type) [Field L] [Algebra F L]
      (T : ValuationSubring L) (s : L ≃ₐ[F] L) =>
      (∀ x : L, s x ∈ T ↔ x ∈ T)
    let geom := fun (L : Type) [Field L] [Algebra F L]
      (v : P) (T : ValuationSubring L) (s : L ≃ₐ[F] L) =>
      stable L T s ∧ ∀ x ∈ T, T.valuation ((s x) ^ size v - x) < 1
    let E := AlgebraicClosure F
    let G := E ≃ₐ[F] E
    let isConstElt := fun x : E => ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x
    let deg := fun (s : G) (n : ℕ) =>
      ∀ x : E, isConstElt x → (s x) ^ (q ^ n) = x
    let isLift := fun (v : P) (s : G) =>
      ∃ T : ValuationSubring E, above E v T ∧ geom E v T s
    (∀ x : F, ∀ᶠ v : P in Filter.cofinite, x ∈ v.val) →
    (∀ (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
      (g : L ≃ₐ[F] L) (M : ℕ),
      ∃ v : P, M < size v ∧ ∃ T : ValuationSubring L, above L v T ∧ geom L v T g) →
    (∀ v : P, ∃ n : ℕ, 0 < n ∧ size v = q ^ n ∧
      (∃ T : ValuationSubring E, above E v T) ∧
      (∀ T : ValuationSubring E, above E v T → ∃ s : G, geom E v T s) ∧
      (∀ s : G, isLift v s → deg s n)) ∧
    (∀ (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
      (g : L ≃ₐ[F] L) (B : Finset P) (N : ℕ),
      ∃ v : P, v ∉ B ∧ (∃ n : ℕ, N < n ∧ size v = q ^ n) ∧
        (∀ T : ValuationSubring L, above L v T →
          IsDiscreteValuationRing T ∧
          (∀ s : L ≃ₐ[F] L, stable L T s →
            (∀ x ∈ T, T.valuation (s x - x) < 1) → s = 1) ∧
          (∃ a : L ≃ₐ[F] L, ∀ s : L ≃ₐ[F] L,
            geom L v T s ↔ s = a * g * a⁻¹)) ∧
        (∀ s : L ≃ₐ[F] L,
          (∃ T : ValuationSubring L, above L v T ∧ geom L v T s) ↔
          ∃ a : L ≃ₐ[F] L, s = a * g * a⁻¹)) ∧
    (∀ (B : Finset P) (N : ℕ) (fr : P → G), (∀ v, isLift v (fr v)) →
      Dense {s : G | ∃ v : P, v ∉ B ∧ (∃ n : ℕ, N < n ∧ size v = q ^ n) ∧
        ∃ a : G, (∃ j : ℕ, deg a j) ∧ s = a * fr v * a⁻¹})) := by
  classical
  intro k F _ _ _ _ _ P q size above stable geom E G isConstElt deg isLift hfin hw
  apply fullOfFinite k F
  intro L _ _ _ _ g B N
  have sep := Filter.eventually_cofinite.mp (inject_outside (L:=L) hfin)
  let C := B ∪ sep.toFinset
  have hq : 1 ≤ q := Nat.card_pos
  obtain ⟨v, hv, T, ht, hg⟩ := hw L g (max (q^N) (C.sup size))
  have avoid : v ∉ C := by
    intro h
    exact (not_lt_of_ge (Finset.le_sup (f:=size) h)) (lt_of_le_of_lt (le_max_right _ _) hv)
  have hb : v ∉ B := fun hh => avoid (Finset.mem_union.mpr (Or.inl hh))
  have hs : ∀ s t : L ≃ₐ[F] L, ∀ U : ValuationSubring L, U.comap (algebraMap F L) = v.val →
        (∀ x ∈ U, U.valuation (s x - t x) < 1) → s = t := by
    by_contra hn
    exact avoid (Finset.mem_union.mpr (Or.inr (sep.mem_toFinset.mpr hn)))
  obtain ⟨n,_,hn⟩ := GeomCheb4.size k F v
  have he : size v = Nat.card k ^ n := hn
  have hn' : N < n := by
    by_contra! h
    have hall : size v ≤ q^N := he.le.trans (pow_le_pow_right₀ hq h)
    exact not_lt_of_ge hall (lt_of_le_of_lt (le_max_left _ _) hv)
  have hi := v.property
  have allU (U : ValuationSubring L) (hu : above L v U) :
      IsDiscreteValuationRing U ∧
      ∃ a : L ≃ₐ[F] L, ∀ s : L ≃ₐ[F] L, geom L v U s ↔ s = a * g * a⁻¹ := by
    obtain ⟨hd, a,ha⟩ := extend v.val U hu T ht
    have ha' (x : L) : a⁻¹ x ∈ U ↔ x ∈ T := by
      rw [←ha]
      change a (a.symm x) ∈ T ↔ x ∈ T
      rw [a.apply_symm_apply]
    have hg' : geom L v U (a⁻¹ * g * (a⁻¹)⁻¹) := transport T U a⁻¹ g (size v) ha' hg
    refine ⟨hd, a⁻¹, fun s => ⟨fun hs' => ?_, fun h => h.symm ▸ hg'⟩⟩
    apply hs _ _ U hu
    apply uniqueAt k U _ _ n
    · rw [←he]; exact hs'.2
    · rw [←he]; exact hg'.2
  refine ⟨v,hb,⟨n,hn',he⟩,?_,?_⟩
  · intro U hu
    obtain ⟨hd,ha⟩ := allU U hu
    exact ⟨hd,fun s _ hi' => hs s 1 U hu hi',ha⟩
  · intro s
    constructor
    · rintro ⟨U,hu,hw'⟩
      obtain ⟨_,a,ha⟩ := allU U hu
      exact ⟨a,(ha s).mp hw'⟩
    · rintro ⟨a,rfl⟩
      let V := T.comap a.symm.toRingEquiv.toRingHom
      have hav (x : L) : a x ∈ V ↔ x ∈ T := by
        change a.symm (a x) ∈ T ↔ _
        rw [a.symm_apply_apply]
      refine ⟨V,?_,transport T V a g (size v) hav hg⟩
      change V.comap (algebraMap F L) = v.val
      change T.comap (algebraMap F L) = v.val at ht
      rw [←ht]
      ext x
      change a.symm (algebraMap F L x) ∈ T ↔ algebraMap F L x ∈ T
      rw [a.symm.commutes]
end GeomCheb4

namespace GeomCheb4
open IsLocalRing

def HasLarge (K : Type) [Field K] : Prop :=
  ∀ (M : Type) [Field M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    (g : M ≃ₐ[K] M) (N : ℕ),
    ∃ v : {V : ValuationSubring K // IsDiscreteValuationRing V}, N < Nat.card (ResidueField v.val) ∧
    ∃ T : ValuationSubring M, T.comap (algebraMap K M) = v.val ∧
      (∀ x, g x ∈ T ↔ x ∈ T) ∧ ∀ x ∈ T,
        T.valuation ((g x) ^ Nat.card (ResidueField v.val) - x) < 1

end GeomCheb4

namespace GeomCheb4

open IsDedekindDomain

theorem base_point (k : Type) [Field k] [Finite k] (p : Polynomial k)
    (hp : Irreducible p) :
    ∃ v : ValuationSubring (RatFunc k), IsDiscreteValuationRing v ∧
      Nat.card (IsLocalRing.ResidueField v) = Nat.card k ^ p.natDegree ∧
      (∀ f : Polynomial k, algebraMap (Polynomial k) (RatFunc k) f ∈ v) ∧
      (∀ f : Polynomial k, algebraMap (Polynomial k) (RatFunc k) f ∈ v.nonunits ↔ p ∣ f) := by
  classical
  let I : Ideal (Polynomial k) := Ideal.span {p}
  have : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp
  have hI : I ≠ ⊥ := fun h => hp.ne_zero (Ideal.span_singleton_eq_bot.mp h)
  let P : HeightOneSpectrum (Polynomial k) := ⟨I, inferInstance, hI⟩
  let v := P.valuationSubringAtPrime (RatFunc k)
  have : IsLocalization I.primeCompl v :=
    Localization.subalgebra.isLocalization_ofField (RatFunc k) P.asIdeal.primeCompl
      P.asIdeal.primeCompl_le_nonZeroDivisors
  refine ⟨v, IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    (Polynomial k) hI v, ?_, ?_, ?_⟩
  · let e := IsLocalization.algEquiv I.primeCompl v (Localization.AtPrime I)
    calc
      Nat.card (IsLocalRing.ResidueField v) = Nat.card I.ResidueField :=
        Nat.card_congr (IsLocalRing.ResidueField.mapEquiv e.toRingEquiv).toEquiv
      _ = Nat.card (AdjoinRoot p) :=
        (Nat.card_congr (Equiv.ofBijective _ I.bijective_algebraMap_quotient_residueField)).symm
      _ = Nat.card (Fin p.natDegree → k) :=
        Nat.card_congr (AdjoinRoot.powerBasisAux hp.ne_zero).equivFun.toEquiv
      _ = Nat.card k ^ p.natDegree := by
        have hn : Nat.card (Fin p.natDegree) = p.natDegree := by
          rw [Nat.card_eq_fintype_card, Fintype.card_fin]
        rw [Nat.card_fun, hn]
  · intro f
    exact (algebraMap (Polynomial k) v f).property
  · intro f
    change ((algebraMap (Polynomial k) v f : v) : RatFunc k) ∈ v.nonunits ↔ p ∣ f
    rw [ValuationSubring.coe_mem_nonunits_iff,
      IsLocalization.AtPrime.to_map_mem_maximal_iff v I f]
    exact Ideal.mem_span_singleton

end GeomCheb4

open scoped Polynomial

namespace GeomCheb4

theorem base_restrict {k M : Type} [Field k] [Field M] [Algebra (RatFunc k) M]
    (T : ValuationSubring M) (v : ValuationSubring (RatFunc k))
    (hT : T.comap (algebraMap (RatFunc k) M) = v) :
    ∀ x : RatFunc k, algebraMap (RatFunc k) M x ∈ T.nonunits ↔ x ∈ v.nonunits := by
  subst v
  intro x
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem base_bounds {k M : Type} [Field k] [Field M] [Algebra (RatFunc k) M]
    (p : k[X]) (hp : Irreducible p) (T : ValuationSubring M)
    (h : ∀ f : k[X], algebraMap (RatFunc k) M (algebraMap k[X] (RatFunc k) f) ∈ T)
    (hu : ∀ f : k[X], algebraMap (RatFunc k) M (algebraMap k[X] (RatFunc k) f) ∈
      T.nonunits ↔ p ∣ f) :
    (∀ z : RatFunc k, T.valuation (algebraMap (RatFunc k) M z) < 1 →
      T.valuation (algebraMap (RatFunc k) M z) ≤
        T.valuation (algebraMap (RatFunc k) M (algebraMap k[X] (RatFunc k) p))) ∧
    ∀ (e : ℕ) (f : k[X]), T.valuation (algebraMap (RatFunc k) M
      (algebraMap k[X] (RatFunc k) f)) ≤
        (T.valuation (algebraMap (RatFunc k) M (algebraMap k[X] (RatFunc k) p))) ^ e →
      p ^ e ∣ f := by
  let A := (algebraMap (RatFunc k) M).comp (algebraMap k[X] (RatFunc k))
  have hle (f : k[X]) : T.valuation (A f) ≤ 1 :=
    (T.valuation_le_one_iff _).mpr (h f)
  have hlt (f : k[X]) : T.valuation (A f) < 1 ↔ p ∣ f :=
    T.mem_nonunits_iff.symm.trans (hu f)
  constructor
  · intro z hz
    have he : algebraMap (RatFunc k) M z * A z.denom = A z.num := by
      rw [RingHom.comp_apply, RingHom.comp_apply, ← map_mul]
      exact congrArg (algebraMap (RatFunc k) M)
        ((eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero z))).mp
          (RatFunc.num_div_denom z).symm)
    have hn : p ∣ z.num := by
      apply (hlt _).mp
      rw [← he, map_mul]
      exact (mul_le_of_le_one_right zero_le (hle _)).trans_lt hz
    have hd : T.valuation (A z.denom) = 1 := by
      refine le_antisymm (hle _) (le_of_not_gt fun hden => ?_)
      exact hp.not_isUnit ((RatFunc.isCoprime_num_denom z).isUnit_of_dvd' hn
        ((hlt _).mp hden))
    have hz' : T.valuation (algebraMap (RatFunc k) M z) = T.valuation (A z.num) := by
      rw [← he, map_mul, hd, mul_one]
    obtain ⟨g, hg⟩ := hn
    rw [hz', hg, map_mul, map_mul]
    exact mul_le_of_le_one_right zero_le (hle g)
  · have hpos : 0 < T.valuation (A p) :=
      T.valuation.pos_iff.mpr ((map_ne_zero (algebraMap (RatFunc k) M)).mpr
        (RatFunc.algebraMap_ne_zero hp.ne_zero))
    have hsmall := (hlt p).mpr (dvd_refl p)
    intro e
    induction e with
    | zero => intro f _; rw [pow_zero]; exact one_dvd f
    | succ e ih =>
      intro f hf
      change T.valuation (A f) ≤ T.valuation (A p) ^ (e + 1) at hf
      obtain ⟨g, rfl⟩ := (hlt f).mp
        (hf.trans_lt (pow_lt_one₀ hpos.le hsmall (Nat.succ_ne_zero _)))
      rw [map_mul, map_mul, pow_succ'] at hf
      rw [pow_succ']
      exact mul_dvd_mul_left p (ih g (le_of_mul_le_mul_left hf hpos))

end GeomCheb4

namespace GeomCheb4

theorem ram_bound {K M : Type} [Field K] [Field M] [Algebra K M]
    [FiniteDimensional K M] (T : ValuationSubring M) (u : K)
    (hu : ∀ z : K, T.valuation (algebraMap K M z) < 1 →
      T.valuation (algebraMap K M z) ≤ T.valuation (algebraMap K M u))
    (x : M) (hx : T.valuation x < 1) :
    (T.valuation x) ^ Module.finrank K M ≤ T.valuation (algebraMap K M u) := by
  obtain ⟨n, z, hn, hd, he⟩ :=
    T.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := K) x)
  have h0 : 0 ≤ T.valuation x := zero_le
  calc
    (T.valuation x) ^ Module.finrank K M ≤ (T.valuation x) ^ n :=
      pow_le_pow_of_le_one h0 hx.le (hd.trans (minpoly.natDegree_le x))
    _ = T.valuation (algebraMap K M z) := he
    _ ≤ T.valuation (algebraMap K M u) := hu z (by
      rw [← he]
      exact pow_lt_one₀ h0 hx hn.ne')

end GeomCheb4

namespace GeomCheb4

private theorem changeBase {K L E : Type} [Field K] [Field L] [Field E]
    [Algebra L E] [FiniteDimensional L E] [Algebra.IsSeparable L E]
    (e : K ≃+* L) :
    ∃ a : Algebra K E, letI := a;
      FiniteDimensional K E ∧ Algebra.IsSeparable K E := by
  let f := (algebraMap L E).comp e.toRingHom
  letI : Algebra K E := f.toAlgebra
  have h (y : L) : algebraMap K E (e.symm y) = algebraMap L E y := by
    change algebraMap L E (e (e.symm y)) = _
    rw [e.apply_symm_apply]
  refine ⟨f.toAlgebra, ?_, ?_⟩
  · have hs (y : L) (z : E) : e.symm y • z = y • z := by
      rw [Algebra.smul_def, Algebra.smul_def, h]
    exact ((Module.finBasis L E).mapCoeffs e.symm hs).finiteDimensional_of_finite
  · apply Algebra.IsSeparable.of_equiv_equiv e.symm (RingEquiv.refl E)
    exact RingHom.ext h

theorem separating_parameter (k F : Type) [Field k] [Finite k] [Field F]
    [Algebra (RatFunc k) F] [FunctionField k F] :
    ∃ a : Algebra (RatFunc k) F, letI := a;
      FiniteDimensional (RatFunc k) F ∧ Algebra.IsSeparable (RatFunc k) F := by
  classical
  letI : Algebra k F :=
    ((algebraMap (RatFunc k) F).comp (algebraMap k (RatFunc k))).toAlgebra
  have : IsScalarTower k (RatFunc k) F :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.EssFiniteType (Polynomial k) (RatFunc k) :=
    Algebra.EssFiniteType.of_isLocalization (RatFunc k) (nonZeroDivisors (Polynomial k))
  have : Algebra.EssFiniteType k (RatFunc k) :=
    Algebra.EssFiniteType.comp k (Polynomial k) (RatFunc k)
  have : Algebra.EssFiniteType k F :=
    Algebra.EssFiniteType.comp k (RatFunc k) F
  obtain ⟨s, hs, hsep⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_perfectField k F
  have ht : Transcendental k (algebraMap (RatFunc k) F RatFunc.X) :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc k) F).injective).mpr
      RatFunc.transcendental_X
  obtain ⟨y⟩ := hs.nonempty_iff_transcendental.mpr ⟨_, ht⟩
  have hy : Transcendental k (y.val : F) := hs.1.transcendental y
  have hfin : FiniteDimensional (IntermediateField.adjoin k ({y.val} : Set F)) F :=
    FunctionField.finiteDimensional_of_adjoin_transcendental hy
  have he : (s : Set F) = {y.val} := by
    ext z
    constructor
    · intro hz
      have hzy : (⟨z, hz⟩ : s) = y := by
        by_contra hn
        have htr := hs.1.transcendental_adjoin
          (s := ({y} : Set s)) (i := (⟨z, hz⟩ : s)) (by simpa using hn)
        rw [Set.image_singleton] at htr
        exact htr (IntermediateField.isAlgebraic_adjoin_iff.mp
          (Algebra.IsAlgebraic.isAlgebraic (R := IntermediateField.adjoin k
            ({y.val} : Set F)) z))
      exact Set.mem_singleton_iff.mpr (congrArg Subtype.val hzy)
    · intro hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact y.property
  rw [he] at hsep
  exact changeBase (E := F) (RatFunc.algEquivOfTranscendental y.val hy).toRingEquiv

end GeomCheb4

namespace GeomCheb4

open Polynomial IsLocalRing

theorem residue_size {K F : Type} [Field K] [Field F] [Algebra K F]
    (v : ValuationSubring K) (w : ValuationSubring F)
    (hv : w.comap (algebraMap K F) = v) (Q : ℕ) (hQ : 1 < Q)
    (hkv : Nat.card (IsLocalRing.ResidueField v) = Q)
    (hF : ∀ x ∈ w, w.valuation (x^Q-x)<1) :
    Nat.card (IsLocalRing.ResidueField w) = Q := by
  classical
  have hv' (x : K) : x ∈ v ↔ algebraMap K F x ∈ w := by rw [← hv]; rfl
  let f : v →+* w := {
    toFun := fun x => ⟨algebraMap K F x.val, (hv' _).mp x.property⟩
    map_one' := Subtype.ext (map_one (algebraMap K F))
    map_zero' := Subtype.ext (map_zero (algebraMap K F))
    map_add' := fun x y => Subtype.ext (map_add (algebraMap K F) x.val y.val)
    map_mul' := fun x y => Subtype.ext (map_mul (algebraMap K F) x.val y.val) }
  let : IsLocalHom f := by
    constructor
    intro x hx
    have hu : w.valuation (algebraMap K F x.val) = 1 :=
      (w.valuation_eq_one_iff (f x)).mp hx
    have hx0 : x.val ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero] at hu
      exact zero_ne_one hu
    have hi : x.val⁻¹ ∈ v := by
      rw [hv', map_inv₀, ← w.valuation_le_one_iff, map_inv₀, hu, inv_one]
    refine IsUnit.of_mul_eq_one (⟨x.val⁻¹, hi⟩ : v) ?_
    exact Subtype.ext (mul_inv_cancel₀ hx0)
  let P : Polynomial (ResidueField w) := X ^ Q - X
  have hp : P ≠ 0 := X_pow_sub_X_ne_zero hQ
  have hr (y : ResidueField w) : P.IsRoot y := by
    obtain ⟨x, rfl⟩ := residue_surjective y
    unfold P
    rw [IsRoot, eval_sub, eval_pow, eval_X, ← map_pow, ← map_sub,
      residue_eq_zero_iff, w.valuation_lt_one_iff]
    change w.valuation (w.subtype (x ^ Q - x)) < 1
    rw [map_sub, map_pow]
    exact hF x.val x.property
  let : Finite (ResidueField w) :=
    Finite.of_finite_univ ((finite_setOfPred_isRoot hp).subset fun y _ => hr y)
  let := Fintype.ofFinite (ResidueField w)
  apply Nat.le_antisymm
  · have hsub : (Finset.univ : Finset (ResidueField w)).val ⊆ P.roots :=
      fun y _ => (mem_roots hp).mpr (hr y)
    have hle := card_le_degree_of_subset_roots hsub
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hle
    exact hle.trans_eq (natDegree_X_pow_sub_X hQ)
  · exact hkv.symm.trans_le
      (Nat.card_le_card_of_injective (ResidueField.map f) (ResidueField.map f).injective)

end GeomCheb4

namespace GeomCheb4

open IsLocalRing

private theorem comap_small {K L : Type} [Field K] [Field L] [Algebra K L]
    (T : ValuationSubring L) (x : K) :
    (T.comap (algebraMap K L)).valuation x < 1 ↔
      T.valuation (algebraMap K L x) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

private theorem separable_dvr {K F : Type} [Field K] [Field F] [Algebra K F]
    [FiniteDimensional K F] [Algebra.IsSeparable K F]
    (v : ValuationSubring K) [IsDiscreteValuationRing v] (w : ValuationSubring F)
    (hw : w.comap (algebraMap K F) = v) : IsDiscreteValuationRing w := by
  let : Algebra v F := ((algebraMap K F).comp (algebraMap v K)).toAlgebra
  let : IsScalarTower v K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let R := integralClosure v F
  let : IsFractionRing R F := integralClosure.isFractionRing_of_finite_extension K F
  let : IsDedekindDomain R := integralClosure.isDedekindDomain v K F
  exact isDVR w (contains_closure v w hw) (not_top v w hw)

private theorem separable_witness (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (h : HasLarge K)
    (g : L ≃ₐ[K] L) (N : ℕ) :
    ∃ v : {V : ValuationSubring K // IsDiscreteValuationRing V},
      N < Nat.card (ResidueField v.val) ∧
      ∃ U : ValuationSubring L, U.comap (algebraMap K L) = v.val ∧
        (∀ x, g x ∈ U ↔ x ∈ U) ∧ ∀ x ∈ U,
          U.valuation ((g x) ^ Nat.card (ResidueField v.val) - x) < 1 := by
  let M := IntermediateField.normalClosure K L (AlgebraicClosure L)
  let : FiniteDimensional K M :=
    normalClosure.is_finiteDimensional K L (AlgebraicClosure L)
  let : IsGalois K M :=
    IsGalois.normalClosure_of_isSeparable K L (AlgebraicClosure L)
  obtain ⟨v, hN, T, hT, hg, hpow⟩ := h M (g.liftNormal M) N
  refine ⟨v, hN, T.comap (algebraMap L M), ?_, ?_, ?_⟩
  · rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq K L M, hT]
  · intro x
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap,
      ← g.liftNormal_commutes M x]
    exact hg _
  · intro x hx
    rw [comap_small, map_sub, map_pow, ← g.liftNormal_commutes M x]
    exact hpow (algebraMap L M x) hx

private theorem separable_descent (K F : Type) [Field K] [Field F] [Algebra K F]
    [FiniteDimensional K F] [Algebra.IsSeparable K F] (h : HasLarge K) : HasLarge F := by
  intro L _ _ _ _ g N
  let : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
  let : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : FiniteDimensional K L := FiniteDimensional.trans K F L
  let : Algebra.IsSeparable K L := Algebra.IsSeparable.trans K F L
  obtain ⟨v, hN, U, hU, hg, hpow⟩ :=
    separable_witness K L h (g.restrictScalars K) (N + 1)
  let w := U.comap (algebraMap F L)
  have hw : w.comap (algebraMap K F) = v.val := by
    rw [show w = U.comap (algebraMap F L) from rfl, ValuationSubring.comap_comap,
      ← IsScalarTower.algebraMap_eq K F L, hU]
  let : IsDiscreteValuationRing v.val := v.property
  have hd := separable_dvr v.val w hw
  have hF (x : F) (hx : x ∈ w) :
      w.valuation (x ^ Nat.card (ResidueField v.val) - x) < 1 := by
    apply (comap_small U _).mpr
    rw [map_sub, map_pow]
    simpa only [AlgEquiv.restrictScalars_apply, AlgEquiv.commutes] using
      hpow (algebraMap F L x) hx
  have hQ : 1 < Nat.card (ResidueField v.val) :=
    lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le N)) hN
  have hc := residue_size v.val w hw _ hQ rfl hF
  refine ⟨⟨w, hd⟩, ?_, U, rfl, hg, ?_⟩
  · change N < Nat.card (ResidueField w)
    rw [hc]
    exact lt_trans (Nat.lt_succ_self N) hN
  · intro x hx
    change U.valuation ((g x) ^ Nat.card (ResidueField w) - x) < 1
    rw [hc]
    exact hpow x hx

theorem descent (k F : Type) [Field k] [Finite k] [Field F]
    [Algebra (RatFunc k) F] [FunctionField k F]
    (h : HasLarge (RatFunc k)) : HasLarge F := by
  obtain ⟨a, ha⟩ := separating_parameter k F
  let : Algebra (RatFunc k) F := a
  let : FiniteDimensional (RatFunc k) F := ha.1
  let : Algebra.IsSeparable (RatFunc k) F := ha.2
  exact separable_descent (RatFunc k) F h

end GeomCheb4

namespace GeomCheb4

open IntermediateField
open scoped Polynomial

private lemma degreePow {k : Type} [Field k] (z : RatFunc k) (n : ℕ) :
    (z ^ n).intDegree = (n : ℤ) * z.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hz : z = 0
    · simp [hz]
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n hz) hz, ih,
      Nat.cast_succ, add_mul, one_mul]

private lemma algCore {k M : Type} [Field k] [Finite k] [Field M]
    [Algebra (RatFunc k) M] [FunctionField k M]
    [Algebra k M] [IsScalarTower k (RatFunc k) M] (x : M)
    (h : ∀ n : ℕ, ∃ y : M, y ^ (Nat.card k ^ n) = x) : IsAlgebraic k x := by
  by_contra ht
  have tr : Transcendental k x := ht
  let : FiniteDimensional k⟮x⟯ M := FunctionField.finiteDimensional_of_adjoin_transcendental tr
  let d := Module.finrank k⟮x⟯ M
  have hd : 0 < d := Module.finrank_pos
  obtain ⟨y, hy⟩ := h d
  let e := (RatFunc.algEquivOfTranscendental x tr).symm
  have hpow : (e (Algebra.norm k⟮x⟯ y)) ^ (Nat.card k ^ d) = (RatFunc.X : RatFunc k) ^ d := by
    rw [← map_pow, ← map_pow, hy]
    have hx : Algebra.norm k⟮x⟯ x = (AdjoinSimple.gen k x) ^ d := by
      change Algebra.norm k⟮x⟯ (algebraMap k⟮x⟯ M (AdjoinSimple.gen k x)) = _
      rw [Algebra.norm_algebraMap]
    rw [hx, map_pow]
    simp only [e, RatFunc.algEquivOfTranscendental_symm_gen]
  have hdeg := congrArg RatFunc.intDegree hpow
  rw [degreePow, degreePow, RatFunc.intDegree_X, mul_one] at hdeg
  have hdv : ((Nat.card k ^ d : ℕ) : ℤ) ∣ (d : ℤ) := ⟨_, hdeg.symm⟩
  have hdv' : Nat.card k ^ d ∣ d := by exact_mod_cast hdv
  let := Fintype.ofFinite k
  have hq : 2 ≤ Nat.card k := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  exact (show d < 2 ^ d from Nat.lt_two_pow_self).not_ge
    ((Nat.pow_le_pow_left hq d).trans (Nat.le_of_dvd hd hdv'))

theorem core_constant (k M : Type) [Field k] [Finite k] [Field M]
    [Algebra (RatFunc k) M] [FunctionField k M] (x : M)
    (h : ∀ n : ℕ, ∃ y : M, y ^ (Nat.card k ^ n) = x) :
    ∃ d : ℕ, 0 < d ∧ x ^ (Nat.card k ^ d) = x := by
  let : Algebra k M := ((algebraMap (RatFunc k) M).comp (algebraMap k (RatFunc k))).toAlgebra
  let : IsScalarTower k (RatFunc k) M := IsScalarTower.of_algebraMap_eq' rfl
  have hx : IsAlgebraic k x := algCore (k := k) x h
  let : FiniteDimensional k k⟮x⟯ := adjoin.finiteDimensional hx.isIntegral
  let : Finite k⟮x⟯ := Module.finite_of_finite k
  let := Fintype.ofFinite k
  let := Fintype.ofFinite k⟮x⟯
  refine ⟨Module.finrank k k⟮x⟯, Module.finrank_pos, ?_⟩
  rw [Nat.card_eq_fintype_card, ← Module.card_eq_pow_finrank]
  have eq := congrArg (algebraMap k⟮x⟯ M) (FiniteField.pow_card (AdjoinSimple.gen k x))
  rw [map_pow] at eq
  exact eq

private lemma finiteConst (k M : Type) [Field k] [Finite k] [Field M]
    [a : Algebra (RatFunc k) M] [hf : FunctionField k M]
    [Algebra k M] [IsScalarTower k (RatFunc k) M] : Finite (algebraicClosure k M) := by
  let t := algebraMap (RatFunc k) M RatFunc.X
  have ht : Transcendental k t :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc k) M).injective).mpr RatFunc.transcendental_X
  let C := algebraicClosure k M
  let : Algebra k[X] M := ((Polynomial.aeval t : k[X] →ₐ[k] M).toRingHom).toAlgebra
  let : FaithfulSMul k[X] M :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr (transcendental_iff_injective.mp ht)
  let : Algebra C[X] M := ((Polynomial.aeval t : C[X] →ₐ[C] M).toRingHom).toAlgebra
  let : FaithfulSMul C[X] M :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr (transcendental_iff_injective.mp ht.algebraicClosure)
  letI : Algebra k[X] C[X] := Polynomial.algebra k C
  let : IsScalarTower k[X] C[X] M := IsScalarTower.of_algebraMap_eq fun p => by
    change Polynomial.aeval t p = Polynomial.aeval t (p.map (algebraMap k C))
    rw [Polynomial.aeval_map_algebraMap]
  have he : RatFunc.liftAlgebra k M = a := by
    apply Algebra.algebra_ext
    intro r
    change IsFractionRing.lift (FaithfulSMul.algebraMap_injective k[X] M) r =
      algebraMap (RatFunc k) M r
    rw [← RatFunc.num_div_denom r, map_div₀, map_div₀,
      IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
    change Polynomial.aeval t r.num / Polynomial.aeval t r.denom = _
    simp only [t, Polynomial.aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]
  let hf' : @FunctionField k M _ _ (RatFunc.liftAlgebra k M) := by rw [he]; exact hf
  let : FiniteDimensional k C :=
    FunctionField.finiteDimensional_of_constantExtension (F := k) (E := C) M
  exact Module.finite_of_finite k

theorem choose_degree (k M : Type) [Field k] [Finite k] [Field M]
    [Algebra (RatFunc k) M] [FunctionField k M]
    (g : M ≃ₐ[RatFunc k] M) (B : ℕ) :
    ∃ d : ℕ, B < d ∧ ∀ x : M, (∃ j : ℕ, 0 < j ∧ x ^ (Nat.card k ^ j) = x) →
      (g x) ^ (Nat.card k ^ d) = x := by
  let : Algebra k M := ((algebraMap (RatFunc k) M).comp (algebraMap k (RatFunc k))).toAlgebra
  let : IsScalarTower k (RatFunc k) M := IsScalarTower.of_algebraMap_eq' rfl
  let C := algebraicClosure k M
  let : Finite C := finiteConst k M
  let := Fintype.ofFinite k
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic k C
  let σ : C ≃ₐ[k] C := (g.symm.restrictScalars k).algebraicClosure
  obtain ⟨a, ha⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k C).2 σ
  let d := a.val + Module.finrank k C * (B + 1)
  have hd : B < d := by
    have hl : B + 1 ≤ Module.finrank k C * (B + 1) :=
      Nat.le_mul_of_pos_left _ Module.finrank_pos
    omega
  have he : φ ^ d = σ := by
    unfold d
    have hφ : φ ^ Module.finrank k C = 1 := by
      rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic k C]
      exact pow_orderOf_eq_one φ
    rw [pow_add, pow_mul, hφ, one_pow, mul_one]
    exact ha
  refine ⟨d, hd, ?_⟩
  rintro x ⟨j, hj, hx⟩
  have hx' : x ∈ C := by
    apply mem_algebraicClosure_iff.mpr
    refine ⟨Polynomial.X ^ (Nat.card k ^ j) - Polynomial.X, ?_, ?_⟩
    · intro hz
      have hh := congrArg Polynomial.natDegree (sub_eq_zero.mp hz)
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X, Nat.card_eq_fintype_card] at hh
      exact (Nat.pow_lt_pow_right (Fintype.one_lt_card (α := k)) hj).ne (by simpa using hh.symm)
    · simp only [map_sub, map_pow, Polynomial.aeval_X, hx, sub_self]
  let u : C := ⟨x, hx'⟩
  have eq : u ^ (Fintype.card k ^ d) = σ u := by
    have eq' := DFunLike.congr_fun he u
    unfold φ at eq'
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] at eq'
    exact eq'
  have hux := congrArg (algebraMap C M) eq
  rw [map_pow] at hux
  change x ^ (Fintype.card k ^ d) = g.symm x at hux
  rw [Nat.card_eq_fintype_card, ← map_pow, hux, g.apply_symm_apply]

end GeomCheb4

namespace GeomCheb4

open Polynomial

private theorem multiple_roots (k E : Type) [Field k] [Field E] [Algebra k E]
    [Fintype E] (e : ℕ) (F : k[X]) (hF : F ≠ 0)
    (h : ∀ x : E, minpoly k x ^ e ∣ F) : Fintype.card E * e ≤ F.natDegree := by
  classical
  let P := F.map (algebraMap k E)
  have hP : P ≠ 0 := Polynomial.map_ne_zero hF
  have hx (x : E) : e ≤ P.roots.count x := by
    rw [count_roots, le_rootMultiplicity_iff hP]
    have hm : X - C x ∣ (minpoly k x).map (algebraMap k E) := by
      rw [dvd_iff_isRoot, IsRoot, eval_map, ← aeval_def]
      exact minpoly.aeval k x
    have hd := Polynomial.map_dvd (algebraMap k E) (h x)
    rw [Polynomial.map_pow] at hd
    exact (pow_dvd_pow_of_dvd hm e).trans hd
  calc
    Fintype.card E * e = ∑ _x : E, e := by simp
    _ ≤ ∑ x : E, P.roots.count x := Finset.sum_le_sum fun x _ => hx x
    _ = P.roots.card := Multiset.sum_count_eq_card fun x _ => Finset.mem_univ x
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = F.natDegree := Polynomial.natDegree_map _

private theorem proper_degree {d n : ℕ} (hn : 0 < n) (hd : d ∣ n) (hne : d ≠ n) :
    d ∈ Finset.Icc 1 (n / 2) := by
  have hpos := Nat.pos_of_dvd_of_pos hd hn
  obtain ⟨m, hm⟩ := hd
  have hm0 : m ≠ 0 := by rintro rfl; simp [hm] at hn
  have hm1 : m ≠ 1 := by rintro rfl; simp [hm] at hne
  have hh : d * 2 ≤ n := by rw [hm]; exact Nat.mul_le_mul_left d (by omega)
  exact Finset.mem_Icc.mpr ⟨hpos, by omega⟩

theorem large_prime (k : Type) [Field k] [Finite k] (n e : ℕ) (hn : 0 < n)
    (_he : 0 < e) (f : Polynomial k) (hf : f ≠ 0)
    (hb : f.natDegree < (Nat.card k ^ n - n * Nat.card k ^ (n / 2)) * e) :
    ∃ p : Polynomial k, Irreducible p ∧ p.natDegree = n ∧ ¬ p ^ e ∣ f := by
  classical
  by_contra! h
  let s := Finset.Icc 1 (n / 2)
  let P := fun d : ℕ => (X ^ (Nat.card k ^ d) - X : k[X])
  let Q := ∏ d ∈ s, P d
  have hq (d : ℕ) (hd : d ∈ s) : 1 < Nat.card k ^ d :=
    Nat.one_lt_pow (Nat.ne_of_gt (Finset.mem_Icc.mp hd).1) Finite.one_lt_card
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun d hd => X_pow_sub_X_ne_zero (hq d hd)
  have hdeg : Q.natDegree ≤ n * Nat.card k ^ (n / 2) := by
    calc
      Q.natDegree ≤ ∑ d ∈ s, (P d).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _d ∈ s, Nat.card k ^ (n / 2) := by
        refine Finset.sum_le_sum fun d hd => ?_
        unfold P
        rw [natDegree_X_pow_sub_X (hq d hd)]
        exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt Finite.one_lt_card)
          (Finset.mem_Icc.mp hd).2
      _ = s.card * Nat.card k ^ (n / 2) := by simp
      _ ≤ n * Nat.card k ^ (n / 2) := by
        apply Nat.mul_le_mul_right
        unfold s
        rw [Nat.card_Icc]
        omega
  obtain ⟨p, hp⟩ := CharP.exists k
  let : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let : NeZero n := ⟨hn.ne'⟩
  let E := FiniteField.Extension k p n
  let := Fintype.ofFinite E
  have hcard : Fintype.card E = Nat.card k ^ n :=
    Fintype.card_eq_nat_card.trans (FiniteField.natCard_extension k p n)
  have hh : Fintype.card E * e ≤ (f * Q ^ e).natDegree := by
    apply multiple_roots k E e _ (mul_ne_zero hf (pow_ne_zero _ hQ))
    intro x
    have hi : Irreducible (minpoly k x) := minpoly.irreducible (Algebra.IsIntegral.isIntegral x)
    by_cases hx : (minpoly k x).natDegree = n
    · exact dvd_mul_of_dvd_left (h _ hi hx) _
    have hd : (minpoly k x).natDegree ∣ n := by
      apply hi.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
      apply minpoly.dvd
      rw [map_sub, map_pow, aeval_X, ← hcard, FiniteField.pow_card, sub_self]
    have hmem : (minpoly k x).natDegree ∈ s := proper_degree hn hd hx
    have hdiv : minpoly k x ∣ Q :=
      (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl).trans
        (Finset.dvd_prod_of_mem P hmem)
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdiv e) _
  rw [hcard, natDegree_mul hf (pow_ne_zero _ hQ), natDegree_pow, Nat.mul_comm e] at hh
  rw [Nat.sub_mul] at hb
  have bound := Nat.mul_le_mul_right e hdeg
  omega

end GeomCheb4

namespace GeomCheb4

private lemma sq_le_exp {q : ℕ} (hq : 1 < q) (a : ℕ) (ha : 5 ≤ a) : a * a ≤ q ^ a := by
  induction a, ha using Nat.le_induction with
  | base =>
    exact (show 5 * 5 ≤ (2 : ℕ) ^ 5 by decide).trans (Nat.pow_le_pow_left hq _)
  | succ a ha ih =>
    calc
      (a + 1) * (a + 1) ≤ a * a * 2 := by nlinarith
      _ ≤ q ^ a * q := Nat.mul_le_mul ih hq
      _ = q ^ (a + 1) := (pow_succ q a).symm

theorem scale_margin {q l r e : ℕ} (hq : 1 < q) (hle : l < e) :
    ∃ b : ℕ, ∀ n ≥ b, q^n * l + r < (q^n - n * q^(n/2)) * e := by
  refine ⟨2 * (3 * e + r + 5), ?_⟩
  intro n hn
  let a := n / 2
  have ha : 5 ≤ a := by omega
  have hne : n * e + r < a * a := by
    calc
      n * e + r ≤ (3 * a) * e + a * r :=
        Nat.add_le_add (Nat.mul_le_mul_right e (by omega)) (Nat.le_mul_of_pos_left r (by omega))
      _ = a * (3 * e + r) := by ring
      _ < a * a := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hp : 0 < q ^ a := Nat.pow_pos (by omega)
  have hsmall : n * q ^ a * e + r < q ^ n := by
    calc
      n * q ^ a * e + r ≤ n * q ^ a * e + r * q ^ a :=
        Nat.add_le_add (Nat.le_refl _) (Nat.le_mul_of_pos_right r hp)
      _ = (n * e + r) * q ^ a := by ring
      _ < q ^ a * q ^ a :=
        Nat.mul_lt_mul_of_pos_right (hne.trans_le (sq_le_exp hq a ha)) hp
      _ = q ^ (a + a) := (pow_add q a a).symm
      _ ≤ q ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have hbig := Nat.mul_le_mul_left (q ^ n) (show l.succ ≤ e from hle)
  rw [Nat.mul_succ] at hbig
  rw [Nat.sub_mul]
  change q ^ n * l + r < q ^ n * e - n * q ^ a * e
  omega

theorem aux_size {m q : ℕ} (hm : 0 < m) (hq : 1 < q) (r d : ℕ) :
    ∃ B D P A : ℕ, 0 < D ∧ (m-1)*(B+r) < D ∧ d*D ≤ q^P ∧
      D * (B + m*(q^P)*r + A + 1) < m*A*(B+1) := by
  let B := m * r + 1
  let D := (m - 1) * (B + r) + 1
  let P := d * D
  let A := D * (B + m * q ^ P * r + 1) + 1
  have hD : D + 1 ≤ m * (B + 1) := by
    have hsub : (m - 1).succ = m := by omega
    have hi : m * (B + r) = (m - 1) * (B + r) + (B + r) := by
      rw [← Nat.succ_mul, hsub]
    rw [Nat.mul_add] at hi
    rw [Nat.mul_add, Nat.mul_one]
    unfold D
    dsimp [B] at hi ⊢
    omega
  refine ⟨B, D, P, A, Nat.succ_pos _, Nat.lt_succ_self _, ?_, ?_⟩
  · exact (show P < 2 ^ P from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hq P)
  · calc
      D * (B + m * q ^ P * r + A + 1) = D * A + D * (B + m * q ^ P * r + 1) := by ring
      _ < D * A + A := Nat.lt_succ_self _
      _ = (D + 1) * A := (Nat.succ_mul D A).symm
      _ ≤ m * (B + 1) * A := Nat.mul_le_mul_right A hD
      _ = m * A * (B + 1) := by ring

end GeomCheb4

namespace GeomCheb4

open scoped Polynomial

theorem rational_setup (k M : Type) [Field k] [Field M] [Algebra (RatFunc k) M]
    [Algebra k M] [IsScalarTower k (RatFunc k) M] :
    ∃ φ : k[X] →ₐ[k] M,
      (∀ f : k[X], φ f = algebraMap (RatFunc k) M (algebraMap k[X] (RatFunc k) f)) ∧
      Function.Injective (fun n : ℕ => (φ Polynomial.X) ^ n) ∧
      (∀ s : M ≃ₐ[RatFunc k] M, s (φ Polynomial.X) = φ Polynomial.X) := by
  let φ : k[X] →ₐ[k] M := (IsScalarTower.toAlgHom k (RatFunc k) M).comp
    (Polynomial.aeval (RatFunc.X : RatFunc k))
  have hφ (f : k[X]) :
      φ f = algebraMap (RatFunc k) M (algebraMap k[X] (RatFunc k) f) := by
    change algebraMap (RatFunc k) M (Polynomial.aeval (RatFunc.X : RatFunc k) f) = _
    rw [RatFunc.aeval_X_left_eq_algebraMap]
  have hi : Function.Injective φ := by
    intro f g h
    rw [hφ, hφ] at h
    exact RatFunc.algebraMap_injective k ((algebraMap (RatFunc k) M).injective h)
  refine ⟨φ, hφ, ?_, ?_⟩
  · intro i j hij
    change φ Polynomial.X ^ i = φ Polynomial.X ^ j at hij
    rw [← map_pow, ← map_pow] at hij
    simpa only [Polynomial.natDegree_X_pow] using
      congrArg Polynomial.natDegree (hi hij)
  · intro s
    rw [hφ, s.commutes]

theorem final_margin {q m B r D d P A : ℕ} (hq : 1 < q) (hd : 0 < d)
    (hl : (m - 1) * (B + r) < D) :
    ∃ b : ℕ, ∀ n ≥ b, d * ((m - 1) * (q ^ n * (B + r) + (m * q ^ P * r + A))) <
      (q ^ n - n * q ^ (n / 2)) * (d * D) := by
  obtain ⟨b, hb⟩ := scale_margin (r := (m - 1) * (m * q ^ P * r + A)) hq hl
  refine ⟨b, ?_⟩
  intro n hn
  calc
    _ = d * (q ^ n * ((m - 1) * (B + r)) + (m - 1) * (m * q ^ P * r + A)) := by ring
    _ < d * ((q ^ n - n * q ^ (n / 2)) * D) := Nat.mul_lt_mul_of_pos_left (hb n hn) hd
    _ = _ := by ring

end GeomCheb4

namespace GeomCheb4

open Filter IsDedekindDomain Polynomial

theorem integral_off_dedekind (R F : Type) [CommRing R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] (x : F) :
    ∀ᶠ v : {V : ValuationSubring F // IsDiscreteValuationRing V} in cofinite,
      (∀ a : R, algebraMap R F a ∈ v.val) → x ∈ v.val := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R x
  have hb' : Ideal.span ({b} : Set R) ≠ 0 := by
    rw [Submodule.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact mem_nonZeroDivisors_iff_ne_zero.mp hb
  let ι : {V : ValuationSubring F // IsDiscreteValuationRing V} → ValuationSubring F :=
    Subtype.val
  have hi : Function.Injective ι := Subtype.val_injective
  have hfin := (Ideal.finite_factors hb').image
    (fun p : HeightOneSpectrum R => p.valuationSubringAtPrime F)
  apply eventually_cofinite.mpr
  apply (hfin.preimage hi.injOn).subset
  intro v hv
  change ¬ ((∀ z : R, algebraMap R F z ∈ v.val) →
    algebraMap R F a / algebraMap R F b ∈ v.val) at hv
  obtain ⟨h, hbad⟩ := not_imp.mp hv
  have htop : v.val ≠ ⊤ := fun he => hbad (by rw [he]; trivial)
  have hbc : b ∈ center v.val h := by
    by_contra hno
    apply hbad
    rw [div_eq_mul_inv]
    exact mul_mem (h a) (inv_mem_of_not_mem v.val h hno)
  refine ⟨point v.val h htop, ?_, center_spec v.val h htop⟩
  exact Ideal.dvd_span_singleton.mpr hbc

theorem integral_off_chart (k F : Type) [Field k] [Finite k] [Field F]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F] (x : F) :
    ∀ᶠ v : {V : ValuationSubring F // IsDiscreteValuationRing V} in cofinite,
      algebraMap (RatFunc k) F RatFunc.X ∈ v.val → x ∈ v.val := by
  let φ := (algebraMap (RatFunc k) F).comp (algebraMap k[X] (RatFunc k))
  let : Algebra k[X] F := φ.toAlgebra
  let : IsScalarTower k[X] (RatFunc k) F := IsScalarTower.of_algebraMap_eq' rfl
  filter_upwards [integral_off_dedekind (FunctionField.ringOfIntegers k F) F x] with v hv
  intro hX
  have hconst (a : k) : φ (C a) ∈ v.val := by
    let := Fintype.ofFinite k
    rw [← v.val.valuation_le_one_iff]
    by_contra! hu
    have ht := pow_right_strictMono₀ hu (Fintype.one_lt_card (α := k))
    change v.val.valuation (φ (C a)) ^ 1 < v.val.valuation (φ (C a)) ^ Fintype.card k at ht
    rw [pow_one, ← map_pow, ← map_pow, ← map_pow, FiniteField.pow_card] at ht
    exact lt_irrefl _ ht
  have hφ : ∀ f : k[X], algebraMap k[X] F f ∈ v.val := by
    intro f
    change φ f ∈ v.val
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | monomial n a =>
      have ht : φ X ∈ v.val := by rw [RingHom.comp_apply, RatFunc.algebraMap_X]; exact hX
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact mul_mem (hconst a) (v.val.toSubring.pow_mem ht n)
  apply hv
  intro z
  let : Algebra k[X] v.val := ((algebraMap k[X] F).codRestrict v.val hφ).toAlgebra
  let : IsScalarTower k[X] v.val F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hz : IsIntegral k[X] (z.val : F) := z.property
  have hc : IsIntegral v.val (z.val : F) := hz.tower_top
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hc
  change z.val ∈ v.val
  rw [← hw]
  exact w.property

private lemma reciprocalParameter (k : Type) [Field k] :
    ∃ e : RatFunc k ≃+* RatFunc k, e RatFunc.X = (RatFunc.X : RatFunc k)⁻¹ := by
  let z := (RatFunc.X : RatFunc k)⁻¹
  have hz : Transcendental k z := fun h =>
    RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)
  let L := IntermediateField.adjoin k ({z} : Set (RatFunc k))
  have hl : L = ⊤ := by
    apply top_unique
    rw [← RatFunc.adjoin_X, IntermediateField.adjoin_simple_le_iff]
    have he : z ∈ L := IntermediateField.mem_adjoin_simple_self k z
    simpa only [z, inv_inv] using L.inv_mem he
  let e := (RatFunc.algEquivOfTranscendental z hz).trans
    ((IntermediateField.equivOfEq hl).trans IntermediateField.topEquiv)
  refine ⟨e.toRingEquiv, ?_⟩
  exact RatFunc.algEquivOfTranscendental_X z hz

private theorem integral_off_rebase (k L F : Type) [Field k] [Finite k] [Field L] [Field F]
    [Algebra L F] [FiniteDimensional L F] [Algebra.IsSeparable L F]
    (e : RatFunc k ≃+* L) (x : F) :
    ∀ᶠ v : {V : ValuationSubring F // IsDiscreteValuationRing V} in cofinite,
      algebraMap L F (e RatFunc.X) ∈ v.val → x ∈ v.val := by
  let f := (algebraMap L F).comp e.toRingHom
  let : Algebra (RatFunc k) F := f.toAlgebra
  have h (y : L) : algebraMap (RatFunc k) F (e.symm y) = algebraMap L F y := by
    change algebraMap L F (e (e.symm y)) = _
    rw [e.apply_symm_apply]
  have : FiniteDimensional (RatFunc k) F := by
    have hs (y : L) (z : F) : e.symm y • z = y • z := by
      rw [Algebra.smul_def, Algebra.smul_def, h]
    exact ((Module.finBasis L F).mapCoeffs e.symm hs).finiteDimensional_of_finite
  have : Algebra.IsSeparable (RatFunc k) F := by
    apply Algebra.IsSeparable.of_equiv_equiv e.symm (RingEquiv.refl F)
    exact RingHom.ext h
  exact integral_off_chart k F x

theorem integral_off (k F : Type) [Field k] [Finite k] [Field F]
    [Algebra (RatFunc k) F] [FunctionField k F] (x : F) :
    ∀ᶠ v : {V : ValuationSubring F // IsDiscreteValuationRing V} in Filter.cofinite,
      x ∈ v.val := by
  obtain ⟨a, hfin, hsep⟩ := separating_parameter k F
  let := a
  obtain ⟨e, he⟩ := reciprocalParameter k
  have hneg := integral_off_rebase k (RatFunc k) F e x
  rw [he, map_inv₀] at hneg
  filter_upwards [integral_off_chart k F x, hneg] with v h₁ h₂
  exact (v.val.mem_or_inv_mem _).elim h₁ h₂

end GeomCheb4

namespace GeomCheb4
open Finset

variable {M ι : Type} [Field M] [Fintype ι]

/-- Coefficients in the intersection of the descending Frobenius images suffice. -/
theorem power_separation (q : ℕ) (x : ι → M)
    (subpow : ∀ (n : ℕ) (a b : M), (a-b)^(q^n) = a^(q^n) - b^(q^n))
    (indep : ∀ c : ι → M, (∀ i n, ∃ y : M, y ^ (q ^ n) = c i) →
      (∑ i, c i * x i) = 0 → ∀ i, c i = 0) :
    ∃ b : ℕ, ∀ n ≥ b, ∀ c : ι → M, (∀ i, ∃ y : M, y ^ (q ^ n) = c i) →
      (∑ i, c i * x i) = 0 → ∀ i, c i = 0 := by
  classical
  let P (n : ℕ) (c : ι → M) := ∀ i, ∃ y : M, y ^ (q ^ n) = c i
  have dec {n m : ℕ} {c : ι → M} (h : m ≤ n) (hc : P n c) : P m c := by
    intro i
    obtain ⟨y,hy⟩ := hc i
    refine ⟨y^(q^(n-m)), ?_⟩
    rw [←pow_mul,←pow_add,Nat.sub_add_cancel h,hy]
  suffices aux : ∀ s : Finset ι, ∃ b : ℕ, ∀ n ≥ b, ∀ c : ι → M, P n c →
      (∀ i ∉ s, c i = 0) → (∑ i, c i * x i) = 0 → ∀ i, c i = 0 by
    obtain ⟨b,hb⟩ := aux univ
    exact ⟨b, fun n hn c hc => hb n hn c hc (by simp)⟩
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|⟨j,hj⟩
    · exact ⟨0,fun _ _ _ _ h _ i => h i (notMem_empty _)⟩
    obtain ⟨b,hb⟩ := ih (s.erase j) (erase_ssubset hj)
    let R (n : ℕ) (c : ι → M) :=
      P n c ∧ (∀ i ∉ s, c i = 0) ∧ (∑ i, c i * x i) = 0 ∧ c j = 1
    have uniq {u v : ι → M} (hu : R b u) (hv : R b v) : u = v := by
      have hz : ∀ i, u i - v i = 0 := by
        apply hb b le_rfl (fun i => u i - v i)
        · intro i
          obtain ⟨a,ha⟩ := hu.1 i
          obtain ⟨a',ha'⟩ := hv.1 i
          exact ⟨a-a',by rw [subpow,ha,ha']⟩
        · intro i hi
          by_cases h : i = j
          · subst i
            rw [hu.2.2.2,hv.2.2.2,sub_self]
          have hn : i ∉ s := fun hh => hi (mem_erase.mpr ⟨h,hh⟩)
          rw [hu.2.1 i hn,hv.2.1 i hn,sub_self]
        · simp only [sub_mul,sum_sub_distrib,hu.2.2.1,hv.2.2.1,sub_self]
      exact funext fun i => sub_eq_zero.mp (hz i)
    by_contra! hn
    have norms (a : ℕ) (ha : b ≤ a) : ∃ c, R a c := by
      obtain ⟨n,hn',c,hp,hs,he,i,hi⟩ := hn a
      have hj' : c j ≠ 0 := by
        intro hz
        apply hi
        apply hb n (ha.trans hn') c hp _ he i
        intro u hu
        by_cases h : u = j
        · rwa [h]
        exact hs u (fun h' => hu (mem_erase.mpr ⟨h,h'⟩))
      refine ⟨fun i => c i / c j, ?_,fun i h => by simp only [hs i h,zero_div],?_,div_self hj'⟩
      · intro u
        obtain ⟨d,hd⟩ := dec hn' hp u
        obtain ⟨e,he'⟩ := dec hn' hp j
        exact ⟨d/e,by rw [div_pow,hd,he']⟩
      · simp only [div_mul_eq_mul_div,←sum_div,he,zero_div]
    obtain ⟨c,hc⟩ := norms b le_rfl
    have hall (i : ι) (n : ℕ) : ∃ y : M, y ^ (q ^ n) = c i := by
      obtain ⟨a,ha⟩ := norms (max b n) (le_max_left _ _)
      have he : c = a := uniq hc ⟨dec (le_max_left _ _) ha.1,ha.2⟩
      rw [he]
      exact dec (le_max_right _ _) ha.1 i
    exact one_ne_zero (hc.2.2.2.symm.trans (indep c hall hc.2.2.1 j))

end GeomCheb4

namespace GeomCheb4
open Finset

variable (k M : Type) [Field k] [Finite k] [Field M] [Algebra k M]

noncomputable def qFrob (n : ℕ) : M →+* M where
  toFun x := x ^ (Nat.card k ^ n)
  map_zero' := zero_pow (pow_ne_zero n Nat.card_pos.ne')
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_add' x y := by
    classical
    let _ := Fintype.ofFinite k
    obtain ⟨d,hd,hc⟩ := FiniteField.card k (ringChar k)
    have h : ringChar k = ringChar M := Algebra.ringChar_eq k M
    have : CharP M (ringChar k) := h.symm ▸ ringChar.charP _
    have : Fact (ringChar k).Prime := ⟨hd⟩
    rw [Nat.card_eq_fintype_card,hc,←pow_mul,add_pow_char_pow]

theorem qFrob_apply (n : ℕ) (x : M) : qFrob k M n x = x ^ (Nat.card k ^ n) := rfl

variable {k M}

theorem periodic_coefficients (k : Type) [Field k] [Finite k] [Algebra k M]
    (t : M) (ht : Function.Injective fun n : ℕ => t ^ n)
    {a : ℕ} (w : Fin a → M) (hw : ∀ i, ∃ r : ℕ, 0 < r ∧ w i ^ (Nat.card k ^ r) = w i)
    (he : ∑ i, w i * t ^ i.val = 0) : w = 0 := by
  classical
  choose r hr hr' using hw
  let d := ∏ i, r i
  have hd : 0 < d := Finset.prod_pos fun i _ => hr i
  have hfix (i : Fin a) (m : ℕ) : w i ^ (Nat.card k ^ (r i * m)) = w i := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,pow_add,pow_mul,ih,hr']
  have hf (i : Fin a) (n : ℕ) : qFrob k M (d*n) (w i) = w i := by
    obtain ⟨u,hu⟩ := dvd_mul_of_dvd_left (dvd_prod_of_mem r (mem_univ i)) n
    rw [qFrob_apply, show d*n = r i*u from hu,hfix]
  let f (j : Fin a) := qFrob k M (d * j.val) t
  have hi : Function.Injective f := by
    intro i j h
    have hq : 1 < Nat.card k := Finite.one_lt_card
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hd ((pow_right_strictMono₀ hq).injective (ht h)))
  apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hi
  intro j
  have hh := congrArg (qFrob k M (d * j.val)) he
  simp only [map_sum,map_mul,map_pow,map_zero,hf] at hh
  exact hh

theorem conjugate_separation (k : Type) [Field k] [Finite k] [Algebra k M]
    (t : M) (ht : Function.Injective fun n : ℕ => t ^ n)
    (core : ∀ x : M, (∀ n : ℕ, ∃ y : M, y ^ (Nat.card k ^ n) = x) →
      ∃ d : ℕ, 0 < d ∧ x ^ (Nat.card k ^ d) = x)
    {m : ℕ} (s : Fin m → (M →+* M)) (hs : ∀ i, s i t = t)
    (hc : ∀ i x, (∀ n : ℕ, ∃ y : M, y ^ (Nat.card k ^ n) = x) → s i x = x)
    (y : M) (hy : Function.Injective fun i => s i y) (a : ℕ) :
    ∃ b : ℕ, ∀ n ≥ b, ∀ c : Fin m × Fin a → M,
      (∀ i, ∃ x : M, x ^ (Nat.card k ^ n) = c i) →
      (∑ i, c i * (y ^ i.1.val * t ^ i.2.val)) = 0 → ∀ i, c i = 0 := by
  apply power_separation (Nat.card k) (fun i : Fin m × Fin a => y ^ i.1.val * t ^ i.2.val)
    (fun n u v => map_sub (qFrob k M n) u v)
  intro c hu he
  let v (i : Fin m) := ∑ j : Fin a, c (i,j) * t ^ j.val
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hy
    intro j
    have hh := congrArg (s j) he
    simp only [map_sum,map_zero,map_mul,map_pow,hs,hc j _ (hu _)] at hh
    rw [Fintype.sum_prod_type] at hh
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hh
    dsimp [v]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by rw [mul_assoc, mul_comm (t ^ z.val)]
  rintro ⟨i,j⟩
  have hzero := periodic_coefficients k t ht (fun j => c (i,j)) (fun j => core _ (hu _))
    (congrFun hv i)
  exact congrFun hzero j

end GeomCheb4

namespace GeomCheb4

variable (k M : Type) [Field k] [Field M] [Algebra (RatFunc k) M] [FunctionField k M]

noncomputable def compatible (g : M ≃ₐ[RatFunc k] M) : Finset (M ≃ₐ[RatFunc k] M) :=
  (Set.toFinite {s : M ≃ₐ[RatFunc k] M | ∀ x : M,
    (∃ r : ℕ, 0 < r ∧ x ^ (Nat.card k ^ r) = x) → s x = g x}).toFinset

theorem compatible_iff (g s : M ≃ₐ[RatFunc k] M) :
    s ∈ compatible k M g ↔ ∀ x : M,
      (∃ r : ℕ, 0 < r ∧ x ^ (Nat.card k ^ r) = x) → s x = g x :=
  Set.Finite.mem_toFinset _

theorem compatible_self (g : M ≃ₐ[RatFunc k] M) : g ∈ compatible k M g :=
  (compatible_iff k M g g).mpr fun _ _ => rfl

variable [Finite k] [Algebra k M]

theorem compatible_mem (g : M ≃ₐ[RatFunc k] M) (n : ℕ) (s : M ≃ₐ[RatFunc k] M)
    (hs : ∀ x : M, (∃ r : ℕ, 0 < r ∧ x ^ (Nat.card k ^ r) = x) →
      (s x) ^ (Nat.card k ^ n) = x)
    (hg : ∀ x : M, (∃ r : ℕ, 0 < r ∧ x ^ (Nat.card k ^ r) = x) →
      (g x) ^ (Nat.card k ^ n) = x) : s ∈ compatible k M g := by
  apply (compatible_iff k M g s).mpr
  intro x hx
  exact (qFrob k M n).injective ((hs x hx).trans (hg x hx).symm)

theorem compatible_indep (g : M ≃ₐ[RatFunc k] M)
    (t y : M) (ht : Function.Injective fun j : ℕ => t ^ j)
    (hst : ∀ s : M ≃ₐ[RatFunc k] M, s t = t)
    (hy : Function.Injective fun s : M ≃ₐ[RatFunc k] M => s y) (a : ℕ) :
    let m := (compatible k M g).card
    ∃ b : ℕ, ∀ n ≥ b, ∀ c : Fin m × Fin a → M,
      (∀ i, ∃ x : M, x ^ (Nat.card k ^ n) = c i) →
      (∑ i, c i * (y ^ i.1.val * t ^ i.2.val)) = 0 → ∀ i, c i = 0 := by
  intro m
  let e : Fin m ≃ ↥(compatible k M g) := (compatible k M g).equivFin.symm
  let s (i : Fin m) : M ≃ₐ[RatFunc k] M := g⁻¹ * (e i).val
  refine conjugate_separation k t ht (core_constant k M)
    (fun i => (s i).toRingEquiv.toRingHom) (fun i => hst (s i)) ?_ y ?_ a
  · intro i x hx
    have he := (compatible_iff k M g (e i).val).mp (e i).property x
      (core_constant k M x hx)
    change g.symm ((e i).val x) = x
    rw [he, g.symm_apply_apply]
  · intro i j hij
    have he : s i = s j := hy hij
    exact e.injective (Subtype.ext (mul_left_cancel he))

end GeomCheb4

namespace GeomCheb4

theorem realize_place (k M : Type) [Field k] [Finite k] [Field M]
    [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [IsGalois (RatFunc k) M]
    (v : {V : ValuationSubring (RatFunc k) // IsDiscreteValuationRing V})
    (n : ℕ) (hn : 0 < n)
    (hv : Nat.card (IsLocalRing.ResidueField v.val) = Nat.card k ^ n) :
    ∃ T : ValuationSubring M, T.comap (algebraMap (RatFunc k) M) = v.val ∧
    ∀ U : ValuationSubring M, U.comap (algebraMap (RatFunc k) M) = v.val →
      ∃ s : M ≃ₐ[RatFunc k] M,
        (∀ x : M, (∃ r : ℕ, 0 < r ∧ x ^ (Nat.card k ^ r) = x) →
          (s x) ^ (Nat.card k ^ n) = x) ∧
        (∀ x, s x ∈ U ↔ x ∈ U) ∧
        (∀ x ∈ U, U.valuation ((s x) ^ (Nat.card k ^ n) - x) < 1) := by
  clear hn
  let E := AlgebraicClosure (RatFunc k)
  let j : M →ₐ[RatFunc k] E := IsAlgClosed.lift
  letI : Algebra M E := j.toRingHom.toAlgebra
  letI : IsScalarTower (RatFunc k) M E :=
    IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  letI : IsDiscreteValuationRing v.val := v.property
  obtain ⟨_, _, _, ⟨A, hA⟩, habove, _⟩ := GeomCheb4.first k (RatFunc k) v
  obtain ⟨σ, hσ, hpow⟩ := habove A hA
  rw [hv] at hpow
  obtain ⟨T, hT, hstable, hres⟩ :=
    restrictGeom (L := M) v.val A hA σ (Nat.card k ^ n) hσ hpow
  have hconst (y : M) (hy : ∃ r : ℕ, 0 < r ∧ y ^ (Nat.card k ^ r) = y) :
      (σ.restrictNormal M y) ^ (Nat.card k ^ n) = y := by
    apply (algebraMap M E).injective
    rw [map_pow, σ.restrictNormal_commutes M]
    apply degree k (RatFunc k) A σ _ hpow
    obtain ⟨r, hr, hy⟩ := hy
    exact ⟨r, hr, by rw [← map_pow, hy]⟩
  refine ⟨T, hT, ?_⟩
  intro U hU
  obtain ⟨_, a, ha⟩ := extend v.val T hT U hU
  refine ⟨a * σ.restrictNormal M * a⁻¹, ?_,
    transport T U a _ _ ha ⟨hstable, hres⟩⟩
  intro x hx
  obtain ⟨y, rfl⟩ := a.surjective x
  obtain ⟨r, hr, hy⟩ := hx
  have he : y ^ (Nat.card k ^ r) = y := a.injective (by rw [map_pow, hy])
  change a (σ.restrictNormal M (a.symm (a y))) ^ (Nat.card k ^ n) = a y
  rw [a.symm_apply_apply, ← map_pow, hconst y ⟨r, hr, he⟩]

end GeomCheb4

namespace GeomCheb4

theorem conjugate_product {K M : Type} [Field K] [Field M] [Algebra K M]
    [FiniteDimensional K M] [Fintype (M ≃ₐ[K] M)]
    (T : ValuationSubring M) (p : K) (z : M) (D : ℕ)
    (h : ∀ σ : M ≃ₐ[K] M, let U := T.comap σ.toRingEquiv.toRingHom;
      U.valuation z ≤ (U.valuation (algebraMap K M p)) ^ D) :
    T.valuation (∏ σ : M ≃ₐ[K] M, σ z) ≤
      T.valuation (algebraMap K M p) ^ (Fintype.card (M ≃ₐ[K] M) * D) := by
  have hσ (σ : M ≃ₐ[K] M) :
      T.valuation (σ z) ≤ T.valuation (algebraMap K M p) ^ D := by
    let U := T.comap σ.toRingEquiv.toRingHom
    have hu : U.valuation z ≤ U.valuation (algebraMap K M p) ^ D := h σ
    rw [← map_pow, U.valuation_le_iff] at hu
    obtain ⟨a, ha⟩ := hu
    rw [← map_pow, T.valuation_le_iff]
    refine ⟨⟨σ a.val, a.property⟩, ?_⟩
    change σ a.val * algebraMap K M p ^ D = σ z
    simpa only [map_mul, map_pow, AlgEquiv.commutes] using congrArg σ ha
  rw [map_prod]
  calc
    _ ≤ ∏ _σ : M ≃ₐ[K] M, T.valuation (algebraMap K M p) ^ D :=
      Finset.prod_le_prod₀ (fun _ _ => zero_le) (fun σ _ => hσ σ)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul, Nat.mul_comm]

theorem invariant_product {K M : Type} [Field K] [Field M] [Algebra K M]
    [FiniteDimensional K M] [Fintype (M ≃ₐ[K] M)]
    (z : M) (τ : M ≃ₐ[K] M) : τ (∏ σ : M ≃ₐ[K] M, σ z) = ∏ σ : M ≃ₐ[K] M, σ z := by
  rw [map_prod]
  exact Equiv.prod_comp (Equiv.mulLeft τ) (fun σ : M ≃ₐ[K] M => σ z)

end GeomCheb4

namespace GeomCheb4

open scoped Polynomial

theorem missing (k M : Type) [Field k] [Finite k] [Field M]
    [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [IsGalois (RatFunc k) M]
    [Fintype (M ≃ₐ[RatFunc k] M)]
    (g : M ≃ₐ[RatFunc k] M) (n D : ℕ) (hn : 0 < n)
    (hg : ∀ x : M, (∃ r : ℕ, 0 < r ∧ x ^ (Nat.card k ^ r) = x) →
      (g x) ^ (Nat.card k ^ n) = x)
    (p f : k[X]) (hp : Irreducible p) (hdeg : p.natDegree = n) (z : M)
    (he : algebraMap (RatFunc k) M (algebraMap k[X] (RatFunc k) f) =
      ∏ σ : M ≃ₐ[RatFunc k] M, σ z)
    (hdiv : ¬ p ^ (Fintype.card (M ≃ₐ[RatFunc k] M) * D) ∣ f)
    (hbound : ∀ U : ValuationSubring M,
      (∀ r : k[X], algebraMap (RatFunc k) M (algebraMap k[X] (RatFunc k) r) ∈ U) →
      (∀ r : k[X], algebraMap (RatFunc k) M (algebraMap k[X] (RatFunc k) r) ∈
        U.nonunits ↔ p ∣ r) →
      ∀ s ∈ compatible k M g, s ≠ g →
        (∀ x, s x ∈ U ↔ x ∈ U) →
        (∀ x ∈ U, U.valuation ((s x) ^ (Nat.card k ^ n) - x) < 1) →
        U.valuation z ≤ U.valuation (algebraMap (RatFunc k) M
          (algebraMap k[X] (RatFunc k) p)) ^ D) :
    ∃ v : {V : ValuationSubring (RatFunc k) // IsDiscreteValuationRing V},
      Nat.card (IsLocalRing.ResidueField v.val) = Nat.card k ^ n ∧
      ∃ T : ValuationSubring M, T.comap (algebraMap (RatFunc k) M) = v.val ∧
        (∀ x, g x ∈ T ↔ x ∈ T) ∧
        ∀ x ∈ T, T.valuation ((g x) ^ (Nat.card k ^ n) - x) < 1 := by
  let : Algebra k M := ((algebraMap (RatFunc k) M).comp (algebraMap k (RatFunc k))).toAlgebra
  obtain ⟨v, hdvr, hv, hmem, hnu⟩ := base_point k p hp
  rw [hdeg] at hv
  obtain ⟨T, hT, hall⟩ := realize_place k M ⟨v, hdvr⟩ n hn hv
  change T.comap (algebraMap (RatFunc k) M) = v at hT
  have hpol (U : ValuationSubring M) (hU : U.comap (algebraMap (RatFunc k) M) = v)
      (r : k[X]) : algebraMap (RatFunc k) M (algebraMap k[X] (RatFunc k) r) ∈ U := by
    rw [← ValuationSubring.mem_comap, hU]
    exact hmem r
  have hnon (U : ValuationSubring M) (hU : U.comap (algebraMap (RatFunc k) M) = v)
      (r : k[X]) :
      algebraMap (RatFunc k) M (algebraMap k[X] (RatFunc k) r) ∈ U.nonunits ↔ p ∣ r :=
    (base_restrict U v hU _).trans (hnu r)
  refine ⟨⟨v, hdvr⟩, hv, ?_⟩
  by_contra hbad
  apply hdiv
  apply (base_bounds p hp T (hpol T hT) (hnon T hT)).2
  rw [he]
  apply conjugate_product T (algebraMap k[X] (RatFunc k) p) z D
  intro σ U
  have hU : U.comap (algebraMap (RatFunc k) M) = v := by
    ext x
    change σ (algebraMap (RatFunc k) M x) ∈ T ↔ x ∈ v
    rw [σ.commutes, ← ValuationSubring.mem_comap, hT]
  obtain ⟨s, hs, hstable, hpow⟩ := hall U hU
  have hne : s ≠ g := by
    rintro rfl
    exact hbad ⟨U, hU, hstable, hpow⟩
  exact hbound U (hpol U hU) (hnon U hU) s (compatible_mem k M g n s hs hg)
    hne hstable hpow

end GeomCheb4

namespace GeomCheb4
open Polynomial Module
variable {k M ι : Type} [Field k] [Field M] [Algebra k M] [Fintype ι]
    (φ : k[X] →ₐ[k] M) (b : ι → M)

noncomputable def toBox (n : ℕ) : (ι → degreeLT k (n+1)) →ₗ[k] M where
  toFun u := ∑ i, φ (u i).val * b i
  map_add' u v := by simp only [Pi.add_apply, Submodule.coe_add,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' z u := by
    simp only [Pi.smul_apply,Submodule.coe_smul_of_tower,map_smul,smul_mul_assoc,
      RingHom.id_apply,Finset.smul_sum]

noncomputable def box (n : ℕ) : Submodule k M := LinearMap.range (toBox φ b n)

theorem mem_box {n : ℕ} {x : M} : x ∈ box φ b n ↔
    ∃ f : ι → k[X], (∀ i, (f i).natDegree ≤ n) ∧ (∑ i, φ (f i) * b i) = x := by
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨fun i => (u i).val, ?_,rfl⟩
    intro i
    have h := (u i).property
    exact natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp ((congrArg (fun U : Submodule k k[X] => (u i).val ∈ U) (degreeLT_succ_eq_degreeLE (R:=k) (n:=n))).mp h))
  · rintro ⟨f,hf,rfl⟩
    refine ⟨fun i => ⟨f i, ?_⟩,rfl⟩
    rw [degreeLT_succ_eq_degreeLE,mem_degreeLE, ←natDegree_le_iff_degree_le]
    exact hf i

def IndependentBox : Prop :=
  ∀ f : ι → k[X], (∑ i, φ (f i) * b i) = 0 → ∀ i, f i = 0

theorem box_dim (hb : IndependentBox φ b) (n : ℕ) :
    FiniteDimensional k (box φ b n) ∧ finrank k (box φ b n) = Fintype.card ι * (n+1) := by
  let e := degreeLTEquiv k (n+1)
  let _ : FiniteDimensional k (degreeLT k (n+1)) := Module.Finite.equiv e.symm
  have hi : Function.Injective (toBox φ b n) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    exact funext fun i => Subtype.ext (hb (fun i => (u i).val) hu i)
  unfold box
  constructor
  · infer_instance
  · rw [LinearMap.finrank_range_of_inj hi,Module.finrank_pi_fintype]
    simp only [e.finrank_eq,Module.finrank_pi,Fintype.card_fin,Finset.sum_const,
      Finset.card_univ,smul_eq_mul]

theorem box_mono {m n : ℕ} (h : m ≤ n) : box φ b m ≤ box φ b n := by
  intro x hx
  obtain ⟨f,hf,rfl⟩ := (mem_box φ b).mp hx
  exact (mem_box φ b).mpr ⟨f,fun i => (hf i).trans h,rfl⟩

theorem box_basis (j : ι) : b j ∈ box φ b 0 := by
  classical
  refine (mem_box φ b).mpr ⟨fun i => if i = j then 1 else 0,?_,?_⟩
  · intro i
    by_cases h : i = j <;> simp [h]
  · simp [apply_ite φ,ite_mul]

theorem box_polynomial {n : ℕ} {x : M} (hx : x ∈ box φ b n) (p : k[X]) :
    φ p * x ∈ box φ b (p.natDegree+n) := by
  obtain ⟨f,hf,rfl⟩ := (mem_box φ b).mp hx
  refine (mem_box φ b).mpr ⟨fun i => p * f i,
    fun i => natDegree_mul_le.trans (Nat.add_le_add_left (hf i) _),?_⟩
  simp only [map_mul,mul_assoc,Finset.mul_sum]

theorem box_shift {n : ℕ} {x : M} (hx : x ∈ box φ b n) (j : ℕ) :
    (φ X)^j * x ∈ box φ b (j+n) := by
  simpa only [map_pow, natDegree_X_pow] using box_polynomial φ b hx (X^j)

theorem box_mul {r : ℕ} (hr : ∀ i j, b i * b j ∈ box φ b r)
    {m n : ℕ} {x y : M} (hx : x ∈ box φ b m) (hy : y ∈ box φ b n) :
    x * y ∈ box φ b (m+n+r) := by
  obtain ⟨f,hf,rfl⟩ := (mem_box φ b).mp hx
  obtain ⟨g,hg,rfl⟩ := (mem_box φ b).mp hy
  rw [Finset.sum_mul]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [mul_mul_mul_comm,← map_mul]
  exact box_mono φ b (Nat.add_le_add_right (natDegree_mul_le.trans
    (Nat.add_le_add (hf i) (hg j))) _) (box_polynomial φ b (hr i j) (f i * g j))

theorem box_power_mul {r : ℕ} (hr : ∀ i j, b i * b j ∈ box φ b r)
    {m n : ℕ} {x y : M} (hx : x ∈ box φ b m) (hy : y ∈ box φ b n) (j : ℕ) :
    x^j * y ∈ box φ b (j*(m+r)+n) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ',mul_assoc,show (j+1)*(m+r)+n = m + (j*(m+r)+n)+r by ring]
    exact box_mul φ b hr hx ih

end GeomCheb4

namespace GeomCheb4
open Polynomial Module nonZeroDivisors
variable {k K M : Type} [Field k] [Field K] [Field M] [Algebra k M] [Algebra K M]
  [Algebra k[X] K] [IsFractionRing k[X] K] [FiniteDimensional K M] [IsGalois K M]
  (φ : k[X] →ₐ[k] M)
  (hφ : ∀ f : k[X], φ f = algebraMap K M (algebraMap k[X] K f))

def ScalarIndependent (K : Type) [Field K] [Algebra K M] [FiniteDimensional K M]
    (b : (M ≃ₐ[K] M) → M) : Prop :=
  ∀ f : (M ≃ₐ[K] M) → K, (∑ i, algebraMap K M (f i) * b i) = 0 → ∀ i, f i = 0

include hφ in
theorem regular_basis : ∃ (b : (M ≃ₐ[K] M) → M) (r : ℕ),
    Function.Injective b ∧ (∀ σ i : M ≃ₐ[K] M, σ (b i) = b (σ * i)) ∧
    ScalarIndependent K b ∧ IndependentBox φ b ∧ (∀ i j, b i * b j ∈ box φ b r) := by
  classical
  let e := IsGalois.normalBasis K M
  let c (u : (M ≃ₐ[K] M) × (M ≃ₐ[K] M) × (M ≃ₐ[K] M)) :=
    e.repr (e u.1 * e u.2.1) u.2.2
  obtain ⟨a,ha⟩ := IsLocalization.exist_integer_multiples_of_finite (k[X]⁰) c
  let A := algebraMap k[X] K a.val
  let z := algebraMap K M A
  have hA : A ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective k[X] K)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp a.property)
  have hz : z ≠ 0 := (map_ne_zero_iff _ (algebraMap K M).injective).mpr hA
  let b (i : M ≃ₐ[K] M) := z * e i
  have hb : ScalarIndependent K b := by
    intro f hf
    apply Fintype.linearIndependent_iff.mp e.linearIndependent f
    apply mul_left_cancel₀ hz
    rw [mul_zero,Finset.mul_sum,←hf]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]
    dsimp only [b]
    ring
  have hs (u) : ∃ f : k[X], algebraMap k[X] K f = A * c u := by
    obtain ⟨f,hf⟩ := ha u
    exact ⟨f,by simpa only [Algebra.smul_def] using hf⟩
  choose f hf using hs
  let r := Finset.univ.sup fun u => (f u).natDegree
  refine ⟨b, r, fun i j he => e.injective (mul_left_cancel₀ hz he), ?_, hb, ?_, ?_⟩
  · intro σ i
    have he (j : M ≃ₐ[K] M) : e j = j (e 1) := IsGalois.normalBasis_apply j
    change σ (algebraMap K M A * e i) = algebraMap K M A * e (σ * i)
    rw [map_mul,σ.commutes,he i,he (σ*i)]
    rfl
  · intro p hp i
    apply IsFractionRing.injective k[X] K
    rw [map_zero]
    exact hb (fun j => algebraMap k[X] K (p j)) (by simpa only [hφ] using hp) i
  · intro i j
    refine (mem_box φ b).mpr ⟨fun l => f (i,j,l), fun l =>
      Finset.le_sup (f:=fun u => (f u).natDegree) (Finset.mem_univ (i,j,l)),?_⟩
    calc
      (∑ l, φ (f (i,j,l)) * b l) = z*z * ∑ l, e.repr (e i * e j) l • e l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hφ,hf,map_mul,Algebra.smul_def]
        dsimp only [b,z,c]
        ring
      _ = b i * b j := by rw [e.sum_repr]; dsimp only [b]; ring

include hφ in
theorem box_action {b : (M ≃ₐ[K] M) → M} (hb : ∀ σ i : M ≃ₐ[K] M, σ (b i) = b (σ * i))
    {n : ℕ} {x : M} (hx : x ∈ box φ b n) (σ : M ≃ₐ[K] M) : σ x ∈ box φ b n := by
  classical
  obtain ⟨f,hf,rfl⟩ := (mem_box φ b).mp hx
  refine (mem_box φ b).mpr ⟨fun i => f (σ⁻¹ * i),fun i => hf _,?_⟩
  rw [map_sum]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft σ)
  intro i
  simp only [show (Equiv.mulLeft σ) i = σ*i from rfl,inv_mul_cancel_left,hφ,map_mul,σ.commutes,hb]

include hφ in
theorem box_scalar {b : (M ≃ₐ[K] M) → M} (hb : ScalarIndependent K b)
    (x : M) (hx : ∀ σ : M ≃ₐ[K] M, σ x = x)
    {n : ℕ} (h : x * b 1 ∈ box φ b n) :
    ∃ p : k[X], p.natDegree ≤ n ∧ φ p = x := by
  classical
  obtain ⟨a,rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F:=K) x).mpr hx
  obtain ⟨f,hf,he⟩ := (mem_box φ b).mp h
  let g (i : M ≃ₐ[K] M) := algebraMap k[X] K (f i) - if i = 1 then a else 0
  have h0 : (∑ i, algebraMap K M (g i) * b i) = 0 := by
    simp only [g,map_sub,apply_ite (algebraMap K M),map_zero,sub_mul,ite_mul,zero_mul,
      Finset.sum_sub_distrib, ←hφ]
    simp [he]
  have h1 : algebraMap k[X] K (f 1) = a := by simpa [g,sub_eq_zero] using hb g h0 1
  exact ⟨f 1,hf _,by rw [hφ,h1]⟩

end GeomCheb4

namespace GeomCheb4
variable {M : Type} [Field M] {m A : ℕ}

noncomputable def jet (t y : M) (P : ℕ) (c : Fin m × Fin A → M) (l : ℕ) : M :=
  ∑ i, (i.2.val.choose l : M) * (t ^ (i.2.val - l) * (y ^ (P * i.1.val) * c i))

noncomputable def witness (t y : M) (P : ℕ) (c : Fin m × Fin A → M) (u : M →+* M) : M :=
  ∑ i, u (c i) * ((y^P) ^ i.1.val * t ^ i.2.val)

end GeomCheb4

namespace GeomCheb4
open Finset

theorem jet_expansion {M : Type} [Field M] {m A : ℕ} (t y : M) (P : ℕ)
    (c : Fin m × Fin A → M) (u : M →+* M) :
    witness t (u y) P c u = ∑ l ∈ Finset.range A, (t - u t)^l * u (jet t y P c l) := by
  have hpow (j : Fin A) :
      t ^ j.val = ∑ l ∈ range A, (t-u t)^l * u t ^ (j.val-l) * (j.val.choose l : M) := by
    have he := add_pow (t-u t) (u t) j.val
    rw [sub_add_cancel] at he
    refine he.trans (Finset.sum_subset (Finset.range_mono j.isLt) ?_)
    intro l _ hl
    have hlt : j.val < l := Nat.lt_of_succ_le (le_of_not_gt (fun h => hl (Finset.mem_range.mpr h)))
    rw [Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero,mul_zero]
  unfold witness jet
  simp only [map_sum,map_mul,map_pow,map_natCast,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hpow i.2,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pow_mul]
  ring

end GeomCheb4

namespace GeomCheb4
open Polynomial Module

variable {k M ι : Type} [Field k] [Field M] [Algebra k M] [Fintype ι] [Nonempty ι]
    (φ : k[X] →ₐ[k] M) (b : ι → M)

theorem kernel_coefficients (hb : IndependentBox φ b) {r : ℕ}
    (hr : ∀ i j, b i * b j ∈ box φ b r) (y : M) (hy : y ∈ box φ b 0)
    (m A P B D : ℕ) (hd : D * (B + m*P*r + A + 1) < m*A*(B+1)) :
    ∃ c : Fin m × Fin A → M, (∀ i, c i ∈ box φ b B) ∧
      (∀ l < D, jet (φ X) y P c l = 0) ∧ (∃ i, c i ≠ 0) := by
  classical
  let N := B + m*P*r + A
  have jmem (u : Fin m × Fin A → box φ b B) (l : ℕ) :
      jet (φ X) y P (fun i => (u i).val) l ∈ box φ b N := by
    apply Submodule.sum_mem
    intro i _
    have h₀ := box_power_mul φ b hr hy (u i).property (P*i.1.val)
    have h₁ := box_shift φ b h₀ (i.2.val-l)
    have h₂ : i.2.val-l+(P*i.1.val*(0+r)+B) ≤ N := by
      have h₃ : P*i.1.val*(0+r) ≤ m*P*r := by
        rw [zero_add,Nat.mul_comm P]
        exact Nat.mul_le_mul_right r (Nat.mul_le_mul_right P i.1.isLt.le)
      unfold N
      have := i.2.isLt
      omega
    rw [←nsmul_eq_mul]
    exact (box φ b N).toAddSubmonoid.nsmul_mem (box_mono φ b h₂ h₁) _
  let L : (Fin m × Fin A → box φ b B) →ₗ[k] (Fin D → box φ b N) := {
    toFun u := fun l => ⟨jet (φ X) y P (fun i => (u i).val) l.val,jmem u l.val⟩
    map_add' := by
      intro u v
      ext l
      simp only [jet,Pi.add_apply,Submodule.coe_add,mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro z u
      ext l
      simp only [jet,Pi.smul_apply,Submodule.coe_smul_of_tower,mul_smul_comm,
        RingHom.id_apply,Finset.smul_sum] }
  obtain ⟨fB,hB⟩ := box_dim φ b hb B
  obtain ⟨fN,hN⟩ := box_dim φ b hb N
  have hlt : finrank k (Fin D → box φ b N) < finrank k (Fin m × Fin A → box φ b B) := by
    simp only [Module.finrank_pi_fintype,hN,hB,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,Fintype.card_prod,smul_eq_mul]
    rw [mul_left_comm D, mul_left_comm (m*A)]
    exact Nat.mul_lt_mul_of_pos_left hd Fintype.card_pos
  obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=L) hlt)
  refine ⟨fun i => (u i).val, fun i => (u i).property, ?_, ?_⟩
  · intro l hl
    exact congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hu) (⟨l,hl⟩ : Fin D))
  · by_contra! he
    exact hne (funext fun i => Subtype.ext (he i))

end GeomCheb4

namespace GeomCheb4

private lemma val_pow_sub {M : Type} [Field M] (T : ValuationSubring M)
    {a b : M} (ha : a ∈ T) (hb : b ∈ T) (j : ℕ) :
    T.valuation (a ^ j - b ^ j) ≤ T.valuation (a - b) := by
  induction j with
  | zero => rw [pow_zero, pow_zero, sub_self, map_zero]; exact zero_le
  | succ j ih =>
    rw [show a ^ (j+1) - b ^ (j+1) = (a ^ j - b ^ j) * a + b ^ j * (a - b) by ring]
    apply T.valuation.map_add_le
    · rw [map_mul]
      exact (mul_le_of_le_one_right zero_le ((T.valuation_le_one_iff _).mpr ha)).trans ih
    · rw [map_mul]
      exact mul_le_of_le_one_left zero_le ((T.valuation_le_one_iff _).mpr
        (T.toSubring.pow_mem hb j))

theorem local_witness {M : Type} [Field M] {m A : ℕ} (t y : M) (P D : ℕ)
    (c : Fin m × Fin A → M) (u : M →+* M) (T : ValuationSubring M)
    (w : M) (hw : T.valuation w < 1) (ht : t ∈ T) (hy : y ∈ T)
    (hc : ∀ i, c i ∈ T) (hu : ∀ x ∈ T, u x ∈ T)
    (ht' : T.valuation (t-u t) ≤ T.valuation w)
    (hy' : T.valuation (y^P - (u y)^P) ≤ T.valuation w ^ D)
    (hj : ∀ l < D, jet t y P c l = 0) :
    T.valuation (witness t y P c u) ≤ T.valuation w ^ D := by
  have hjet (l : ℕ) : jet t y P c l ∈ T := by
    unfold jet
    apply T.toSubring.sum_mem
    intro i _
    exact mul_mem (natCast_mem T.toSubring _) (mul_mem (T.toSubring.pow_mem ht _)
      (mul_mem (T.toSubring.pow_mem hy _) (hc i)))
  have hmain : T.valuation (witness t (u y) P c u) ≤ T.valuation w ^ D := by
    rw [jet_expansion]
    refine T.valuation.map_sum_le fun l _ => ?_
    by_cases hl : l < D
    · rw [hj l hl, map_zero, mul_zero, map_zero]
      exact zero_le
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right zero_le
      ((T.valuation_le_one_iff _).mpr (hu _ (hjet l)))).trans
      ((pow_le_pow_left₀ zero_le ht' l).trans (pow_le_pow_of_le_one zero_le hw.le (le_of_not_gt hl)))
  have herr : T.valuation (witness t y P c u - witness t (u y) P c u) ≤ T.valuation w ^ D := by
    unfold witness
    rw [← Finset.sum_sub_distrib]
    refine T.valuation.map_sum_le fun i _ => ?_
    rw [← mul_sub, ← sub_mul, map_mul, map_mul]
    apply (mul_le_of_le_one_left zero_le ((T.valuation_le_one_iff _).mpr (hu _ (hc i)))).trans
    apply (mul_le_of_le_one_right zero_le
      ((T.valuation_le_one_iff _).mpr (T.toSubring.pow_mem ht i.2.val))).trans
    exact (val_pow_sub T (T.toSubring.pow_mem hy P) (T.toSubring.pow_mem (hu _ hy) P)
      i.1.val).trans hy'
  simpa only [sub_add_cancel] using T.valuation.map_add_le herr hmain

end GeomCheb4

namespace GeomCheb4

open Polynomial

theorem apply_jets {k M : Type} [Field k] [Finite k] [Field M] [Algebra k M]
    [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] {m A : ℕ}
    (p : k[X]) (hp : Irreducible p) (T : ValuationSubring M)
    (h : ∀ f : k[X], algebraMap (RatFunc k) M (algebraMap k[X] (RatFunc k) f) ∈ T)
    (hu : ∀ f : k[X], algebraMap (RatFunc k) M (algebraMap k[X] (RatFunc k) f) ∈
      T.nonunits ↔ p ∣ f) (n P D : ℕ) (hb : Module.finrank (RatFunc k) M * D ≤ Nat.card k ^ P)
    (s : M ≃ₐ[RatFunc k] M) (hs : ∀ x, s x ∈ T ↔ x ∈ T)
    (hg : ∀ x ∈ T, T.valuation ((s x) ^ (Nat.card k ^ n) - x) < 1)
    (y : M) (hy : y ∈ T) (c : Fin m × Fin A → M) (hc : ∀ i, c i ∈ T) :
    let t := algebraMap (RatFunc k) M (algebraMap k[X] (RatFunc k) X)
    (∀ l < D, jet t y (Nat.card k ^ P) c l = 0) →
      T.valuation (witness t y (Nat.card k ^ P) c ((qFrob k M n).comp s.toRingEquiv.toRingHom)) ≤
        T.valuation (algebraMap (RatFunc k) M (algebraMap k[X] (RatFunc k) p)) ^ D := by
  intro t hj
  let u := (qFrob k M n).comp s.toRingEquiv.toRingHom
  let a := algebraMap k[X] (RatFunc k) p
  let w := algebraMap (RatFunc k) M a
  have hw : T.valuation w < 1 := T.mem_nonunits_iff.mp ((hu p).mpr dvd_rfl)
  have huT : ∀ x ∈ T, u x ∈ T := fun x hx =>
    T.toSubring.pow_mem ((hs x).mpr hx) (Nat.card k ^ n)
  have hu' : ∀ x ∈ T, T.valuation (x - u x) < 1 := by
    intro x hx
    rw [T.valuation.map_sub_swap]
    exact hg x hx
  have hbase := (base_bounds p hp T h hu).1
  have ht : t ∈ T := h X
  have ht' : T.valuation (t - u t) ≤ T.valuation w := by
    let z := algebraMap k[X] (RatFunc k) X
    have he : algebraMap (RatFunc k) M (z - z ^ (Nat.card k ^ n)) = t - u t := by
      rw [map_sub, map_pow]
      change t - t ^ (Nat.card k ^ n) = t - (s t) ^ (Nat.card k ^ n)
      rw [show s t = t from s.commutes z]
    rw [← he]
    exact hbase _ (by rw [he]; exact hu' _ ht)
  have hy' : T.valuation (y ^ (Nat.card k ^ P) - (u y) ^ (Nat.card k ^ P)) ≤
      T.valuation w ^ D := by
    have hr := ram_bound T a hbase (y - u y) (hu' y hy)
    change T.valuation (qFrob k M P y - qFrob k M P (u y)) ≤ _
    rw [← map_sub, qFrob_apply, map_pow]
    refine (pow_le_pow_of_le_one zero_le (hu' y hy).le hb).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ zero_le hr D
  exact local_witness t y (Nat.card k ^ P) D c u T w hw ht hy hc huT ht' hy' hj

end GeomCheb4

namespace GeomCheb4

open Polynomial

theorem box_integral {k M ι : Type} [Field k] [Field M] [Algebra k M]
    [Fintype ι] [Nonempty ι] (φ : k[X] →ₐ[k] M) (b : ι → M) (r : ℕ)
    (hr : ∀ i j, b i * b j ∈ box φ b r) (T : ValuationSubring M)
    (ht : ∀ f, φ f ∈ T) (n : ℕ) {x : M} (hx : x ∈ box φ b n) : x ∈ T := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => T.valuation (b j)) Finset.univ_nonempty
  have bound {d : ℕ} {y : M} (hy : y ∈ box φ b d) :
      T.valuation y ≤ T.valuation (b i) := by
    obtain ⟨f, _, rfl⟩ := (mem_box φ b).mp hy
    refine T.valuation.map_sum_le fun j hj => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le ((T.valuation_le_one_iff _).mpr (ht _))).trans
      (hi j hj)
  have hs := bound (hr i i)
  rw [map_mul] at hs
  apply T.mem_of_valuation_le_one
  apply (bound hx).trans
  by_contra! h
  have he := mul_lt_mul_of_pos_right h (zero_lt_one.trans h)
  rw [one_mul] at he
  exact he.not_ge hs

end GeomCheb4

namespace GeomCheb4
open Polynomial
variable {k K M : Type} [Field k] [Field K] [Field M] [Algebra k M] [Algebra K M]
  [Algebra k[X] K] [IsFractionRing k[X] K] [FiniteDimensional K M] [IsGalois K M]
  (φ : k[X] →ₐ[k] M)
  (hφ : ∀ f : k[X], φ f = algebraMap K M (algebraMap k[X] K f))
  (b : (M ≃ₐ[K] M) → M)

def boundedBy (z : M) (d : ℕ) : Prop :=
  ∀ (a : ℕ) (x : M), x ∈ box φ b a → z * x ∈ box φ b (d+a)

theorem bound_prod {ι : Type} (S : Finset ι) (f : ι → M) (d : ℕ)
    (h : ∀ i ∈ S, boundedBy φ b (f i) d) : boundedBy φ b (∏ i ∈ S, f i) (S.card * d) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro a x hx
    simpa using hx
  | @insert i S hi ih =>
    intro a x hx
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul,mul_assoc,
      show S.card*d+d+a = d+(S.card*d+a) by omega]
    exact h i (Finset.mem_insert_self _ _) _ _
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) a x hx)

include hφ in
theorem bound_witness {r : ℕ} (hr : ∀ i j, b i * b j ∈ box φ b r)
    (hact : ∀ σ i : M ≃ₐ[K] M, σ (b i) = b (σ * i))
    {m A B P Q : ℕ} (y : M) (hy : y ∈ box φ b 0)
    (c : Fin m × Fin A → M) (hc : ∀ i, c i ∈ box φ b B)
    (u : M →+* M) (s : M ≃ₐ[K] M) (hu : ∀ x, u x = (s x)^Q) (σ : M ≃ₐ[K] M) :
    boundedBy φ b (σ (witness (φ X) y P c u)) (Q*(B+r) + (m*P*r+A)) := by
  intro a x hx
  have ht : σ (φ X) = φ X := by rw [hφ,σ.commutes]
  have hy' := box_action φ hφ hact hy σ
  unfold witness
  rw [map_sum,Finset.sum_mul]
  apply Submodule.sum_mem
  intro i _
  have h' := box_action φ hφ hact (box_action φ hφ hact (hc i) s) σ
  have h₁ := box_power_mul φ b hr hy' hx (P*i.1.val)
  have h₂ := box_shift φ b h₁ i.2.val
  have h₃ := box_power_mul φ b hr h' h₂ Q
  have h₄ : P*i.1.val*(0+r) ≤ m*P*r := by
    rw [zero_add,Nat.mul_comm P]
    exact Nat.mul_le_mul_right r (Nat.mul_le_mul_right P i.1.isLt.le)
  simp only [map_mul,hu,map_pow,ht,←pow_mul]
  rw [mul_assoc (σ (s (c i)) ^ Q), mul_comm _ ((φ X) ^ i.2.val), mul_assoc ((φ X) ^ i.2.val)]
  apply box_mono φ b _ h₃
  have := i.2.isLt
  omega

end GeomCheb4

namespace GeomCheb4
open Polynomial
variable {k K M : Type} [Field k] [Field K] [Field M] [Finite k] [Algebra k M] [Algebra K M]
  [Algebra k[X] K] [IsFractionRing k[X] K] [FiniteDimensional K M] [IsGalois K M]
  (φ : k[X] →ₐ[k] M)
  (hφ : ∀ f : k[X], φ f = algebraMap K M (algebraMap k[X] K f))
  (b : (M ≃ₐ[K] M) → M)

noncomputable def test (k : Type) [Field k] [Finite k] [Algebra k M] (t y : M) (P n : ℕ) {m A : ℕ} (c : Fin m × Fin A → M)
    (s : M ≃ₐ[K] M) : M :=
  witness t y (Nat.card k ^ P) c ((qFrob k M n).comp s.toRingEquiv.toRingHom)

include hφ in
theorem norm_polynomial (hb : ScalarIndependent K b) (S : Finset (M ≃ₐ[K] M))
    (f : (M ≃ₐ[K] M) → M) (h0 : ∀ s, f s ≠ 0) (d : ℕ)
    (hbd : ∀ σ s : M ≃ₐ[K] M, boundedBy φ b (σ (f s)) d) :
    ∃ p : k[X], p ≠ 0 ∧ p.natDegree ≤ Fintype.card (M ≃ₐ[K] M) * (S.card * d) ∧
      φ p = ∏ σ : M ≃ₐ[K] M, σ (∏ s ∈ S, f s) := by
  let z := ∏ s ∈ S, f s
  have hz : z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => h0 s
  have hz' (σ : M ≃ₐ[K] M) : boundedBy φ b (σ z) (S.card * d) := by
    unfold z
    rw [map_prod]
    exact bound_prod φ b S (fun s => σ (f s)) d (fun s _ => hbd σ s)
  have hn := bound_prod φ b Finset.univ (fun σ : M ≃ₐ[K] M => σ z) (S.card*d) (fun σ _ => hz' σ)
  have ht := hn 0 (b 1) (box_basis φ b _)
  rw [Nat.add_zero,Finset.card_univ] at ht
  obtain ⟨p,hp,he⟩ := box_scalar φ hφ hb _ (invariant_product z) ht
  refine ⟨p,?_,hp,he⟩
  intro hp0
  rw [hp0,map_zero] at he
  exact (Finset.prod_ne_zero_iff.mpr fun (σ : M ≃ₐ[K] M) _ => (map_ne_zero_iff σ σ.injective).mpr hz) he.symm

include hφ in
theorem test_integral (hact : ∀ σ i : M ≃ₐ[K] M, σ (b i) = b (σ * i))
    {r : ℕ} (hr : ∀ i j, b i * b j ∈ box φ b r)
    {m A B P n : ℕ} (y : M) (hy : y ∈ box φ b 0)
    (c : Fin m × Fin A → M) (hc : ∀ i, c i ∈ box φ b B)
    (U : ValuationSubring M) (ht : ∀ f, φ f ∈ U) (s : M ≃ₐ[K] M) :
    test (k:=k) (φ X) y P n c s ∈ U := by
  have hy' := box_integral φ b r hr U ht 0 hy
  unfold test witness
  apply sum_mem
  intro i _
  have hh := box_integral φ b r hr U ht B (box_action φ hφ hact (hc i) s)
  exact mul_mem (pow_mem hh (Nat.card k ^ n))
    (mul_mem (pow_mem (pow_mem hy' _) _) (pow_mem (ht X) _))

theorem prod_small {ι : Type} (U : ValuationSubring M) (f : ι → M) (S : Finset ι)
    (i : ι) (hi : i ∈ S) (hf : ∀ j, f j ∈ U) :
    U.valuation (∏ j ∈ S, f j) ≤ U.valuation (f i) := by
  classical
  rw [←Finset.mul_prod_erase _ f hi,map_mul]
  exact mul_le_of_le_one_right zero_le
    ((U.valuation_le_one_iff _).mpr (prod_mem fun j _ => hf j))

end GeomCheb4

namespace GeomCheb4
open Polynomial Module

set_option maxHeartbeats 2000000 in
theorem rational_large (k : Type) [Field k] [Finite k] : HasLarge (RatFunc k) := by
  classical
  intro M _ _ _ _ g N
  let : Algebra k M := ((algebraMap (RatFunc k) M).comp (algebraMap k (RatFunc k))).toAlgebra
  let : IsScalarTower k (RatFunc k) M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let G := M ≃ₐ[RatFunc k] M
  let q := Nat.card k
  let S := compatible k M g
  let m := S.card
  let d := Fintype.card G
  have hq : 1 < q := Finite.one_lt_card
  have hgS : g ∈ S := compatible_self k M g
  have hm : 0 < m := Finset.card_pos.mpr ⟨g,hgS⟩
  have hd : 0 < d := Fintype.card_pos
  obtain ⟨φ,hφ,ht,hst⟩ := rational_setup k M
  obtain ⟨b,r,hi,hact,hb,hb',hr⟩ := regular_basis φ hφ
  let y := b 1
  have hy : y ∈ box φ b 0 := box_basis φ b _
  have hinj : Function.Injective fun s : G => s y := by
    intro s s' he
    apply hi
    simpa only [y,hact,mul_one] using he
  obtain ⟨B,D,P,A,hD,hscale,hRam,hDim⟩ :=
    aux_size hm hq r (finrank (RatFunc k) M)
  obtain ⟨c,hc,hj,⟨i₀,hi₀⟩⟩ :=
    kernel_coefficients φ b hb' hr y hy m A (q^P) B D hDim
  have hInjP : Function.Injective fun s : G => s (y ^ (q^P)) := by
    intro s s' he
    apply hinj
    simp only [map_pow] at he
    exact (qFrob k M P).injective he
  obtain ⟨b₀,hb₀⟩ := compatible_indep k M g (φ X) (y ^ (q^P)) ht hst hInjP A
  obtain ⟨b₁,hb₁⟩ := final_margin (P:=P) (A:=A) hq hd hscale
  obtain ⟨n,hn,hg⟩ := choose_degree k M g (b₀+b₁+N)
  have hn₀ : b₀ ≤ n := by omega
  have hn₁ : b₁ ≤ n := by omega
  have hn' : 0 < n := by omega
  have hN : N < q^n := (show N < n by omega).trans
    (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hq n))
  let f : G → M := test k (φ X) y P n c
  have hf (s : G) : f s ≠ 0 := by
    intro he
    have hzero := hb₀ n hn₀ (fun i => (s (c i))^(q^n)) (fun i => ⟨s (c i),rfl⟩) he i₀
    exact hi₀ (s.injective (by
      rw [map_zero]
      apply (qFrob k M n).injective
      rw [map_zero]
      exact hzero))
  let R := q^n * (B+r) + (m * q^P * r + A)
  have hbd (σ s : G) : boundedBy φ b (σ (f s)) R :=
    bound_witness φ hφ b hr hact y hy c hc
      ((qFrob k M n).comp s.toRingEquiv.toRingHom) s (fun _ => rfl) σ
  let V := S.erase g
  let z := ∏ s ∈ V, f s
  obtain ⟨a,ha,hdeg,he⟩ := norm_polynomial φ hφ b hb V f hf R hbd
  have hsv : V.card = m-1 := Finset.card_erase_of_mem hgS
  rw [hsv] at hdeg
  obtain ⟨p,hp,hpn,hnd⟩ := large_prime k n (d*D) hn' (Nat.mul_pos hd hD) a ha
    (hdeg.trans_lt (hb₁ n hn₁))
  rw [hφ] at he
  have hloc := missing k M g n D hn' hg p a hp hpn z he hnd
  suffices H : ∃ v : {V : ValuationSubring (RatFunc k) // IsDiscreteValuationRing V},
      Nat.card (IsLocalRing.ResidueField v.val) = q^n ∧
      ∃ T : ValuationSubring M, T.comap (algebraMap (RatFunc k) M) = v.val ∧
        (∀ x, g x ∈ T ↔ x ∈ T) ∧
        ∀ x ∈ T, T.valuation ((g x) ^ (q ^ n) - x) < 1 by
    obtain ⟨v,hv,T,hT,hs,ht'⟩ := H
    refine ⟨v,by rw [hv]; exact hN,T,hT,hs,?_⟩
    rw [hv]
    exact ht'
  apply hloc
  intro U hU hu s hs hne hs' hu'
  have hU' (p : k[X]) : φ p ∈ U := by rw [hφ]; exact hU p
  have hmem (s : G) : f s ∈ U :=
    test_integral φ hφ b hact hr y hy c hc U hU' s
  apply (prod_small U f V s (Finset.mem_erase.mpr ⟨hne,hs⟩) hmem).trans
  have hj' := hj
  rw [hφ] at hj'
  have hw := apply_jets p hp U hU hu n P D hRam s hs' hu' y
    (box_integral φ b r hr U hU' _ hy) c (fun i => box_integral φ b r hr U hU' _ (hc i)) hj'
  unfold f test
  rw [hφ]
  exact hw

end GeomCheb4

set_option maxHeartbeats 1800000 in
theorem Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev : (by
  classical
  exact
    ∀ (k F : Type) [Field k] [Finite k] [Field F]
      [Algebra (RatFunc k) F] [FunctionField k F],
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let q := Nat.card k
    let size := fun v : P => Nat.card (IsLocalRing.ResidueField v.val)
    let above := fun (L : Type) [Field L] [Algebra F L]
      (v : P) (T : ValuationSubring L) =>
      T.comap (algebraMap F L) = v.val
    let stable := fun (L : Type) [Field L] [Algebra F L]
      (T : ValuationSubring L) (s : L ≃ₐ[F] L) =>
      (∀ x : L, s x ∈ T ↔ x ∈ T)
    let geom := fun (L : Type) [Field L] [Algebra F L]
      (v : P) (T : ValuationSubring L) (s : L ≃ₐ[F] L) =>
      stable L T s ∧ ∀ x ∈ T, T.valuation ((s x) ^ size v - x) < 1
    let E := AlgebraicClosure F
    let G := E ≃ₐ[F] E
    let isConstElt := fun x : E => ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x
    let deg := fun (s : G) (n : ℕ) =>
      ∀ x : E, isConstElt x → (s x) ^ (q ^ n) = x
    let isLift := fun (v : P) (s : G) =>
      ∃ T : ValuationSubring E, above E v T ∧ geom E v T s
    (∀ v : P, ∃ n : ℕ, 0 < n ∧ size v = q ^ n ∧
      (∃ T : ValuationSubring E, above E v T) ∧
      (∀ T : ValuationSubring E, above E v T → ∃ s : G, geom E v T s) ∧
      (∀ s : G, isLift v s → deg s n)) ∧
    (∀ (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
      (g : L ≃ₐ[F] L) (B : Finset P) (N : ℕ),
      ∃ v : P, v ∉ B ∧ (∃ n : ℕ, N < n ∧ size v = q ^ n) ∧
        (∀ T : ValuationSubring L, above L v T →
          IsDiscreteValuationRing T ∧
          (∀ s : L ≃ₐ[F] L, stable L T s →
            (∀ x ∈ T, T.valuation (s x - x) < 1) → s = 1) ∧
          (∃ a : L ≃ₐ[F] L, ∀ s : L ≃ₐ[F] L,
            geom L v T s ↔ s = a * g * a⁻¹)) ∧
        (∀ s : L ≃ₐ[F] L,
          (∃ T : ValuationSubring L, above L v T ∧ geom L v T s) ↔
          ∃ a : L ≃ₐ[F] L, s = a * g * a⁻¹)) ∧
    (∀ (B : Finset P) (N : ℕ) (fr : P → G), (∀ v, isLift v (fr v)) →
      Dense {s : G | ∃ v : P, v ∉ B ∧ (∃ n : ℕ, N < n ∧ size v = q ^ n) ∧
        ∃ a : G, (∃ j : ℕ, deg a j) ∧ s = a * fr v * a⁻¹})) := by
  classical
  intro k F _ _ _ _ _
  exact GeomCheb4.fullOfLarge k F (GeomCheb4.integral_off k F)
    (GeomCheb4.descent k F (GeomCheb4.rational_large k))
