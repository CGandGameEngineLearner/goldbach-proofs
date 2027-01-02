import Conjectures.Liuxiv.ParabolicInductionSection
import Conjectures.Liuxiv.CyclicSphericalQuotient
import Conjectures.LanglandsBridges.DanusShrinkBadLevel
import Conjectures.LanglandsBridges.DanusModulusLevel
import Conjectures.LanglandsBridges.DanusLocalIwasawaSupport

noncomputable section
namespace Liuxiv.PrescribedSphericalSection
open RestrictedProduct RestrictedProductFixedVectors LocalFactorAdmissibility
open ParabolicInductionSection CyclicSphericalQuotient
open scoped RestrictedProduct

variable {ι : Type} [DecidableEq ι] {H : ι → Type}
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
    (K : ∀ i, Subgroup (H i)) (S : Finset ι)
    {M V : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [AddCommGroup V] [Module ℂ V]
    {P : Subgroup (Πʳ i, [H i, K i])} (pr : P →* M)
    (δ : P →* ℂˣ) (τ : Representation ℂ M V) (v : V)

open RestrictedProductLevelSplit LocalFactorExtraction

omit [DecidableEq ι] [∀ i, IsTopologicalGroup (H i)] in
private theorem rectangle
    (basis : ∀ i ∈ S, ∀ U : Set (H i), IsOpen U → 1 ∈ U →
      ∃ L : Subgroup (H i), IsOpen (L : Set (H i)) ∧
        IsCompact (L : Set (H i)) ∧ (L : Set (H i)) ⊆ U)
    (U : Set (∀ i : S, H i.val)) (ho : IsOpen U) (hu : 1 ∈ U) :
    ∃ L : ∀ i : S, Subgroup (H i.val), (∀ i, IsOpen (L i : Set (H i.val))) ∧
      (∀ i, IsCompact (L i : Set (H i.val))) ∧ ∀ x, (∀ i, x i ∈ L i) → x ∈ U := by
  have hm := ho.mem_nhds hu
  rw [nhds_pi, Filter.mem_pi] at hm
  obtain ⟨T, _, A, ha, hsub⟩ := hm
  choose B hB hBo h1 using fun i => mem_nhds_iff.mp (ha i)
  choose L hl hc hs using fun i : S => basis i.val i.property (B i) (hBo i) (h1 i)
  exact ⟨L, hl, hc, fun x hx => hsub fun i _ => hB i (hs i (hx i))⟩

-- Replace the bad coordinates by a separate finite tuple. The first
-- variable can range over the original compact level, without separation assumptions.
private theorem initial
    (hK : standard K K) (hP : IsClosed (P : Set (Πʳ i, [H i, K i])))
    (basis : ∀ i ∈ S, ∀ U : Set (H i), IsOpen U → 1 ∈ U →
      ∃ L : Subgroup (H i), IsOpen (L : Set (H i)) ∧
        IsCompact (L : Set (H i)) ∧ (L : Set (H i)) ⊆ U)
    (hp : Continuous pr) (hs : smooth τ)
    (hU : ∀ p : P, p.val ∈ level K K S → τ (pr p) v = v) :
    ∃ J : ∀ i, Subgroup (H i), standard K J ∧ (∀ i, J i ≤ K i) ∧
      (∀ i ∉ S, J i = K i) ∧ ∀ p : P, p.val ∈ level K J ∅ → τ (pr p) v = v := by
  classical
  have : Fact (∀ i, IsOpen (K i : Set (H i))) := ⟨hK.2.1⟩
  let A := Πʳ i, [H i, K i]
  let B := ∀ i : S, H i.val
  let E := splitFinsetMulEquiv K S
  let j : A × B →* A := MonoidHom.mk' (fun z => E.symm (z.2, (E z.1).2)) (by
    intro x y
    rw [← map_mul]
    rfl)
  have hj : Continuous j := (splitFinsetHomeomorph K S).symm.continuous.comp
    (continuous_snd.prodMk (((splitFinsetHomeomorph K S).continuous.comp continuous_fst).snd))
  have hbad (z : A × B) (i : ι) (hi : i ∈ S) : j z i = z.2 ⟨i,hi⟩ :=
    splitFinsetMulEquiv_symm_apply_of_mem K S _ hi
  have hgood (z : A × B) (i : ι) (hi : i ∉ S) : j z i = z.1 i :=
    splitFinsetMulEquiv_symm_apply_of_notMem K S _ hi
  let Q := P.comap j
  let q : Q →* P := (j.comp Q.subtype).codRestrict P (fun z => z.property)
  have hq : Continuous q := (hj.comp continuous_subtype_val).subtype_mk _
  have hpr : Continuous (pr.comp q) :=
    continuous_of_continuousAt_one (pr.comp q) (hp.comp hq).continuousAt
  have hb (U : Set B) (ho : IsOpen U) (hu : 1 ∈ U) :
      ∃ L : Subgroup B, IsOpen (L : Set B) ∧ IsCompact (L : Set B) ∧ (L : Set B) ⊆ U := by
    obtain ⟨L, hl, hc, hs'⟩ := rectangle S basis U ho hu
    refine ⟨Subgroup.pi Set.univ L, ?_, ?_, fun x hx => hs' x (fun i => hx i trivial)⟩
    · exact isOpen_set_pi (s := fun i : S => (L i : Set (H i.val))) Set.finite_univ
        (fun i _ => hl i)
    · exact isCompact_univ_pi (s := fun i : S => (L i : Set (H i.val))) hc
  have hu (z : Q) (hx : z.val.1 ∈ level K K ∅) (hy : z.val.2 = 1) : τ (pr (q z)) v = v := by
    apply hU
    change j z.val ∈ level K K S
    constructor
    · intro i hi
      rw [hbad _ i hi, hy]; rfl
    · intro i
      by_cases hi : i ∈ S
      · rw [hbad _ i hi, hy]; exact (K i).one_mem
      · rw [hgood _ i hi]; exact hx.2 i
  obtain ⟨L, hLo, _, hLv⟩ := Conjectures.LanglandsBridges.DanusShrinkBadLevel A B V
    Q (level K K ∅) ((τ.comp pr).comp q) v (level_topology K K hK.2.1 hK).1
    (hP.preimage hj) hb ((hs v).comp_continuous hpr) hu
  obtain ⟨T, ht, htc, htl⟩ := rectangle S basis _ hLo L.one_mem
  let J := fun i => if hi : i ∈ S then T ⟨i,hi⟩ ⊓ K i else K i
  have hjk (i) : J i ≤ K i := by unfold J; split <;> simp
  have hjg (i) (hi : i ∉ S) : J i = K i := by simp [J, hi]
  refine ⟨J, ⟨?_, ?_, S.finite_toSet.subset ?_⟩, hjk, hjg, ?_⟩
  · intro i
    unfold J
    split
    · rename_i hi
      exact (htc ⟨i,hi⟩).inter_right ((K i).isClosed_of_isOpen (hK.2.1 i))
    · exact hK.1 i
  · intro i
    unfold J
    split
    · rename_i hi
      exact (ht ⟨i,hi⟩).inter (hK.2.1 i)
    · exact hK.2.1 i
  · exact fun i hi => by_contra fun hn => hi (hjg i hn)
  · intro x hx
    let z : A × B := (x.val, (E x.val).1)
    have he : j z = x.val := E.symm_apply_apply _
    let y : Q := ⟨z, show j z ∈ P from he.symm ▸ x.property⟩
    have heq : q y = x := Subtype.ext he
    rw [← heq]
    apply hLv y ⟨by simp, fun i => hjk i (hx.2 i)⟩
    apply htl
    intro i
    have hi := hx.2 i.val
    simp only [J, dite_eq_left i.property] at hi
    exact hi.1

omit [DecidableEq ι] [IsTopologicalGroup M] [TopologicalSpace M] in
private theorem modulus (hK : standard K K) (hP : IsClosed (P : Set (Πʳ i, [H i, K i])))
    (hd : Continuous fun p => (δ p : ℂ))
    (hpos : ∀ p, ∃ r : ℝ, 0 < r ∧ (δ p : ℂ) = r)
    (J : ∀ i, Subgroup (H i)) (hJ : standard K J)
    (hv : ∀ p : P, p.val ∈ level K J ∅ → τ (pr p) v = v) :
    ∀ p : P, p.val ∈ level K J ∅ → δ p = 1 := by
  have : Fact (∀ i, IsOpen (K i : Set (H i))) := ⟨hK.2.1⟩
  let d : P →* ℝ := {
    toFun p := ‖(δ p : ℂ)‖
    map_one' := by simp
    map_mul' a b := by rw [map_mul, Units.val_mul, norm_mul] }
  have h := Conjectures.LanglandsBridges.DanusModulusLevel _ V P (level K J ∅) d (τ.comp pr) v
    hP (level_topology K J hK.2.1 hJ).1 hd.norm (fun p => norm_pos_iff.mpr (δ p).ne_zero) hv
  intro p hp
  obtain ⟨r, hr, he⟩ := hpos p
  have ht : ‖(δ p : ℂ)‖ = 1 := (h p hp).1
  rw [he, Complex.norm_of_nonneg hr.le] at ht
  exact Units.ext (he.trans (by rw [ht, Complex.ofReal_one]; rfl))

section Single
variable (J : ∀ i, Subgroup (H i)) (i : ι) (hji : J i = K i)

omit [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)] in
private theorem conjugate (a : Πʳ i, [H i, K i]) (x : H i) :
    a * mulSingleMonoidHom K i x * a⁻¹ = mulSingleMonoidHom K i (a i * x * (a i)⁻¹) := by
  apply RestrictedProduct.ext
  intro j
  change a j * mulSingle K i x j * (a j)⁻¹ = mulSingle K i _ j
  by_cases h : j = i
  · subst j; rw [mulSingle_eq_same, mulSingle_eq_same]
  · rw [mulSingle_eq_of_ne K _ h, mulSingle_eq_of_ne K _ h, mul_one, mul_inv_cancel]

include hji in
omit [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)] in
private theorem atLevel {x : H i} (hx : x ∈ K i) :
    mulSingleMonoidHom K i x ∈ level K J ∅ :=
  single_mem K J i (hji.symm ▸ hx)

include hji in
omit [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)] in
private theorem support
    (lift : H i → P) (hi : ∀ x : H i, ∃ k ∈ K i,
      mulSingle K i x = (lift x).val * mulSingle K i k)
    (g : Πʳ i, [H i, K i]) (hg : ∀ p : P, p.val⁻¹ * g ∉ level K J ∅) (x : H i) :
    ∀ p : P, p.val⁻¹ * (g * mulSingleMonoidHom K i x) ∉ level K J ∅ := by
  let j := mulSingleMonoidHom K i
  let L := level K J ∅
  have hI : ∀ z ∈ j.range, ∃ p : P, ∃ t : L, z = p.val * t.val := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨k, hk, he⟩ := hi y
    exact ⟨lift y, ⟨j k, atLevel K J i hji hk⟩, he⟩
  have hN : ∀ z ∈ L, ∀ y ∈ j.range, z*y*z⁻¹ ∈ j.range := by
    rintro z _ _ ⟨y, rfl⟩
    exact ⟨_, (conjugate K i z y).symm⟩
  have he := (Conjectures.LanglandsBridges.DanusLocalIwasawaSupport _ P L j.range hI hN).2.1
    (j x) ⟨1, ⟨j x, x, rfl⟩, 1, by simp⟩ g
  intro p hp
  obtain ⟨q, t, ht⟩ := he.mp ⟨p, ⟨_, hp⟩, (mul_inv_cancel_left p.val (g * j x)).symm⟩
  apply hg q
  rw [ht, inv_mul_cancel_left]
  exact t.property

variable {X : Type} [AddCommGroup X] [Module ℂ X]
  (π : Representation ℂ (Πʳ i, [H i, K i]) X) (x : X)

include hji in
omit [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)] in
private theorem oneFixed (hx : ∀ g ∈ level K J ∅, π g x = x) :
    x ∈ invariants (π.comp (mulSingleMonoidHom K i)) (K i) :=
  fun a => hx _ (atLevel K J i hji a.property)

include hji in
private theorem operatorFixed (hK : standard K K) (hx : ∀ g ∈ level K J ∅, π g x = x)
    (a : H i) : ∀ g ∈ level K J ∅,
      π g (operator (π.comp (mulSingleMonoidHom K i)) (K i) a x) =
        operator (π.comp (mulSingleMonoidHom K i)) (K i) a x := by
  classical
  intro g hg
  let j := mulSingleMonoidHom K i
  let ρ := π.comp j
  have hgi : g i ∈ K i := hji ▸ hg.2 i
  have hf := (double_coset ρ (K i) (hK.1 i) (hK.2.1 i) a x
    (oneFixed K J i hji π x hx) 1 1).1
  let b := g * (j (g i))⁻¹
  have hb : b ∈ level K J ∅ := (level K J ∅).mul_mem hg
    ((level K J ∅).inv_mem (atLevel K J i hji hgi))
  have hbi : b i = 1 := by
    change g i * (mulSingle K i (g i) i)⁻¹ = 1
    rw [mulSingle_eq_same, mul_inv_cancel]
  change π g (operator ρ (K i) a x) = _
  have hg' : g = b * j (g i) := (inv_mul_cancel_right _ _).symm
  have hfix : π (j (g i)) (operator ρ (K i) a x) = operator ρ (K i) a x := hf ⟨_,hgi⟩
  rw [hg', map_mul, mul_apply_eq_comp, hfix]
  let _ := (finite_cells (K i) (hK.1 i) (hK.2.1 i) a).fintype
  change π b (operator ρ (K i) a x) = operator ρ (K i) a x
  rw [operator, finsum_eq_sum_of_fintype, map_sum]
  apply Finset.sum_congr rfl
  intro z _
  change π b (π (mulSingleMonoidHom K i z.val.out) x) = _
  rw [← mul_apply_eq_comp, ← map_mul, (away_commute K i b hbi _).eq,
    map_mul, mul_apply_eq_comp, hx b hb]
  rfl

end Single

section Evaluation
variable (J : ∀ i, Subgroup (H i)) (i : ι) (hji : J i = K i)
  (h : ∀ p : P, p.val ∈ level K J ∅ → δ p = 1)
  (u : leviFixed pr τ (level K J ∅)) (lift : H i → P)
  (hi : ∀ x : H i, ∃ k ∈ K i, mulSingle K i x = (lift x).val * mulSingle K i k)

omit [TopologicalSpace M] [IsTopologicalGroup M] in
private theorem evaluate (hK : standard K K) (a : H i)
    (s : parabolicInd pr δ τ) (g : Πʳ i, [H i, K i]) :
    (operator ((rightAction pr δ τ).comp (mulSingleMonoidHom K i)) (K i) a s).val g =
      ∑ᶠ z : cells (K i) a, s.val (g * mulSingle K i z.val.out) := by
  let _ := (finite_cells (K i) (hK.1 i) (hK.2.1 i) a).fintype
  let ev : parabolicInd pr δ τ →ₗ[ℂ] V :=
    (LinearMap.proj g).comp (parabolicInd pr δ τ).subtype
  rw [operator, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact map_sum ev _ _

omit [TopologicalSpace M] [IsTopologicalGroup M] in
include hi hji in
private theorem atOne (hK : standard K K) (a : H i) :
    (operator ((rightAction pr δ τ).comp (mulSingleMonoidHom K i)) (K i) a
      (supportedSection pr δ τ (level K J ∅) h u).val).val 1 =
      ∑ᶠ z : cells (K i) a, (δ (lift z.val.out) : ℂ) • τ (pr (lift z.val.out)) u.val := by
  rw [evaluate K pr δ τ i hK]
  apply finsum_congr
  intro z
  obtain ⟨k, hk, he⟩ := hi z.val.out
  rw [one_mul, he]
  exact supportedSection_apply_mul pr δ τ _ h u (lift z.val.out) (atLevel K J i hji hk)

omit [TopologicalSpace M] [IsTopologicalGroup M] in
include hi hji in
private theorem local_iff (hK : standard K K) (eigen : H i → ℂ) :
    spectral ((rightAction pr δ τ).comp (mulSingleMonoidHom K i)) (K i) eigen
      (supportedSection pr δ τ (level K J ∅) h u).val ↔
    ∀ a : H i, (∑ᶠ z : cells (K i) a, (δ (lift z.val.out) : ℂ) • τ (pr (lift z.val.out)) u.val) =
      eigen a • u.val := by
  let L := level K J ∅
  let s := supportedSection pr δ τ L h u
  let π := rightAction pr δ τ
  let T := operator (π.comp (mulSingleMonoidHom K i)) (K i)
  have hs : s.val.val 1 = u.val := congrArg Subtype.val (evalOne_supportedSection pr δ τ L h u)
  have ht (a : H i) : (T a s.val).val 1 =
      ∑ᶠ z : cells (K i) a, (δ (lift z.val.out) : ℂ) • τ (pr (lift z.val.out)) u.val :=
    atOne K pr δ τ J i hji h u lift hi hK a
  constructor
  · rintro ⟨_, he⟩ a
    have he' : T a s.val = eigen a • s.val := he a
    rw [← ht, he']
    exact congrArg (eigen a • ·) hs
  · intro he
    refine ⟨oneFixed K J i hji π s.val s.property, ?_⟩
    intro a
    let b : rightFixed pr δ τ L := ⟨T a s.val, operatorFixed K J i hji π s.val hK s.property a⟩
    let c : rightFixed pr δ τ L := eigen a • s
    have h1 : b.val.val 1 = c.val.val 1 :=
      (ht a).trans ((he a).trans (congrArg (eigen a • ·) hs.symm))
    change b.val = c.val
    apply Subtype.ext
    funext g
    by_cases hg : ∃ p : P, p.val⁻¹ * g ∈ L
    · obtain ⟨p,hp⟩ := hg
      have hh := eq_on_support_of_evalOne_eq pr δ τ L b c h1 p hp
      rwa [mul_inv_cancel_left] at hh
    · have hoff : ∀ p : P, p.val⁻¹ * g ∉ L := not_exists.mp hg
      have hz : s.val.val g = 0 := supportedSection_apply_off pr δ τ L h u hoff
      change (T a s.val).val g = eigen a • s.val.val g
      rw [hz, smul_zero, show (T a s.val).val g = _ from evaluate K pr δ τ i hK a s.val g]
      apply finsum_eq_zero_of_forall_eq_zero
      intro z
      exact supportedSection_apply_off pr δ τ L h u (support K J i hji lift hi g hoff z.val.out)

end Evaluation

theorem prescribed
    (hK : standard K K) (hP : IsClosed (P : Set (Πʳ i, [H i, K i])))
    (basis : ∀ i ∈ S, ∀ U : Set (H i), IsOpen U → 1 ∈ U →
      ∃ L : Subgroup (H i), IsOpen (L : Set (H i)) ∧
        IsCompact (L : Set (H i)) ∧ (L : Set (H i)) ⊆ U)
    (hp : Continuous pr) (hs : smooth τ) (hv : v ≠ 0)
    (hd : Continuous fun p => (δ p : ℂ))
    (hpos : ∀ p, ∃ r : ℝ, 0 < r ∧ (δ p : ℂ) = r)
    (hU : ∀ p : P, p.val ∈ level K K S → τ (pr p) v = v)
    (lift : ∀ i, H i → P)
    (hi : ∀ i ∉ S, ∀ x : H i, ∃ k ∈ K i,
      mulSingle K i x = (lift i x).val * mulSingle K i k) :
    ∃ J₀ : ∀ i, Subgroup (H i), standard K J₀ ∧ (∀ i, J₀ i ≤ K i) ∧
      (∀ i ∉ S, J₀ i = K i) ∧
      ∀ J : ∀ i, Subgroup (H i), standard K J → (∀ i, J i ≤ J₀ i) →
        (∀ i ∉ S, J i = K i) →
        ∃ (h : ∀ p : P, p.val ∈ level K J ∅ → δ p = 1)
          (u : leviFixed pr τ (level K J ∅)), u.val = v ∧
          let s := (supportedSection pr δ τ (level K J ∅) h u).val
          s.val 1 = v ∧ s ≠ 0 ∧
          ∀ Λ : ∀ i, H i → ℂ, joint K J S Λ (rightAction pr δ τ) s ↔
            ∀ i ∉ S, ∀ a : H i,
              (∑ᶠ z : cells (K i) a,
                (δ (lift i z.val.out) : ℂ) • τ (pr (lift i z.val.out)) v) = Λ i a • v := by
  obtain ⟨J₀, h₀, hle, hg, hfix⟩ := initial K S pr τ v hK hP basis hp hs hU
  refine ⟨J₀, h₀, hle, hg, ?_⟩
  intro J hJ hJJ hgood
  have hlev : ∀ p : P, p.val ∈ level K J ∅ → τ (pr p) v = v := by
    intro p hmem
    exact hfix p ⟨hmem.1, fun i => hJJ i (hmem.2 i)⟩
  let u : leviFixed pr τ (level K J ∅) := ⟨v,hlev⟩
  have h := modulus K pr δ τ v hK hP hd hpos J hJ hlev
  refine ⟨h, u, rfl, ?_⟩
  let s := supportedSection pr δ τ (level K J ∅) h u
  have h1 : s.val.val 1 = v := congrArg Subtype.val (evalOne_supportedSection pr δ τ _ h u)
  have hn : s.val ≠ 0 := fun he => hv (h1.symm.trans (congrArg
    (fun z : parabolicInd pr δ τ => z.val 1) he))
  refine ⟨h1, hn, ?_⟩
  intro Λ
  have hlocal (i : ι) (hgood' : i ∉ S) :
      spectral ((rightAction pr δ τ).comp (mulSingleMonoidHom K i)) (J i) (Λ i) s.val ↔
      ∀ a : H i, (∑ᶠ z : cells (K i) a,
        (δ (lift i z.val.out) : ℂ) • τ (pr (lift i z.val.out)) v) = Λ i a • v := by
    rw [hgood i hgood']
    exact local_iff K pr δ τ J i (hgood i hgood') h u (lift i) (hi i hgood') hK (Λ i)
  constructor
  · exact fun hj i hgood' => (hlocal i hgood').mp (hj.2.2 i hgood')
  · intro hall
    exact ⟨hn, fun g => s.property g.val ⟨by simp, g.property.2⟩,
      fun i hgood' => (hlocal i hgood').mpr (hall i hgood')⟩

end Liuxiv.PrescribedSphericalSection
end
