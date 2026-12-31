import Conjectures.Liuxiv.SimpleSubquotientDirectSum
import Conjectures.Liuxiv.LocalFactorAdmissibility

noncomputable section
namespace Liuxiv.CyclicSphericalQuotient
open RestrictedProduct RestrictedProductFixedVectors LocalFactorExtraction LocalFactorAdmissibility
open scoped RestrictedProduct

variable {A V W : Type*} [Group A] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ A V)
    (τ : Representation ℂ A W) (L : Subgroup A)

def cells (a : A) : Set (A ⧸ L) :=
  Set.range (fun k : L => (QuotientGroup.mk (k.val*a) : A ⧸ L))

def operator (a : A) (x : V) : V :=
  ∑ᶠ z : cells L a, ρ z.val.out x

def spectral (eig : A → ℂ) (x : V) : Prop :=
  x ∈ invariants ρ L ∧ ∀ a, operator ρ L a x = eig a • x

def generated (x : V) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range fun a => ρ a x)

/-- Use the cyclic group-algebra quotient of T000022 and transport its coatom
back to the lattice of subrepresentations. -/
private theorem cyclic_coatom (x : V) (hx : x ≠ 0)
    (gen : ∀ P : Subrepresentation ρ, x ∈ P → P = ⊤) :
    ∃ N : Subrepresentation ρ, IsCoatom N := by
  let R := MonoidAlgebra ℂ A
  let u := ρ.asModuleEquiv.symm x
  let C := Submodule.span R ({u} : Set ρ.asModule)
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  have htop : C = ⊤ := by
    have h : e.symm C = ⊤ := gen _ (show u ∈ C from Submodule.subset_span (Set.mem_singleton u))
    exact e.symm.injective (h.trans e.symm.map_top.symm)
  have hu : u ≠ 0 := (map_ne_zero_iff _ ρ.asModuleEquiv.symm.injective).mpr hx
  have hC : ∃ N : Submodule R C, IsCoatom N := by
    obtain ⟨N, hs, _⟩ :=
      SimpleSubquotientDirectSum.exists_simple_quotient_of_ne_zero (R := R) u hu
    exact ⟨N, isSimpleModule_iff_isCoatom.mp hs⟩
  rw [htop] at hC
  obtain ⟨N, hn⟩ := hC
  let f := (Submodule.orderIsoMapComap Submodule.topEquiv).trans e.symm
  exact ⟨f N, (f.isCoatom_iff N).mpr hn⟩

private theorem simple_of_maximal (x : V)
    (gen : ∀ P : Subrepresentation ρ, x ∈ P → P = ⊤)
    (hx : x ≠ 0) :
    ∃ N : Subrepresentation ρ, N.quotient.IsIrreducible ∧ N.toSubmodule.mkQ x ≠ 0 := by
  obtain ⟨N, h⟩ := cyclic_coatom ρ x hx gen
  refine ⟨N, ?_⟩
  let p := N.toSubmodule.mkQ
  have hn : p x ≠ 0 := fun he => h.1 (gen N ((Submodule.Quotient.mk_eq_zero _).mp he))
  have : Nontrivial (Subrepresentation N.quotient) := by
    refine ⟨⊤, ⊥, fun he => hn ?_⟩
    have hz : p x ∈ (⊤ : Subrepresentation N.quotient) := trivial
    rw [he] at hz
    exact hz
  refine ⟨⟨?_⟩, hn⟩
  intro T
  let B : Subrepresentation ρ :=
    ⟨T.toSubmodule.comap p, fun g _ hv => T.apply_mem_toSubmodule g hv⟩
  by_cases hb : x ∈ B
  · right
    apply top_unique
    intro z _
    obtain ⟨v, rfl⟩ := N.toSubmodule.mkQ_surjective z
    change v ∈ B
    rw [gen B hb]
    trivial
  · left
    have hNB : N ≤ B := by
      intro v hv
      change p v ∈ T.toSubmodule
      rw [show p v = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hv]
      exact T.toSubmodule.zero_mem
    have hBN : B ≤ N := by
      by_contra hne
      apply hb
      rw [h.2 B (lt_of_le_not_ge hNB hne)]
      trivial
    apply bot_unique
    intro z hz
    obtain ⟨v, rfl⟩ := N.toSubmodule.mkQ_surjective z
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hBN (show v ∈ B from hz))

theorem simple_quotient (x : V) (hx : x ≠ 0) :
    ∃ M : Subrepresentation ρ, M.toSubmodule = generated ρ x ∧
      ∃ (y : M.toSubmodule) (N : Subrepresentation M.toRepresentation),
        y.val = x ∧ N.quotient.IsIrreducible ∧ N.toSubmodule.mkQ y ≠ 0 := by
  let M : Subrepresentation ρ := ⟨generated ρ x, by
    intro g
    change generated ρ x ≤ (generated ρ x).comap (ρ g)
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact Submodule.subset_span ⟨g * a, by dsimp only; rw [map_mul]; rfl⟩⟩
  let y : M.toSubmodule := ⟨x, Submodule.subset_span ⟨1, by dsimp only; rw [map_one]; rfl⟩⟩
  have hy : y ≠ 0 := fun he => hx (congrArg Subtype.val he)
  suffices ∀ P : Subrepresentation M.toRepresentation, y ∈ P → P = ⊤ by
    obtain ⟨N, hn⟩ := simple_of_maximal _ y this hy
    exact ⟨M, rfl, y, N, rfl, hn⟩
  intro P hp
  have hle : generated ρ x ≤ P.toSubmodule.map M.toSubmodule.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact ⟨_, P.apply_mem_toSubmodule a hp, rfl⟩
  apply top_unique
  intro v _
  obtain ⟨w, hw, he⟩ := hle v.property
  exact (Subtype.ext he : w = v) ▸ hw

variable [TopologicalSpace A] [IsTopologicalGroup A]
    (hc : IsCompact (L : Set A)) (ho : IsOpen (L : Set A))

include hc ho in
theorem finite_cells (a : A) : (cells L a).Finite := by
  have : DiscreteTopology (A ⧸ L) := QuotientGroup.discreteTopology_iff.mpr ho
  let f : A → A ⧸ L := fun b => QuotientGroup.mk (b * a)
  have hf : Continuous f := QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const)
  change (Set.range ((L : Set A).domRestrict f)).Finite
  rw [Set.range_domRestrict]
  exact (hc.image hf).finite_of_discrete

omit [TopologicalSpace A] [IsTopologicalGroup A] in
private theorem same_value (x : V) (hx : x ∈ invariants ρ L)
    (a b : A) (hab : (QuotientGroup.mk a : A ⧸ L) = QuotientGroup.mk b) :
    ρ a x = ρ b x := by
  have h : ρ (a⁻¹ * b) x = x := hx ⟨_, QuotientGroup.eq.mp hab⟩
  calc
    ρ a x = ρ a (ρ (a⁻¹ * b) x) := congrArg (ρ a) h.symm
    _ = ρ b x := by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]

include hc ho in
theorem representatives (a : A) (x : V) (hx : x ∈ invariants ρ L)
    (r : cells L a → A) (hr : ∀ z, (QuotientGroup.mk (r z) : A ⧸ L) = z.val) :
    operator ρ L a x = ∑ᶠ z, ρ (r z) x := by
  classical
  let _ := (finite_cells L hc ho a).fintype
  rw [operator, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun z _ =>
    same_value ρ L x hx _ _ ((Quotient.out_eq z.val).trans (hr z).symm)

omit [TopologicalSpace A] [IsTopologicalGroup A] in
private theorem move_cell (a : A) (k : L) (z : A ⧸ L) (hz : z ∈ cells L a) :
    k.val • z ∈ cells L a := by
  obtain ⟨t, rfl⟩ := hz
  exact ⟨k * t, by change (QuotientGroup.mk (k.val * t.val * a) : A ⧸ L) =
    QuotientGroup.mk (k.val * (t.val * a)); rw [mul_assoc]⟩

omit [TopologicalSpace A] [IsTopologicalGroup A] in
private theorem cells_eq (a : A) (k l : L) : cells L (k.val * a * l.val) = cells L a := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t * k, ?_⟩
    dsimp only [Subgroup.coe_mul]
    rw [← mul_assoc, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ l.property]
  · rintro ⟨t, rfl⟩
    refine ⟨t * k⁻¹, ?_⟩
    dsimp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel_right, QuotientGroup.mk_mul_of_mem _ l.property]

include hc ho in
theorem double_coset (a : A) (x : V) (hx : x ∈ invariants ρ L)
    (k l : L) :
    operator ρ L a x ∈ invariants ρ L ∧
      operator ρ L (k.val*a*l.val) x = operator ρ L a x := by
  constructor
  · change ∀ g : L, ρ g.val (operator ρ L a x) = operator ρ L a x
    intro g
    let e : Equiv.Perm (cells L a) :=
      Equiv.subtypeEquiv (MulAction.toPerm g.val) fun z =>
        ⟨move_cell L a g z, fun hz => by
          have h := move_cell L a g⁻¹ (g.val • z) hz
          simpa only [Subgroup.coe_inv, inv_smul_smul] using h⟩
    let _ := (finite_cells L hc ho a).fintype
    rw [operator, finsum_eq_sum_of_fintype, map_sum]
    refine Eq.trans ?_ (Equiv.sum_comp e (fun z => ρ z.val.out x))
    apply Finset.sum_congr rfl
    intro z _
    rw [← mul_apply_eq_comp, ← map_mul]
    apply same_value ρ L x hx
    refine Eq.trans ?_ (Quotient.out_eq (e z).val).symm
    exact congrArg (fun u : A ⧸ L => g.val • u) (Quotient.out_eq z.val)
  · unfold operator
    rw [cells_eq L a k l]

include hc ho in
theorem naturality (p : V →ₗ[ℂ] W) (he : ∀ a x, p (ρ a x) = τ a (p x))
    (a : A) (x : V) :
    p (operator ρ L a x) = operator τ L a (p x) := by
  let _ := (finite_cells L hc ho a).fintype
  simp only [operator, finsum_eq_sum_of_fintype, map_sum, he]

omit [IsTopologicalGroup A] in
theorem exact_invariants [IsTopologicalGroup A] (hc : IsCompact (L : Set A)) (hs : smooth ρ) (p : V →ₗ[ℂ] W) (hp : Function.Surjective p)
    (he : ∀ a x, p (ρ a x) = τ a (p x)) :
    (invariants ρ L).map p = invariants τ L := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    change ∀ l : L, τ l.val (p x) = p x
    intro l
    rw [← he, show ρ l.val x = x from hx l]
  intro y hy
  obtain ⟨x, rfl⟩ := hp y
  obtain ⟨S, hS, hmem, hsum⟩ := orbit_sum ρ L hs hc x
  have hcard : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  refine ⟨(S.card : ℂ)⁻¹ • ∑ z ∈ S, z, (invariants ρ L).smul_mem _ hsum, ?_⟩
  have hconst : ∀ z ∈ S, p z = p x := by
    intro z hz
    obtain ⟨g, hg, rfl⟩ := hmem z hz
    rw [he]
    exact hy ⟨g, hg⟩
  rw [map_smul, map_sum, Finset.sum_congr rfl hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ hcard]

theorem subquotient_bound (hs : smooth ρ) (ha : admissible ρ)
    (M : Subrepresentation ρ) (N : Subrepresentation M.toRepresentation) :
    smooth N.quotient ∧ admissible N.quotient ∧
      ∀ D : Subgroup A, IsCompact (D : Set A) → IsOpen (D : Set A) →
        Module.finrank ℂ (invariants N.quotient D) ≤ Module.finrank ℂ (invariants ρ D) := by
  have hm : smooth M.toRepresentation := by
    intro x
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro a
    exact ((IsLocallyConstant.iff_eventually_eq _).mp (hs x.val) a).mono
      fun _ he => Subtype.ext he
  have hq : smooth N.quotient := by
    intro q
    obtain ⟨x, rfl⟩ := N.toSubmodule.mkQ_surjective q
    exact (hm x).comp N.toSubmodule.mkQ
  have both (D : Subgroup A) (hd : IsCompact (D : Set A)) (ho : IsOpen (D : Set A)) :
      FiniteDimensional ℂ (invariants N.quotient D) ∧
      Module.finrank ℂ (invariants N.quotient D) ≤ Module.finrank ℂ (invariants ρ D) := by
    let f := M.toSubmodule.subtype
    let i : invariants M.toRepresentation D →ₗ[ℂ] invariants ρ D :=
      (f.comp (invariants M.toRepresentation D).subtype).codRestrict _ fun x g =>
        congrArg Subtype.val (x.property g)
    have hi : Function.Injective i := by
      intro x y he
      have he' : x.val.val = y.val.val := congrArg (fun z : invariants ρ D => z.val) he
      exact Subtype.ext (Subtype.ext he')
    have := ha D hd ho
    have := FiniteDimensional.of_injective i hi
    rw [← exact_invariants M.toRepresentation N.quotient D hd hm N.toSubmodule.mkQ
      N.toSubmodule.mkQ_surjective (fun _ _ => rfl)]
    exact ⟨inferInstance, (Submodule.finrank_map_le _ _).trans
      (LinearMap.finrank_le_finrank_of_injective hi)⟩
  exact ⟨hq, fun D hd ho => (both D hd ho).1, fun D hd ho => (both D hd ho).2⟩

section Global
variable {ι : Type*} [DecidableEq ι] {H : ι → Type*}
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
    (K J : ∀ i, Subgroup (H i)) (S : Finset ι)
    (Λ : ∀ i, H i → ℂ) (π : Representation ℂ (Πʳ i, [H i, K i]) V)

def joint (s : V) : Prop :=
  s ≠ 0 ∧ s ∈ invariants π (level K J S) ∧
    ∀ i ∉ S, spectral (π.comp (mulSingleMonoidHom K i)) (J i) (Λ i) s

variable (hK : standard K K) (hJ : standard K J) (s : V) (hs : joint K J S Λ π s)

include hJ hs in
theorem descend (M : Subrepresentation π) (y : M.toSubmodule)
    (N : Subrepresentation M.toRepresentation) (hy : y.val = s)
    (hn : N.toSubmodule.mkQ y ≠ 0) :
    joint K J S Λ N.quotient (N.toSubmodule.mkQ y) := by
  refine ⟨hn, ?_, ?_⟩
  · change ∀ g : level K J S, N.quotient g.val (N.toSubmodule.mkQ y) = N.toSubmodule.mkQ y
    intro g
    apply congrArg N.toSubmodule.mkQ (show M.toRepresentation g.val y = y from ?_)
    apply Subtype.ext
    change π g.val y.val = y.val
    rw [hy]
    exact hs.2.1 g
  intro i hi
  let e := mulSingleMonoidHom K i
  have hm : spectral (M.toRepresentation.comp e) (J i) (Λ i) y := by
    obtain ⟨hf, he⟩ := hs.2.2 i hi
    constructor
    · intro g
      apply Subtype.ext
      change π (e g.val) y.val = y.val
      rw [hy]
      exact hf g
    intro a
    apply Subtype.ext
    have h := naturality (M.toRepresentation.comp e) (π.comp e) (J i)
      (hJ.1 i) (hJ.2.1 i) M.toSubmodule.subtype (fun _ _ => rfl) a y
    change M.toSubmodule.subtype _ = Λ i a • y.val
    rw [h, Submodule.subtype_apply, hy]
    exact he a
  constructor
  · intro g
    exact congrArg N.toSubmodule.mkQ (hm.1 g)
  intro a
  rw [← naturality (M.toRepresentation.comp e) (N.quotient.comp e) (J i)
    (hJ.1 i) (hJ.2.1 i) N.toSubmodule.mkQ (fun _ _ => rfl) a y, hm.2, map_smul]

include hJ hs in
theorem at_factors [π.IsIrreducible] {Y : ι → Type*}
    [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]
    (σ : ∀ i, Representation ℂ (H i) (Y i)) (hf : factors K π σ) :
    ∀ i ∉ S, ∃ p : V →ₗ[ℂ] Y i, intertwines K π σ i p ∧
      p s ≠ 0 ∧ spectral (σ i) (J i) (Λ i) (p s) := by
  intro i hi
  obtain ⟨p, hp, hn⟩ := separates K π σ hf i s hs.1
  obtain ⟨hf', he⟩ := hs.2.2 i hi
  refine ⟨p, hp, hn, ?_, ?_⟩
  · change ∀ g : J i, σ i g.val (p s) = p s
    intro g
    rw [← hp]
    exact congrArg p (hf' g)
  intro a
  rw [← naturality (π.comp (mulSingleMonoidHom K i)) (σ i) (J i)
    (hJ.1 i) (hJ.2.1 i) p hp a s, he, map_smul]

include hK hJ hs in
theorem simultaneous_quotient (hr : smooth π) (ha : admissible π) :
    ∃ M : Subrepresentation π, M.toSubmodule = generated π s ∧
      ∃ (y : M.toSubmodule) (N : Subrepresentation M.toRepresentation),
        let Q := M.toSubmodule ⧸ N.toSubmodule
        let q := N.toSubmodule.mkQ y
        y.val = s ∧ N.quotient.IsIrreducible ∧ smooth N.quotient ∧ admissible N.quotient ∧
        joint K J S Λ N.quotient q ∧
        (∀ D : Subgroup (Πʳ i, [H i, K i]), IsCompact (D : Set (Πʳ i, [H i, K i])) →
          IsOpen (D : Set (Πʳ i, [H i, K i])) →
          Module.finrank ℂ (invariants N.quotient D) ≤ Module.finrank ℂ (invariants π D)) ∧
        ∃ (B : ι → Submodule ℂ Q) (σ : ∀ i, Representation ℂ (H i) (B i)),
          factors K N.quotient σ ∧
          (∀ i, (σ i).IsIrreducible ∧ smooth (σ i) ∧ admissible (σ i)) ∧
          (∀ i ∉ S, ∃ p : Q →ₗ[ℂ] B i, intertwines K N.quotient σ i p ∧
            p q ≠ 0 ∧ spectral (σ i) (J i) (Λ i) (p q)) ∧
          ∀ T : Finset ι, fixed N.quotient (level K K T) ↔ ∀ i ∉ T, fixed (σ i) (K i) := by
  have : Fact (∀ i, IsOpen (K i : Set (H i))) := ⟨hK.2.1⟩
  obtain ⟨M, hM, y, N, hy, hirr, hn⟩ := simple_quotient π s hs.1
  obtain ⟨hr', ha', hb⟩ := subquotient_bound π hr ha M N
  have hj := descend K J S Λ π hJ s hs M y N hy hn
  obtain ⟨B, σ, hf, hσ, _, hfix⟩ := extract_admissible K N.quotient hK hr' ha'
  exact ⟨M, hM, y, N, hy, hirr, hr', ha', hj, hb, B, σ, hf, hσ,
    at_factors K J S Λ N.quotient hJ _ hj σ hf, hfix⟩

end Global
end Liuxiv.CyclicSphericalQuotient
end
