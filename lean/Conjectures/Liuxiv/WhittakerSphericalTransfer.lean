import Conjectures.Liuxiv.LocalFactorIsotypy
import Conjectures.Liuxiv.SmoothUnitarySplitting

/-!
# Retaining a Whittaker value on a spherical vector

Liu, 2612.0205v1, p. 62, proof of Theorem 4.11.
We separate the scalar nonvanishing and the linear algebra from the
specific local principal series. No irreducibility of those series is
required.
-/

noncomputable section
namespace Liuxiv.WhittakerSphericalTransfer
open LocalFactorExtraction RestrictedProductFixedVectors LocalFactorIsotypy
open scoped BigOperators

variable {G E V W : Type*} [Group G] [Field E]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
  (r : Representation E G V) (s : Representation E G W)
  (U K : Subgroup G) (ψ : U →* Eˣ)

def functional (f : V →ₗ[E] E) : Prop :=
  ∀ (u : U) (x : V), f (r u.val x) = (ψ u : E) * f x

def detects : Prop :=
  ∀ f : V →ₗ[E] E, functional r U ψ f → f ≠ 0 →
    ∃ x ∈ invariants r K, f x ≠ 0

def semisimple : Prop :=
  ∀ P : Submodule E V, stable r P →
    ∃ N : Submodule E V, stable r N ∧ IsCompl P N

theorem detects_quotient (hr : detects r U K ψ)
    (q : V →ₗ[E] W) (hq : Function.Surjective q)
    (he : ∀ g x, q (r g x) = s g (q x)) : detects s U K ψ := by
  intro f hf hn
  have ht : functional r U ψ (f.comp q) := by
    intro u v
    simp only [LinearMap.comp_apply, he, hf u]
  have hz : f.comp q ≠ 0 := by
    intro h
    apply hn
    ext y
    obtain ⟨x,rfl⟩ := hq y
    exact LinearMap.congr_fun h x
  obtain ⟨x,hx,h⟩ := hr _ ht hz
  refine ⟨q x, fun a => ?_,h⟩
  change s a.val (q x) = q x
  rw [← he, show r a.val x = x from hx a]

theorem detects_submodule (hr : detects r U K ψ) (hs : semisimple r)
    (P : Submodule E V) (hP : stable r P) :
    detects (subrep r P hP).toRepresentation U K ψ := by
  obtain ⟨N,hN,hc⟩ := hs P hP
  obtain ⟨p,hp,he⟩ := retraction r P N hP hN hc
  exact detects_quotient r _ U K ψ hr p (fun x => ⟨x,hp x⟩) he

theorem detects_subquotient (hr : detects r U K ψ) (hs : semisimple r)
    (P : Submodule E V) (hP : stable r P) (q : P →ₗ[E] W)
    (hq : Function.Surjective q)
    (he : ∀ g x, q ((subrep r P hP).toRepresentation g x) = s g (q x)) :
    detects s U K ψ :=
  detects_quotient _ s U K ψ (detects_submodule r U K ψ hr hs P hP) q hq he

theorem preimage_stable (j : W →ₗ[E] V) (he : ∀ g y, j (s g y) = r g (j y))
    (P : Submodule E V) (hP : stable r P) : stable s (P.comap j) := by
  intro g y hy
  change j (s g y) ∈ P
  rw [he]
  exact hP g _ hy

theorem image_stable (j : W →ₗ[E] V) (he : ∀ g y, j (s g y) = r g (j y))
    (P : Submodule E W) (hP : stable s P) : stable r (P.map j) := by
  rintro g _ ⟨x,hx,rfl⟩
  exact ⟨s g x,hP g x hx,he g x⟩

theorem disjoint_enlarge {P N D : Submodule E V} (h : Disjoint P N)
    (hd : Disjoint (P ⊔ N) D) : Disjoint P (N ⊔ D) := by
  refine Submodule.disjoint_def.mpr fun x hp hx => ?_
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp hx
  have h0 := Submodule.disjoint_def.mp hd z (Submodule.mem_sup.mpr
    ⟨x,hp,-y,N.neg_mem hy,by rw [← he]; abel⟩) hz
  rw [h0,add_zero] at he
  exact Submodule.disjoint_def.mp h x hp (he ▸ hy)

theorem maximal_contains (hs : semisimple s) (j : W →ₗ[E] V)
    (he : ∀ g y, j (s g y) = r g (j y))
    {P N : Submodule E V} (hP : stable r P) (hN : stable r N) (hd : Disjoint P N)
    (hm : ∀ M, stable r M → Disjoint P M → N ≤ M → M ≤ N) :
    LinearMap.range j ≤ P ⊔ N := by
  let A := (P ⊔ N).comap j
  obtain ⟨B,hB,hc⟩ := hs A (preimage_stable r s j he _ (stable_sup r hP hN))
  have hdis : Disjoint (P ⊔ N) (B.map j) := by
    refine Submodule.disjoint_def.mpr ?_
    rintro _ hy ⟨x,hx,rfl⟩
    rw [Submodule.disjoint_def.mp hc.disjoint x hy hx, map_zero]
  have hle : B.map j ≤ N :=
    le_sup_right.trans (hm (N ⊔ B.map j) (stable_sup r hN (image_stable r s j he B hB))
      (disjoint_enlarge hd hdis) le_sup_left)
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp (show x ∈ A ⊔ B by rw [hc.sup_eq_top]; trivial)
  rw [← e, map_add]
  exact Submodule.add_mem _ hy (Submodule.mem_sup_right (hle ⟨z,hz,rfl⟩))


section Generators

variable {ι : Type*} {Y : ι → Type*} [∀ i, AddCommGroup (Y i)] [∀ i, Module E (Y i)]
  (a : ∀ i, Representation E G (Y i)) (j : ∀ i, Y i →ₗ[E] V)
  (he : ∀ i g x, j i (a i g x) = r g (j i x))
  (ht : (⨆ i, LinearMap.range (j i)) = ⊤)

include he ht

theorem sum_semisimple (hs : ∀ i, semisimple (a i)) : semisimple r := by
  intro P hP
  obtain ⟨N,hN,hd,hm⟩ := maximal_disjoint r P
  refine ⟨N,hN,hd,codisjoint_iff.mpr (top_unique ?_)⟩
  rw [← ht]
  exact iSup_le fun i => maximal_contains r (a i) (hs i) (j i) (he i) hP hN hd hm

theorem sum_detects (hs : ∀ i, detects (a i) U K ψ) : detects r U K ψ := by
  intro f hf hn
  have hu : ∃ i, f.comp (j i) ≠ 0 := by
    by_contra! h
    apply hn
    apply LinearMap.ker_eq_top.mp
    apply top_unique
    rw [← ht]
    refine iSup_le fun i => ?_
    rintro _ ⟨x,rfl⟩
    exact LinearMap.congr_fun (h i) x
  obtain ⟨i,hi⟩ := hu
  have hw : functional (a i) U ψ (f.comp (j i)) := by
    intro u y
    simp only [LinearMap.comp_apply, he, hf u]
  obtain ⟨x,hx,hf⟩ := hs i _ hw hi
  refine ⟨j i x, fun k => ?_,hf⟩
  change r k.val (j i x) = j i x
  rw [← he, show a i k.val x = x from hx k]

theorem sum_subquotient (hs : ∀ i, semisimple (a i)) (hd : ∀ i, detects (a i) U K ψ)
    (P : Submodule E V) (hP : stable r P) (q : P →ₗ[E] W)
    (hq : Function.Surjective q)
    (h : ∀ g x, q ((subrep r P hP).toRepresentation g x) = s g (q x)) :
    detects s U K ψ :=
  detects_subquotient r s U K ψ (sum_detects r U K ψ a j he ht hd)
    (sum_semisimple r a j he ht hs) P hP q hq h

end Generators

theorem irreducible_semisimple [r.IsIrreducible] : semisimple r := by
  have hs (M : Submodule E V) (h : stable r M) : M = ⊥ ∨ M = ⊤ := by
    rcases eq_bot_or_eq_top (subrep r M h) with h0 | h1
    · exact Or.inl (congrArg Subrepresentation.toSubmodule h0)
    · exact Or.inr (congrArg Subrepresentation.toSubmodule h1)
  intro P hP
  rcases hs P hP with rfl | rfl
  · exact ⟨⊤,fun _ _ _ => trivial, isCompl_bot_top⟩
  · refine ⟨⊥,?_,isCompl_top_bot⟩
    intro g x hx
    rw [(Submodule.mem_bot E).mp hx, map_zero]
    exact Submodule.zero_mem _

theorem copies_semisimple (ht : total s r = ⊤) (hs : semisimple s) : semisimple r :=
  sum_semisimple r (fun _ : Copies s r => s) (fun j => j.val)
    (fun j => j.property.2) ht (fun _ => hs)

theorem copies_detect (ht : total s r = ⊤) (hs : detects s U K ψ) :
    detects r U K ψ :=
  sum_detects r U K ψ (fun _ : Copies s r => s) (fun j => j.val)
    (fun j => j.property.2) ht (fun _ => hs)


theorem retain (hs : semisimple r) (hd : detects r U K ψ)
    (P : Submodule E V) (hP : stable r P)
    (f : V →ₗ[E] E) (hf : functional r U ψ f)
    (x : V) (hx : x ∈ P) (hn : f x ≠ 0) :
    ∃ y ∈ P, y ∈ invariants r K ∧ f y ≠ 0 := by
  have hn' : f.domRestrict P ≠ 0 := by
    intro he
    exact hn (LinearMap.congr_fun he ⟨x,hx⟩)
  obtain ⟨y,hy,hv⟩ := detects_submodule r U K ψ hd hs P hP
    (f.domRestrict P) (fun u z => hf u z) hn'
  exact ⟨y.val,y.property,fun k => congrArg Subtype.val (hy k),hv⟩

theorem twist_functional (χ : G →* Eˣ) (hχ : ∀ u : U, χ u.val = 1)
    (f : V →ₗ[E] E) (hf : functional r U ψ f) :
    functional (characterTwist r χ) U ψ f := by
  intro u x
  change f ((χ u.val : E) • r u.val x) = _
  rw [hχ,Units.val_one,one_smul,hf]

theorem fixed_iff_eigen (χ : G →* Eˣ) (x : V) :
    x ∈ invariants (characterTwist r χ) K ↔
      ∀ g ∈ K, r g x = (χ g : E)⁻¹ • x := by
  constructor
  · intro hx g hg
    have he : (χ g : E) • r g x = x := hx ⟨g,hg⟩
    rw [← he, inv_smul_smul₀ (χ g).ne_zero, he]
  · intro he k
    change (χ k.val : E) • r k.val x = x
    rw [he _ k.property, smul_inv_smul₀ (χ k.val).ne_zero]

theorem local_operation (χ : G →* Eˣ) (hχ : ∀ u : U, χ u.val = 1)
    (hs : semisimple (characterTwist r χ)) (hd : detects (characterTwist r χ) U K ψ)
    (P : Submodule E V) (hP : stable r P)
    (f : V →ₗ[E] E) (hf : functional r U ψ f)
    (x : V) (hx : x ∈ P) (hn : f x ≠ 0) :
    ∃ y ∈ P, f y ≠ 0 ∧ ∀ g ∈ K, r g y = (χ g : E)⁻¹ • y := by
  obtain ⟨y,hy,hk,hn⟩ := retain _ U K ψ hs hd P ((stable_twist r χ _).mpr hP) f
    (twist_functional r U ψ χ hχ f hf) x hx hn
  exact ⟨y,hy,hn,(fixed_iff_eigen r K χ y).mp hk⟩

section Unitary

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  (t : Representation ℂ G M) (ρ : G →* (M ≃ₗᵢ[ℂ] M)) (he : ∀ g x, t g x = ρ g x)

include he in
theorem fixed_unitary (H : Subgroup G) :
    invariants t H = SmoothUnitarySplitting.fixed ρ H := by
  ext x
  constructor
  · intro hx g hg
    rw [← he]
    exact hx ⟨g,hg⟩
  · intro hx g
    change t g.val x = x
    rw [he]
    exact hx g.val g.property

variable [TopologicalSpace G] [IsTopologicalGroup G] {ι : Type*}

include he in
theorem unitary_semisimple (L : ι → Subgroup G)
    (ho : ∀ i, IsOpen (L i : Set G)) (hc : ∀ i, IsCompact (L i : Set G))
    (hf : ∀ x, ∃ i, x ∈ invariants t (L i))
    (hd : ∀ i, FiniteDimensional ℂ (invariants t (L i))) :
    semisimple t := by
  intro P hP
  have h : SmoothUnitarySplitting.Stable ρ P := by
    intro g x hx
    rw [← he]
    exact hP g x hx
  have hu := fixed_unitary t ρ he
  have hs (x : M) : ∃ i, x ∈ SmoothUnitarySplitting.fixed ρ (L i) := by
    obtain ⟨i,hi⟩ := hf x
    exact ⟨i, by rwa [← hu]⟩
  have ha (i : ι) : FiniteDimensional ℂ (SmoothUnitarySplitting.fixed ρ (L i)) := by
    rw [← hu]
    exact hd i
  refine ⟨_, ?_, SmoothUnitarySplitting.isCompl_orthogonal ρ L ho hc hs ha h⟩
  intro g x hx
  rw [he]
  exact h.orthogonal g hx

end Unitary

theorem detect_from_line (w : V →ₗ[E] E)
    (hl : ∀ f : V →ₗ[E] E, functional r U ψ f → ∃ c : E, f = c • w)
    (v : V) (hv : v ∈ invariants r K) (hn : w v ≠ 0) :
    detects r U K ψ := by
  intro f hf hne
  obtain ⟨c,rfl⟩ := hl f hf
  have hc : c ≠ 0 := fun h => hne (by rw [h,zero_smul])
  exact ⟨v,hv,mul_ne_zero hc hn⟩

section Product
variable {I M : Type*} [AddCommGroup M] [Module ℂ M]
  (A : Finset I) (q : ℕ) (z : I → ℂ)

theorem product_nonzero (hq : 1 < q) (hz : ∀ i ∈ A, ‖z i‖ = 1) :
    ∏ i ∈ A, (1 - (q : ℂ)⁻¹ * z i) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr ?_
  intro he
  have hb : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht := (inv_mul_eq_one₀ hb).mp he.symm
  have h1 : (q : ℝ) = 1 := (Complex.norm_natCast q).symm.trans
    ((congrArg norm ht).trans (hz i hi))
  exact (ne_of_gt (show (1 : ℝ) < q by exact_mod_cast hq)) h1

theorem inverse_product_nonzero (hq : 1 < q) (hz : ∀ i ∈ A, ‖z i‖ = 1) :
    ∏ i ∈ A, (1 - (q : ℂ)⁻¹ * (z i)⁻¹) ≠ 0 :=
  product_nonzero A q (fun i => (z i)⁻¹) hq fun i hi => by
    rw [norm_inv, hz i hi, inv_one]

theorem spherical_formula (t : Representation ℂ G M) (η : U →* ℂˣ)
    (w : M →ₗ[ℂ] ℂ)
    (hl : ∀ f : M →ₗ[ℂ] ℂ, functional t U η f → ∃ c : ℂ, f = c • w)
    (v : M) (hv : v ∈ invariants t K) (c : ℂ) (hc : c ≠ 0)
    (hq : 1 < q) (hz : ∀ i ∈ A, ‖z i‖ = 1)
    (hw : w v = c * ∏ i ∈ A, (1 - (q : ℂ)⁻¹ * z i)) :
    detects t U K η := by
  apply detect_from_line t U K η w hl v hv
  rw [hw]
  exact mul_ne_zero hc (product_nonzero A q z hq hz)

end Product

theorem span_stable (x : V) :
    stable r (Submodule.span E (Set.range fun g => r g x)) := by
  intro g y hy
  have h : Submodule.span E (Set.range fun a => r a x) ≤
      Submodule.comap (r g) (Submodule.span E (Set.range fun a => r a x)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact Submodule.subset_span ⟨g * a, by
      change r (g * a) x = r g (r a x)
      rw [map_mul, mul_apply_eq_comp]⟩
  exact h hy

theorem on_subspace (χ : G →* Eˣ) (hχ : ∀ u : U, χ u.val = 1)
    (P : Submodule E V) (hP : stable r P)
    (hd : detects (characterTwist (subrep r P hP).toRepresentation χ) U K ψ)
    (f : V →ₗ[E] E) (hf : functional r U ψ f)
    (x : V) (hx : x ∈ P) (hn : f x ≠ 0) :
    ∃ y ∈ P, f y ≠ 0 ∧ ∀ g ∈ K, r g y = (χ g : E)⁻¹ • y := by
  have he : functional (subrep r P hP).toRepresentation U ψ (f.domRestrict P) :=
    fun u y => hf u y
  obtain ⟨y,hy,hn⟩ := hd _ (twist_functional _ U ψ χ hχ _ he)
    (fun h => hn (LinearMap.congr_fun h ⟨x,hx⟩))
  refine ⟨y.val,y.property,hn,fun g hg => ?_⟩
  exact congrArg Subtype.val ((fixed_iff_eigen _ K χ y).mp hy g hg)

theorem on_cyclic (χ : G →* Eˣ) (hχ : ∀ u : U, χ u.val = 1)
    (f : V →ₗ[E] E) (hf : functional r U ψ f) (x : V) (hn : f x ≠ 0)
    (hd : detects (characterTwist
      (subrep r (Submodule.span E (Set.range fun g => r g x))
      (span_stable r x)).toRepresentation χ) U K ψ) :
    ∃ y ∈ Submodule.span E (Set.range fun g => r g x), f y ≠ 0 ∧
      ∀ g ∈ K, r g y = (χ g : E)⁻¹ • y :=
  on_subspace r U K ψ χ hχ _ (span_stable r x) hd f hf x
    (Submodule.subset_span ⟨1,by change r 1 x = x; rw [map_one]; rfl⟩) hn

theorem isotypic_operation [s.IsIrreducible] (ht : total s r = ⊤)
    (χ : G →* Eˣ) (hχ : ∀ u : U, χ u.val = 1)
    (hd : detects (characterTwist s χ) U K ψ)
    (f : V →ₗ[E] E) (hf : functional r U ψ f) (x : V) (hn : f x ≠ 0) :
    ∃ y ∈ Submodule.span E (Set.range fun g => r g x), f y ≠ 0 ∧
      ∀ g ∈ K, r g y = (χ g : E)⁻¹ • y := by
  have h := twist_total s r χ ht
  have := (irreducible_twist s χ).mpr (by infer_instance)
  exact local_operation r U K ψ χ hχ (copies_semisimple _ _ h (irreducible_semisimple _))
    (copies_detect _ _ U K ψ h hd) _ (span_stable r x) f hf x
    (Submodule.subset_span ⟨1,by change r 1 x = x; rw [map_one]; rfl⟩) hn

end Liuxiv.WhittakerSphericalTransfer
end
