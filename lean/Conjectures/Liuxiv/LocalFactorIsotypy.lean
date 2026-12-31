import Conjectures.Liuxiv.LocalFactorExtraction

/-!
# Finite sums of local factors

Liu, 2612.0205v1, p. 63, proof of Theorem 4.11, type A.
The translates of a single embedded factor by the commuting complement
span the full representation. A given vector needs only finitely many
such translates, which also contain the span of its local orbit.
-/

noncomputable section
namespace Liuxiv.LocalFactorIsotypy
open LocalFactorExtraction RestrictedProductFixedVectors
open scoped Classical

variable {E A G V M W : Type*} [Field E] [Group A] [Group G]
  [AddCommGroup V] [Module E V] [AddCommGroup M] [Module E M]
  [AddCommGroup W] [Module E W]
  (ρ : Representation E A V) (e : G →* A)
  (σ : Representation E G M) (τ : Representation E G W)

variable (r : Representation E G V)

/-- Injective local intertwiners into a prescribed restriction. -/
def Copies := {j : M →ₗ[E] V // Function.Injective j ∧
  ∀ (g : G) (x : M), j (σ g x) = r g (j x)}

def total : Submodule E V := ⨆ j : Copies σ r, LinearMap.range j.val

theorem stable_range (j : Copies σ r) : stable r (LinearMap.range j.val) := by
  intro g _ hx
  obtain ⟨x,rfl⟩ := hx
  exact ⟨σ g x, j.property.2 g x⟩

theorem stable_supremum {ι : Sort*} (P : ι → Submodule E V) (h : ∀ i, stable r (P i)) :
    stable r (⨆ i, P i) := by
  intro g x hx
  refine Submodule.iSup_induction P (motive := fun y => r g y ∈ ⨆ i, P i) hx ?_ ?_ ?_
  · exact fun i y hy => (le_iSup P i) (h i g y hy)
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb

theorem stable_sum (S : Finset (Copies σ r)) :
    stable r (⨆ j ∈ S, LinearMap.range j.val) :=
  stable_supremum r _ (fun j => stable_supremum r _ (fun _ => stable_range σ r j))

theorem finite_orbit_sum (ht : total σ r = ⊤) (x : V) :
    ∃ S : Finset (Copies σ r), Submodule.span E (Set.range fun g => r g x) ≤
      ⨆ j ∈ S, LinearMap.range j.val := by
  have hx : x ∈ total σ r := by rw [ht]; trivial
  obtain ⟨S,hS⟩ := Submodule.mem_iSup_iff_exists_finset.mp hx
  refine ⟨S,Submodule.span_le.mpr ?_⟩
  rintro _ ⟨g,rfl⟩
  exact stable_sum σ r S g x hS

theorem finds_copy (ht : total σ r = ⊤) (p : V →ₗ[E] W) (hp : p ≠ 0) :
    ∃ j : Copies σ r, p.comp j.val ≠ 0 := by
  by_contra! h
  apply hp
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← ht, total]
  refine iSup_le fun j x hx => ?_
  obtain ⟨m,rfl⟩ := hx
  exact LinearMap.congr_fun (h j) m

theorem copy_equiv [σ.IsIrreducible] [τ.IsIrreducible] (ht : total σ r = ⊤)
    (p : V →ₗ[E] W) (hp : p ≠ 0) (he : ∀ g x, p (r g x) = τ g (p x)) :
    ∃ (j : Copies σ r) (a : σ.Equiv τ), ∀ x, a x = p (j.val x) := by
  obtain ⟨j,hj⟩ := finds_copy σ r ht p hp
  let f : σ.IntertwiningMap τ :=
    { p.comp j.val with
      isIntertwining' := by
        intro g
        ext x
        change p (j.val (σ g x)) = τ g (p (j.val x))
        rw [j.property.2, he] }
  have hf : f ≠ 0 := fun h => hj (congrArg Representation.IntertwiningMap.toLinearMap h)
  have hb := (Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right hf
  exact ⟨j,f.ofBijective hb,fun _ => rfl⟩

theorem lift_copy (j : Copies σ r) (a : σ.Equiv τ) :
    ∃ i : Copies τ r, ∀ x, i.val x = j.val (a.symm x) := by
  let f := j.val.comp a.symm.toLinearEquiv.toLinearMap
  have hf : Function.Injective f := j.property.1.comp a.symm.toLinearEquiv.injective
  have he (g : G) (x : W) : f (τ g x) = r g (f x) := by
    change j.val (a.symm (τ g x)) = r g (j.val (a.symm x))
    have h : a.symm (τ g x) = σ g (a.symm x) :=
      Representation.IntertwiningMap.isIntertwining τ σ a.symm.toIntertwiningMap g x
    rw [h,j.property.2]
  exact ⟨⟨f,hf,he⟩,fun _ => rfl⟩

theorem split_quotient [σ.IsIrreducible] [τ.IsIrreducible] (ht : total σ r = ⊤)
    (p : V →ₗ[E] W) (hp : p ≠ 0) (he : ∀ g x, p (r g x) = τ g (p x)) :
    ∃ i : Copies τ r, ∀ x, p (i.val x) = x := by
  obtain ⟨j,a,ha⟩ := copy_equiv σ τ r ht p hp he
  obtain ⟨i,hi⟩ := lift_copy σ τ r j a
  exact ⟨i, fun x => by rw [hi, ← ha, a.apply_symm_apply]⟩

theorem equiv_total (ht : total σ r = ⊤) (a : σ.Equiv τ) : total τ r = ⊤ := by
  apply top_unique
  rw [← ht, total, total]
  refine iSup_le fun j => ?_
  obtain ⟨i,hi⟩ := lift_copy σ τ r j a
  refine le_trans ?_ (le_iSup _ i)
  rintro _ ⟨x,rfl⟩
  exact ⟨a x,by rw [hi,a.symm_apply_apply]⟩

theorem translate (j : Copies σ (ρ.comp e)) (b : A) (hb : ∀ g, Commute b (e g)) :
    ∃ i : Copies σ (ρ.comp e), ∀ x, i.val x = ρ b (j.val x) := by
  let f := (ρ b).comp j.val
  have hi : Function.Injective (ρ b) := by
    intro x y he
    have h := congrArg (ρ b⁻¹) he
    simp only [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one] at h
    exact h
  have he (g : G) (x : M) : f (σ g x) = (ρ.comp e) g (f x) := by
    change ρ b (j.val (σ g x)) = ρ (e g) (ρ b (j.val x))
    rw [j.property.2]
    change ρ b (ρ (e g) (j.val x)) = _
    rw [← mul_apply_eq_comp, ← map_mul, (hb g).eq, map_mul, mul_apply_eq_comp]
  exact ⟨⟨f, hi.comp j.property.1, he⟩, fun _ => rfl⟩

theorem from_embedding [ρ.IsIrreducible] (hs : splits e) (j : Copies σ (ρ.comp e))
    (x : M) (hx : j.val x ≠ 0) : total σ (ρ.comp e) = ⊤ := by
  apply top_unique
  rw [← cyclic ρ (j.val x) hx]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  obtain ⟨b,g,rfl,hb⟩ := hs a
  obtain ⟨i,hi⟩ := translate ρ e σ j b hb
  unfold total
  apply (Submodule.mem_iSup _).mpr
  intro N hN
  apply hN i
  refine ⟨σ g x, ?_⟩
  change i.val (σ g x) = ρ (b * e g) (j.val x)
  rw [hi, j.property.2, map_mul, mul_apply_eq_comp]
  rfl

theorem from_map [ρ.IsIrreducible] (hs : splits e) (j : Copies σ (ρ.comp e))
    (f : V →ₗ[E] M) (hf : f ≠ 0) : total σ (ρ.comp e) = ⊤ := by
  have h : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  obtain ⟨x,hx⟩ := h
  apply from_embedding ρ e σ hs j (f x)
  intro h0
  exact hx (j.property.1 (h0.trans (map_zero j.val).symm))

theorem common_sum (ht : total σ r = ⊤) (X : Finset V) :
    ∃ S : Finset (Copies σ r), ∀ x ∈ X, Submodule.span E (Set.range fun g => r g x) ≤
      ⨆ j ∈ S, LinearMap.range j.val := by
  choose T hT using finite_orbit_sum σ r ht
  refine ⟨X.biUnion T, fun x hx => (hT x).trans ?_⟩
  refine iSup_le fun j => iSup_le fun hj => ?_
  exact le_iSup_of_le j (le_iSup_of_le (Finset.mem_biUnion.mpr ⟨x,hx,hj⟩) le_rfl)

section Twist

variable (χ : G →* Eˣ)

/-- Scalar twist with the same underlying vector space. -/
def characterTwist : Representation E G V where
  toFun g := (χ g : E) • r g
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul, Units.val_mul, smul_mul_assoc, mul_smul_comm, mul_smul]
    exact smul_comm _ _ _

theorem stable_twist (P : Submodule E V) :
    stable (characterTwist r χ) P ↔ stable r P := by
  constructor
  · intro h g x hx
    have hm := P.smul_mem ((χ g : E)⁻¹) (h g x hx)
    change (χ g : E)⁻¹ • (χ g : E) • r g x ∈ P at hm
    rwa [inv_smul_smul₀ (χ g).ne_zero] at hm
  · exact fun h g x hx => P.smul_mem (χ g : E) (h g x hx)

theorem orbit_span_twist (x : V) :
    Submodule.span E (Set.range fun g => characterTwist r χ g x) =
      Submodule.span E (Set.range fun g => r g x) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact Submodule.smul_mem _ (χ g : E) (Submodule.subset_span ⟨g,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    have h : (χ g : E) • r g x ∈
        Submodule.span E (Set.range fun a => characterTwist r χ a x) :=
      Submodule.subset_span ⟨g,rfl⟩
    have hm := Submodule.smul_mem _ ((χ g : E)⁻¹) h
    rwa [inv_smul_smul₀ (χ g).ne_zero] at hm

theorem twist_copy (j : Copies σ r) :
    ∃ k : Copies (characterTwist σ χ) (characterTwist r χ), k.val = j.val := by
  refine ⟨⟨j.val, j.property.1, ?_⟩, rfl⟩
  intro g x
  change j.val ((χ g : E) • σ g x) = (χ g : E) • r g (j.val x)
  rw [map_smul, j.property.2]

theorem twist_total (ht : total σ r = ⊤) :
    total (characterTwist σ χ) (characterTwist r χ) = ⊤ := by
  apply top_unique
  rw [← ht, total, total]
  refine iSup_le fun j => ?_
  obtain ⟨k,hk⟩ := twist_copy σ r χ j
  rw [← hk]
  exact le_iSup (fun i : Copies (characterTwist σ χ) (characterTwist r χ) =>
    LinearMap.range i.val) k

theorem irreducible_twist : (characterTwist r χ).IsIrreducible ↔ r.IsIrreducible := by
  let e : Subrepresentation (characterTwist r χ) ≃o Subrepresentation r := {
    toFun P := subrep r P.toSubmodule ((stable_twist r χ _).mp
      (fun g _ hx => P.apply_mem_toSubmodule g hx))
    invFun P := subrep _ P.toSubmodule ((stable_twist r χ _).mpr
      (fun g _ hx => P.apply_mem_toSubmodule g hx))
    left_inv _ := rfl
    right_inv _ := rfl
    map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder_iff

end Twist

section Place

open RestrictedProduct RestrictedProductLevelSplit
open scoped RestrictedProduct

variable {ι : Type*} [DecidableEq ι] {H : ι → Type*} [∀ i, Group (H i)]
  (K : ∀ i, Subgroup (H i))
  (π : Representation E (Πʳ i, [H i, K i]) V) (J : ∀ i, Subgroup (H i))
  [∀ i, TopologicalSpace (H i)] [CharZero E] [π.IsIrreducible]
  (hr : smooth π) (hc : ∀ i, IsCompact (J i : Set (H i)))
  (hf : fixed π (level K J ∅)) (hd : FiniteDimensional E (invariants π (level K J ∅)))

include hr hc hf hd in
theorem extracted_total (i : ι) :
    ∃ (P : Submodule E V) (s : Representation E (H i) P),
      P ≤ invariants π (level K J {i}) ∧ s.IsIrreducible ∧ smooth s ∧
      total s (π.comp (mulSingleMonoidHom K i)) = ⊤ := by
  obtain ⟨P,s,hP,hir,hsm,he,f,hf,_,_⟩ := at_place K π J hr hc hf hd i
  let j : Copies s (π.comp (mulSingleMonoidHom K i)) :=
    ⟨P.subtype,P.subtype_injective,he⟩
  exact ⟨P,s,hP,hir,hsm,from_map π _ s (coordinate_splits K i) j f hf⟩

include hr hc hf hd in
theorem at_quotient (i : ι) (t : Representation E (H i) W) [t.IsIrreducible]
    (p : V →ₗ[E] W) (hp : p ≠ 0)
    (he : ∀ g x, p (π (mulSingleMonoidHom K i g) x) = t g (p x)) :
    total t (π.comp (mulSingleMonoidHom K i)) = ⊤ := by
  obtain ⟨P,s,_,hir,_,ht⟩ := extracted_total K π J hr hc hf hd i
  obtain ⟨_,a,_⟩ := copy_equiv s t _ ht p hp he
  exact equiv_total s t _ ht a

include hr hc hf hd in
theorem local_retract (i : ι) (t : Representation E (H i) W) [t.IsIrreducible]
    (p : V →ₗ[E] W) (hp : p ≠ 0)
    (he : ∀ g x, p (π (mulSingleMonoidHom K i g) x) = t g (p x)) :
    ∃ j : Copies t (π.comp (mulSingleMonoidHom K i)), ∀ x, p (j.val x) = x :=
  split_quotient t t _ (at_quotient K π J hr hc hf hd i t p hp he) p hp he

include hr hc hf hd in
theorem smooth_quotient (i : ι) (t : Representation E (H i) W) [t.IsIrreducible]
    (p : V →ₗ[E] W) (hp : p ≠ 0)
    (he : ∀ g x, p (π (mulSingleMonoidHom K i g) x) = t g (p x)) :
    smooth t := by
  obtain ⟨j,hj⟩ := local_retract K π J hr hc hf hd i t p hp he
  intro x
  have h : (fun g => t g x) =
      p ∘ (fun a => π a (j.val x)) ∘ mulSingleMonoidHom K i := by
    funext g
    simp only [Function.comp_apply, he, hj]
  rw [h]
  exact ((hr _).comp_continuous (isEmbedding_mulSingle_of_topology K i).continuous).comp p

variable {X : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module E (X i)]
  (s : ∀ i, Representation E (H i) (X i))
  (hs : ∀ i, (s i).IsIrreducible) (hfac : factors K π s)

include hr hc hf hd hs hfac

theorem family_total (i : ι) : total (s i) (π.comp (mulSingleMonoidHom K i)) = ⊤ := by
  have := hs i
  obtain ⟨p,hp,he⟩ := hfac i
  exact at_quotient K π J hr hc hf hd i (s i) p hp he

theorem finite_local_span (i : ι) (x : V) :
    ∃ S : Finset (Copies (s i) (π.comp (mulSingleMonoidHom K i))),
      Submodule.span E (Set.range fun g => π (mulSingleMonoidHom K i g) x) ≤
        ⨆ j ∈ S, LinearMap.range j.val :=
  finite_orbit_sum _ _ (family_total K π J hr hc hf hd s hs hfac i) x

theorem finite_local_family (i : ι) (Y : Finset V) :
    ∃ S : Finset (Copies (s i) (π.comp (mulSingleMonoidHom K i))), ∀ x ∈ Y,
      Submodule.span E (Set.range fun g => π (mulSingleMonoidHom K i g) x) ≤
        ⨆ j ∈ S, LinearMap.range j.val :=
  common_sum _ _ (family_total K π J hr hc hf hd s hs hfac i) Y

theorem local_unique {Y : ι → Type*} [∀ i, AddCommGroup (Y i)] [∀ i, Module E (Y i)]
    (t : ∀ i, Representation E (H i) (Y i))
    (ht : ∀ i, (t i).IsIrreducible) (htf : factors K π t) (i : ι) :
    Nonempty ((s i).Equiv (t i)) := by
  have := hs i
  have := ht i
  obtain ⟨p,hp,he⟩ := htf i
  obtain ⟨_,a,_⟩ := copy_equiv (s i) (t i) _
    (family_total K π J hr hc hf hd s hs hfac i) p hp he
  exact ⟨a⟩

theorem finite_twisted_span (i : ι) (χ : H i →* Eˣ) (x : V) :
    ∃ S : Finset (Copies (characterTwist (s i) χ)
        (characterTwist (π.comp (mulSingleMonoidHom K i)) χ)),
      Submodule.span E (Set.range fun g => (χ g : E) • π (mulSingleMonoidHom K i g) x) ≤
        ⨆ j ∈ S, LinearMap.range j.val :=
  finite_orbit_sum _ _ (twist_total _ _ χ (family_total K π J hr hc hf hd s hs hfac i)) x

end Place
end Liuxiv.LocalFactorIsotypy
end
