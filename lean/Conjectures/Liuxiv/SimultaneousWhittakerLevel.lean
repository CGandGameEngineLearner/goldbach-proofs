import Conjectures.Liuxiv.WhittakerSphericalTransfer
import Conjectures.Liuxiv.LocalFactorAdmissibility

/-!
# Simultaneous local levels with a prescribed Whittaker value

Liu, 2612.0205v1, pp. 62–63, proof of Theorem 4.11.
Only finitely many places need changing. Each change stays in the local
cyclic span and hence respects all earlier eigenconditions. A separate
tail argument turns coordinate conditions into a statement on the whole
level, even when it is not open.
-/

noncomputable section
namespace Liuxiv.SimultaneousWhittakerLevel
open RestrictedProduct RestrictedProductLevelSplit RestrictedProductFixedVectors
open LocalFactorExtraction LocalFactorIsotypy LocalFactorAdmissibility
open WhittakerSphericalTransfer
open scoped RestrictedProduct

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
  {ι : Type*} [DecidableEq ι] {H : ι → Type*} [∀ i, Group (H i)]
  (K J : ∀ i, Subgroup (H i))
  (π : Representation E (Πʳ i, [H i, K i]) V)
  (χ : ∀ i, H i →* Eˣ) (D : Set ι) (f : V →ₗ[E] E)

/-- The group acts by the inverse of the local twist. -/
def eigenspace (i : ι) : Submodule E V :=
  invariants (characterTwist (π.comp (mulSingleMonoidHom K i)) (χ i)) (J i)

def localStep (i : ι) : Prop :=
  ∀ x, f x ≠ 0 → ∃ y ∈ Submodule.span E
    (Set.range fun g => π (mulSingleMonoidHom K i g) x),
      f y ≠ 0 ∧ y ∈ eigenspace K J π χ i

theorem mem_iff (i : ι) (x : V) :
    x ∈ eigenspace K J π χ i ↔
      ∀ g ∈ J i, π (mulSingleMonoidHom K i g) x = (χ i g : E)⁻¹ • x :=
  fixed_iff_eigen (π.comp (mulSingleMonoidHom K i)) (J i) (χ i) x

/-- Local translates at one place preserve the required character at every other place. -/
theorem stable_away {i j : ι} (hne : i ≠ j) :
    stable (π.comp (mulSingleMonoidHom K i)) (eigenspace K J π χ j) := by
  intro a x hx
  rw [mem_iff] at hx ⊢
  intro b hb
  have h := away_commute K i (mulSingleMonoidHom K j b)
    (mulSingle_eq_of_ne K b hne) a
  change π _ (π (mulSingleMonoidHom K i a) x) =
    _ • π (mulSingleMonoidHom K i a) x
  rw [← mul_apply_eq_comp, ← map_mul, h.eq, map_mul, mul_apply_eq_comp,
    hx b hb, map_smul]

theorem normalize (i : ι) (op : localStep K J π χ f i) (x : V) (hx : f x ≠ 0) :
    ∃ y ∈ Submodule.span E (Set.range fun g => π (mulSingleMonoidHom K i g) x),
      f y = f x ∧ y ∈ eigenspace K J π χ i := by
  obtain ⟨y, hy, hv, hj⟩ := op x hx
  refine ⟨(f x / f y) • y, Submodule.smul_mem _ _ hy, ?_, Submodule.smul_mem _ _ hj⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]


/-- The finite induction keeps both the exact value and all earlier local conditions. -/
theorem finite_steps (op : ∀ i ∈ D, localStep K J π χ f i)
    (x : V) (hx : f x ≠ 0) (T : Finset ι) (hT : ∀ i ∈ T, i ∈ D) :
    ∃ y, f y = f x ∧ ∀ i, i ∈ T ∨ x ∈ eigenspace K J π χ i →
      y ∈ eigenspace K J π χ i := by
  induction T using Finset.induction_on with
  | empty => exact ⟨x, rfl, fun i h => h.resolve_left (Finset.notMem_empty i)⟩
  | @insert i T _ ih =>
    obtain ⟨z, hz, hz'⟩ := ih fun j hj => hT j (Finset.mem_insert_of_mem hj)
    obtain ⟨y, hy, hv, hi⟩ := normalize K J π χ f i (op i (hT i (Finset.mem_insert_self i T)))
      z (hz.symm ▸ hx)
    refine ⟨y, hv.trans hz, fun j hj => ?_⟩
    by_cases he : i = j
    · exact he ▸ hi
    have hm : z ∈ eigenspace K J π χ j := hz' j (hj.imp_left fun h =>
      (Finset.mem_insert.mp h).resolve_left (Ne.symm he))
    refine (Submodule.span_le.mpr ?_ : Submodule.span E
      (Set.range fun g => π (mulSingleMonoidHom K i g) z) ≤ eigenspace K J π χ j) hy
    rintro _ ⟨g,rfl⟩
    exact stable_away K J π χ he g z hm

/-- The tail of the character is only assumed trivial on the required subgroups. -/
def outside (S : Finset ι) : Prop :=
  ∀ i ∈ D, i ∉ S → J i ≤ K i ∧ J i ≤ (χ i).ker

section SmoothTail
variable [∀ i, TopologicalSpace (H i)]

theorem cofinite (hr : smooth π) (S : Finset ι) (hS : outside K J χ D S) (x : V) :
    {i | i ∈ D ∧ x ∉ eigenspace K J π χ i}.Finite := by
  obtain ⟨R, hr'⟩ := tail K π hr x
  refine (S ∪ R).finite_toSet.subset ?_
  rintro i ⟨hd, hi⟩
  by_contra he
  simp only [Finset.mem_coe, Finset.mem_union, not_or] at he
  obtain ⟨hk,hc⟩ := hS i hd he.1
  apply hi
  rw [mem_iff]
  intro a ha
  have ha' : χ i a = 1 := hc ha
  rw [ha', Units.val_one, inv_one, one_smul]
  exact hr' (mulSingle_mem_productLevel K ⊥ he.2 (hk ha))

theorem simultaneous_eigen (op : ∀ i ∈ D, localStep K J π χ f i)
    (hr : smooth π) (S : Finset ι) (hS : outside K J χ D S) (x : V) (hx : f x ≠ 0) :
    ∃ y, f y = f x ∧ ∀ i ∈ D, y ∈ eigenspace K J π χ i := by
  classical
  let B := cofinite K J π χ D hr S hS x
  obtain ⟨y, hv, h⟩ := finite_steps K J π χ D f op x hx B.toFinset
    (fun i hi => (B.mem_toFinset.mp hi).1)
  refine ⟨y,hv,fun i hi => h i ?_⟩
  exact or_iff_not_imp_right.mpr fun he => B.mem_toFinset.mpr ⟨hi,he⟩

end SmoothTail

section LocalData

variable {X : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module E (X i)]
  (s : ∀ i, Representation E (H i) (X i))
  (U : ∀ i, Subgroup (H i)) (ψ : ∀ i, U i →* Eˣ)

theorem from_factor (i : ι) (hs : (s i).IsIrreducible)
    (ht : total (s i) (π.comp (mulSingleMonoidHom K i)) = ⊤)
    (hχ : ∀ u : U i, χ i u.val = 1)
    (hd : WhittakerSphericalTransfer.detects (characterTwist (s i) (χ i)) (U i) (J i) (ψ i))
    (hf : functional (π.comp (mulSingleMonoidHom K i)) (U i) (ψ i) f) :
    localStep K J π χ f i := by
  intro x hx
  obtain ⟨y, hy, hv, hj⟩ := isotypic_operation _ _ _ _ _ ht (χ i) hχ hd f hf x hx
  exact ⟨y, hy, hv, (mem_iff K J π χ i y).mpr hj⟩

variable [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)] [CharZero E] [π.IsIrreducible]

theorem from_family (hK : standard K K) (hr : smooth π) (ha : admissible π)
    (hs : ∀ i, (s i).IsIrreducible) (hfac : factors K π s)
    (hχ : ∀ i ∈ D, ∀ u : U i, χ i u.val = 1)
    (hd : ∀ i ∈ D, WhittakerSphericalTransfer.detects
      (characterTwist (s i) (χ i)) (U i) (J i) (ψ i))
    (hf : ∀ i ∈ D, functional (π.comp (mulSingleMonoidHom K i)) (U i) (ψ i) f) :
    ∀ i ∈ D, localStep K J π χ f i := by
  obtain ⟨L, hL, hl, hfin⟩ := initial_level K π hK hr ha
  intro i hi
  exact from_factor K J π χ f s U ψ i (hs i)
    (family_total K π L hr hL.1 hl hfin s hs hfac i) (hχ i hi) (hd i hi) (hf i hi)

end LocalData

/-- Extend the character of the level to the restricted product using a finite block. -/
def blockChar (S : Finset ι) : (Πʳ i, [H i, K i]) →* Eˣ where
  toFun g := ∏ i ∈ S, χ i (g i)
  map_one' := by
    change (∏ i ∈ S, χ i 1) = 1
    simp
  map_mul' := by
    intro g h
    change (∏ i ∈ S, χ i (g i * h i)) = _
    simp only [map_mul, Finset.prod_mul_distrib]

omit [DecidableEq ι] in
theorem block_apply (S : Finset ι) (g : Πʳ i, [H i, K i]) :
    blockChar K χ S g = ∏ i ∈ S, χ i (g i) := rfl

theorem single_char (S : Finset ι) (hS : outside K J χ D S)
    (i : ι) (hi : i ∈ D) (g : H i) (hg : g ∈ J i) :
    blockChar K χ S (mulSingleMonoidHom K i g) = χ i g := by
  change (∏ j ∈ S, χ j (mulSingle K i g j)) = χ i g
  rw [Finset.prod_eq_single i]
  · rw [mulSingle_eq_same]
  · intro j _ h
    rw [mulSingle_eq_of_ne K _ h, map_one]
  · intro h
    rw [mulSingle_eq_same]
    exact (hS i hi h).2 hg

open scoped Classical in
def supported (i : ι) : Subgroup (H i) := if i ∈ D then J i else ⊥

omit [DecidableEq ι] in
theorem mem_supported (g : Πʳ i, [H i, K i]) :
    g ∈ level K (supported J D) ∅ ↔ (∀ i ∈ D, g i ∈ J i) ∧ ∀ i ∉ D, g i = 1 := by
  constructor
  · intro hg
    constructor
    · intro i hi
      simpa [supported, hi] using hg.2 i
    · intro i hi
      simpa [supported, hi] using hg.2 i
  · rintro ⟨h,h'⟩
    refine ⟨by simp, fun i => ?_⟩
    by_cases hi : i ∈ D
    · simpa [supported, hi] using h i hi
    · simpa [supported, hi] using h' i hi


/-- A finite block and the individual coordinates suffice, even for non-open levels. -/
theorem join_block (x : V) (hs : ∀ i, ∀ g ∈ J i, π (mulSingleMonoidHom K i g) x = x)
    (T : Finset ι) (ht : ∀ g ∈ level K J T, π g x = x) :
    ∀ g ∈ level K J ∅, π g x = x := by
  induction T using Finset.induction_on with
  | empty => exact ht
  | @insert i T hi ih => exact ih (combine K π J i T hi x ht (hs i))

theorem on_single (S : Finset ι) (hS : outside K J χ D S) (x : V)
    (he : ∀ i ∈ D, x ∈ eigenspace K J π χ i) (i : ι) (a : H i)
    (ha : a ∈ supported J D i) :
    characterTwist π (blockChar K χ S) (mulSingleMonoidHom K i a) x = x := by
  by_cases hi : i ∈ D
  · have hj : a ∈ J i := by simpa [supported, hi] using ha
    change (blockChar K χ S (mulSingleMonoidHom K i a) : E) •
      π (mulSingleMonoidHom K i a) x = x
    rw [single_char K J χ D S hS i hi a hj, (mem_iff K J π χ i x).mp (he i hi) a hj,
      smul_inv_smul₀ (Units.ne_zero _)]
  · have he' : a = 1 := by simpa [supported, hi] using ha
    rw [he', map_one, map_one]
    rfl

omit [DecidableEq ι] in
theorem block_one (S : Finset ι) (g : Πʳ i, [H i, K i]) (hg : ∀ i ∈ S, g i = 1) :
    blockChar K χ S g = 1 :=
  Finset.prod_eq_one (fun i hi => show χ i (g i) = 1 by rw [hg i hi, map_one])

theorem tail_inclusion (S R : Finset ι) (hS : outside K J χ D S) :
    level K (supported J D) (S ∪ R) ≤ tailLevel K R := by
  intro g hg
  rw [tailLevel, mem_productLevel]
  constructor
  · apply Subgroup.mem_bot.mpr
    funext i
    exact hg.1 i.val (Finset.mem_union_right _ i.property)
  · intro i _
    by_cases hi : i ∈ S
    · rw [hg.1 i (Finset.mem_union_left _ hi)]
      exact (K i).one_mem
    by_cases hd : i ∈ D
    · apply (hS i hd hi).1
      simpa [supported, hd] using hg.2 i
    · have hn : g i = 1 := by simpa [supported, hd] using hg.2 i
      rw [hn]
      exact (K i).one_mem

variable [∀ i, TopologicalSpace (H i)]

/-- Assemble all local conditions. Only the original action is required to be smooth. -/
theorem on_level (hr : smooth π) (S : Finset ι) (hS : outside K J χ D S) (x : V)
    (he : ∀ i ∈ D, x ∈ eigenspace K J π χ i) :
    ∀ g ∈ level K (supported J D) ∅, π g x = (blockChar K χ S g : E)⁻¹ • x := by
  obtain ⟨R, hR⟩ := tail K π hr x
  apply (fixed_iff_eigen π _ _ x).mp
  intro a
  refine join_block K _ _ x (on_single K J π χ D S hS x he) (S ∪ R) ?_ a.val a.property
  intro g hg
  have hu : π g x = x := hR (tail_inclusion K J χ D S R hS hg)
  change (blockChar K χ S g : E) • π g x = x
  rw [hu, block_one K χ S g (fun i hi => hg.1 i (Finset.mem_union_left _ hi)),
    Units.val_one, one_smul]

/-- The new vector has the prescribed eigencharacter on the entire subgroup. -/
theorem prescribed (op : ∀ i ∈ D, localStep K J π χ f i)
    (hr : smooth π) (S : Finset ι) (hS : outside K J χ D S) (x : V) :
    ∃ y, f y = f x ∧ ∀ g : Πʳ i, [H i, K i],
      (∀ i ∈ D, g i ∈ J i) → (∀ i ∉ D, g i = 1) →
        π g y = ((∏ i ∈ S, χ i (g i) : Eˣ) : E)⁻¹ • y := by
  by_cases hx : f x = 0
  · exact ⟨0, by simp [hx], fun g _ _ => by simp⟩
  obtain ⟨y,hv,hy⟩ := simultaneous_eigen K J π χ D f op hr S hS x hx
  exact ⟨y, hv, fun g hg hg' => on_level K J π χ D hr S hS y hy g
    ((mem_supported K J D g).mpr ⟨hg, hg'⟩)⟩

theorem kernel_fixed (op : ∀ i ∈ D, localStep K J π χ f i)
    (hr : smooth π) (S : Finset ι) (hS : outside K J χ D S) (x : V) (hx : f x ≠ 0) :
    ∃ y ∈ invariants π (level K (supported J D) ∅ ⊓ (blockChar K χ S).ker),
      f y = f x ∧ y ≠ 0 := by
  obtain ⟨y, hv, hy⟩ := simultaneous_eigen K J π χ D f op hr S hS x hx
  refine ⟨y, ?_, hv, fun e => hx (hv.symm.trans (by rw [e, map_zero]))⟩
  intro g
  have hg : blockChar K χ S g.val = 1 := g.property.2
  change π g.val y = y
  rw [on_level K J π χ D hr S hS y hy g.val g.property.1, hg, Units.val_one, inv_one, one_smul]

omit [∀ i, TopologicalSpace (H i)] in
theorem from_cyclic (i : ι) (U : Subgroup (H i)) (ψ : U →* Eˣ)
    (hχ : ∀ u : U, χ i u.val = 1)
    (hf : functional (π.comp (mulSingleMonoidHom K i)) U ψ f)
    (hd : ∀ x, f x ≠ 0 → WhittakerSphericalTransfer.detects (characterTwist
      (subrep (π.comp (mulSingleMonoidHom K i))
        (Submodule.span E (Set.range fun g => π (mulSingleMonoidHom K i g) x))
        (span_stable _ x)).toRepresentation (χ i)) U (J i) ψ) :
    localStep K J π χ f i := by
  intro x hx
  obtain ⟨y, hy, hv, hj⟩ := on_cyclic _ U (J i) ψ (χ i) hχ f hf x hx (hd x hx)
  exact ⟨y, hy, hv, (mem_iff K J π χ i y).mpr hj⟩

omit [∀ i, TopologicalSpace (H i)] in
theorem block_independent (S T : Finset ι)
    (hS : outside K J χ D S) (hT : outside K J χ D T)
    (g : Πʳ i, [H i, K i]) (hg : g ∈ level K (supported J D) ∅) :
    blockChar K χ S g = blockChar K χ T g := by
  obtain ⟨hj, hn⟩ := (mem_supported K J D g).mp hg
  have grow (A B : Finset ι) (h : outside K J χ D A) (hab : A ⊆ B) :
      blockChar K χ A g = blockChar K χ B g := by
    change (∏ i ∈ A, χ i (g i)) = ∏ i ∈ B, χ i (g i)
    apply Finset.prod_subset hab
    intro i _ hi
    by_cases hd : i ∈ D
    · exact (h i hd hi).2 (hj i hd)
    rw [hn i hd, map_one]
  exact (grow S (S ∪ T) hS Finset.subset_union_left).trans
    (grow T (S ∪ T) hT Finset.subset_union_right).symm

theorem level_iff (hr : smooth π) (S : Finset ι) (hS : outside K J χ D S) (x : V) :
    (∀ i ∈ D, x ∈ eigenspace K J π χ i) ↔
      ∀ g ∈ level K (supported J D) ∅, π g x = (blockChar K χ S g : E)⁻¹ • x := by
  refine ⟨on_level K J π χ D hr S hS x, ?_⟩
  intro h i hi
  rw [mem_iff]
  intro a ha
  rw [← single_char K J χ D S hS i hi a ha]
  apply h
  refine ⟨by simp, fun j => ?_⟩
  by_cases he : j = i
  · subst j
    simpa [mulSingleMonoidHom_apply, mulSingle_eq_same, supported, hi] using ha
  rw [mulSingleMonoidHom_apply, mulSingle_eq_of_ne K a he]
  exact Subgroup.one_mem _

end Liuxiv.SimultaneousWhittakerLevel
end
