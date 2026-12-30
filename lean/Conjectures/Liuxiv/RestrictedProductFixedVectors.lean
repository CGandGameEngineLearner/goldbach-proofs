import Conjectures.Liuxiv.RestrictedProductLevelSplit

/-!
# One global vector for all locally spherical places

Liuxiv 2612.0205v2, Set-up 2.1(7),(8), Proposition 2.4(1) and the choice
of levels at the start of the proof of Theorem 1.2 on p. 391.

A local factor is witnessed by a nonzero map intertwining that place.
Global irreducibility lets us change the map to detect any prescribed
nonzero vector. To add a compact local level we sum a finite orbit inside
the space already fixed away from that place. No tensor decomposition
or averaging operator is assumed.
-/

noncomputable section
namespace Liuxiv.RestrictedProductFixedVectors
open RestrictedProduct RestrictedProductLevelSplit
open scoped RestrictedProduct
variable {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
  (ρ : Representation E (Πʳ i, [G i, K i]) V)
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module E (W i)]
  (σ : ∀ i, Representation E (G i) (W i))

section Linear
variable {A : Type*} [Group A] (r : Representation E A V)

theorem cyclic [r.IsIrreducible] (x : V) (hx : x ≠ 0) :
    Submodule.span E (Set.range fun a => r a x) = ⊤ := by
  let L : Subrepresentation r := {
    toSubmodule := Submodule.span E (Set.range fun a => r a x)
    apply_mem_toSubmodule := by
      intro a y hy
      refine (show Submodule.span E (Set.range fun g => r g x) ≤
        Submodule.comap (r a) (Submodule.span E (Set.range fun g => r g x)) from
        Submodule.span_le.mpr ?_) hy
      rintro _ ⟨b, rfl⟩
      exact Submodule.subset_span ⟨a * b, by dsimp only; rw [map_mul]; rfl⟩ }
  have hm : x ∈ L := Submodule.subset_span (Set.mem_range.mpr ⟨1, by rw [map_one]; rfl⟩)
  rcases eq_bot_or_eq_top L with hb | ht
  · rw [hb] at hm
    exact (hx (Submodule.mem_bot E |>.mp hm)).elim
  · exact congrArg Subrepresentation.toSubmodule ht

theorem translates [r.IsIrreducible] {X : Type*} [AddCommGroup X] [Module E X]
    (f : V →ₗ[E] X) (hf : f ≠ 0) (x : V) (hx : x ≠ 0) : ∃ a, f (r a x) ≠ 0 := by
  by_contra! he
  apply hf
  apply LinearMap.ker_eq_top.mp
  exact top_unique (by
    rw [← cyclic r x hx]
    exact Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact he a))

end Linear

def intertwines (i : ι) (f : V →ₗ[E] W i) : Prop :=
  ∀ (a : G i) (x : V), f (ρ (mulSingleMonoidHom K i a) x) = σ i a (f x)

def factors : Prop := ∀ i, ∃ f : V →ₗ[E] W i, f ≠ 0 ∧ intertwines K ρ σ i f

theorem away_commute (i : ι) (g : Πʳ j, [G j, K j]) (hg : g i = 1) (a : G i) :
    Commute g (mulSingleMonoidHom K i a) := by
  apply RestrictedProduct.ext
  intro j
  change g j * mulSingle K i a j = mulSingle K i a j * g j
  by_cases he : j = i
  · subst j
    rw [hg, one_mul, mul_one]
  · rw [mulSingle_eq_of_ne _ _ he, mul_one, one_mul]

/-- A complementary translate changes the intertwiner while preserving equivariance. -/
theorem separates [ρ.IsIrreducible] (hf : factors K ρ σ)
    (i : ι) (x : V) (hx : x ≠ 0) :
    ∃ f : V →ₗ[E] W i, intertwines K ρ σ i f ∧ f x ≠ 0 := by
  obtain ⟨f, hne, he⟩ := hf i
  obtain ⟨a, ha⟩ := translates ρ f hne x hx
  let b := mulSingleMonoidHom K i (a i)
  let g := b⁻¹ * a
  have hg : g i = 1 := by
    change (mulSingle K i (a i) i)⁻¹ * a i = 1
    rw [mulSingle_eq_same, inv_mul_cancel]
  refine ⟨f.comp (ρ g), ?_, ?_⟩
  · intro y v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← mul_apply_eq_comp,
      ← map_mul, (away_commute K i g hg y).eq, map_mul, mul_apply_eq_comp, he]
  · intro hz
    apply ha
    have heq : a = b * g := (mul_inv_cancel_left b a).symm
    rw [heq, map_mul, mul_apply_eq_comp, show b = mulSingleMonoidHom K i (a i) from rfl, he,
      show f (ρ g x) = 0 from hz, map_zero]

section Fixed
variable {A : Type*} [Group A] (r : Representation E A V)

def fixed (J : Subgroup A) : Prop := ∃ x : V, x ≠ 0 ∧ ∀ a ∈ J, r a x = x

def stabilizer (x : V) : Subgroup A where
  carrier := {a | r a x = x}
  one_mem' := by change r 1 x = x; rw [map_one]; rfl
  mul_mem' := by
    intro a b ha hb
    change r (a * b) x = x
    rw [map_mul, mul_apply_eq_comp, show r b x = x from hb]
    exact ha
  inv_mem' := by
    intro a ha
    have he := congrArg (r a⁻¹) (show r a x = x from ha)
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one] at he
    exact he.symm

variable [TopologicalSpace A]
def smooth : Prop := ∀ x, IsLocallyConstant (fun a => r a x)

theorem open_stabilizer (hr : smooth r) (x : V) : IsOpen (stabilizer r x : Set A) :=
  hr x {x}

theorem finite_orbit (hr : smooth r) (J : Subgroup A) (hj : IsCompact (J : Set A))
    (x : V) : ((fun a => r a x) '' (J : Set A)).Finite := by
  let : TopologicalSpace V := ⊥
  have : DiscreteTopology V := ⟨rfl⟩
  exact (hj.image ((IsLocallyConstant.iff_continuous _).mp (hr x))).finite_of_discrete

end Fixed

omit [DecidableEq ι] in
theorem tail [∀ i, TopologicalSpace (G i)] (hr : smooth ρ) (x : V) :
    ∃ S, tailLevel K S ≤ stabilizer ρ x :=
  exists_tailLevel_le_of_isOpen K _ (open_stabilizer ρ hr x)

theorem local_of_single [ρ.IsIrreducible] (hf : factors K ρ σ) (i : ι)
    (J : Subgroup (G i)) (x : V) (hx : x ≠ 0)
    (hfix : ∀ a ∈ J, ρ (mulSingleMonoidHom K i a) x = x) : fixed (σ i) J := by
  obtain ⟨f, he, hn⟩ := separates K ρ σ hf i x hx
  exact ⟨f x, hn, fun a ha => by rw [← he, hfix a ha]⟩

theorem cofinite_fixed [∀ i, TopologicalSpace (G i)] [ρ.IsIrreducible] [Nontrivial V]
    (hf : factors K ρ σ) (hr : smooth ρ) : {i | ¬ fixed (σ i) (K i)}.Finite := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  obtain ⟨S, hs⟩ := tail K ρ hr x
  apply S.finite_toSet.subset
  intro i hi
  by_contra he
  exact hi (local_of_single K ρ σ hf i (K i) x hx
    fun _ ha => hs (mulSingle_mem_productLevel K ⊥ he ha))

section Average
variable {A X : Type*} [Group A] [TopologicalSpace A] [AddCommGroup X] [Module E X]
  (r : Representation E A V) (s : Representation E A X) (J : Subgroup A)

/-- A finite orbit sum maps to a nonzero multiple of the original fixed vector. -/
theorem lift_fixed [CharZero E] [s.IsIrreducible] (hr : smooth r)
    (hc : IsCompact (J : Set A)) (f : V →ₗ[E] X) (he : ∀ a x, f (r a x) = s a (f x))
    (M : Submodule E V) (hm : ∀ a x, x ∈ M → r a x ∈ M)
    (hne : ∃ x ∈ M, f x ≠ 0) (hs : fixed s J) :
    ∃ y ∈ M, y ≠ 0 ∧ ∀ a ∈ J, r a y = y := by
  classical
  obtain ⟨x, hx, hn⟩ := hne
  obtain ⟨z, hz, hfix⟩ := hs
  have htop : M.map f = ⊤ := by
    apply top_unique
    rw [← cyclic s (f x) hn]
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact ⟨r g x, hm g x hx, he g x⟩
  obtain ⟨y, hy, ey⟩ := Submodule.mem_map.mp (show z ∈ M.map f by rw [htop]; trivial)
  let S := (finite_orbit r hr J hc y).toFinset
  have mem (w : V) : w ∈ S ↔ ∃ a ∈ J, r a y = w := Set.Finite.mem_toFinset _
  have hS : S.Nonempty := ⟨_, (mem _).mpr ⟨1, J.one_mem, rfl⟩⟩
  have hact (a : A) (ha : a ∈ J) (w : V) (hw : w ∈ S) : r a w ∈ S := by
    obtain ⟨b, hb, rfl⟩ := (mem w).mp hw
    exact (mem _).mpr ⟨a * b, J.mul_mem ha hb, by rw [map_mul]; rfl⟩
  refine ⟨∑ w ∈ S, w, M.sum_mem ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨a, _, rfl⟩ := (mem w).mp hw
    exact hm a y hy
  · intro e
    have ht := congrArg f e
    rw [map_sum, map_zero, Finset.sum_congr rfl (show ∀ w ∈ S, f w = z from by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := (mem w).mp hw
      rw [he, ey, hfix a ha]), Finset.sum_const, ← Nat.cast_smul_eq_nsmul E] at ht
    exact (smul_ne_zero (Nat.cast_ne_zero.mpr hS.card_pos.ne') hz) ht
  · intro a ha
    rw [map_sum]
    refine Finset.sum_bij (fun w _ => r a w) (hact a ha) ?_ ?_ (fun _ _ => rfl)
    · intro w _ v _ e
      have eq := congrArg (r a⁻¹) e
      simpa only [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] using eq
    · intro w hw
      exact ⟨r a⁻¹ w, hact _ (J.inv_mem ha) w hw,
        by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl⟩

end Average

variable (J : ∀ i, Subgroup (G i))

/-- Prescribe the identity on S and the indicated subgroups elsewhere. -/
def level (S : Finset ι) : Subgroup (Πʳ i, [G i, K i]) where
  carrier := {g | (∀ i ∈ S, g i = 1) ∧ ∀ i, g i ∈ J i}
  one_mem' := ⟨fun _ _ => rfl, fun i => (J i).one_mem⟩
  mul_mem' := by
    intro a b ha hb
    refine ⟨fun i hi => ?_, fun i => (J i).mul_mem (ha.2 i) (hb.2 i)⟩
    change a i * b i = 1
    rw [ha.1 i hi, hb.1 i hi, one_mul]
  inv_mem' := by
    intro a ha
    refine ⟨fun i hi => ?_, fun i => (J i).inv_mem (ha.2 i)⟩
    change (a i)⁻¹ = 1
    rw [ha.1 i hi, inv_one]

theorem combine (i : ι) (S : Finset ι) (hi : i ∉ S) (x : V)
    (hx : ∀ g ∈ level K J (insert i S), ρ g x = x)
    (hy : ∀ a ∈ J i, ρ (mulSingleMonoidHom K i a) x = x) :
    ∀ g ∈ level K J S, ρ g x = x := by
  intro g hg
  let b := mulSingleMonoidHom K i (g i)
  have h1 (j : ι) (hj : j ≠ i) : b j = 1 := mulSingle_eq_of_ne K _ hj
  have hb : b i = g i := mulSingle_eq_same K i _
  have h : b⁻¹ * g ∈ level K J (insert i S) := by
    constructor
    · intro j hj
      change (b j)⁻¹ * g j = 1
      rcases Finset.mem_insert.mp hj with rfl | hm
      · rw [hb, inv_mul_cancel]
      · rw [h1 j (fun e => hi (e ▸ hm)), hg.1 j hm, inv_one, one_mul]
    · intro j
      change (b j)⁻¹ * g j ∈ J j
      by_cases e : j = i
      · subst j
        rw [hb, inv_mul_cancel]
        exact (J i).one_mem
      · rw [h1 j e, inv_one, one_mul]
        exact hg.2 j
  calc
    ρ g x = ρ (b * (b⁻¹ * g)) x := by rw [mul_inv_cancel_left]
    _ = x := by rw [map_mul, mul_apply_eq_comp, hx _ h]; exact hy _ (hg.2 i)

variable [∀ i, TopologicalSpace (G i)]

theorem add_place [CharZero E] [ρ.IsIrreducible] [∀ i, (σ i).IsIrreducible]
    (hf : factors K ρ σ) (hr : smooth ρ) (i : ι) (S : Finset ι) (hi : i ∉ S)
    (hc : IsCompact (J i : Set (G i))) (hj : fixed (σ i) (J i))
    (hx : fixed ρ (level K J (insert i S))) : fixed ρ (level K J S) := by
  obtain ⟨x, hn, hx⟩ := hx
  obtain ⟨f, he, hne⟩ := separates K ρ σ hf i x hn
  let r : Representation E (G i) V := ρ.comp (mulSingleMonoidHom K i)
  have hs : smooth r := fun y =>
    (hr y).comp_continuous (isEmbedding_mulSingle_of_topology K i).continuous
  let L := level K J (insert i S)
  let M := Representation.invariants (ρ.comp L.subtype : Representation E L V)
  have hm (a : G i) (w : V) (hw : w ∈ M) : r a w ∈ M := by
    intro g
    change ρ g.val (ρ (mulSingleMonoidHom K i a) w) = _
    have hgi := g.property.1 i (Finset.mem_insert_self _ _)
    rw [← mul_apply_eq_comp, ← map_mul, (away_commute K i g.val hgi a).eq,
      map_mul, mul_apply_eq_comp, show ρ g.val w = w from hw g]
    rfl
  obtain ⟨y, hy, hy', hyi⟩ := lift_fixed r (σ i) (J i) hs hc f he M hm
    ⟨x, fun g => hx g.val g.property, hne⟩ hj
  exact ⟨y, hy', combine K ρ J i S hi y (fun g hg => hy ⟨g,hg⟩) hyi⟩

variable [CharZero E] [ρ.IsIrreducible] [∀ i, (σ i).IsIrreducible] [Nontrivial V]

theorem simultaneous (hf : factors K ρ σ) (hr : smooth ρ)
    (hc : ∀ i, IsCompact (J i : Set (G i))) (hjk : {i | ¬ J i ≤ K i}.Finite)
    (hj : ∀ i, fixed (σ i) (J i)) : fixed ρ (level K J ∅) := by
  classical
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  obtain ⟨S, hs⟩ := tail K ρ hr x
  have hstart : fixed ρ (level K J (S ∪ hjk.toFinset)) := by
    refine ⟨x, hx, fun g hg => hs (show g ∈ tailLevel K S from ?_)⟩
    refine ⟨Subgroup.mem_bot.mpr (funext fun i => hg.1 i.val (Finset.mem_union_left _ i.property)), ?_⟩
    intro i hi
    by_cases e : J i ≤ K i
    · exact e (hg.2 i)
    · rw [hg.1 i (Finset.mem_union_right _ (hjk.mem_toFinset.mpr e))]
      exact (K i).one_mem
  suffices ∀ T, fixed ρ (level K J T) → fixed ρ (level K J ∅) from this _ hstart
  intro T
  induction T using Finset.induction_on with
  | empty => exact id
  | @insert i S hi ih => exact fun h => ih (add_place K ρ σ J hf hr i S hi (hc i) (hj i) h)

theorem global_iff (hf : factors K ρ σ) (hr : smooth ρ)
    (hc : ∀ i, IsCompact (J i : Set (G i))) (hjk : {i | ¬ J i ≤ K i}.Finite) :
    fixed ρ (level K J ∅) ↔ ∀ i, fixed (σ i) (J i) := by
  refine ⟨?_, simultaneous K ρ σ J hf hr hc hjk⟩
  rintro ⟨x, hx, hfix⟩ i
  apply local_of_single K ρ σ hf i _ x hx
  intro a ha
  apply hfix
  refine ⟨by simp, fun j => ?_⟩
  change mulSingle K i a j ∈ J j
  by_cases he : j = i
  · subst j
    rwa [mulSingle_eq_same]
  · rw [mulSingle_eq_of_ne K _ he]
    exact (J j).one_mem

/-- One vector realizes the exact local fixed-vector locus and is fixed
by the full restricted product supported there. -/
theorem exact_vector (hf : factors K ρ σ) (hr : smooth ρ)
    (hc : ∀ i, IsCompact (J i : Set (G i))) (hjk : {i | ¬ J i ≤ K i}.Finite) :
    ∃ x : V, x ≠ 0 ∧
      (∀ i, fixed (σ i) (J i) ↔ ∀ a ∈ J i, ρ (mulSingleMonoidHom K i a) x = x) ∧
      ∀ g : Πʳ i, [G i, K i], (∀ i, g i ∈ J i) →
        (∀ i, ¬ fixed (σ i) (J i) → g i = 1) → ρ g x = x := by
  classical
  let L (i) := if fixed (σ i) (J i) then J i else ⊥
  have hL (i) : L i ≤ J i := by unfold L; split <;> simp
  have hfin : {i | ¬ L i ≤ K i}.Finite :=
    hjk.subset fun i hi he => hi ((hL i).trans he)
  have hcomp (i) : IsCompact (L i : Set (G i)) := by
    unfold L
    split
    · exact hc i
    · exact isCompact_singleton
  have hfix (i) : fixed (σ i) (L i) := by
    unfold L
    split
    · assumption
    · obtain ⟨x, hx⟩ := exists_ne (0 : V)
      obtain ⟨f, _, hn⟩ := separates K ρ σ hf i x hx
      refine ⟨f x, hn, fun a ha => ?_⟩
      rw [Subgroup.mem_bot.mp ha, map_one]
      rfl
  obtain ⟨x, hx, he⟩ := simultaneous K ρ σ L hf hr hcomp hfin hfix
  refine ⟨x, hx, fun i => ⟨?_, local_of_single K ρ σ hf i _ x hx⟩, ?_⟩
  · intro hi a ha
    apply he
    refine ⟨by simp, fun j => ?_⟩
    change mulSingle K i a j ∈ L j
    by_cases hj : j = i
    · subst j
      simpa [L, hi] using ha
    · rw [mulSingle_eq_of_ne K _ hj]
      exact (L j).one_mem
  · intro g hg hn
    apply he
    refine ⟨by simp, fun i => ?_⟩
    unfold L
    split
    · exact hg i
    · exact Subgroup.mem_bot.mpr (hn i (by assumption))

end Liuxiv.RestrictedProductFixedVectors
end
