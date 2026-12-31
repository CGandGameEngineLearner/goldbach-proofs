import Conjectures.Liuxiv.LocalFactorIsotypy

/-!
# Compact open levels and admissibility of local factors

Liu, 2612.0205v1, Theorem 2.1, pp. 4 and 7. Separate the compact open
levels used to prove admissibility from the level with identity constraints
at exceptional places. Extract each factor inside the away invariants.
Varying one local subgroup now bounds its fixed space by a global one.
-/

noncomputable section
namespace Liuxiv.LocalFactorAdmissibility
open RestrictedProduct RestrictedProductLevelSplit RestrictedProductFixedVectors
open LocalFactorExtraction LocalFactorIsotypy
open scoped RestrictedProduct

variable {A E V W : Type*} [Group A] [TopologicalSpace A] [Field E]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
  (r : Representation E A V)

/-- Finiteness of compact open invariants. Smoothness is imposed separately. -/
def admissible : Prop :=
  ∀ L : Subgroup A, IsCompact (L : Set A) → IsOpen (L : Set A) →
    FiniteDimensional E (invariants r L)

variable {ι : Type*} [DecidableEq ι] {H : ι → Type*} [∀ i, Group (H i)]
  (K J : ∀ i, Subgroup (H i)) (π : Representation E (Πʳ i, [H i, K i]) V)

section Levels

variable [∀ i, TopologicalSpace (H i)]

/-- Compact open subgroups agreeing with the reference family away from a finite set. -/
def standard : Prop :=
  (∀ i, IsCompact (J i : Set (H i))) ∧ (∀ i, IsOpen (J i : Set (H i))) ∧
    {i | J i ≠ K i}.Finite

omit [DecidableEq ι] in
theorem standard_at (hc : ∀ i, IsCompact (K i : Set (H i)))
    (ho : ∀ i, IsOpen (K i : Set (H i))) : standard K K :=
  ⟨hc,ho,by simp⟩

theorem change_one (h : standard K J) (i : ι) (L : Subgroup (H i))
    (hc : IsCompact (L : Set (H i))) (ho : IsOpen (L : Set (H i))) :
    standard K (Function.update J i L) := by
  refine ⟨fun j => ?_, fun j => ?_, (h.2.2.insert i).subset ?_⟩
  · by_cases he : j = i
    · subst j
      rwa [Function.update_self]
    · rw [Function.update_of_ne he]
      exact h.1 j
  · by_cases he : j = i
    · subst j
      rwa [Function.update_self]
    · rw [Function.update_of_ne he]
      exact h.2.1 j
  · intro j hj
    by_cases he : j = i
    · exact Or.inl he
    · exact Or.inr (fun h0 => hj ((Function.update_of_ne he L J).trans h0))

omit [∀ i, TopologicalSpace (H i)] [DecidableEq ι] in
theorem as_product (S : Finset ι) (h : ∀ i ∉ S, J i = K i) :
    level K J ∅ = productLevel K S (Subgroup.pi Set.univ (fun i : S => J i.val)) := by
  ext x
  constructor
  · intro hx
    refine ⟨(Subgroup.mem_pi _).mpr (fun i _ => hx.2 i.val), fun i hi => ?_⟩
    rw [← h i hi]
    exact hx.2 i
  · intro hx
    refine ⟨by simp, fun i => ?_⟩
    by_cases hi : i ∈ S
    · exact (Subgroup.mem_pi _).mp hx.1 ⟨i,hi⟩ trivial
    · rw [h i hi]
      exact hx.2 i hi

omit [DecidableEq ι] in
theorem level_topology (ho : ∀ i, IsOpen (K i : Set (H i))) (h : standard K J) :
    IsCompact (level K J ∅ : Set (Πʳ i, [H i, K i])) ∧
    IsOpen (level K J ∅ : Set (Πʳ i, [H i, K i])) := by
  have : Fact (∀ i, IsOpen (K i : Set (H i))) := ⟨ho⟩
  let S := h.2.2.toFinset
  have he (i : ι) (hi : i ∉ S) : J i = K i :=
    by_contra fun hn => hi (h.2.2.mem_toFinset.mpr hn)
  rw [as_product K J S he]
  constructor
  · apply isCompact_productLevel
    · exact isCompact_univ_pi (s := fun i : S => (J i.val : Set (H i.val))) fun i => h.1 i.val
    · intro i hi
      rw [← he i hi]
      exact h.1 i
  · apply isOpen_productLevel
    exact isOpen_set_pi (s := fun i : S => (J i.val : Set (H i.val)))
      Set.finite_univ (fun i _ => h.2.1 i.val)

omit [∀ i, TopologicalSpace (H i)] in
theorem single_mem (i : ι) {a : H i} (ha : a ∈ J i) :
    mulSingleMonoidHom K i a ∈ level K J ∅ := by
  refine ⟨by simp, fun j => ?_⟩
  change mulSingle K i a j ∈ J j
  by_cases he : j = i
  · subst j
    rwa [mulSingle_eq_same]
  · rw [mulSingle_eq_of_ne K _ he]
    exact (J j).one_mem

omit [∀ i, TopologicalSpace (H i)] in
theorem absorb (L : Subgroup (Πʳ i, [H i, K i])) (S : Finset ι)
    (ht : level K J S ≤ L) (hs : ∀ i ∈ S, J i ≤ L.comap (mulSingleMonoidHom K i)) :
    level K J ∅ ≤ L := by
  induction S using Finset.induction_on with
  | empty => exact ht
  | @insert i S hi ih =>
    refine ih (fun x hx => ?_) (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    let a := mulSingleMonoidHom K i (x i)
    have ha : a ∈ L := hs i (Finset.mem_insert_self _ _) (hx.2 i)
    have hb : a ∈ level K J ∅ := single_mem K J i (hx.2 i)
    have h : a⁻¹ * x ∈ level K J (insert i S) := by
      refine ⟨fun j hj => ?_, ((level K J ∅).mul_mem ((level K J ∅).inv_mem hb)
        (show x ∈ level K J ∅ from ⟨by simp,hx.2⟩)).2⟩
      change (mulSingle K i (x i) j)⁻¹ * x j = 1
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [mulSingle_eq_same, inv_mul_cancel]
      · rw [mulSingle_eq_of_ne K _ (show j ≠ i from fun p => hi (p ▸ hj)),
          inv_one, one_mul, hx.1 j hj]
    have hz := L.mul_mem ha (ht h)
    rwa [mul_inv_cancel_left] at hz

variable [∀ i, IsTopologicalGroup (H i)]

theorem refine_open (hK : standard K K) (L : Subgroup (Πʳ i, [H i, K i]))
    (ho : IsOpen (L : Set (Πʳ i, [H i, K i]))) :
    ∃ J, standard K J ∧ (∀ i, J i ≤ K i) ∧ level K J ∅ ≤ L := by
  obtain ⟨S,hS⟩ := exists_tailLevel_le_of_isOpen K L ho
  let R := fun i => L.comap (mulSingleMonoidHom K i)
  let P := fun i => if i ∈ S then K i ⊓ R i else K i
  have op (i : ι) : IsOpen (R i : Set (H i)) :=
    ho.preimage (isEmbedding_mulSingle_of_topology K i).continuous
  have hP (i : ι) : P i ≤ K i := by
    unfold P
    split
    · exact inf_le_left
    · exact le_rfl
  refine ⟨P, ⟨fun i => ?_, fun i => ?_, S.finite_toSet.subset ?_⟩, hP, ?_⟩
  · unfold P
    split
    · exact (hK.1 i).inter_right ((R i).isClosed_of_isOpen (op i))
    · exact hK.1 i
  · unfold P
    split
    · exact (hK.2.1 i).inter (op i)
    · exact hK.2.1 i
  · intro i hi
    by_contra hn
    apply hi
    simp [P, show i ∉ S from hn]
  · apply absorb K P L S
    · intro x hx
      apply hS
      exact ⟨Subgroup.mem_bot.mpr (funext fun i => hx.1 i.val i.property),
        fun i _ => hP i (hx.2 i)⟩
    · intro i hi
      simp only [P, hi, ↓reduceIte]
      exact inf_le_right

theorem admissible_iff (hK : standard K K) :
    admissible π ↔ ∀ J, standard K J → FiniteDimensional E (invariants π (level K J ∅)) := by
  constructor
  · intro h J hJ
    obtain ⟨hc,ho⟩ := level_topology K J hK.2.1 hJ
    exact h _ hc ho
  · intro h L _ ho
    obtain ⟨P,hP,_,hp⟩ := refine_open K hK L ho
    have := h P hP
    apply Submodule.finiteDimensional_of_le (S₂ := invariants π (level K P ∅))
    exact fun x hx g => hx ⟨g.val,hp g.property⟩

end Levels

section Comparison

variable (i : ι) (t : Representation E (H i) W)
  (j : Copies t (π.comp (mulSingleMonoidHom K i)))
  (hj : LinearMap.range j.val ≤ invariants π (level K J {i}))

theorem away_change (L : Subgroup (H i)) :
    level K (Function.update J i L) {i} = level K J {i} := by
  ext x
  constructor
  · intro h
    refine ⟨h.1,fun m => ?_⟩
    by_cases hm : m = i
    · subst m
      rw [h.1 i (Finset.mem_singleton_self _)]
      exact (J i).one_mem
    · rw [← Function.update_of_ne hm L J]
      exact h.2 m
  · intro h
    refine ⟨h.1,fun m => ?_⟩
    by_cases hm : m = i
    · subst m
      rw [Function.update_self, h.1 i (Finset.mem_singleton_self _)]
      exact L.one_mem
    · rw [Function.update_of_ne hm]
      exact h.2 m

include hj in
theorem fixed_iff (L : Subgroup (H i)) (x : W) :
    j.val x ∈ invariants π (level K (Function.update J i L) ∅) ↔
      x ∈ invariants t L := by
  constructor
  · intro hx a
    apply j.property.1
    change j.val (t a.val x) = j.val x
    rw [j.property.2]
    have ha : a.val ∈ Function.update J i L i := by
      rw [Function.update_self]
      exact a.property
    exact hx ⟨_, single_mem K (Function.update J i L) i ha⟩
  · intro hx g
    have hv := hj (show j.val x ∈ LinearMap.range j.val from ⟨x,rfl⟩)
    rw [← away_change K J i L] at hv
    apply combine K π (Function.update J i L) i ∅ (Finset.notMem_empty i)
      (j.val x) (fun b hb => hv ⟨b,hb⟩) _ g.val g.property
    intro a ha
    rw [Function.update_self] at ha
    have hf : t a x = x := hx ⟨a,ha⟩
    exact (j.property.2 a x).symm.trans (congrArg j.val hf)

include hj in
theorem fixed_injection (L : Subgroup (H i)) :
    ∃ f : invariants t L →ₗ[E] invariants π (level K (Function.update J i L) ∅),
      Function.Injective f ∧ ∀ x, (f x : V) = j.val x := by
  let u := j.val.comp (invariants t L).subtype
  let f := u.codRestrict (invariants π (level K (Function.update J i L) ∅))
    (fun x => (fixed_iff K J π i t j hj L x).mpr x.property)
  exact ⟨f, fun _ _ h => Subtype.ext (j.property.1 (congrArg Subtype.val h)), fun _ => rfl⟩

include hj in
theorem fixed_bound (L : Subgroup (H i))
    (hd : FiniteDimensional E (invariants π (level K (Function.update J i L) ∅))) :
    FiniteDimensional E (invariants t L) ∧
    Module.finrank E (invariants t L) ≤
      Module.finrank E (invariants π (level K (Function.update J i L) ∅)) := by
  obtain ⟨f,hf,_⟩ := fixed_injection K J π i t j hj L
  exact ⟨FiniteDimensional.of_injective f hf, LinearMap.finrank_le_finrank_of_injective hf⟩

variable [∀ i, TopologicalSpace (H i)]

include hj in
theorem supported_admissible (hK : standard K K) (hJ : standard K J)
    (hπ : admissible π) : admissible t := by
  intro L hc ho
  obtain ⟨h1,h2⟩ := level_topology K _ hK.2.1 (change_one K J hJ i L hc ho)
  exact (fixed_bound K J π i t j hj L (hπ _ h1 h2)).1

variable [CharZero E] [π.IsIrreducible] (hr : smooth π) (hc : ∀ i, IsCompact (J i : Set (H i)))
  (hf : fixed π (level K J ∅)) (hd : FiniteDimensional E (invariants π (level K J ∅)))

include hr hc hf hd in
theorem supported_copy [t.IsIrreducible] (p : V →ₗ[E] W) (hp : p ≠ 0)
    (he : ∀ g x, p (π (mulSingleMonoidHom K i g) x) = t g (p x)) :
    ∃ b : Copies t (π.comp (mulSingleMonoidHom K i)),
      LinearMap.range b.val ≤ invariants π (level K J {i}) := by
  obtain ⟨P,s,hP,hir,_,hs,f,hf,_,_⟩ := at_place K π J hr hc hf hd i
  let a : Copies s (π.comp (mulSingleMonoidHom K i)) :=
    ⟨P.subtype,P.subtype_injective,hs⟩
  have ht := from_map π _ s (coordinate_splits K i) a f hf
  obtain ⟨_,u,_⟩ := copy_equiv s t _ ht p hp he
  obtain ⟨b,hb⟩ := lift_copy s t _ a u
  refine ⟨b,?_⟩
  rintro _ ⟨x,rfl⟩
  rw [hb]
  exact hP (u.symm x).property

end Comparison


omit [TopologicalSpace A] in
theorem has_vector [r.IsIrreducible] : ∃ x : V, x ≠ 0 := by
  by_contra! h
  apply top_ne_bot (α := Subrepresentation r)
  apply Subrepresentation.ext
  exact (Submodule.eq_bot_iff (⊤ : Submodule E V)).mpr (fun x _ => h x)

section Global
variable [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
  [π.IsIrreducible] (hK : standard K K) (hr : smooth π) (ha : admissible π)

include hK hr ha in
theorem initial_level :
    ∃ J, standard K J ∧ fixed π (level K J ∅) ∧
      FiniteDimensional E (invariants π (level K J ∅)) := by
  obtain ⟨x,hx⟩ := has_vector π
  obtain ⟨P,hP,_,hp⟩ := refine_open K hK _ (open_stabilizer π hr x)
  exact ⟨P,hP,⟨x,hx,fun g hg => hp hg⟩,(admissible_iff K π hK).mp ha P hP⟩

variable [CharZero E]

include hK hr ha in
theorem admissible_quotient (i : ι) (t : Representation E (H i) W)
    [t.IsIrreducible] (p : V →ₗ[E] W) (hp : p ≠ 0)
    (he : ∀ g x, p (π (mulSingleMonoidHom K i g) x) = t g (p x)) :
    smooth t ∧ admissible t := by
  obtain ⟨P,hP,hf,hd⟩ := initial_level K π hK hr ha
  obtain ⟨b,hb⟩ := supported_copy K P π i t hr hP.1 hf hd p hp he
  exact ⟨smooth_quotient K π P hr hP.1 hf hd i t p hp he,
    supported_admissible K P π i t b hb hK hP ha⟩

variable {X : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module E (X i)]
  (s : ∀ i, Representation E (H i) (X i)) (hs : ∀ i, (s i).IsIrreducible)
  (hfac : factors K π s)

include hK hr ha hs hfac in
theorem family_bound :
    ∃ J, standard K J ∧ fixed π (level K J ∅) ∧
      ∀ (i : ι) (L : Subgroup (H i)), IsCompact (L : Set (H i)) →
        IsOpen (L : Set (H i)) → FiniteDimensional E (invariants (s i) L) ∧
        Module.finrank E (invariants (s i) L) ≤
          Module.finrank E (invariants π (level K (Function.update J i L) ∅)) := by
  obtain ⟨P,hP,hf,hd⟩ := initial_level K π hK hr ha
  refine ⟨P,hP,hf,?_⟩
  intro i L hc ho
  have := hs i
  obtain ⟨p,hp,he⟩ := hfac i
  obtain ⟨b,hb⟩ := supported_copy K P π i (s i) hr hP.1 hf hd p hp he
  exact fixed_bound K P π i (s i) b hb L
    ((admissible_iff K π hK).mp ha _ (change_one K P hP i L hc ho))

include hK hr ha hs hfac in
theorem cofinite_bound :
    ∃ n : ℕ, ∀ᶠ i in Filter.cofinite, 0 < Module.finrank E (invariants (s i) (K i)) ∧
      Module.finrank E (invariants (s i) (K i)) ≤ n := by
  obtain ⟨P,hP,⟨x,hx,hg⟩,h⟩ := family_bound K π hK hr ha s hs hfac
  refine ⟨Module.finrank E (invariants π (level K P ∅)),?_⟩
  have he : ∀ᶠ i in Filter.cofinite, P i = K i := Filter.eventually_cofinite.mpr hP.2.2
  filter_upwards [he] with i hi
  rw [← hi]
  obtain ⟨hd,hb⟩ := h i (P i) (hP.1 i) (hP.2.1 i)
  rw [Function.update_eq_self] at hb
  obtain ⟨y,hy,hf⟩ := local_of_single K π s hfac i (P i) x hx
    (fun a ha => hg _ (single_mem K P i ha))
  have huv : y ∈ invariants (s i) (P i) := fun g => hf g.val g.property
  have : Nontrivial (invariants (s i) (P i)) :=
    ⟨⟨y,huv⟩,0,fun z => hy (congrArg Subtype.val z)⟩
  exact ⟨Module.finrank_pos,hb⟩

omit [∀ i, IsTopologicalGroup (H i)] in
include hr hs hfac in
theorem fixed_outside (S : Finset ι) (hc : ∀ i, IsCompact (J i : Set (H i)))
    (hj : {i | ¬ J i ≤ K i}.Finite) :
    fixed π (level K J S) ↔ ∀ i ∉ S, fixed (s i) (J i) := by
  obtain ⟨x,hx⟩ := has_vector π
  have : Nontrivial V := ⟨x,0,hx⟩
  constructor
  · rintro ⟨y,hy,hg⟩ i hi
    apply local_of_single K π s hfac i _ y hy
    intro a ha
    apply hg
    refine ⟨fun m hm => ?_,(single_mem K J i ha).2⟩
    exact mulSingle_eq_of_ne K a (show m ≠ i from fun e => hi (e ▸ hm))
  · intro h
    obtain ⟨y,hy,_,hg⟩ := exact_vector K π s J hfac hr hc hj
    refine ⟨y,hy,fun g h0 => hg g h0.2 ?_⟩
    exact fun i hn => h0.1 i (by_contra fun h' => hn (h i h'))

omit [∀ i, IsTopologicalGroup (H i)] in
include hK hr hs hfac in
theorem least_exceptions :
    ∃ S : Finset ι, (∀ i, i ∈ S ↔ ¬ fixed (s i) (K i)) ∧
      ∀ T : Finset ι, fixed π (level K K T) ↔ S ⊆ T := by
  obtain ⟨x,hx⟩ := has_vector π
  have : Nontrivial V := ⟨x,0,hx⟩
  have hv := cofinite_fixed K π s hfac hr
  refine ⟨hv.toFinset,fun i => hv.mem_toFinset,fun T => ?_⟩
  rw [fixed_outside K K π hr s hs hfac T hK.1 (by simp)]
  constructor
  · intro h i hi
    exact by_contra fun hn => (hv.mem_toFinset.mp hi) (h i hn)
  · intro h i hi
    exact by_contra fun hn => hi (h (hv.mem_toFinset.mpr hn))

include hK hr ha in
theorem extract_admissible :
    ∃ (M : ι → Submodule E V) (t : ∀ i, Representation E (H i) (M i)),
      factors K π t ∧ (∀ i, (t i).IsIrreducible ∧ smooth (t i) ∧ admissible (t i)) ∧
      {i | ¬ fixed (t i) (K i)}.Finite ∧
      ∀ S : Finset ι, fixed π (level K K S) ↔ ∀ i ∉ S, fixed (t i) (K i) := by
  obtain ⟨P,hP,hf,hd⟩ := initial_level K π hK hr ha
  obtain ⟨M,t,hi,sm,hf,_,_,hc,_⟩ := local_factors K π P hr hP.1 hf hd
  refine ⟨M,t,hf,?_,hc,fun S => fixed_outside K K π hr t hi hf S hK.1 (by simp)⟩
  intro i
  have := hi i
  obtain ⟨p,hp,he⟩ := hf i
  exact ⟨hi i,sm i,(admissible_quotient K π hK hr ha i (t i) p hp he).2⟩

end Global
end Liuxiv.LocalFactorAdmissibility
end
