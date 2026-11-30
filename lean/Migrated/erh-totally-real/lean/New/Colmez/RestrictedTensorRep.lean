import New.Colmez.RestrictedTensor

/-!
# The restricted tensor product of local representations

Setting of `RestrictedTensor.lean`: local spaces `S v ⊆ (X v → ℂ)` with distinguished vectors
`e v`, and their restricted tensor product `globalSpace S e`.  Let `G` be a group with
homomorphisms `π v : G →* H v` to local groups, and `ρ v : H v →* Module.End ℂ (S v)` local
representations such that every `g : G` fixes the distinguished vector at all but finitely many
places: `{v | ρ v (π v g) (e v) ≠ e v}` is finite.  Then

`restrictedRep π ρ hfin : G →* Module.End ℂ (globalSpace S e)`

is the representation with `restrictedRep g (⊗ φ v) = ⊗ ρ v (π v g) (φ v)`
(`restrictedRep_ptVec`).  On a vector `Φ` it is the product of the operators at the finitely many
places where `g` does not fix `e v` or `Φ` is not fixed (`restrictedRep_apply_eq`: any larger
finite set of places gives the same result).

For `G = GL₂(𝔸_K)`, `π v` the projection to `GL₂(K_v)`, and `ρ v` the local Weil representations
this is the Weil representation `r` of `GL₂(𝔸)` of Yuan–Zhang §6.1 (YZZ §2.1.3).
-/

noncomputable section

namespace ERH.Colmez.RestrictedTensor

open Function Set Filter

open scoped Classical

variable {ι : Type*} {X : ι → Type*} {S : ∀ v, Submodule ℂ (X v → ℂ)} {e : ∀ v, S v}
  {G : Type*} [Group G] {H : ι → Type*} [∀ v, Group (H v)]
  (π : ∀ v, G →* H v) (ρ : ∀ v, H v →* Module.End ℂ (S v))

/-- The action of `G` on the restricted tensor product through the place `v`. -/
def locHom (v : ι) : G →* Module.End ℂ (globalSpace S e) :=
  (sliceHom e v).comp ((ρ v).comp (π v))

lemma locHom_apply (v : ι) (g : G) :
    locHom (e := e) π ρ v g = sliceHom e v (ρ v (π v g)) := rfl

lemma locHom_commute {v w : ι} (hvw : v ≠ w) (g h : G) :
    Commute (locHom (e := e) π ρ v g) (locHom π ρ w h) :=
  sliceHom_commute hvw _ _

lemma locHom_pairwise (F : Finset ι) (g : G) :
    (F : Set ι).Pairwise (Function.onFun Commute fun v ↦ locHom (e := e) π ρ v g) :=
  fun _ _ _ _ hvw ↦ locHom_commute π ρ hvw g g

/-- The product of the actions through the places of a finite set. -/
def opF (F : Finset ι) (g : G) : Module.End ℂ (globalSpace S e) :=
  F.noncommProd (fun v ↦ locHom π ρ v g) (locHom_pairwise π ρ F g)

lemma opF_empty (g : G) : opF (e := e) π ρ ∅ g = 1 := Finset.noncommProd_empty _ _

lemma opF_insert {F : Finset ι} {v : ι} (hv : v ∉ F) (g : G) :
    opF (e := e) π ρ (insert v F) g = opF π ρ F g * locHom π ρ v g :=
  Finset.noncommProd_insert_of_notMem' F v _ _ hv

lemma opF_insert' {F : Finset ι} {v : ι} (hv : v ∉ F) (g : G) :
    opF (e := e) π ρ (insert v F) g = locHom π ρ v g * opF π ρ F g :=
  Finset.noncommProd_insert_of_notMem F v _ _ hv

lemma opF_one (F : Finset ι) : opF (e := e) π ρ F 1 = 1 := by
  induction F using Finset.induction_on with
  | empty => exact opF_empty π ρ 1
  | insert v F hv ih => rw [opF_insert π ρ hv, ih, map_one, mul_one]

lemma commute_opF {F : Finset ι} {v : ι} (hv : v ∉ F) (T : Module.End ℂ (S v)) (g : G) :
    Commute (sliceHom e v T) (opF π ρ F g) :=
  Finset.noncommProd_commute F _ _ _ fun w hw ↦
    sliceHom_commute (fun h ↦ hv (by rw [h]; exact hw)) _ _

lemma opF_mul (F : Finset ι) (g h : G) :
    opF (e := e) π ρ F (g * h) = opF π ρ F g * opF π ρ F h := by
  induction F using Finset.induction_on with
  | empty => simp [opF_empty]
  | insert v F hv ih =>
    rw [opF_insert π ρ hv, opF_insert π ρ hv, opF_insert π ρ hv, ih, map_mul]
    have hc : Commute (locHom (e := e) π ρ v g) (opF π ρ F h) := commute_opF π ρ hv _ h
    simp only [mul_assoc]
    rw [← mul_assoc (opF π ρ F h), ← hc.eq, mul_assoc]

/-- Enlarging the set of places by places that act trivially on `Φ` does not change the
product. -/
lemma opF_union_apply (F E : Finset ι) (g : G) (Φ : globalSpace S e)
    (hE : ∀ v ∈ E, v ∉ F → locHom π ρ v g Φ = Φ) : opF π ρ (F ∪ E) g Φ = opF π ρ F g Φ := by
  induction E using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert v E hv ih =>
    have ih' := ih fun w hw ↦ hE w (Finset.mem_insert_of_mem hw)
    by_cases hvF : v ∈ F
    · rw [show F ∪ insert v E = F ∪ E from by
        rw [Finset.union_insert, Finset.insert_eq_self.2 (Finset.mem_union_left _ hvF)]]
      exact ih'
    · rw [Finset.union_insert, opF_insert π ρ (by simp [hvF, hv]), mul_apply_eq_comp,
        hE v (Finset.mem_insert_self v E) hvF]
      exact ih'

lemma opF_apply_of_subset {F F' : Finset ι} (hF : F ⊆ F') (g : G) (Φ : globalSpace S e)
    (h : ∀ v ∈ F', v ∉ F → locHom π ρ v g Φ = Φ) : opF π ρ F' g Φ = opF π ρ F g Φ := by
  rw [← Finset.union_eq_right.2 hF]
  exact opF_union_apply π ρ F F' g Φ h

/-- The product over a finite set of places acts factor by factor on a pure tensor. -/
lemma opF_ptVec (F : Finset ι) (g : G) {φ : ∀ v, S v} (hφ : ∀ᶠ v in cofinite, φ v = e v) :
    (opF π ρ F g (ptVec hφ) : (∀ v, X v) → ℂ) =
      pt S fun v ↦ if v ∈ F then ρ v (π v g) (φ v) else φ v := by
  induction F using Finset.induction_on with
  | empty => simp [opF_empty, ptVec]
  | insert w F hw ih =>
    have hev : ∀ᶠ v in cofinite, (fun v ↦ if v ∈ F then ρ v (π v g) (φ v) else φ v) v = e v := by
      have hF : ∀ᶠ v in cofinite, v ∉ F := F.finite_toSet.compl_mem_cofinite
      filter_upwards [hφ, hF] with v hv hvF
      simp only [hvF, ↓reduceIte, hv]
    have h1 : opF π ρ F g (ptVec hφ) = ptVec hev := Subtype.ext ih
    rw [opF_insert' π ρ hw, mul_apply_eq_comp, h1, locHom_apply, sliceHom_pt]
    change pt S _ = pt S _
    congr 1
    funext v
    by_cases hvw : v = w
    · subst hvw
      simp [hw]
    · simp [hvw]

variable (hfin : ∀ g : G, {v | ρ v (π v g) (e v) ≠ e v}.Finite)

/-- The finite set of places attached to `g` and a vector `Φ`: where `g` moves the
distinguished vector or `Φ` is not fixed. -/
def badSet (g : G) (Φ : globalSpace S e) : Finset ι :=
  (hfin g).toFinset ∪ (finite_not_fixedAt Φ).toFinset

lemma notMem_badSet {g : G} {Φ : globalSpace S e} {v : ι} (hv : v ∉ badSet π ρ hfin g Φ) :
    ρ v (π v g) (e v) = e v ∧ FixedAt Φ v := by
  simp only [badSet, Finset.mem_union, Set.Finite.mem_toFinset, mem_ofPred_eq, not_or,
    not_not] at hv
  exact hv

/-- The action of `g` on a vector of the restricted tensor product. -/
def repFun (g : G) (Φ : globalSpace S e) : globalSpace S e :=
  opF π ρ (badSet π ρ hfin g Φ) g Φ

/-- The action of `g` on `Φ` is the product over any finite set of places containing the places
where `g` moves the distinguished vector and those where `Φ` is not fixed. -/
theorem repFun_eq (g : G) (Φ : globalSpace S e) {F : Finset ι}
    (hF : ∀ v, v ∉ F → ρ v (π v g) (e v) = e v ∧ FixedAt Φ v) :
    repFun π ρ hfin g Φ = opF π ρ F g Φ := by
  have h1 : opF π ρ (badSet π ρ hfin g Φ ∪ F) g Φ = opF π ρ (badSet π ρ hfin g Φ) g Φ :=
    opF_union_apply π ρ _ F g Φ fun v _ hv ↦
      (notMem_badSet π ρ hfin hv).2 _ (notMem_badSet π ρ hfin hv).1
  have h2 : opF π ρ (badSet π ρ hfin g Φ ∪ F) g Φ = opF π ρ F g Φ := by
    rw [Finset.union_comm]
    exact opF_union_apply π ρ F _ g Φ fun v _ hv ↦ (hF v hv).2 _ (hF v hv).1
  rw [repFun, ← h1, h2]

lemma fixedAt_add {Φ Φ' : globalSpace S e} {v : ι} (h : FixedAt Φ v) (h' : FixedAt Φ' v) :
    FixedAt (Φ + Φ') v := fun T hT ↦ by rw [map_add, h T hT, h' T hT]

lemma fixedAt_smul (c : ℂ) {Φ : globalSpace S e} {v : ι} (h : FixedAt Φ v) :
    FixedAt (c • Φ) v := fun T hT ↦ by rw [map_smul, h T hT]

lemma fixedAt_opF {F : Finset ι} {v : ι} (hv : v ∉ F) (g : G) {Φ : globalSpace S e}
    (h : FixedAt Φ v) : FixedAt (opF π ρ F g Φ) v := fun T hT ↦ by
  rw [← mul_apply_eq_comp, (commute_opF π ρ hv T g).eq, mul_apply_eq_comp, h T hT]

/-- The restricted tensor product of the local representations `ρ v`, as a representation of
`G`. -/
def restrictedRep : G →* Module.End ℂ (globalSpace S e) where
  toFun g :=
    { toFun := repFun π ρ hfin g
      map_add' := fun Φ Φ' ↦ by
        set F := badSet π ρ hfin g Φ ∪ badSet π ρ hfin g Φ' with hFdef
        have hF : ∀ v, v ∉ F → (ρ v (π v g) (e v) = e v ∧ FixedAt Φ v) ∧ FixedAt Φ' v := by
          intro v hv
          rw [hFdef, Finset.mem_union, not_or] at hv
          exact ⟨notMem_badSet π ρ hfin hv.1, (notMem_badSet π ρ hfin hv.2).2⟩
        rw [repFun_eq π ρ hfin g Φ fun v hv ↦ (hF v hv).1,
          repFun_eq π ρ hfin g Φ' fun v hv ↦ ⟨(hF v hv).1.1, (hF v hv).2⟩,
          repFun_eq π ρ hfin g (Φ + Φ') fun v hv ↦
            ⟨(hF v hv).1.1, fixedAt_add (hF v hv).1.2 (hF v hv).2⟩, map_add]
      map_smul' := fun c Φ ↦ by
        rw [repFun_eq π ρ hfin g (c • Φ) (F := badSet π ρ hfin g Φ) fun v hv ↦
            ⟨(notMem_badSet π ρ hfin hv).1, fixedAt_smul c (notMem_badSet π ρ hfin hv).2⟩,
          map_smul]
        rfl }
  map_one' := by
    refine LinearMap.ext fun Φ ↦ ?_
    change repFun π ρ hfin 1 Φ = Φ
    rw [repFun, opF_one]
    rfl
  map_mul' g h := by
    refine LinearMap.ext fun Φ ↦ ?_
    change repFun π ρ hfin (g * h) Φ = repFun π ρ hfin g (repFun π ρ hfin h Φ)
    set F := badSet π ρ hfin (g * h) Φ ∪ badSet π ρ hfin g Φ ∪ badSet π ρ hfin h Φ with hFdef
    have hF : ∀ v, v ∉ F → ρ v (π v (g * h)) (e v) = e v ∧ ρ v (π v g) (e v) = e v ∧
        ρ v (π v h) (e v) = e v ∧ FixedAt Φ v := by
      intro v hv
      rw [hFdef, Finset.mem_union, Finset.mem_union, not_or, not_or] at hv
      exact ⟨(notMem_badSet π ρ hfin hv.1.1).1, (notMem_badSet π ρ hfin hv.1.2).1,
        notMem_badSet π ρ hfin hv.2⟩
    rw [repFun_eq π ρ hfin (g * h) Φ fun v hv ↦ ⟨(hF v hv).1, (hF v hv).2.2.2⟩,
      repFun_eq π ρ hfin h Φ fun v hv ↦ (hF v hv).2.2,
      repFun_eq π ρ hfin g (opF π ρ F h Φ) fun v hv ↦
        ⟨(hF v hv).2.1, fixedAt_opF π ρ hv h (hF v hv).2.2.2⟩, opF_mul, mul_apply_eq_comp]

/-- The restricted tensor product representation on `Φ` is the product over any finite set of
places containing the places where `g` moves the distinguished vector and those where `Φ` is not
fixed. -/
theorem restrictedRep_apply_eq (g : G) (Φ : globalSpace S e) {F : Finset ι}
    (hF : ∀ v, v ∉ F → ρ v (π v g) (e v) = e v ∧ FixedAt Φ v) :
    restrictedRep π ρ hfin g Φ = opF π ρ F g Φ :=
  repFun_eq π ρ hfin g Φ hF

include hfin in
lemma eventually_rep (g : G) {φ : ∀ v, S v} (hφ : ∀ᶠ v in cofinite, φ v = e v) :
    ∀ᶠ v in cofinite, ρ v (π v g) (φ v) = e v := by
  have hg : ∀ᶠ v in cofinite, ρ v (π v g) (e v) = e v := by
    have := (hfin g).compl_mem_cofinite
    filter_upwards [this] with v hv
    simpa using hv
  filter_upwards [hφ, hg] with v hv hgv
  rw [hv, hgv]

/-- The restricted tensor product representation acts factor by factor on pure tensors:
`r(g) (⊗ φ v) = ⊗ ρ v (π v g) (φ v)`. -/
theorem restrictedRep_ptVec (g : G) {φ : ∀ v, S v} (hφ : ∀ᶠ v in cofinite, φ v = e v) :
    restrictedRep π ρ hfin g (ptVec hφ) = ptVec (eventually_rep π ρ hfin g hφ) := by
  set F : Finset ι := (hfin g).toFinset ∪ (show {v | ¬ φ v = e v}.Finite from hφ).toFinset
    with hFdef
  have hF : ∀ v, v ∉ F → ρ v (π v g) (e v) = e v ∧ φ v = e v := by
    intro v hv
    simpa [hFdef] using hv
  rw [restrictedRep_apply_eq π ρ hfin g (ptVec hφ) (F := F) fun v hv ↦
    ⟨(hF v hv).1, fixedAt_ptVec hφ (hF v hv).2⟩]
  apply Subtype.ext
  rw [opF_ptVec]
  change pt S _ = pt S _
  congr 1
  funext v
  by_cases hv : v ∈ F
  · simp [hv]
  · simp only [hv, ↓reduceIte]
    rw [(hF v hv).2, (hF v hv).1]

end ERH.Colmez.RestrictedTensor
