import Conjectures.Liuxiv.FunctorialityFromReciprocity
import Conjectures.Liuxiv.EffectiveSplittingAction

/-!
# Comparing two effective splitting groups

Liu, liuxiv 2612.0205v2, Proposition 2.5 (pp. 15–16) and the proof of
Theorem 1.2 after (25.11) (p. 391). The descent here concerns the splitting
coordinate only. In particular, the cocycle remains a function on W.
-/

namespace Liuxiv.CommonSplittingTransport

open SemidirectProduct LGroupHomomorphism FunctorialityFromReciprocity EffectiveSplittingAction

variable {W Δ G H : Type*} [Group W] [Group Δ] [Group G] [Group H]
    (p : W →* Δ) (σ : Δ →* MulAut G) (τ : Δ →* MulAut H)

/- The subgroup invisible to both dual actions. -/
abbrev jointKernel := σ.ker ⊓ τ.ker

abbrev common := Δ ⧸ jointKernel σ τ

abbrev jointMap := QuotientGroup.mk' (jointKernel σ τ)

abbrev leftAction : common σ τ →* MulAut G :=
  descendAction σ (show jointKernel σ τ ≤ σ.ker from inf_le_left)

abbrev rightAction : common σ τ →* MulAut H :=
  descendAction τ (show jointKernel σ τ ≤ τ.ker from inf_le_right)

theorem jointMap_eq_one (δ : Δ) :
    jointMap σ τ δ = 1 ↔ σ δ = 1 ∧ τ δ = 1 := by
  exact QuotientGroup.eq_one_iff (N := jointKernel σ τ) δ

theorem joint_faithful : (leftAction σ τ).ker ⊓ (rightAction σ τ).ker = ⊥ := by
  refine bot_unique ?_
  intro q hq
  obtain ⟨δ, rfl⟩ := QuotientGroup.mk'_surjective (jointKernel σ τ) q
  exact (jointMap_eq_one σ τ δ).mpr ⟨hq.1, hq.2⟩

def toLeft : common σ τ →* (Δ ⧸ σ.ker) := QuotientGroup.map _ _ (MonoidHom.id Δ) (fun _ h => h.1)

def toRight : common σ τ →* (Δ ⧸ τ.ker) := QuotientGroup.map _ _ (MonoidHom.id Δ) (fun _ h => h.2)

theorem projections :
    Function.Surjective (toLeft σ τ) ∧ Function.Surjective (toRight σ τ) ∧
    Function.Injective ((toLeft σ τ).prod (toRight σ τ)) := by
  refine ⟨?_, ?_, (MonoidHom.ker_eq_bot_iff _).mp (bot_unique ?_)⟩
  · intro q
    obtain ⟨δ, rfl⟩ := QuotientGroup.mk'_surjective σ.ker q
    exact ⟨jointMap σ τ δ, rfl⟩
  · intro q
    obtain ⟨δ, rfl⟩ := QuotientGroup.mk'_surjective τ.ker q
    exact ⟨jointMap σ τ δ, rfl⟩
  · intro q hq
    obtain ⟨δ, rfl⟩ := QuotientGroup.mk'_surjective (jointKernel σ τ) q
    change (QuotientGroup.mk' σ.ker δ, QuotientGroup.mk' τ.ker δ) = (1, 1) at hq
    exact (jointMap_eq_one σ τ δ).mpr
      ⟨(QuotientGroup.eq_one_iff (N := σ.ker) δ).mp (congrArg Prod.fst hq),
       (QuotientGroup.eq_one_iff (N := τ.ker) δ).mp (congrArg Prod.snd hq)⟩

theorem finite_common [Finite (Δ ⧸ σ.ker)] [Finite (Δ ⧸ τ.ker)] :
    Finite (common σ τ) := Finite.of_injective _ (projections σ τ).2.2

/- Parameters with prescribed splitting coordinate on the whole of W. -/
abbrev Over := {ρ : W →* G ⋊[σ] Δ // ∀ w, (ρ w).right = p w}

variable {N : Subgroup Δ} [N.Normal] (hn : N ≤ σ.ker)

/- Fixing the right coordinate before descent makes the lift canonical. -/
def overEquiv : Over p σ ≃ Over ((QuotientGroup.mk' N).comp p) (descendAction σ hn) where
  toFun ρ := ⟨(splittingQuotientHom σ hn).comp ρ.1,
    fun w => congrArg (QuotientGroup.mk' N) (ρ.2 w)⟩
  invFun η := ⟨{
    toFun := fun w => ⟨(η.1 w).left, p w⟩
    map_one' := by
      have hl := congrArg SemidirectProduct.left (map_one η.1)
      exact SemidirectProduct.ext hl (map_one p)
    map_mul' := fun w t => by
      refine SemidirectProduct.ext ?_ (map_mul p w t)
      rw [map_mul η.1, mul_left, η.2 w]
      rfl
  }, fun _ => rfl⟩
  left_inv ρ := Subtype.ext (MonoidHom.ext fun w =>
    SemidirectProduct.ext rfl (ρ.2 w).symm)
  right_inv η := Subtype.ext (MonoidHom.ext fun w =>
    SemidirectProduct.ext rfl (η.2 w).symm)

theorem overEquiv_inv_apply
    (η : Over ((QuotientGroup.mk' N).comp p) (descendAction σ hn)) (w : W) :
    ((overEquiv p σ hn).symm η).1 w = ⟨(η.1 w).left, p w⟩ := rfl

theorem lift_inertia_iff
    (η : Over ((QuotientGroup.mk' N).comp p) (descendAction σ hn)) (I : Subgroup W) :
    I ≤ ((overEquiv p σ hn).symm η).1.ker ↔ I ≤ η.1.ker ∧ I ≤ p.ker := by
  constructor
  · intro h
    have hr (w : W) (hw : w ∈ I) :
        ((overEquiv p σ hn).symm η).1 w = 1 := h hw
    refine ⟨?_, fun w hw => congrArg SemidirectProduct.right (hr w hw)⟩
    intro w hw
    have hl := congrArg SemidirectProduct.left (hr w hw)
    refine SemidirectProduct.ext hl ?_
    have hp : p w = 1 := congrArg SemidirectProduct.right (hr w hw)
    rw [η.2, MonoidHom.comp_apply, hp, map_one]
    rfl
  · rintro ⟨he, hp⟩ w hw
    have hw' : η.1 w = 1 := he hw
    have hl := congrArg SemidirectProduct.left hw'
    exact SemidirectProduct.ext hl (hp hw)

variable (d : WeilCocycleData (σ.comp p) (τ.comp p))

abbrev effectiveOver := Over ((QuotientGroup.mk' σ.ker).comp p) (effective σ)

def transferOver (d : WeilCocycleData (σ.comp p) (τ.comp p)) (ρ : Over p σ) : Over p τ :=
  ⟨transferParam p σ τ d ρ.1 ρ.2, transferParam_right p σ τ d ρ.1 ρ.2⟩

/- Lift from the source effective quotient, transfer on W, then project. -/
def transferMinimal (d : WeilCocycleData (σ.comp p) (τ.comp p)) (ρ : effectiveOver p σ) : effectiveOver p τ :=
  overEquiv p τ (le_refl τ.ker)
    (transferOver p σ τ d ((overEquiv p σ (le_refl σ.ker)).symm ρ))

theorem transferMinimal_apply (ρ : effectiveOver p σ) (w : W) :
    (transferMinimal p σ τ d ρ).1 w =
      ⟨d.f (ρ.1 w).left * d.a w, QuotientGroup.mk' τ.ker (p w)⟩ := rfl

theorem transfer_natural (ht : N ≤ τ.ker) (ρ : Over p σ) :
    overEquiv p τ ht (transferOver p σ τ d ρ) =
      transferOver ((QuotientGroup.mk' N).comp p) (descendAction σ hn) (descendAction τ ht)
        d (overEquiv p σ hn ρ) := by
  exact Subtype.ext (MonoidHom.ext fun _ => rfl)

theorem transfer_common (ρ : Over p σ) :
    overEquiv p τ (show jointKernel σ τ ≤ τ.ker from inf_le_right) (transferOver p σ τ d ρ) =
      transferOver ((jointMap σ τ).comp p) (leftAction σ τ) (rightAction σ τ) d
        (overEquiv p σ (show jointKernel σ τ ≤ σ.ker from inf_le_left) ρ) := transfer_natural p σ τ (show jointKernel σ τ ≤ σ.ker from inf_le_left) d
    (show jointKernel σ τ ≤ τ.ker from inf_le_right) ρ

theorem left_compat (q : common σ τ) :
    effective σ (toLeft σ τ q) = leftAction σ τ q := by
  obtain ⟨δ, rfl⟩ := QuotientGroup.mk'_surjective (jointKernel σ τ) q
  rfl

theorem right_compat (q : common σ τ) :
    effective τ (toRight σ τ q) = rightAction σ τ q := by
  obtain ⟨δ, rfl⟩ := QuotientGroup.mk'_surjective (jointKernel σ τ) q
  rfl

/- On the left coordinate this is the identity. The right coordinate passes through toLeft. -/
def collapseLeft (ρ : Over ((jointMap σ τ).comp p) (leftAction σ τ)) : effectiveOver p σ :=
  overEquiv p σ (le_refl σ.ker)
    ((overEquiv p σ (show jointKernel σ τ ≤ σ.ker from inf_le_left)).symm ρ)

/- On the left coordinate this is the identity. The right coordinate passes through toRight. -/
def collapseRight (ρ : Over ((jointMap σ τ).comp p) (rightAction σ τ)) : effectiveOver p τ :=
  overEquiv p τ (le_refl τ.ker)
    ((overEquiv p τ (show jointKernel σ τ ≤ τ.ker from inf_le_right)).symm ρ)

theorem minimal_via_common (ρ : Over ((jointMap σ τ).comp p) (leftAction σ τ)) :
    collapseRight p σ τ
      (transferOver ((jointMap σ τ).comp p) (leftAction σ τ) (rightAction σ τ) d ρ) =
        transferMinimal p σ τ d (collapseLeft p σ τ ρ) := by
  exact Subtype.ext (MonoidHom.ext fun _ => rfl)

theorem class_square (w : W) (s : Quot (TwistedConj σ (p w))) :
    splittingFrobClassEquiv τ (show jointKernel σ τ ≤ τ.ker from inf_le_right) (p w)
        (rFrobClass p σ τ d w s) =
      rFrobClass ((jointMap σ τ).comp p) (leftAction σ τ) (rightAction σ τ) d w
        (splittingFrobClassEquiv σ (show jointKernel σ τ ≤ σ.ker from inf_le_left) (p w) s) := rfl

/- With inertially trivial source, both target action and cocycle must be trivial on inertia. -/
theorem transfer_kernel_iff (ρ : effectiveOver p σ) (I : Subgroup W) (hi : I ≤ ρ.1.ker) :
    I ≤ (transferMinimal p σ τ d ρ).1.ker ↔ I ≤ (τ.comp p).ker ∧ ∀ w ∈ I, d.a w = 1 := by
  let ψ := (transferOver p σ τ d ((overEquiv p σ (le_refl σ.ker)).symm ρ)).1
  have left_iff (w : W) (hw : w ∈ I) : (ψ w).left = 1 ↔ d.a w = 1 := by
    have hw' : ρ.1 w = 1 := hi hw
    change d.f (ρ.1 w).left * d.a w = 1 ↔ _
    rw [hw', one_left, map_one, one_mul]
  change I ≤ ((projection τ).comp ψ).ker ↔ _
  rw [projected_inertia]
  constructor
  · intro h
    exact ⟨fun w hw => (h w hw).2, fun w hw => (left_iff w hw).mp (h w hw).1⟩
  · rintro ⟨ht, ha⟩ w hw
    exact ⟨(left_iff w hw).mpr (ha w hw), ht hw⟩

variable {Place : Type*} (I : Place → Subgroup W)

theorem joint_unramified_iff (v : Place) :
    I v ≤ ((jointMap σ τ).comp p).ker ↔ I v ≤ (σ.comp p).ker ∧ I v ≤ (τ.comp p).ker := by
  constructor
  · intro h
    exact ⟨fun w hw => ((jointMap_eq_one σ τ (p w)).mp (h hw)).1,
      fun w hw => ((jointMap_eq_one σ τ (p w)).mp (h hw)).2⟩
  · rintro ⟨hG, hH⟩ w hw
    exact (jointMap_eq_one σ τ (p w)).mpr ⟨hG hw, hH hw⟩

/- No good input place is discarded. The source condition also gives the reverse inclusion. -/
theorem locus_equal (ρ : effectiveOver p σ) (sph : Place → Prop)
    (hs : ∀ v ∈ goodPlacesPi (fun v => I v ≤ (σ.comp p).ker)
      (fun v => I v ≤ ((jointMap σ τ).comp p).ker) sph, I v ≤ ρ.1.ker) :
    goodPlaces12 (fun v => I v ≤ (σ.comp p).ker) (fun v => I v ≤ (τ.comp p).ker)
        (fun v => ∀ w ∈ I v, d.a w = 1) sph =
      goodPlacesPi (fun v => I v ≤ (σ.comp p).ker)
        (fun v => I v ≤ ((jointMap σ τ).comp p).ker) sph ∩
      goodPlaces13 (fun v => I v ≤ (τ.comp p).ker)
        (fun v => I v ≤ (transferMinimal p σ τ d ρ).1.ker) := by
  apply Set.ext
  intro v
  constructor
  · rintro ⟨hG, hH, ha, hsph⟩
    have hj := (joint_unramified_iff p σ τ I v).mpr ⟨hG, hH⟩
    have hi := hs v ⟨hG, hj, hsph⟩
    exact ⟨⟨hG, hj, hsph⟩, hH, (transfer_kernel_iff p σ τ d ρ (I v) hi).mpr ⟨hH, ha⟩⟩
  · rintro ⟨hπ, hH, ht⟩
    have ha := ((transfer_kernel_iff p σ τ d ρ (I v) (hs v hπ)).mp ht).2
    exact ⟨hπ.1, hH, ha, hπ.2.2⟩

/- Neither individual projection need be injective, even when their product is. -/
theorem independent_sign_actions :
    let P := Equiv.Perm (Fin 3)
    let a := signConjAction.comp (MonoidHom.fst P P)
    let b := signConjAction.comp (MonoidHom.snd P P)
    jointKernel a b ≠ ⊥ ∧ jointKernel a b < a.ker ∧ jointKernel a b < b.ker ∧
      ¬ Function.Injective (toLeft a b) ∧ ¬ Function.Injective (toRight a b) := by
  intro P a b
  obtain ⟨s, hs, hks⟩ := signConjAction_ker_nontrivial
  obtain ⟨u, hu⟩ := signConjAction_nontrivial
  have h₁ : a (1, u) = 1 := map_one signConjAction
  have h₂ : b (u, 1) = 1 := map_one signConjAction
  refine ⟨?_, lt_of_le_not_ge inf_le_left ?_, lt_of_le_not_ge inf_le_right ?_, ?_, ?_⟩
  · intro he
    have h : (s, (1 : P)) ∈ jointKernel a b := ⟨hks, map_one signConjAction⟩
    rw [he, Subgroup.mem_bot] at h
    exact hs (congrArg Prod.fst h)
  · intro he
    exact hu (he (show (1, u) ∈ a.ker from h₁)).2
  · intro he
    exact hu (he (show (u, 1) ∈ b.ker from h₂)).1
  · intro hi
    have h : toLeft a b (jointMap a b (1, u)) = 1 :=
      (QuotientGroup.eq_one_iff (N := a.ker) (1, u)).mpr h₁
    exact hu ((jointMap_eq_one a b (1, u)).mp (hi (h.trans (map_one _).symm))).2
  · intro hi
    have h : toRight a b (jointMap a b (u, 1)) = 1 :=
      (QuotientGroup.eq_one_iff (N := b.ker) (u, 1)).mpr h₂
    exact hu ((jointMap_eq_one a b (u, 1)).mp (hi (h.trans (map_one _).symm))).1

/- A trivial splitting map cannot detect ramification of the cocycle. -/
theorem cocycle_obstruction (K : Type*) [CommGroup K] [Nontrivial K] :
    let a : K →* MulAut K := 1
    let q : K →* K := 1
    ∃ (d₀ : WeilCocycleData (a.comp q) (a.comp q)) (ρ : effectiveOver q a),
      (⊤ : Subgroup K) ≤ ((jointMap a a).comp q).ker ∧
      (⊤ : Subgroup K) ≤ ρ.1.ker ∧
      ¬ (⊤ : Subgroup K) ≤ (transferMinimal q a a d₀ ρ).1.ker := by
  intro a q
  let d₀ : WeilCocycleData (a.comp q) (a.comp q) :=
    { f := MonoidHom.id K
      a := id
      cocycle := fun _ _ => rfl
      intertwine := fun w g => by
        change g = w * g * w⁻¹
        rw [mul_comm w g, mul_assoc, mul_inv_cancel, mul_one] }
  let ρ : effectiveOver q a :=
    ⟨1, fun _ => (map_one (QuotientGroup.mk' a.ker)).symm⟩
  have hρ : (⊤ : Subgroup K) ≤ ρ.1.ker := fun _ _ => rfl
  refine ⟨d₀, ρ, fun _ _ => map_one (jointMap a a), hρ, ?_⟩
  intro h
  obtain ⟨u, hu⟩ := exists_ne (1 : K)
  have he : (transferMinimal q a a d₀ ρ).1 u = 1 := h (by simp : u ∈ (⊤ : Subgroup K))
  rw [transferMinimal_apply] at he
  have hl : (1 : K) * u = 1 := congrArg SemidirectProduct.left he
  exact hu ((one_mul u).symm.trans hl)

end Liuxiv.CommonSplittingTransport
