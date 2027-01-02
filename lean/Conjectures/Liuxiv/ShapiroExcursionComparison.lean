import Conjectures.LanglandsBridges.DistinguishedSheetExcursion
import Conjectures.Liuxiv.ShapiroSectionTransport

noncomputable section
namespace Liuxiv.ShapiroExcursionComparison
open scoped Classical

variable {Γ Δ D k : Type} [Group Γ] [Group Δ] [Fintype Δ] [Group D] [Field k]
    (p : Γ →* Δ) (H : Subgroup Δ)

abbrev Sheet := Δ ⧸ H
def origin : Sheet H := (1 : Δ)
variable (α : Δ →* MulAut (Sheet H → D)) (β : H →* MulAut D)
abbrev Big := SemidirectProduct (Sheet H → D) Δ α
abbrev Small := SemidirectProduct D H β

def compatible : Prop :=
  (∀ d x (f g : Sheet H → D), f x = g x → α d f (d • x) = α d g (d • x)) ∧
  ∀ h f, α (h : H).val f (origin H) = β h (f (origin H))

def atOrigin (g : Big H α) (h : g.right ∈ H) : Small H β :=
  ⟨g.left (origin H), ⟨g.right, h⟩⟩

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module k V]
def put (x : V) (s : I → Sheet H) : V := if s = (fun _ => origin H) then x else 0

def move (g : I → Big H α) (s : I → Sheet H) : I → Sheet H :=
  fun i => (g i).right • s i

def selected (ρ : (I → Small H β) →* Module.End k V)
    (A : (I → Big H α) →* Module.End k ((I → Sheet H) → V)) : Prop :=
  ∀ (g : I → Big H α) (h : ∀ i, (g i).right ∈ H) w,
    A g w (fun _ => origin H) = ρ (fun i => atOrigin H α β (g i) (h i)) (w (fun _ => origin H))

private lemma atOrigin_congr {Δ D : Type} [Group Δ] [Group D] (H : Subgroup Δ)
    (α : Δ →* MulAut (Sheet H → D)) (β : H →* MulAut D)
    {g₁ g₂ : Big H α} (heq : g₁ = g₂) (h₁ : g₁.right ∈ H) (h₂ : g₂.right ∈ H) :
    atOrigin H α β g₁ h₁ = atOrigin H α β g₂ h₂ := by
  subst heq; rfl

private lemma atOrigin_one {Δ D : Type} [Group Δ] [Group D] (H : Subgroup Δ)
    (α : Δ →* MulAut (Sheet H → D)) (β : H →* MulAut D) :
    atOrigin H α β 1 H.one_mem = 1 := by
  ext <;> rfl

private lemma atOrigin_mul {Δ D : Type} [Group Δ] [Group D] (H : Subgroup Δ)
    (α : Δ →* MulAut (Sheet H → D)) (β : H →* MulAut D) (hc : compatible H α β)
    (g₁ g₂ : Big H α) (h₁ : g₁.right ∈ H) (h₂ : g₂.right ∈ H) :
    atOrigin H α β (g₁ * g₂) (H.mul_mem h₁ h₂) =
      atOrigin H α β g₁ h₁ * atOrigin H α β g₂ h₂ := by
  ext
  · change (g₁.left * α g₁.right g₂.left) (origin H) =
      g₁.left (origin H) * β ⟨g₁.right, h₁⟩ (g₂.left (origin H))
    rw [Pi.mul_apply, hc.2 ⟨g₁.right, h₁⟩ g₂.left]
  · rfl

private lemma move_one {Δ D I : Type} [Group Δ] [Group D] (H : Subgroup Δ)
    (α : Δ →* MulAut (Sheet H → D)) (s : I → Sheet H) :
    move H α (1 : I → Big H α) s = s := by
  ext i
  change (1 : Δ) • s i = s i
  exact one_smul Δ (s i)

private lemma move_mul {Δ D I : Type} [Group Δ] [Group D] (H : Subgroup Δ)
    (α : Δ →* MulAut (Sheet H → D)) (g₁ g₂ : I → Big H α) (s : I → Sheet H) :
    move H α (g₁ * g₂) s = move H α g₁ (move H α g₂ s) := by
  ext i
  change ((g₁ i).right * (g₂ i).right) • s i = (g₁ i).right • ((g₂ i).right • s i)
  exact mul_smul (g₁ i).right (g₂ i).right (s i)

private lemma move_inv_move {Δ D I : Type} [Group Δ] [Group D] (H : Subgroup Δ)
    (α : Δ →* MulAut (Sheet H → D)) (g : I → Big H α) (s : I → Sheet H) :
    move H α g⁻¹ (move H α g s) = s := by
  rw [← move_mul, inv_mul_cancel, move_one]

private lemma move_move_inv {Δ D I : Type} [Group Δ] [Group D] (H : Subgroup Δ)
    (α : Δ →* MulAut (Sheet H → D)) (g : I → Big H α) (s : I → Sheet H) :
    move H α g (move H α g⁻¹ s) = s := by
  rw [← move_mul, mul_inv_cancel, move_one]

private lemma smul_origin_eq {Δ : Type} [Group Δ] (H : Subgroup Δ) (d : Δ) :
    d • origin H = origin H ↔ d ∈ H := by
  change ((d * 1 : Δ) : Δ ⧸ H) = ((1 : Δ) : Δ ⧸ H) ↔ d ∈ H
  rw [mul_one, QuotientGroup.eq]
  simp

private def fiberMap {Δ D : Type} [Group Δ] [Group D] (H : Subgroup Δ)
    (α : Δ →* MulAut (Sheet H → D)) (d : Δ) (x : Sheet H) : D →* D where
  toFun a := α d (Function.const _ a) (d • x)
  map_one' := by
    change α d (1 : Sheet H → D) (d • x) = 1
    rw [map_one]; rfl
  map_mul' a₁ a₂ := by
    change α d (Function.const _ a₁ * Function.const _ a₂) (d • x) = _
    rw [map_mul]; rfl

private lemma alpha_eq_fiberMap {Δ D : Type} [Group Δ] [Group D] (H : Subgroup Δ)
    (α : Δ →* MulAut (Sheet H → D)) (β : H →* MulAut D) (hc : compatible H α β)
    (d : Δ) (x : Sheet H) (f : Sheet H → D) :
    α d f (d • x) = fiberMap H α d x (f x) :=
  hc.1 d x f (Function.const _ (f x)) rfl

private lemma fiberMap_mul {Δ D : Type} [Group Δ] [Group D] (H : Subgroup Δ)
    (α : Δ →* MulAut (Sheet H → D)) (β : H →* MulAut D) (hc : compatible H α β)
    (d₁ d₂ : Δ) (x : Sheet H) (a : D) :
    fiberMap H α (d₁ * d₂) x a = fiberMap H α d₁ (d₂ • x) (fiberMap H α d₂ x a) := by
  change α (d₁ * d₂) (Function.const _ a) ((d₁ * d₂) • x) = _
  rw [map_mul, MulAut.mul_apply, mul_smul]
  exact alpha_eq_fiberMap H α β hc d₁ (d₂ • x) (α d₂ (Function.const _ a))

private lemma fiberMap_atOrigin {Δ D : Type} [Group Δ] [Group D] (H : Subgroup Δ)
    (α : Δ →* MulAut (Sheet H → D)) (β : H →* MulAut D) (hc : compatible H α β)
    (h : H) (a : D) :
    fiberMap H α h.val (origin H) a = β h a := by
  have hsmul : h.val • origin H = origin H := (smul_origin_eq H h.val).mpr h.2
  change α h.val (Function.const _ a) (h.val • origin H) = β h a
  rw [hsmul, hc.2 h (Function.const _ a)]
  rfl

theorem induce (hc : compatible H α β) (ρ : (I → Small H β) →* Module.End k V)
    (r : Sheet H → Δ) (ho : r (origin H) = 1) (hr : ∀ s, r s • origin H = s) :
    let R := fun (s : I → Sheet H) i => SemidirectProduct.inr (φ := α) (r (s i))
    ∃! A : (I → Big H α) →* Module.End k ((I → Sheet H) → V),
      selected H α β ρ A ∧
      (∀ g s (h : I → Big H α) (hh : ∀ i, (h i).right ∈ H),
        g * R s = R (move H α g s) * h →
        ∀ w, A g w (move H α g s) = ρ (fun i => atOrigin H α β (h i) (hh i)) (w s)) ∧
      (∀ g, move H α g (fun _ => origin H) ≠ (fun _ => origin H) →
        ∀ x, A g (put H x) (fun _ => origin H) = 0) ∧
      (∀ x, (∀ a : Sheet H → D, A (fun _ => SemidirectProduct.inl a) (put H x) = put H x) ↔
        ∀ d : D, ρ (fun _ => SemidirectProduct.inl d) x = x) ∧
      (∀ ξ : V →ₗ[k] k, (∀ (a : Sheet H → D) w,
        ξ (A (fun _ => SemidirectProduct.inl a) w (fun _ => origin H)) =
          ξ (w (fun _ => origin H))) ↔ ∀ (d : D) x, ξ (ρ (fun _ => SemidirectProduct.inl d) x) = ξ x) := by
  intro R
  have _ := Fintype.card Δ
  have _ := Fintype.card I
  have hcoc_mem : ∀ (g : I → Big H α) (s' : I → Sheet H) (i : I),
      (((R s')⁻¹ * g * R (move H α g⁻¹ s')) i).right ∈ H := by
    intro g s' i
    rw [← smul_origin_eq H]
    change ((r (s' i))⁻¹ * (g i).right * r ((g i).right⁻¹ • s' i)) • origin H = origin H
    rw [mul_smul, mul_smul, hr ((g i).right⁻¹ • s' i), smul_inv_smul]
    conv_lhs => rhs; rw [← hr (s' i)]
    rw [inv_smul_smul]
  let coc (g : I → Big H α) (s' : I → Sheet H) : I → Small H β :=
    fun i => atOrigin H α β (((R s')⁻¹ * g * R (move H α g⁻¹ s')) i) (hcoc_mem g s' i)
  let Afun (g : I → Big H α) : Module.End k ((I → Sheet H) → V) := {
    toFun := fun w s' => ρ (coc g s') (w (move H α g⁻¹ s'))
    map_add' := fun w₁ w₂ => by ext s'; simp [map_add]
    map_smul' := fun c w => by ext s'; simp [map_smul]
  }
  have hcoc_one : ∀ s' : I → Sheet H, coc 1 s' = 1 := by
    intro s'
    funext i
    have h1 : ((R s')⁻¹ * (1 : I → Big H α) * R (move H α (1 : I → Big H α)⁻¹ s')) i = 1 := by
      rw [inv_one, move_one, mul_one, inv_mul_cancel]
      rfl
    exact (atOrigin_congr H α β h1 (hcoc_mem 1 s' i) H.one_mem).trans (atOrigin_one H α β)
  have hcoc_mul : ∀ (g₁ g₂ : I → Big H α) (s' : I → Sheet H),
      coc (g₁ * g₂) s' = coc g₁ s' * coc g₂ (move H α g₁⁻¹ s') := by
    intro g₁ g₂ s'
    funext i
    have hbig : ((R s')⁻¹ * (g₁ * g₂) * R (move H α (g₁ * g₂)⁻¹ s')) i =
        ((R s')⁻¹ * g₁ * R (move H α g₁⁻¹ s')) i *
        ((R (move H α g₁⁻¹ s'))⁻¹ * g₂ * R (move H α g₂⁻¹ (move H α g₁⁻¹ s'))) i := by
      have hmv : move H α (g₁ * g₂)⁻¹ s' = move H α g₂⁻¹ (move H α g₁⁻¹ s') := by
        rw [mul_inv_rev, move_mul]
      rw [hmv]
      change ((R s')⁻¹ i * (g₁ i * g₂ i) * R (move H α g₂⁻¹ (move H α g₁⁻¹ s')) i) =
        ((R s')⁻¹ i * g₁ i * R (move H α g₁⁻¹ s') i) *
        ((R (move H α g₁⁻¹ s'))⁻¹ i * g₂ i * R (move H α g₂⁻¹ (move H α g₁⁻¹ s')) i)
      have hinv : R (move H α g₁⁻¹ s') i * (R (move H α g₁⁻¹ s'))⁻¹ i = 1 :=
        mul_inv_cancel (R (move H α g₁⁻¹ s') i)
      calc (R s')⁻¹ i * (g₁ i * g₂ i) * R (move H α g₂⁻¹ (move H α g₁⁻¹ s')) i
          = (R s')⁻¹ i * g₁ i * 1 * g₂ i * R (move H α g₂⁻¹ (move H α g₁⁻¹ s')) i := by
            simp [mul_assoc]
        _ = (R s')⁻¹ i * g₁ i * (R (move H α g₁⁻¹ s') i * (R (move H α g₁⁻¹ s'))⁻¹ i) *
              g₂ i * R (move H α g₂⁻¹ (move H α g₁⁻¹ s')) i := by rw [hinv]
        _ = ((R s')⁻¹ i * g₁ i * R (move H α g₁⁻¹ s') i) *
              ((R (move H α g₁⁻¹ s'))⁻¹ i * g₂ i * R (move H α g₂⁻¹ (move H α g₁⁻¹ s')) i) := by
            simp [mul_assoc]
    have hmul := atOrigin_mul H α β hc
      (((R s')⁻¹ * g₁ * R (move H α g₁⁻¹ s')) i)
      (((R (move H α g₁⁻¹ s'))⁻¹ * g₂ * R (move H α g₂⁻¹ (move H α g₁⁻¹ s'))) i)
      (hcoc_mem g₁ s' i) (hcoc_mem g₂ (move H α g₁⁻¹ s') i)
    exact (atOrigin_congr H α β hbig (hcoc_mem (g₁ * g₂) s' i)
      (H.mul_mem (hcoc_mem g₁ s' i) (hcoc_mem g₂ (move H α g₁⁻¹ s') i))).trans hmul
  let A : (I → Big H α) →* Module.End k ((I → Sheet H) → V) := {
    toFun := Afun
    map_one' := by
      apply LinearMap.ext; intro w; funext s'
      change ρ (coc 1 s') (w (move H α (1 : I → Big H α)⁻¹ s')) = w s'
      rw [hcoc_one, inv_one, move_one, map_one]
      rfl
    map_mul' := fun g₁ g₂ => by
      apply LinearMap.ext; intro w; funext s'
      change ρ (coc (g₁ * g₂) s') (w (move H α (g₁ * g₂)⁻¹ s')) =
        ρ (coc g₁ s') (ρ (coc g₂ (move H α g₁⁻¹ s')) (w (move H α g₂⁻¹ (move H α g₁⁻¹ s'))))
      rw [hcoc_mul, mul_inv_rev, move_mul, map_mul]
      rfl
  }
  have hR_orig : R (fun _ => origin H) = 1 := by
    funext i
    ext
    · rfl
    · exact ho
  have hform : ∀ g s (h : I → Big H α) (hh : ∀ i, (h i).right ∈ H),
      g * R s = R (move H α g s) * h →
      ∀ w, A g w (move H α g s) = ρ (fun i => atOrigin H α β (h i) (hh i)) (w s) := by
    intro g s h hh heq w
    change ρ (coc g (move H α g s)) (w (move H α g⁻¹ (move H α g s))) = _
    rw [move_inv_move]
    congr 2
    funext i
    have hEq : ((R (move H α g s))⁻¹ * g * R (move H α g⁻¹ (move H α g s))) i = h i := by
      rw [move_inv_move]
      have h1 : (R (move H α g s))⁻¹ * (g * R s) = h := by
        rw [heq, inv_mul_cancel_left]
      rw [← mul_assoc] at h1
      exact congrFun h1 i
    exact atOrigin_congr H α β hEq (hcoc_mem g (move H α g s) i) (hh i)
  have hsel : selected H α β ρ A := by
    intro g hg w
    have hmv : move H α g (fun _ => origin H) = (fun _ => origin H) := by
      ext i
      exact (smul_origin_eq H (g i).right).mpr (hg i)
    have heq : g * R (fun _ => origin H) = R (move H α g (fun _ => origin H)) * g := by
      rw [hmv, hR_orig, mul_one, one_mul]
    have hstep := hform g (fun _ => origin H) g hg heq w
    exact (congrArg (fun s => A g w s) hmv.symm).trans hstep
  have hzero : ∀ g, move H α g (fun _ => origin H) ≠ (fun _ => origin H) →
      ∀ x, A g (put H x) (fun _ => origin H) = 0 := by
    intro g hne x
    have hne' : move H α g⁻¹ (fun _ => origin H) ≠ (fun _ => origin H) := by
      intro heq
      apply hne
      have h1 := congrArg (move H α g) heq
      rw [move_move_inv] at h1
      exact h1.symm
    change ρ (coc g (fun _ => origin H)) (put H x (move H α g⁻¹ (fun _ => origin H))) = 0
    simp only [put, hne', ↓reduceIte, map_zero]
  have hinl_right : ∀ a : Sheet H → D, ∀ i : I,
      ((fun _ : I => SemidirectProduct.inl (φ := α) a) i).right ∈ H :=
    fun _ _ => H.one_mem
  have hinl_at : ∀ a : Sheet H → D,
      (fun i : I => atOrigin H α β ((fun _ : I => SemidirectProduct.inl (φ := α) a) i)
        (hinl_right a i)) =
      fun _ : I => SemidirectProduct.inl (φ := β) (a (origin H)) := by
    intro a
    funext i
    ext <;> rfl
  have hput_iff : ∀ x, (∀ a : Sheet H → D,
      A (fun _ => SemidirectProduct.inl a) (put H x) = put H x) ↔
      ∀ d : D, ρ (fun _ => SemidirectProduct.inl d) x = x := by
    intro x
    constructor
    · intro h d
      have h0 := congrFun (h (Function.const _ d)) (fun _ => origin H)
      rw [hsel _ (hinl_right (Function.const _ d)), hinl_at] at h0
      simpa [put] using h0
    · intro h a
      ext s'
      have hmv : move H α (fun _ : I => SemidirectProduct.inl (φ := α) a)⁻¹ s' = s' := by
        ext i
        change (1 : Δ)⁻¹ • s' i = s' i
        simp
      change ρ (coc (fun _ => SemidirectProduct.inl a) s') (put H x (move H α _ s')) = put H x s'
      rw [hmv]
      by_cases hs' : s' = (fun _ => origin H)
      · subst hs'
        have hcoc_eq : coc (fun _ => SemidirectProduct.inl a) (fun _ => origin H) =
            fun _ => SemidirectProduct.inl (a (origin H)) := by
          funext i
          have h1 : (((R (fun _ => origin H))⁻¹ *
              (fun _ : I => SemidirectProduct.inl (φ := α) a) *
              R (move H α (fun _ : I => SemidirectProduct.inl (φ := α) a)⁻¹
                (fun _ => origin H))) i) = SemidirectProduct.inl (φ := α) a := by
            rw [hmv, hR_orig, inv_one, one_mul, mul_one]
          exact (atOrigin_congr H α β h1 _ (hinl_right a i)).trans (by ext <;> rfl)
        rw [hcoc_eq]
        simpa [put] using h (a (origin H))
      · simp [put, hs']
  have hxi_iff : ∀ ξ : V →ₗ[k] k, (∀ (a : Sheet H → D) w,
      ξ (A (fun _ => SemidirectProduct.inl a) w (fun _ => origin H)) =
        ξ (w (fun _ => origin H))) ↔
      ∀ (d : D) x, ξ (ρ (fun _ => SemidirectProduct.inl d) x) = ξ x := by
    intro ξ
    constructor
    · intro h d x
      have h0 := h (Function.const _ d) (put H x)
      rw [hsel _ (hinl_right (Function.const _ d)), hinl_at] at h0
      simpa [put] using h0
    · intro h a w
      rw [hsel _ (hinl_right a), hinl_at]
      exact h (a (origin H)) (w (fun _ => origin H))
  refine ⟨A, ⟨hsel, hform, hzero, hput_iff, hxi_iff⟩, ?_⟩
  rintro A' ⟨_, hform', _, _, _⟩
  apply MonoidHom.ext; intro g; apply LinearMap.ext; intro w; funext s'
  let s := move H α g⁻¹ s'
  let h := (R s')⁻¹ * g * R s
  have heq : g * R s = R (move H α g s) * h := by
    have hmv : move H α g s = s' := move_move_inv H α g s'
    rw [hmv]
    simp [h, mul_assoc]
  have h1 := hform' g s h (hcoc_mem g s') heq w
  have h2 := hform g s h (hcoc_mem g s') heq w
  have hmv : move H α g s = s' := move_move_inv H α g s'
  rw [hmv] at h1 h2
  exact h1.trans h2.symm

variable {U J Z M N : Type} [AddCommGroup U] [Module k U]
    (s : M → Γ →* Big H α) (t : N → H.comap p →* Small H β)

def isProjection (m : M) (n : N) : Prop :=
  ∃ d : D, ∀ γ : H.comap p,
    d * (s m γ.val).left (origin H) = (t n γ).left * β (p.subgroupComap H γ) d

theorem coefficient (m : M) (n : N) (hm : isProjection p H α β s t m n)
    (hs : ∀ g, (s m g).right = p g) (ht : ∀ g, (t n g).right = p.subgroupComap H g)
    (ρ : (I → Small H β) →* Module.End k V)
    (A : (I → Big H α) →* Module.End k ((I → Sheet H) → V))
    (ha : selected H α β ρ A) (x : V) (ξ : V →ₗ[k] k)
    (hx : ∀ d : D, ρ (fun _ => SemidirectProduct.inl d) x = x)
    (hξ : ∀ (d : D) y, ξ (ρ (fun _ => SemidirectProduct.inl d) y) = ξ y) :
    ∀ γ : I → H.comap p,
      ξ (A (fun i => s m (γ i).val) (put H x) (fun _ => origin H)) =
        ξ (ρ (fun i => t n (γ i)) x) := by
  intro γ
  have _ := Fintype.card Δ
  have _ := Fintype.card I
  rcases hm with ⟨d, hd⟩
  have hmem : ∀ i : I, (s m (γ i).val).right ∈ H := fun i => by
    rw [hs (γ i).val]
    exact (γ i).2
  have hconj : (fun _ : I => SemidirectProduct.inl (φ := β) d) *
      (fun i => atOrigin H α β (s m (γ i).val) (hmem i)) =
      (fun i => t n (γ i)) * (fun _ : I => SemidirectProduct.inl (φ := β) d) := by
    funext i
    ext
    · change d * β 1 ((s m (γ i).val).left (origin H)) =
        (t n (γ i)).left * β (t n (γ i)).right d
      rw [map_one, MulAut.one_apply, ht (γ i)]
      exact hd (γ i)
    · change (1 : Δ) * (s m (γ i).val).right = (t n (γ i)).right.val * (1 : Δ)
      rw [one_mul, mul_one, ht (γ i)]
      exact hs (γ i).val
  have h1 : A (fun i => s m (γ i).val) (put H x) (fun _ => origin H) =
      ρ (fun i => atOrigin H α β (s m (γ i).val) (hmem i)) x := by
    rw [ha _ hmem]
    simp [put]
  rw [h1, ← hξ d]
  have hmul : ρ (fun _ => SemidirectProduct.inl d)
      (ρ (fun i => atOrigin H α β (s m (γ i).val) (hmem i)) x) =
      ρ (fun i => t n (γ i)) (ρ (fun _ => SemidirectProduct.inl d) x) := by
    have hact : ∀ a b : I → Small H β, ρ a (ρ b x) = ρ (a * b) x := fun a b => by
      rw [map_mul]; rfl
    rw [hact, hact, hconj]
  rw [hmul, hx d]

def block {R : Type} (T : R → Module.End k U) (c : R → k) : Submodule k U :=
  ⨅ j, (T j).maxGenEigenspace (c j)

theorem comparison (hc : compatible H α β) (hp : Function.Surjective p)
    (hs : ∀ m g, (s m g).right = p g) (ht : ∀ n g, (t n g).right = p.subgroupComap H g)
    (sep : ∀ m m' (a : Sheet H → D), (∀ g,
      a * (s m g).left = (s m' g).left * α (p g) a) → m = m')
    (π : M → N) (proj : ∀ m, isProjection p H α β s t m (π m))
    (G : Z → Module.End k U) (F : J → Module.End k U) (c : M → Z → k) (b : N → J → k)
    (span : (⨆ m, block G (c m)) = ⊤) (direct : iSupIndep (fun n => block F (b n)))
    (tests : ∀ j, ∃ z, G z = F j ∧ ∀ m, c m z = b (π m) j) :
    Function.Injective π ∧
    (∀ n, block F (b n) = ⨆ m : {m // π m = n}, block G (c m.val)) ∧
    (∀ m, block G (c m) = block F (b (π m))) ∧
    (∀ n, n ∉ Set.range π → block F (b n) = ⊥) ∧
    ∀ (R : Type) (l : R → Module.End k U) m,
      block G (c m) ⊓ (⨅ r, LinearMap.ker (l r - 1)) =
      block F (b (π m)) ⊓ (⨅ r, LinearMap.ker (l r - 1)) := by
  have _ := Fintype.card Δ
  have _ := ht
  have hinj : Function.Injective π := by
    intro m m' hπ
    rcases proj m with ⟨d₁, hd₁⟩
    rcases proj m' with ⟨d₂, hd₂⟩
    rw [hπ] at hd₁
    let d : D := d₂⁻¹ * d₁
    have hd : ∀ γ : H.comap p,
        d * (s m γ.val).left (origin H) =
          (s m' γ.val).left (origin H) * β (p.subgroupComap H γ) d := by
      intro γ
      have h1 := hd₁ γ
      have h2 := hd₂ γ
      apply mul_left_cancel (a := d₂)
      calc d₂ * (d * (s m γ.val).left (origin H))
          = d₁ * (s m γ.val).left (origin H) := by simp [d, mul_assoc]
        _ = (t (π m') γ).left * β (p.subgroupComap H γ) d₁ := h1
        _ = (t (π m') γ).left * β (p.subgroupComap H γ) d₂ *
              β (p.subgroupComap H γ) d := by
            rw [mul_assoc, ← map_mul]
            simp [d]
        _ = d₂ * (s m' γ.val).left (origin H) * β (p.subgroupComap H γ) d := by rw [← h2]
        _ = d₂ * ((s m' γ.val).left (origin H) * β (p.subgroupComap H γ) d) := by
            simp [mul_assoc]
    have hcoc_s : ∀ (m₀ : M) (g₁ g₂ : Γ),
        (s m₀ (g₁ * g₂)).left = (s m₀ g₁).left * α (p g₁) (s m₀ g₂).left := by
      intro m₀ g₁ g₂
      rw [map_mul]
      change (s m₀ g₁).left * α (s m₀ g₁).right (s m₀ g₂).left = _
      rw [hs m₀ g₁]
    have hwell : ∀ g₁ g₂ : Γ, p g₁ • origin H = p g₂ • origin H →
        (s m' g₁).left (p g₁ • origin H) * fiberMap H α (p g₁) (origin H) d *
          ((s m g₁).left (p g₁ • origin H))⁻¹ =
        (s m' g₂).left (p g₂ • origin H) * fiberMap H α (p g₂) (origin H) d *
          ((s m g₂).left (p g₂ • origin H))⁻¹ := by
      intro g₁ g₂ heq
      have hmemH : p (g₁⁻¹ * g₂) ∈ H := by
        rw [← smul_origin_eq H, map_mul, map_inv, mul_smul, ← heq, inv_smul_smul]
      let γ : H.comap p := ⟨g₁⁻¹ * g₂, hmemH⟩
      have hg2 : g₂ = g₁ * γ.val := (mul_inv_cancel_left g₁ g₂).symm
      rw [← heq]
      conv_rhs => rw [hg2]
      have hsm : (s m (g₁ * γ.val)).left (p g₁ • origin H) =
          (s m g₁).left (p g₁ • origin H) *
            fiberMap H α (p g₁) (origin H) ((s m γ.val).left (origin H)) := by
        rw [hcoc_s m g₁ γ.val, Pi.mul_apply,
          alpha_eq_fiberMap H α β hc (p g₁) (origin H) (s m γ.val).left]
      have hsm' : (s m' (g₁ * γ.val)).left (p g₁ • origin H) =
          (s m' g₁).left (p g₁ • origin H) *
            fiberMap H α (p g₁) (origin H) ((s m' γ.val).left (origin H)) := by
        rw [hcoc_s m' g₁ γ.val, Pi.mul_apply,
          alpha_eq_fiberMap H α β hc (p g₁) (origin H) (s m' γ.val).left]
      have hfd : fiberMap H α (p (g₁ * γ.val)) (origin H) d =
          fiberMap H α (p g₁) (origin H) (β (p.subgroupComap H γ) d) := by
        rw [map_mul p, fiberMap_mul H α β hc (p g₁) (p γ.val) (origin H),
          (smul_origin_eq H (p γ.val)).mpr hmemH]
        exact congrArg (fiberMap H α (p g₁) (origin H))
          (fiberMap_atOrigin H α β hc (p.subgroupComap H γ) d)
      rw [hsm, hsm', hfd, mul_inv_rev]
      have hmap : fiberMap H α (p g₁) (origin H) d *
            fiberMap H α (p g₁) (origin H) ((s m γ.val).left (origin H)) =
          fiberMap H α (p g₁) (origin H) ((s m' γ.val).left (origin H)) *
            fiberMap H α (p g₁) (origin H) (β (p.subgroupComap H γ) d) := by
        rw [← map_mul, ← map_mul, hd γ]
      calc (s m' g₁).left (p g₁ • origin H) * fiberMap H α (p g₁) (origin H) d *
            ((s m g₁).left (p g₁ • origin H))⁻¹
          = (s m' g₁).left (p g₁ • origin H) *
              (fiberMap H α (p g₁) (origin H) d *
                fiberMap H α (p g₁) (origin H) ((s m γ.val).left (origin H))) *
              ((fiberMap H α (p g₁) (origin H) ((s m γ.val).left (origin H)))⁻¹ *
                ((s m g₁).left (p g₁ • origin H))⁻¹) := by simp [mul_assoc]
        _ = (s m' g₁).left (p g₁ • origin H) *
              (fiberMap H α (p g₁) (origin H) ((s m' γ.val).left (origin H)) *
                fiberMap H α (p g₁) (origin H) (β (p.subgroupComap H γ) d)) *
              ((fiberMap H α (p g₁) (origin H) ((s m γ.val).left (origin H)))⁻¹ *
                ((s m g₁).left (p g₁ • origin H))⁻¹) := by rw [hmap]
        _ = (s m' g₁).left (p g₁ • origin H) *
              fiberMap H α (p g₁) (origin H) ((s m' γ.val).left (origin H)) *
              fiberMap H α (p g₁) (origin H) (β (p.subgroupComap H γ) d) *
              ((fiberMap H α (p g₁) (origin H) ((s m γ.val).left (origin H)))⁻¹ *
                ((s m g₁).left (p g₁ • origin H))⁻¹) := by simp [mul_assoc]
    have hlift : ∀ x : Sheet H, ∃ g : Γ, p g • origin H = x := by
      intro x
      obtain ⟨g, hg⟩ := hp (Quotient.out x)
      refine ⟨g, ?_⟩
      change ((p g * 1 : Δ) : Δ ⧸ H) = x
      rw [mul_one, hg]
      exact Quotient.out_eq x
    let a : Sheet H → D := fun x =>
      let g := (hlift x).choose
      (s m' g).left (p g • origin H) * fiberMap H α (p g) (origin H) d *
        ((s m g).left (p g • origin H))⁻¹
    have ha_eq : ∀ g : Γ, a (p g • origin H) =
        (s m' g).left (p g • origin H) * fiberMap H α (p g) (origin H) d *
          ((s m g).left (p g • origin H))⁻¹ := by
      intro g
      exact hwell (hlift (p g • origin H)).choose g (hlift (p g • origin H)).choose_spec
    apply sep m m' a
    intro g
    ext x
    obtain ⟨g0, hg0⟩ := hlift ((p g)⁻¹ • x)
    have hx : x = p (g * g0) • origin H := by
      rw [map_mul, mul_smul, hg0, smul_inv_smul]
    change a x * (s m g).left x = (s m' g).left x * α (p g) a x
    have hαa : α (p g) a x = fiberMap H α (p g) (p g0 • origin H) (a (p g0 • origin H)) := by
      rw [hx, map_mul, mul_smul]
      exact alpha_eq_fiberMap H α β hc (p g) (p g0 • origin H) a
    rw [hαa, hx, ha_eq (g * g0), ha_eq g0]
    have hsm : (s m (g * g0)).left (p (g * g0) • origin H) =
        (s m g).left (p (g * g0) • origin H) *
          fiberMap H α (p g) (p g0 • origin H) ((s m g0).left (p g0 • origin H)) := by
      rw [hcoc_s m g g0, Pi.mul_apply, map_mul, mul_smul,
        alpha_eq_fiberMap H α β hc (p g) (p g0 • origin H) (s m g0).left]
    have hsm' : (s m' (g * g0)).left (p (g * g0) • origin H) =
        (s m' g).left (p (g * g0) • origin H) *
          fiberMap H α (p g) (p g0 • origin H) ((s m' g0).left (p g0 • origin H)) := by
      rw [hcoc_s m' g g0, Pi.mul_apply, map_mul, mul_smul,
        alpha_eq_fiberMap H α β hc (p g) (p g0 • origin H) (s m' g0).left]
    rw [hsm, hsm', map_mul (p), fiberMap_mul H α β hc (p g) (p g0) (origin H) d,
      map_mul, map_mul, map_inv, mul_inv_rev]
    simp [mul_assoc]
  have hle : ∀ m : M, block G (c m) ≤ block F (b (π m)) := by
    intro m
    refine le_iInf fun j => ?_
    rcases tests j with ⟨z, hGz, hcz⟩
    rw [← hGz, ← hcz m]
    exact iInf_le (fun z' => (G z').maxGenEigenspace (c m z')) z
  have hblock_eq : ∀ n : N, block F (b n) = ⨆ m : {m // π m = n}, block G (c m.val) := by
    intro n
    refine le_antisymm ?_ ?_
    · intro u hu
      have hu_top : u ∈ ⨆ m : M, block G (c m) := by rw [span]; trivial
      rw [Submodule.mem_iSup_iff_exists_finsupp] at hu_top
      rcases hu_top with ⟨f, hf_mem, rfl⟩
      let S := f.support
      let Seq := S.filter (fun m => π m = n)
      let Sne := S.filter (fun m => π m ≠ n)
      have hsplit : (Finsupp.sum f fun _ x => x) = (∑ m ∈ Seq, f m) + (∑ m ∈ Sne, f m) := by
        rw [Finsupp.sum]
        exact (Finset.sum_filter_add_sum_filter_not S (fun m => π m = n) (fun m => f m)).symm
      have hseq_in : (∑ m ∈ Seq, f m) ∈ block F (b n) := by
        refine Submodule.sum_mem _ fun m hm => ?_
        have hπm : π m = n := (Finset.mem_filter.mp hm).2
        rw [← hπm]
        exact hle m (hf_mem m)
      have hsne_in : (∑ m ∈ Sne, f m) ∈ block F (b n) := by
        have heq : (∑ m ∈ Sne, f m) = (Finsupp.sum f fun _ x => x) - (∑ m ∈ Seq, f m) := by
          rw [hsplit, add_sub_cancel_left]
        rw [heq]
        exact (block F (b n)).sub_mem hu hseq_in
      have hsne_other : (∑ m ∈ Sne, f m) ∈ ⨆ n' ≠ n, block F (b n') := by
        refine Submodule.sum_mem _ fun m hm => ?_
        have hne : π m ≠ n := (Finset.mem_filter.mp hm).2
        exact Submodule.mem_iSup_of_mem (π m) (Submodule.mem_iSup_of_mem hne (hle m (hf_mem m)))
      have hsne_zero : (∑ m ∈ Sne, f m) = 0 :=
        Submodule.disjoint_def.mp (direct n) _ hsne_in hsne_other
      have hsum_eq : (Finsupp.sum f fun _ x => x) = ∑ m ∈ Seq, f m := by
        rw [hsplit, hsne_zero, add_zero]
      rw [hsum_eq]
      refine Submodule.sum_mem _ fun m hm => ?_
      have hπm : π m = n := (Finset.mem_filter.mp hm).2
      exact Submodule.mem_iSup_of_mem ⟨m, hπm⟩ (hf_mem m)
    · refine iSup_le fun ⟨m, hm⟩ => ?_
      subst hm
      exact hle m
  have hsingle : ∀ m : M, block G (c m) = block F (b (π m)) := by
    intro m
    rw [hblock_eq (π m)]
    refine le_antisymm (le_iSup (fun m' : {m' // π m' = π m} => block G (c m'.val)) ⟨m, rfl⟩) ?_
    refine iSup_le fun m' => ?_
    have heq : m'.val = m := hinj m'.2
    rw [heq]
  have hempty : ∀ n, n ∉ Set.range π → block F (b n) = ⊥ := by
    intro n hn
    rw [hblock_eq n]
    refine le_antisymm (iSup_le fun m => False.elim (hn ⟨m.val, m.2⟩)) bot_le
  refine ⟨hinj, hblock_eq, hsingle, hempty, fun R l m => ?_⟩
  rw [hsingle m]

end Liuxiv.ShapiroExcursionComparison
end
