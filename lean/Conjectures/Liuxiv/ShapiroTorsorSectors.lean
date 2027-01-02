import Conjectures.Liuxiv.ShapiroSectionTransport

noncomputable section
namespace Liuxiv.ShapiroTorsorSectors

variable {Γ D : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [Group D] [TopologicalSpace D] [DiscreteTopology D]
    (H : Subgroup Γ) [Finite (Γ ⧸ H)]
    (α : Γ →* MulAut ((Γ ⧸ H) → D)) (β : H →* MulAut D)

def base : Γ ⧸ H := (1 : Γ)

def upper (s : Γ → (Γ ⧸ H) → D) : Prop :=
  ∀ g h, s (g * h) = s g * α g (s h)

def lower (u : H → D) : Prop :=
  ∀ g h, u (g * h) = u g * β g (u h)

def ev (s : Γ → (Γ ⧸ H) → D) (h : H) : D := s h.val (base H)

def arrows (s t : Γ → (Γ ⧸ H) → D) (P : Subgroup Γ) :=
  {b : (Γ ⧸ H) → D // ∀ g ∈ P, b * s g = t g * α g b}

def localArrows (u v : H → D) (P : Subgroup Γ) (r : Γ) :=
  {d : D // ∀ h : H, r * h.val * r⁻¹ ∈ P → d * u h = v h * β h d}

def transversal (P : Subgroup Γ) (R : Set Γ) : Prop :=
  ∀ g : Γ, ∃! r : R, ∃ l ∈ P, ∃ h : H, g = l * r.val * h.val

private def fiberMap {Γ D : Type} [Group Γ] [Group D] (H : Subgroup Γ)
    (α : Γ →* MulAut ((Γ ⧸ H) → D)) (g : Γ) (x : Γ ⧸ H) : D →* D where
  toFun d := α g (Function.const _ d) (g • x)
  map_one' := by
    change α g (1 : (Γ ⧸ H) → D) (g • x) = 1
    rw [map_one]; rfl
  map_mul' d₁ d₂ := by
    change α g (Function.const _ d₁ * Function.const _ d₂) (g • x) = _
    rw [map_mul]; rfl

private lemma alpha_apply_eq_fiberMap {Γ D : Type} [Group Γ] [Group D] (H : Subgroup Γ)
    (α : Γ →* MulAut ((Γ ⧸ H) → D))
    (transport : ∀ g x (b c : (Γ ⧸ H) → D), b x = c x → α g b (g • x) = α g c (g • x))
    (g : Γ) (x : Γ ⧸ H) (b : (Γ ⧸ H) → D) :
    α g b (g • x) = fiberMap H α g x (b x) :=
  transport g x b (Function.const _ (b x)) rfl

private lemma alpha_apply_eq_fiberMap' {Γ D : Type} [Group Γ] [Group D] (H : Subgroup Γ)
    (α : Γ →* MulAut ((Γ ⧸ H) → D))
    (transport : ∀ g x (b c : (Γ ⧸ H) → D), b x = c x → α g b (g • x) = α g c (g • x))
    (g : Γ) (y : Γ ⧸ H) (b : (Γ ⧸ H) → D) :
    α g b y = fiberMap H α g (g⁻¹ • y) (b (g⁻¹ • y)) := by
  have h := alpha_apply_eq_fiberMap H α transport g (g⁻¹ • y) b
  rwa [smul_inv_smul] at h

private lemma fiberMap_one {Γ D : Type} [Group Γ] [Group D] (H : Subgroup Γ)
    (α : Γ →* MulAut ((Γ ⧸ H) → D)) (x : Γ ⧸ H) (d : D) :
    fiberMap H α 1 x d = d := by
  simp [fiberMap]

private lemma fiberMap_mul {Γ D : Type} [Group Γ] [Group D] (H : Subgroup Γ)
    (α : Γ →* MulAut ((Γ ⧸ H) → D))
    (transport : ∀ g x (b c : (Γ ⧸ H) → D), b x = c x → α g b (g • x) = α g c (g • x))
    (g₁ g₂ : Γ) (x : Γ ⧸ H) (d : D) :
    fiberMap H α (g₁ * g₂) x d = fiberMap H α g₁ (g₂ • x) (fiberMap H α g₂ x d) := by
  change α (g₁ * g₂) (Function.const _ d) ((g₁ * g₂) • x) = _
  rw [map_mul, MulAut.mul_apply, mul_smul]
  exact alpha_apply_eq_fiberMap H α transport g₁ (g₂ • x) (α g₂ (Function.const _ d))

private lemma fiberMap_inv_mul {Γ D : Type} [Group Γ] [Group D] (H : Subgroup Γ)
    (α : Γ →* MulAut ((Γ ⧸ H) → D))
    (transport : ∀ g x (b c : (Γ ⧸ H) → D), b x = c x → α g b (g • x) = α g c (g • x))
    (g : Γ) (x : Γ ⧸ H) (d : D) :
    fiberMap H α g⁻¹ (g • x) (fiberMap H α g x d) = d := by
  rw [← fiberMap_mul H α transport g⁻¹ g x d, inv_mul_cancel, fiberMap_one]

private lemma fiberMap_mul_inv {Γ D : Type} [Group Γ] [Group D] (H : Subgroup Γ)
    (α : Γ →* MulAut ((Γ ⧸ H) → D))
    (transport : ∀ g x (b c : (Γ ⧸ H) → D), b x = c x → α g b (g • x) = α g c (g • x))
    (g : Γ) (x : Γ ⧸ H) (d : D) :
    fiberMap H α g (g⁻¹ • x) (fiberMap H α g⁻¹ x d) = d := by
  rw [← fiberMap_mul H α transport g g⁻¹ x d, mul_inv_cancel, fiberMap_one]

private lemma fiberMap_atBase {Γ D : Type} [Group Γ] [Group D] (H : Subgroup Γ)
    (α : Γ →* MulAut ((Γ ⧸ H) → D)) (β : H →* MulAut D)
    (atBase : ∀ h : H, ∀ b, α h.val b (base H) = β h (b (base H)))
    (h : H) (d : D) :
    fiberMap H α h.val (base H) d = β h d := by
  have hsmul : h.val • base H = base H := by
    change ((h.val * 1 : Γ) : Γ ⧸ H) = ((1 : Γ) : Γ ⧸ H)
    rw [mul_one]
    exact QuotientGroup.eq.mpr (by simp [h.2])
  change α h.val (Function.const _ d) (h.val • base H) = β h d
  rw [hsmul, atBase h (Function.const _ d)]
  rfl

private lemma upper_one {Γ D : Type} [Group Γ] [Group D] (H : Subgroup Γ)
    (α : Γ →* MulAut ((Γ ⧸ H) → D)) {s : Γ → (Γ ⧸ H) → D} (hs : upper H α s) :
    s 1 = 1 := by
  have h1 := hs 1 1
  simp only [mul_one, map_one, MulAut.one_apply] at h1
  exact mul_left_cancel (a := s 1) (by rw [mul_one]; exact h1.symm)

private lemma upper_inv {Γ D : Type} [Group Γ] [Group D] (H : Subgroup Γ)
    (α : Γ →* MulAut ((Γ ⧸ H) → D)) {s : Γ → (Γ ⧸ H) → D} (hs : upper H α s) (g : Γ) :
    s g⁻¹ = (α g⁻¹ (s g))⁻¹ := by
  have h1 := hs g⁻¹ g
  rw [inv_mul_cancel, upper_one H α hs] at h1
  exact eq_inv_of_mul_eq_one_left h1.symm

private lemma lower_one {Γ D : Type} [Group Γ] [Group D] (H : Subgroup Γ)
    (β : H →* MulAut D) {u : H → D} (hu : lower H β u) :
    u 1 = 1 := by
  have h1 := hu 1 1
  simp only [mul_one, map_one, MulAut.one_apply] at h1
  exact mul_left_cancel (a := u 1) (by rw [mul_one]; exact h1.symm)

private lemma smul_base {Γ : Type} [Group Γ] (H : Subgroup Γ) (g : Γ) :
    g • base H = (g : Γ ⧸ H) := by
  change ((g * 1 : Γ) : Γ ⧸ H) = (g : Γ ⧸ H)
  rw [mul_one]

private lemma smul_base_eq {Γ : Type} [Group Γ] (H : Subgroup Γ) (h : H) :
    h.val • base H = base H := by
  rw [smul_base]
  exact QuotientGroup.eq.mpr (by simp [h.2])

theorem sectors (op : IsOpen (H : Set Γ))
    (act : ∀ b, Continuous fun g => α g b)
    (transport : ∀ g x (b c : (Γ ⧸ H) → D), b x = c x → α g b (g • x) = α g c (g • x))
    (atBase : ∀ h : H, ∀ b, α h.val b (base H) = β h (b (base H))) :
    (∀ s, upper H α s → lower H β (ev H s) ∧ (Continuous s ↔ Continuous (ev H s))) ∧
    (∀ u, lower H β u → Continuous u → ∃ s, upper H α s ∧ Continuous s ∧ ev H s = u) ∧
    ∀ s t, upper H α s → upper H α t →
      (∃ e : arrows H α s t ⊤ ≃ localArrows H β (ev H s) (ev H t) ⊤ 1,
        ∀ b, (e b).val = b.val (base H)) ∧
      ∀ (P : Subgroup Γ) (R : Set Γ), transversal H P R →
        ∃ e : arrows H α s t P ≃ ((r : R) → localArrows H β (ev H s) (ev H t) P r.val),
          ∀ b r, (e b r).val =
            α (r.val⁻¹) ((t r.val)⁻¹ * b.val * s r.val) (base H) := by
  classical
  have hpart1 : ∀ s, upper H α s → lower H β (ev H s) ∧ (Continuous s ↔ Continuous (ev H s)) := by
    intro s hs
    have hlow : lower H β (ev H s) := by
      intro h₁ h₂
      change s (h₁.val * h₂.val) (base H) = s h₁.val (base H) * β h₁ (s h₂.val (base H))
      rw [hs h₁.val h₂.val, Pi.mul_apply, atBase h₁ (s h₂.val)]
    refine ⟨hlow, ⟨fun hcs => (continuous_apply (base H)).comp (hcs.comp continuous_subtype_val),
      fun hcev => ?_⟩⟩
    have : DiscreteTopology ((Γ ⧸ H) → D) := Pi.discreteTopology
    let W_q : (Γ ⧸ H) → Set Γ := fun q =>
      let r := Quotient.out q
      ((fun g : Γ => r⁻¹ * g * r) ⁻¹' ((H : Set Γ) ∩
        (Subtype.val '' ((ev H s) ⁻¹' ({1} : Set D))))) ∩
      ((fun g : Γ => α g (s r)) ⁻¹' {s r})
    have hW_q_open : ∀ q : Γ ⧸ H, IsOpen (W_q q) := by
      intro q
      let r := Quotient.out q
      have h1_open : IsOpen ((ev H s) ⁻¹' ({1} : Set D)) := hcev.isOpen_preimage _ (isOpen_discrete _)
      have hsub_open : IsOpen (Subtype.val '' ((ev H s) ⁻¹' ({1} : Set D)) : Set Γ) :=
        op.isOpenMap_subtype_val _ h1_open
      have hleft : IsOpen ((fun g : Γ => r⁻¹ * g * r) ⁻¹' ((H : Set Γ) ∩
          (Subtype.val '' ((ev H s) ⁻¹' ({1} : Set D))))) :=
        (op.inter hsub_open).preimage ((continuous_const.mul continuous_id).mul continuous_const)
      have hright : IsOpen ((fun g : Γ => α g (s r)) ⁻¹' {s r}) :=
        (act (s r)).isOpen_preimage _ (isOpen_discrete _)
      exact hleft.inter hright
    have h1_mem : ∀ q : Γ ⧸ H, (1 : Γ) ∈ W_q q := by
      intro q
      refine ⟨⟨by simp [H.one_mem], ⟨1, ?_, by simp⟩⟩, by simp⟩
      show ev H s 1 = 1
      exact lower_one H β hlow
    let W : Set Γ := ⋂ q : Γ ⧸ H, W_q q
    have hW_open : IsOpen W := isOpen_iInter_of_finite hW_q_open
    have h1W : (1 : Γ) ∈ W := Set.mem_iInter.mpr h1_mem
    have hW_triv : ∀ g ∈ W, s g = 1 := by
      intro g hg
      ext q
      have hgq := Set.mem_iInter.mp hg q
      let r := Quotient.out q
      rcases hgq with ⟨⟨hrgH, ⟨h', hh'1, hh'eq⟩⟩, hαg⟩
      have hhr : r⁻¹ * g * r = h'.val := hh'eq.symm
      have hgr : g * r = r * h'.val := by
        rw [← hhr]; simp [mul_assoc]
      have hq_eq : q = r • base H := by
        rw [smul_base]
        exact (Quotient.out_eq q).symm
      have hαg' : α g (s r) = s r := hαg
      have h1 : s (g * r) q = s g q * s r q := by
        rw [hs g r, Pi.mul_apply, hαg']
      have h2 : s (r * h'.val) q = s r q := by
        rw [hs r h'.val, Pi.mul_apply, hq_eq,
          alpha_apply_eq_fiberMap H α transport r (base H) (s h'.val)]
        have hev1 : s h'.val (base H) = 1 := hh'1
        rw [hev1, map_one, mul_one]
      have h3 : s g q * s r q = s r q := by
        rw [← h1, hgr, h2]
      change s g q = 1
      exact mul_right_cancel (b := s r q) (by rw [one_mul]; exact h3)
    rw [continuous_def]
    intro U _
    rw [isOpen_iff_mem_nhds]
    intro g₀ hg₀
    have hnhds : (fun g : Γ => g₀⁻¹ * g) ⁻¹' W ∈ nhds g₀ :=
      (hW_open.preimage (continuous_const.mul continuous_id)).mem_nhds (by simpa using h1W)
    refine Filter.mem_of_superset hnhds fun g hg => ?_
    have hsg : s (g₀⁻¹ * g) = 1 := hW_triv _ hg
    have hg_eq : g = g₀ * (g₀⁻¹ * g) := (mul_inv_cancel_left g₀ g).symm
    have hseq : s g = s g₀ := by
      rw [hg_eq, hs g₀ (g₀⁻¹ * g), hsg, map_one, mul_one]
    change s g ∈ U
    rwa [hseq]
  have hpart2 : ∀ u, lower H β u → Continuous u → ∃ s, upper H α s ∧ Continuous s ∧ ev H s = u := by
    intro u hu hcu
    let σ : (Γ ⧸ H) → Γ := fun q => if q = base H then 1 else Quotient.out q
    have hσ_base : σ (base H) = 1 := by simp [σ]
    have hσ_mk : ∀ q : Γ ⧸ H, (σ q : Γ ⧸ H) = q := by
      intro q
      by_cases hq : q = base H
      · subst hq; simp [σ, base]
      · simp [σ, hq, Quotient.out_eq]
    have hk_mem : ∀ (g : Γ) (q : Γ ⧸ H), (σ q)⁻¹ * g * σ (g⁻¹ • q) ∈ H := by
      intro g q
      have hmk : ((σ q : Γ) : Γ ⧸ H) = ((g * σ (g⁻¹ • q) : Γ) : Γ ⧸ H) := by
        rw [hσ_mk]
        change q = g • (σ (g⁻¹ • q) : Γ ⧸ H)
        rw [hσ_mk, smul_inv_smul]
      have hrel := QuotientGroup.eq.mp hmk
      simpa [mul_assoc] using hrel
    let k (g : Γ) (q : Γ ⧸ H) : H := ⟨(σ q)⁻¹ * g * σ (g⁻¹ • q), hk_mem g q⟩
    let s : Γ → (Γ ⧸ H) → D := fun g q => fiberMap H α (σ q) (base H) (u (k g q))
    have hs_upper : upper H α s := by
      intro g₁ g₂
      ext q
      have hk_mul : k (g₁ * g₂) q = k g₁ q * k g₂ (g₁⁻¹ • q) := by
        apply Subtype.ext
        change (σ q)⁻¹ * (g₁ * g₂) * σ ((g₁ * g₂)⁻¹ • q) =
          ((σ q)⁻¹ * g₁ * σ (g₁⁻¹ • q)) * ((σ (g₁⁻¹ • q))⁻¹ * g₂ * σ (g₂⁻¹ • (g₁⁻¹ • q)))
        rw [mul_inv_rev, mul_smul]
        simp [mul_assoc]
      have hσk : σ q * (k g₁ q).val = g₁ * σ (g₁⁻¹ • q) := by
        change σ q * ((σ q)⁻¹ * g₁ * σ (g₁⁻¹ • q)) = g₁ * σ (g₁⁻¹ • q)
        simp [mul_assoc]
      change fiberMap H α (σ q) (base H) (u (k (g₁ * g₂) q)) =
        fiberMap H α (σ q) (base H) (u (k g₁ q)) * α g₁ (s g₂) q
      rw [hk_mul, hu, map_mul, alpha_apply_eq_fiberMap' H α transport g₁ q (s g₂)]
      congr 1
      rw [← fiberMap_atBase H α β atBase (k g₁ q)]
      have hfm : fiberMap H α (σ q) (base H) (fiberMap H α (k g₁ q).val (base H)
            (u (k g₂ (g₁⁻¹ • q)))) =
          fiberMap H α (σ q * (k g₁ q).val) (base H) (u (k g₂ (g₁⁻¹ • q))) := by
        rw [fiberMap_mul H α transport (σ q) (k g₁ q).val (base H), smul_base_eq H (k g₁ q)]
      rw [hfm, hσk, fiberMap_mul H α transport g₁ (σ (g₁⁻¹ • q)) (base H), smul_base, hσ_mk]
    have hs_ev : ev H s = u := by
      ext h
      change fiberMap H α (σ (base H)) (base H) (u (k h.val (base H))) = u h
      rw [hσ_base, fiberMap_one]
      congr 1
      apply Subtype.ext
      change (σ (base H))⁻¹ * h.val * σ (h.val⁻¹ • base H) = h.val
      have hinv : h.val⁻¹ • base H = base H := smul_base_eq H h⁻¹
      rw [hinv, hσ_base]
      simp
    have hs_cont : Continuous s := ((hpart1 s hs_upper).2).mpr (by rwa [hs_ev])
    exact ⟨s, hs_upper, hs_cont, hs_ev⟩
  have hpart3_gen : ∀ s t, upper H α s → upper H α t →
      ∀ (P : Subgroup Γ) (R : Set Γ), transversal H P R →
        ∃ e : arrows H α s t P ≃ ((r : R) → localArrows H β (ev H s) (ev H t) P r.val),
          ∀ b r, (e b r).val =
            α (r.val⁻¹) ((t r.val)⁻¹ * b.val * s r.val) (base H) := by
    intro s t hs ht P R htr
    have hto : ∀ (b : arrows H α s t P) (r : R),
        ∀ h : H, r.val * h.val * r.val⁻¹ ∈ P →
          α r.val⁻¹ ((t r.val)⁻¹ * b.val * s r.val) (base H) * ev H s h =
          ev H t h * β h (α r.val⁻¹ ((t r.val)⁻¹ * b.val * s r.val) (base H)) := by
      intro b r h hmem
      let g := r.val * h.val * r.val⁻¹
      have hgr : g * r.val = r.val * h.val := by simp [g, mul_assoc]
      have hbg : b.val * s g = t g * α g b.val := b.2 g hmem
      have hsg : s g * α g (s r.val) = s r.val * α r.val (s h.val) := by
        rw [← hs g r.val, hgr, hs r.val h.val]
      have htg : t g * α g (t r.val) = t r.val * α r.val (t h.val) := by
        rw [← ht g r.val, hgr, ht r.val h.val]
      have hkey : ((t r.val)⁻¹ * b.val * s r.val) * α r.val (s h.val) =
          α r.val (t h.val) * α (r.val * h.val) (α r.val⁻¹ ((t r.val)⁻¹ * b.val * s r.val)) := by
        have hstep1 : b.val * (s r.val * α r.val (s h.val)) =
            t g * α g (b.val * s r.val) := by
          rw [← hsg, ← mul_assoc, hbg, map_mul (α g), mul_assoc]
        have hstep2 : t g * α g (t r.val * ((t r.val)⁻¹ * b.val * s r.val)) =
            t r.val * α r.val (t h.val) * α g ((t r.val)⁻¹ * b.val * s r.val) := by
          rw [map_mul (α g), ← mul_assoc, htg]
        have hstep3 : t r.val * ((t r.val)⁻¹ * b.val * s r.val) = b.val * s r.val := by
          simp [mul_assoc]
        have hstep4 : b.val * (s r.val * α r.val (s h.val)) =
            t r.val * α r.val (t h.val) * α g ((t r.val)⁻¹ * b.val * s r.val) := by
          rw [hstep1, ← hstep3, hstep2]
        have hstep5 : α g ((t r.val)⁻¹ * b.val * s r.val) =
            α (r.val * h.val) (α r.val⁻¹ ((t r.val)⁻¹ * b.val * s r.val)) := by
          change α (r.val * h.val * r.val⁻¹) _ = _
          rw [map_mul α, MulAut.mul_apply]
        rw [← hstep5]
        apply mul_left_cancel (a := t r.val)
        calc t r.val * (((t r.val)⁻¹ * b.val * s r.val) * α r.val (s h.val))
            = b.val * (s r.val * α r.val (s h.val)) := by simp [mul_assoc]
          _ = t r.val * α r.val (t h.val) * α g ((t r.val)⁻¹ * b.val * s r.val) := hstep4
          _ = t r.val * (α r.val (t h.val) * α g ((t r.val)⁻¹ * b.val * s r.val)) := by
              simp [mul_assoc]
      have happ := congrArg (fun f => α r.val⁻¹ f (base H)) hkey
      have hcancel : ∀ f : (Γ ⧸ H) → D, α r.val⁻¹ (α r.val f) = f := fun f => by
        rw [← MulAut.mul_apply, ← map_mul α, inv_mul_cancel, map_one, MulAut.one_apply]
      have hcancel2 : α r.val⁻¹ (α (r.val * h.val) (α r.val⁻¹ ((t r.val)⁻¹ * b.val * s r.val)))
            (base H) = β h (α r.val⁻¹ ((t r.val)⁻¹ * b.val * s r.val) (base H)) := by
        rw [← MulAut.mul_apply, ← map_mul α, inv_mul_cancel_left, atBase h]
      have hlhs : α r.val⁻¹ (((t r.val)⁻¹ * b.val * s r.val) * α r.val (s h.val)) (base H) =
          α r.val⁻¹ ((t r.val)⁻¹ * b.val * s r.val) (base H) * ev H s h := by
        rw [map_mul (α r.val⁻¹), Pi.mul_apply, hcancel]
        rfl
      have hrhs : α r.val⁻¹ (α r.val (t h.val) *
            α (r.val * h.val) (α r.val⁻¹ ((t r.val)⁻¹ * b.val * s r.val))) (base H) =
          ev H t h * β h (α r.val⁻¹ ((t r.val)⁻¹ * b.val * s r.val) (base H)) := by
        rw [map_mul (α r.val⁻¹), Pi.mul_apply, hcancel, hcancel2]
        rfl
      exact hlhs.symm.trans (happ.trans hrhs)
    let toFun : arrows H α s t P → ((r : R) → localArrows H β (ev H s) (ev H t) P r.val) :=
      fun b r => ⟨α r.val⁻¹ ((t r.val)⁻¹ * b.val * s r.val) (base H), hto b r⟩
    have hval_formula : ∀ (f : (r : R) → localArrows H β (ev H s) (ev H t) P r.val)
        (r : R) (l₁ l₂ : Γ) (hl₁ : l₁ ∈ P) (hl₂ : l₂ ∈ P) (h₁ h₂ : H),
        l₁ * r.val * h₁.val = l₂ * r.val * h₂.val →
        t (l₁ * r.val) ((l₁ * r.val) • base H) *
          fiberMap H α (l₁ * r.val) (base H) (f r).val *
          (s (l₁ * r.val) ((l₁ * r.val) • base H))⁻¹ =
        t (l₂ * r.val) ((l₂ * r.val) • base H) *
          fiberMap H α (l₂ * r.val) (base H) (f r).val *
          (s (l₂ * r.val) ((l₂ * r.val) • base H))⁻¹ := by
      intro f r l₁ l₂ hl₁ hl₂ h₁ h₂ heq
      let h : H := h₁ * h₂⁻¹
      have hmemP : r.val * h.val * r.val⁻¹ ∈ P := by
        have hrel : l₁⁻¹ * l₂ = r.val * h.val * r.val⁻¹ := by
          have h1 : l₁ * (r.val * h₁.val) = l₂ * (r.val * h₂.val) := by
            simpa [mul_assoc] using heq
          have h2 : l₁⁻¹ * l₂ = r.val * h₁.val * (r.val * h₂.val)⁻¹ := by
            apply mul_right_cancel (b := r.val * h₂.val)
            rw [inv_mul_cancel_right]
            apply mul_left_cancel (a := l₁)
            rw [← mul_assoc, mul_inv_cancel_left]
            exact h1.symm
          rw [h2]
          change _ = r.val * (h₁.val * h₂.val⁻¹) * r.val⁻¹
          simp [mul_inv_rev, mul_assoc]
        rw [← hrel]
        exact P.mul_mem (P.inv_mem hl₁) hl₂
      have hloc : (f r).val * ev H s h = ev H t h * β h (f r).val := (f r).2 h hmemP
      have hl2 : l₂ * r.val = l₁ * r.val * h.val := by
        apply mul_right_cancel (b := h₂.val)
        change l₂ * r.val * h₂.val = l₁ * r.val * (h₁.val * h₂.val⁻¹) * h₂.val
        rw [← heq]
        simp [mul_assoc]
      have hpt : (l₂ * r.val) • base H = (l₁ * r.val) • base H := by
        rw [hl2, mul_smul, smul_base_eq H h]
      rw [hpt, hl2]
      have hs_exp : s (l₁ * r.val * h.val) ((l₁ * r.val) • base H) =
          s (l₁ * r.val) ((l₁ * r.val) • base H) *
            fiberMap H α (l₁ * r.val) (base H) (ev H s h) := by
        rw [hs (l₁ * r.val) h.val, Pi.mul_apply,
          alpha_apply_eq_fiberMap H α transport (l₁ * r.val) (base H) (s h.val)]
        rfl
      have ht_exp : t (l₁ * r.val * h.val) ((l₁ * r.val) • base H) =
          t (l₁ * r.val) ((l₁ * r.val) • base H) *
            fiberMap H α (l₁ * r.val) (base H) (ev H t h) := by
        rw [ht (l₁ * r.val) h.val, Pi.mul_apply,
          alpha_apply_eq_fiberMap H α transport (l₁ * r.val) (base H) (t h.val)]
        rfl
      have hf_exp : fiberMap H α (l₁ * r.val * h.val) (base H) (f r).val =
          fiberMap H α (l₁ * r.val) (base H) (β h (f r).val) := by
        rw [fiberMap_mul H α transport (l₁ * r.val) h.val (base H),
          smul_base_eq H h, fiberMap_atBase H α β atBase h (f r).val]
      rw [hs_exp, ht_exp, hf_exp, mul_inv_rev]
      have hmap : fiberMap H α (l₁ * r.val) (base H) ((f r).val * ev H s h) =
          fiberMap H α (l₁ * r.val) (base H) (ev H t h * β h (f r).val) :=
        congrArg (fiberMap H α (l₁ * r.val) (base H)) hloc
      rw [map_mul, map_mul] at hmap
      calc t (l₁ * r.val) ((l₁ * r.val) • base H) *
            fiberMap H α (l₁ * r.val) (base H) (f r).val *
            (s (l₁ * r.val) ((l₁ * r.val) • base H))⁻¹
          = t (l₁ * r.val) ((l₁ * r.val) • base H) *
              (fiberMap H α (l₁ * r.val) (base H) (f r).val *
                fiberMap H α (l₁ * r.val) (base H) (ev H s h)) *
              ((fiberMap H α (l₁ * r.val) (base H) (ev H s h))⁻¹ *
                (s (l₁ * r.val) ((l₁ * r.val) • base H))⁻¹) := by
            simp [mul_assoc]
        _ = t (l₁ * r.val) ((l₁ * r.val) • base H) *
              (fiberMap H α (l₁ * r.val) (base H) (ev H t h) *
                fiberMap H α (l₁ * r.val) (base H) (β h (f r).val)) *
              ((fiberMap H α (l₁ * r.val) (base H) (ev H s h))⁻¹ *
                (s (l₁ * r.val) ((l₁ * r.val) • base H))⁻¹) := by
            rw [hmap]
        _ = t (l₁ * r.val) ((l₁ * r.val) • base H) *
              fiberMap H α (l₁ * r.val) (base H) (ev H t h) *
              fiberMap H α (l₁ * r.val) (base H) (β h (f r).val) *
              ((fiberMap H α (l₁ * r.val) (base H) (ev H s h))⁻¹ *
                (s (l₁ * r.val) ((l₁ * r.val) • base H))⁻¹) := by
            simp [mul_assoc]
    have hdecomp : ∀ x : Γ ⧸ H, ∃ r : R, ∃ l ∈ P, x = (l * r.val) • base H := by
      intro x
      rcases htr (Quotient.out x) with ⟨r, ⟨l, hl, h, heq⟩, _⟩
      refine ⟨r, l, hl, ?_⟩
      have hx : ((Quotient.out x : Γ) : Γ ⧸ H) = x := Quotient.out_eq x
      rw [← hx, heq, ← smul_base, mul_smul, smul_base_eq H h]
    let invFunFun (f : (r : R) → localArrows H β (ev H s) (ev H t) P r.val) : (Γ ⧸ H) → D :=
      fun x =>
        let r := (hdecomp x).choose
        let l := (hdecomp x).choose_spec.choose
        t (l * r.val) ((l * r.val) • base H) *
          fiberMap H α (l * r.val) (base H) (f r).val *
          (s (l * r.val) ((l * r.val) • base H))⁻¹
    have hinvFun_eq : ∀ (f : (r : R) → localArrows H β (ev H s) (ev H t) P r.val)
        (r : R) (l : Γ) (hl : l ∈ P),
        invFunFun f ((l * r.val) • base H) =
          t (l * r.val) ((l * r.val) • base H) *
            fiberMap H α (l * r.val) (base H) (f r).val *
            (s (l * r.val) ((l * r.val) • base H))⁻¹ := by
      intro f r l hl
      let x := (l * r.val) • base H
      let r' := (hdecomp x).choose
      let l' := (hdecomp x).choose_spec.choose
      have hl' : l' ∈ P := (hdecomp x).choose_spec.choose_spec.1
      have hx' : x = (l' * r'.val) • base H := (hdecomp x).choose_spec.choose_spec.2
      have hsame_coset : ((l' * r'.val : Γ) : Γ ⧸ H) = ((l * r.val : Γ) : Γ ⧸ H) := by
        rw [← smul_base, ← smul_base, ← hx']
      have hrel : (l' * r'.val)⁻¹ * (l * r.val) ∈ H := QuotientGroup.eq.mp hsame_coset
      let h : H := ⟨(l' * r'.val)⁻¹ * (l * r.val), hrel⟩
      have heq_lr : l' * r'.val * h.val = l * r.val * (1 : H).val := by
        change l' * r'.val * ((l' * r'.val)⁻¹ * (l * r.val)) = l * r.val * 1
        simp [mul_assoc]
      have hrr' : r' = r := by
        rcases htr (l * r.val) with ⟨r0, _, huniq⟩
        have hr1 : r = r0 := huniq r ⟨l, hl, 1, by simp⟩
        have hr2 : r' = r0 := huniq r' ⟨l', hl', h, by simpa using heq_lr.symm⟩
        exact hr2.trans hr1.symm
      change t (l' * r'.val) ((l' * r'.val) • base H) *
          fiberMap H α (l' * r'.val) (base H) (f r').val *
          (s (l' * r'.val) ((l' * r'.val) • base H))⁻¹ = _
      have hrew : t (l' * r'.val) ((l' * r'.val) • base H) *
            fiberMap H α (l' * r'.val) (base H) (f r').val *
            (s (l' * r'.val) ((l' * r'.val) • base H))⁻¹ =
          t (l' * r.val) ((l' * r.val) • base H) *
            fiberMap H α (l' * r.val) (base H) (f r).val *
            (s (l' * r.val) ((l' * r.val) • base H))⁻¹ := by
        rw [hrr']
      rw [hrew]
      exact hval_formula f r l' l hl' hl h 1 (by simpa [hrr'] using heq_lr)
    let invFun (f : (r : R) → localArrows H β (ev H s) (ev H t) P r.val) : arrows H α s t P :=
      ⟨invFunFun f, by
        intro g hg
        ext x
        rcases hdecomp (g⁻¹ • x) with ⟨r, l, hl, hgx⟩
        have hx : x = ((g * l) * r.val) • base H := by
          have := congrArg (g • ·) hgx
          simpa [smul_inv_smul, mul_assoc, mul_smul] using this
        have hgl : g * l ∈ P := P.mul_mem hg hl
        change invFunFun f x * s g x = t g x * α g (invFunFun f) x
        rw [alpha_apply_eq_fiberMap' H α transport g x (invFunFun f), hgx,
          hinvFun_eq f r l hl, hx, hinvFun_eq f r (g * l) hgl]
        have hglr : (g * l) * r.val = g * (l * r.val) := mul_assoc g l r.val
        have hs_g : s (g * (l * r.val)) ((g * (l * r.val)) • base H) =
            s g ((g * (l * r.val)) • base H) *
              fiberMap H α g ((l * r.val) • base H) (s (l * r.val) ((l * r.val) • base H)) := by
          rw [hs g (l * r.val), Pi.mul_apply, mul_smul,
            alpha_apply_eq_fiberMap H α transport g ((l * r.val) • base H) (s (l * r.val))]
        have ht_g : t (g * (l * r.val)) ((g * (l * r.val)) • base H) =
            t g ((g * (l * r.val)) • base H) *
              fiberMap H α g ((l * r.val) • base H) (t (l * r.val) ((l * r.val) • base H)) := by
          rw [ht g (l * r.val), Pi.mul_apply, mul_smul,
            alpha_apply_eq_fiberMap H α transport g ((l * r.val) • base H) (t (l * r.val))]
        rw [hglr, hs_g, ht_g,
          fiberMap_mul H α transport g (l * r.val) (base H) (f r).val,
          map_mul, map_mul, map_inv, mul_inv_rev]
        simp [mul_assoc]⟩
    have hright : Function.RightInverse invFun toFun := by
      intro f
      funext r
      apply Subtype.ext
      change α r.val⁻¹ ((t r.val)⁻¹ * invFunFun f * s r.val) (base H) = (f r).val
      rw [alpha_apply_eq_fiberMap' H α transport r.val⁻¹ (base H), inv_inv,
        Pi.mul_apply, Pi.mul_apply, Pi.inv_apply]
      have h1 : invFunFun f (r.val • base H) =
          t r.val (r.val • base H) * fiberMap H α r.val (base H) (f r).val *
            (s r.val (r.val • base H))⁻¹ := by
        simpa [one_mul] using hinvFun_eq f r 1 P.one_mem
      rw [h1]
      have hcancel : (t r.val (r.val • base H))⁻¹ *
          (t r.val (r.val • base H) * fiberMap H α r.val (base H) (f r).val *
            (s r.val (r.val • base H))⁻¹) * s r.val (r.val • base H) =
          fiberMap H α r.val (base H) (f r).val := by
        simp [mul_assoc]
      rw [hcancel, fiberMap_inv_mul H α transport r.val (base H) (f r).val]
    have hleft : Function.LeftInverse invFun toFun := by
      intro b
      apply Subtype.ext
      ext x
      rcases hdecomp x with ⟨r, l, hl, hx⟩
      rw [hx]
      change invFunFun (toFun b) ((l * r.val) • base H) = b.val ((l * r.val) • base H)
      rw [hinvFun_eq (toFun b) r l hl]
      have hfr : (toFun b r).val =
          fiberMap H α r.val⁻¹ (r.val • base H)
            ((t r.val (r.val • base H))⁻¹ * b.val (r.val • base H) *
              s r.val (r.val • base H)) := by
        change α r.val⁻¹ ((t r.val)⁻¹ * b.val * s r.val) (base H) = _
        rw [alpha_apply_eq_fiberMap' H α transport r.val⁻¹ (base H), inv_inv]
        rfl
      rw [hfr, fiberMap_mul H α transport l r.val (base H)]
      have hfm_inv : fiberMap H α r.val (base H)
            (fiberMap H α r.val⁻¹ (r.val • base H)
              ((t r.val (r.val • base H))⁻¹ * b.val (r.val • base H) *
                s r.val (r.val • base H))) =
          (t r.val (r.val • base H))⁻¹ * b.val (r.val • base H) * s r.val (r.val • base H) := by
        have h1 := fiberMap_mul_inv H α transport r.val (r.val • base H)
          ((t r.val (r.val • base H))⁻¹ * b.val (r.val • base H) * s r.val (r.val • base H))
        rwa [inv_smul_smul] at h1
      rw [hfm_inv]
      have hbl := congrFun (b.2 l hl) ((l * r.val) • base H)
      simp only [Pi.mul_apply] at hbl
      have hαb : α l b.val ((l * r.val) • base H) =
          fiberMap H α l (r.val • base H) (b.val (r.val • base H)) := by
        rw [mul_smul, alpha_apply_eq_fiberMap H α transport l (r.val • base H) b.val]
      have hsl : s (l * r.val) ((l * r.val) • base H) =
          s l ((l * r.val) • base H) *
            fiberMap H α l (r.val • base H) (s r.val (r.val • base H)) := by
        rw [hs l r.val, Pi.mul_apply, mul_smul,
          alpha_apply_eq_fiberMap H α transport l (r.val • base H) (s r.val)]
      have htl : t (l * r.val) ((l * r.val) • base H) =
          t l ((l * r.val) • base H) *
            fiberMap H α l (r.val • base H) (t r.val (r.val • base H)) := by
        rw [ht l r.val, Pi.mul_apply, mul_smul,
          alpha_apply_eq_fiberMap H α transport l (r.val • base H) (t r.val)]
      rw [hαb] at hbl
      rw [hsl, htl, map_mul, map_mul, map_inv, mul_inv_rev]
      have hstep : t l ((l * r.val) • base H) *
          fiberMap H α l (r.val • base H) (b.val (r.val • base H)) =
          b.val ((l * r.val) • base H) * s l ((l * r.val) • base H) := hbl.symm
      calc t l ((l * r.val) • base H) *
            fiberMap H α l (r.val • base H) (t r.val (r.val • base H)) *
            ((fiberMap H α l (r.val • base H) (t r.val (r.val • base H)))⁻¹ *
              fiberMap H α l (r.val • base H) (b.val (r.val • base H)) *
              fiberMap H α l (r.val • base H) (s r.val (r.val • base H))) *
            ((fiberMap H α l (r.val • base H) (s r.val (r.val • base H)))⁻¹ *
              (s l ((l * r.val) • base H))⁻¹)
          = (t l ((l * r.val) • base H) *
              fiberMap H α l (r.val • base H) (b.val (r.val • base H))) *
              (s l ((l * r.val) • base H))⁻¹ := by
            simp [mul_assoc]
        _ = b.val ((l * r.val) • base H) := by
            rw [hstep, mul_inv_cancel_right]
    exact ⟨⟨toFun, invFun, hleft, hright⟩, fun b r => rfl⟩
  refine ⟨hpart1, hpart2, fun s t hs ht => ⟨?_, hpart3_gen s t hs ht⟩⟩
  have htr1 : transversal H ⊤ ({1} : Set Γ) := by
    intro g
    refine ⟨⟨1, rfl⟩, ⟨g, trivial, 1, by simp⟩, ?_⟩
    rintro ⟨r, hr⟩ _
    exact Subtype.ext hr
  obtain ⟨e0, he0⟩ := hpart3_gen s t hs ht ⊤ {1} htr1
  let e1 : ((r : ({1} : Set Γ)) → localArrows H β (ev H s) (ev H t) ⊤ r.val) ≃
      localArrows H β (ev H s) (ev H t) ⊤ 1 := {
    toFun := fun f => f ⟨1, rfl⟩
    invFun := fun d r => ⟨d.val, fun h _ => d.2 h trivial⟩
    left_inv := fun f => by
      ext ⟨r, hr⟩
      subst hr
      rfl
    right_inv := fun d => rfl
  }
  refine ⟨e0.trans e1, fun b => ?_⟩
  change (e0 b ⟨1, rfl⟩).val = b.val (base H)
  rw [he0 b ⟨1, rfl⟩, upper_one H α hs, upper_one H α ht]
  simp

theorem kernelCriterion (op : IsOpen (H : Set Γ))
    (act : ∀ b, Continuous fun g => α g b)
    (transport : ∀ g x (b c : (Γ ⧸ H) → D), b x = c x → α g b (g • x) = α g c (g • x))
    (atBase : ∀ h : H, ∀ b, α h.val b (base H) = β h (b (base H)))
    (s : Γ → (Γ ⧸ H) → D) (hs : upper H α s) (cs : Continuous s)
    (V : Type) (P : V → Subgroup Γ) (R : V → Set Γ) (tr : ∀ v, transversal H (P v) (R v)) :
    (∀ v, ∃ b, ∀ g ∈ P v, b * s g = α g b) ↔
      ∀ v, ∀ r ∈ R v, ∃ d, ∀ h : H, r * h.val * r⁻¹ ∈ P v →
        d * ev H s h = β h d := by
  have _ := cs
  have htriv : upper H α (fun _ => 1) := fun _ _ => by simp
  have hpart3 := (sectors H α β op act transport atBase).2.2 s (fun _ => 1) hs htriv
  constructor
  · intro h v r hr
    obtain ⟨e, _⟩ := hpart3.2 (P v) (R v) (tr v)
    rcases h v with ⟨b, hb⟩
    let b' : arrows H α s (fun _ => 1) (P v) := ⟨b, fun g hg => by simpa using hb g hg⟩
    refine ⟨(e b' ⟨r, hr⟩).val, fun h hh => ?_⟩
    simpa [ev] using (e b' ⟨r, hr⟩).2 h hh
  · intro h v
    obtain ⟨e, _⟩ := hpart3.2 (P v) (R v) (tr v)
    have hloc : ∀ r : R v, ∃ d : localArrows H β (ev H s) (ev H (fun _ => 1)) (P v) r.val, True := by
      intro r
      rcases h v r.val r.2 with ⟨d, hd⟩
      exact ⟨⟨d, fun h hh => by simpa [ev] using hd h hh⟩, trivial⟩
    choose f _ using hloc
    let b := e.symm f
    exact ⟨b.val, fun g hg => by simpa using b.2 g hg⟩

end Liuxiv.ShapiroTorsorSectors
end
