import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.Group.Basic

noncomputable section
namespace Liuxiv.VerticalShapiro

variable {k G H W : Type} [Field k] [Group G] [Group H] [TopologicalSpace G]
    [AddCommGroup W] [Module k W]

def OneClass (π : G →* H) (ρ : Representation k H W) (a : G → W) : Prop :=
  IsLocallyConstant a ∧ ∀ g h, a (g*h) = a g + ρ (π g) (a h)

def TwoClass (π : G →* H) (ρ : Representation k H W) (b : G → G → W) : Prop :=
  IsLocallyConstant (Function.uncurry b) ∧
    ∀ g h l, b g h + b (g*h) l = ρ (π g) (b h l) + b g (h*l)

def Split (π : G →* H) (ρ : Representation k H W) (b : G → G → W) : Prop :=
  ∃ a : G → W, IsLocallyConstant a ∧ ∀ g h, a (g*h) = a g + ρ (π g) (a h) + b g h

variable [IsTopologicalGroup G] [Finite H] (π : G →* H) (S : Subgroup H)
    (τ : Representation k S W)

omit [Group G] [IsTopologicalGroup G] [TopologicalSpace G] in
private theorem isLocallyConstant_coindV_iff {X : Type} [TopologicalSpace X]
    (f : X → Representation.coindV S.subtype τ) :
    IsLocallyConstant f ↔ ∀ x : H, IsLocallyConstant (fun g => (f g).val x) := by
  constructor
  · intro hf x
    exact IsLocallyConstant.comp hf fun v => v.val x
  · intro hcoord
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g₀
    have hev : ∀ x : H, ∀ᶠ g in nhds g₀, (f g).val x = (f g₀).val x := fun x =>
      (IsLocallyConstant.iff_eventually_eq (f := fun g => (f g).val x)).mp (hcoord x) g₀
    have hall : ∀ᶠ g in nhds g₀, ∀ x : H, (f g).val x = (f g₀).val x :=
      Filter.eventually_all.mpr hev
    exact hall.mono fun g hg => Subtype.ext (funext hg)

omit [Finite H] in
private theorem exists_rightCoset_decomp (S : Subgroup H) :
    ∃ (s : H → S) (t : H → H),
      (∀ x : H, x = (s x).val * t x) ∧
      (∀ (u : S) (x : H), t (u.val * x) = t x) ∧
      (∀ (u : S) (x : H), s (u.val * x) = u * s x) := by
  classical
  let R : Setoid H :=
    { r := fun x y => ∃ u : S, x = u.val * y
      iseqv :=
        { refl := fun x => ⟨1, by simp only [OneMemClass.coe_one, one_mul]⟩
          symm := fun {x y} ⟨u, hu⟩ => ⟨u⁻¹, by rw [hu, ← mul_assoc, Subgroup.coe_inv,
            inv_mul_cancel, one_mul]⟩
          trans := fun {x y z} ⟨u, hu⟩ ⟨v, hv⟩ => ⟨u * v, by
            rw [hu, hv, Subgroup.coe_mul, mul_assoc]⟩ } }
  let q : H → Quotient R := Quotient.mk R
  let rep : Quotient R → H := Quotient.out
  let t : H → H := fun x => rep (q x)
  have ht_rel : ∀ x : H, R.r x (t x) := fun x => Quotient.exact (Quotient.out_eq (q x)).symm
  have hs_ex : ∀ x : H, ∃ u : S, x = u.val * t x := ht_rel
  choose s hs using hs_ex
  have ht_inv : ∀ (u : S) (x : H), t (u.val * x) = t x := fun u x => by
    change rep (q (u.val * x)) = rep (q x)
    congr 1
    exact Quotient.sound ⟨u, rfl⟩
  have hs_inv : ∀ (u : S) (x : H), s (u.val * x) = u * s x := fun u x => by
    apply Subtype.ext
    apply mul_right_cancel (b := t x)
    calc (s (u.val * x)).val * t x
        = (s (u.val * x)).val * t (u.val * x) := by rw [ht_inv u x]
      _ = u.val * x := (hs (u.val * x)).symm
      _ = u.val * ((s x).val * t x) := by rw [← hs x]
      _ = (u * s x).val * t x := by rw [Subgroup.coe_mul, mul_assoc]
  exact ⟨s, t, hs, ht_inv, hs_inv⟩

theorem detect (sur : Function.Surjective π) (lc : IsLocallyConstant π)
    (b : G → G → Representation.coindV S.subtype τ)
    (hb : TwoClass π (Representation.coind S.subtype τ) b) :
    let c := fun g h : S.comap π => (b g.val h.val).val 1
    TwoClass (π.subgroupComap S) τ c ∧
      (Split π (Representation.coind S.subtype τ) b ↔ Split (π.subgroupComap S) τ c) := by
  classical
  intro c
  have hc_two : TwoClass (π.subgroupComap S) τ c := by
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun p : S.comap π × S.comap π => (p.1.val, p.2.val)) :=
        Continuous.prodMk (continuous_subtype_val.comp continuous_fst)
          (continuous_subtype_val.comp continuous_snd)
      exact IsLocallyConstant.comp (hb.1.comp_continuous hcont) fun v => v.val 1
    · intro g h l
      have h2 := congrArg (fun v : Representation.coindV S.subtype τ => v.val 1)
        (hb.2 g.val h.val l.val)
      change (b g.val h.val).val 1 + (b (g.val * h.val) l.val).val 1 =
        (b h.val l.val).val (1 * π g.val) + (b g.val (h.val * l.val)).val 1 at h2
      rw [one_mul] at h2
      have hmem : (b h.val l.val).val (π g.val) = τ (π.subgroupComap S g) ((b h.val l.val).val 1) := by
        have hm := (Representation.mem_coindV _ _ _).mp (b h.val l.val).property
          (π.subgroupComap S g) 1
        simp only [Subgroup.coe_subtype, mul_one] at hm
        exact hm
      rw [hmem] at h2
      exact h2
  refine ⟨hc_two, ?_⟩
  constructor
  · rintro ⟨a, ha_lc, ha_eq⟩
    refine ⟨fun g : S.comap π => (a g.val).val 1,
      IsLocallyConstant.comp (ha_lc.comp_continuous continuous_subtype_val) fun v => v.val 1, ?_⟩
    intro g h
    have heq := congrArg (fun v : Representation.coindV S.subtype τ => v.val 1) (ha_eq g.val h.val)
    change (a (g.val * h.val)).val 1 =
      (a g.val).val 1 + (a h.val).val (1 * π g.val) + (b g.val h.val).val 1 at heq
    rw [one_mul] at heq
    have hmem : (a h.val).val (π g.val) = τ (π.subgroupComap S g) ((a h.val).val 1) := by
      have hm := (Representation.mem_coindV _ _ _).mp (a h.val).property
        (π.subgroupComap S g) 1
      simp only [Subgroup.coe_subtype, mul_one] at hm
      exact hm
    rw [hmem] at heq
    exact heq
  · rintro ⟨a₀, ha₀_lc, ha₀_eq⟩
    obtain ⟨s, t, hst, ht_inv, hs_inv⟩ := exists_rightCoset_decomp S
    have hγ_ex : ∀ x : H, ∃ g : G, π g = t x := fun x => sur (t x)
    choose γ₀ hγ₀ using hγ_ex
    let γ : H → G := fun x => γ₀ (t x)
    have hγ_pi : ∀ x : H, π (γ x) = t x := fun x => by
      have h1 : t (t x) = t x := by
        have h2 := ht_inv (s x) (t x)
        rw [← hst x] at h2
        exact h2.symm
      rw [hγ₀ (t x), h1]
    have hγ_inv : ∀ (u : S) (x : H), γ (u.val * x) = γ x := fun u x => by
      simp only [γ, ht_inv u x]
    have hprod_coset : ∀ (x : H) (g : G),
        (s x).val⁻¹ * (s (x * π g)).val = t x * π g * (t (x * π g))⁻¹ := fun x g => by
      have h1 : (s x).val * (t x * π g) = (s (x * π g)).val * t (x * π g) := by
        rw [← mul_assoc, ← hst x, ← hst (x * π g)]
      calc (s x).val⁻¹ * (s (x * π g)).val
          = (s x).val⁻¹ * ((s (x * π g)).val * t (x * π g)) * (t (x * π g))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel_right]
        _ = (s x).val⁻¹ * ((s x).val * (t x * π g)) * (t (x * π g))⁻¹ := by rw [h1]
        _ = t x * π g * (t (x * π g))⁻¹ := by rw [inv_mul_cancel_left]
    have hh_mem : ∀ (x : H) (g : G), γ x * g * (γ (x * π g))⁻¹ ∈ S.comap π := fun x g => by
      change π (γ x * g * (γ (x * π g))⁻¹) ∈ S
      rw [map_mul, map_mul, map_inv, hγ_pi, hγ_pi, ← hprod_coset x g]
      exact S.mul_mem (S.inv_mem (s x).property) (s (x * π g)).property
    let hEl (x : H) (g : G) : S.comap π := ⟨γ x * g * (γ (x * π g))⁻¹, hh_mem x g⟩
    have hs_mul : ∀ (x : H) (g : G), s x * π.subgroupComap S (hEl x g) = s (x * π g) := by
      intro x g
      apply Subtype.ext
      change (s x).val * π (γ x * g * (γ (x * π g))⁻¹) = (s (x * π g)).val
      rw [map_mul, map_mul, map_inv, hγ_pi, hγ_pi, ← hprod_coset x g, mul_inv_cancel_left]
    let F (x : H) (g : G) : W :=
      a₀ (hEl x g) + (b (hEl x g).val (γ (x * π g))).val 1 - (b (γ x) g).val 1
    have hF_inv : ∀ (u : S) (x : H) (g : G), F (u.val * x) g = F x g := fun u x g => by
      have hux : γ (u.val * x * π g) = γ (x * π g) := by
        rw [mul_assoc, hγ_inv u (x * π g)]
      have hh : hEl (u.val * x) g = hEl x g := by
        apply Subtype.ext
        change γ (u.val * x) * g * (γ (u.val * x * π g))⁻¹ = γ x * g * (γ (x * π g))⁻¹
        rw [hγ_inv u x, hux]
      simp only [F, hh, hγ_inv u x, hux]
    let a : G → Representation.coindV S.subtype τ := fun g =>
      ⟨fun x => τ (s x) (F x g), (Representation.mem_coindV _ _ _).mpr fun u x => by
        change τ (s (u.val * x)) (F (u.val * x) g) = τ u (τ (s x) (F x g))
        rw [hs_inv u x, hF_inv u x g, map_mul, mul_apply_eq_comp]⟩
    have ha_lc : IsLocallyConstant a := by
      rw [isLocallyConstant_coindV_iff]
      intro x
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g₀
      have hπ : ∀ᶠ g in nhds g₀, π g = π g₀ :=
        (IsLocallyConstant.iff_eventually_eq (f := π)).mp lc g₀
      let hConst : G → G := fun g => γ x * g * (γ (x * π g₀))⁻¹
      have hhConst_cont : Continuous hConst :=
        (continuous_const.mul continuous_id).mul continuous_const
      have hmem0 : hConst g₀ ∈ S.comap π := hh_mem x g₀
      have hopenS : IsOpen (S.comap π : Set G) := by
        have h1 : (S.comap π : Set G) = π ⁻¹' (S : Set H) := rfl
        rw [h1]
        exact lc (S : Set H)
      have ha₀_ev : ∀ᶠ g in nhds g₀,
          ∃ hg : hConst g ∈ S.comap π, a₀ ⟨hConst g, hg⟩ = a₀ (hEl x g₀) := by
        have hnhds : hConst ⁻¹' (S.comap π : Set G) ∈ nhds g₀ :=
          (hopenS.preimage hhConst_cont).mem_nhds hmem0
        have ha₀_open : IsOpen ((a₀ ⁻¹' {a₀ (hEl x g₀)}) : Set (S.comap π)) :=
          ha₀_lc {a₀ (hEl x g₀)}
        rw [isOpen_induced_iff] at ha₀_open
        obtain ⟨U, hUopen, hUeq⟩ := ha₀_open
        have hg₀U : hConst g₀ ∈ U := by
          have : hEl x g₀ ∈ Subtype.val ⁻¹' U := by
            rw [hUeq]; exact Set.mem_singleton _
          exact this
        have hUev : ∀ᶠ g in nhds g₀, hConst g ∈ U := (hUopen.preimage hhConst_cont).mem_nhds hg₀U
        exact (Filter.eventually_iff.mpr hnhds).and hUev |>.mono fun g ⟨hgS, hgU⟩ => by
          refine ⟨hgS, ?_⟩
          have : (⟨hConst g, hgS⟩ : S.comap π) ∈ Subtype.val ⁻¹' U := hgU
          rw [hUeq, Set.mem_preimage, Set.mem_singleton_iff] at this
          exact this
      have hb1_ev : ∀ᶠ g in nhds g₀,
          b (hConst g) (γ (x * π g₀)) = b (hConst g₀) (γ (x * π g₀)) := by
        have hlc1 : IsLocallyConstant (fun g => b (hConst g) (γ (x * π g₀))) :=
          hb.1.comp_continuous (hhConst_cont.prodMk continuous_const)
        exact (IsLocallyConstant.iff_eventually_eq (f := fun g => b (hConst g) (γ (x * π g₀)))).mp
          hlc1 g₀
      have hb2_ev : ∀ᶠ g in nhds g₀, b (γ x) g = b (γ x) g₀ := by
        have hlc2 : IsLocallyConstant (fun g => b (γ x) g) :=
          hb.1.comp_continuous (continuous_const.prodMk continuous_id)
        exact (IsLocallyConstant.iff_eventually_eq (f := fun g => b (γ x) g)).mp hlc2 g₀
      exact (hπ.and (ha₀_ev.and (hb1_ev.and hb2_ev))).mono fun g ⟨hπg, ⟨hgS, ha₀g⟩, hb1g, hb2g⟩ => by
        change τ (s x) (F x g) = τ (s x) (F x g₀)
        congr 1
        have hhEq : hEl x g = ⟨hConst g, hgS⟩ := by
          apply Subtype.ext
          change γ x * g * (γ (x * π g))⁻¹ = γ x * g * (γ (x * π g₀))⁻¹
          rw [hπg]
        simp only [F, hhEq, ha₀g, hπg, hb1g, hb2g]
        rfl
    refine ⟨a, ha_lc, fun g₁ g₂ => ?_⟩
    apply Subtype.ext
    funext x
    change τ (s x) (F x (g₁ * g₂)) =
      τ (s x) (F x g₁) + τ (s (x * π g₁)) (F (x * π g₁) g₂) + (b g₁ g₂).val x
    let y : H := x * π g₁
    let z : H := y * π g₂
    have hz_eq : x * π (g₁ * g₂) = z := by rw [map_mul, ← mul_assoc]
    let h₁ := hEl x g₁
    let h₂ := hEl y g₂
    have hh₁₂ : hEl x (g₁ * g₂) = h₁ * h₂ := by
      apply Subtype.ext
      change γ x * (g₁ * g₂) * (γ (x * π (g₁ * g₂)))⁻¹ =
        (γ x * g₁ * (γ y)⁻¹) * (γ y * g₂ * (γ z)⁻¹)
      rw [hz_eq]
      simp only [mul_assoc, inv_mul_cancel_left]
    have hτs : τ (s y) (F y g₂) = τ (s x) (τ (π.subgroupComap S h₁) (F y g₂)) := by
      rw [← hs_mul x g₁, map_mul, mul_apply_eq_comp]
    have hb_tx : (b g₁ g₂).val x = τ (s x) ((b g₁ g₂).val (t x)) := by
      have hm := (Representation.mem_coindV _ _ _).mp (b g₁ g₂).property (s x) (t x)
      rw [Subgroup.coe_subtype, ← hst x] at hm
      exact hm
    rw [hτs, hb_tx, ← map_add, ← map_add]
    congr 1
    have ha₀_step : a₀ (h₁ * h₂) = a₀ h₁ + τ (π.subgroupComap S h₁) (a₀ h₂) +
        (b h₁.val h₂.val).val 1 := ha₀_eq h₁ h₂
    have hA : (b h₁.val h₂.val).val 1 + (b (h₁.val * h₂.val) (γ z)).val 1 =
        τ (π.subgroupComap S h₁) ((b h₂.val (γ z)).val 1) +
        (b h₁.val (h₂.val * γ z)).val 1 := by
      have h2 := congrArg (fun v : Representation.coindV S.subtype τ => v.val 1)
        (hb.2 h₁.val h₂.val (γ z))
      change (b h₁.val h₂.val).val 1 + (b (h₁.val * h₂.val) (γ z)).val 1 =
        (b h₂.val (γ z)).val (1 * π h₁.val) + (b h₁.val (h₂.val * γ z)).val 1 at h2
      rw [one_mul] at h2
      have hm := (Representation.mem_coindV _ _ _).mp (b h₂.val (γ z)).property
        (π.subgroupComap S h₁) 1
      simp only [Subgroup.coe_subtype, mul_one] at hm
      change (b h₂.val (γ z)).val (π h₁.val) = τ (π.subgroupComap S h₁) ((b h₂.val (γ z)).val 1) at hm
      rw [hm] at h2
      exact h2
    have hB : (b h₁.val (γ y)).val 1 + (b (h₁.val * γ y) g₂).val 1 =
        τ (π.subgroupComap S h₁) ((b (γ y) g₂).val 1) + (b h₁.val (γ y * g₂)).val 1 := by
      have h2 := congrArg (fun v : Representation.coindV S.subtype τ => v.val 1)
        (hb.2 h₁.val (γ y) g₂)
      change (b h₁.val (γ y)).val 1 + (b (h₁.val * γ y) g₂).val 1 =
        (b (γ y) g₂).val (1 * π h₁.val) + (b h₁.val (γ y * g₂)).val 1 at h2
      rw [one_mul] at h2
      have hm := (Representation.mem_coindV _ _ _).mp (b (γ y) g₂).property
        (π.subgroupComap S h₁) 1
      simp only [Subgroup.coe_subtype, mul_one] at hm
      change (b (γ y) g₂).val (π h₁.val) = τ (π.subgroupComap S h₁) ((b (γ y) g₂).val 1) at hm
      rw [hm] at h2
      exact h2
    have hC : (b (γ x) g₁).val 1 + (b (γ x * g₁) g₂).val 1 =
        (b g₁ g₂).val (t x) + (b (γ x) (g₁ * g₂)).val 1 := by
      have h2 := congrArg (fun v : Representation.coindV S.subtype τ => v.val 1)
        (hb.2 (γ x) g₁ g₂)
      change (b (γ x) g₁).val 1 + (b (γ x * g₁) g₂).val 1 =
        (b g₁ g₂).val (1 * π (γ x)) + (b (γ x) (g₁ * g₂)).val 1 at h2
      rw [one_mul, hγ_pi] at h2
      exact h2
    have hprod1 : h₂.val * γ z = γ y * g₂ := by
      change γ y * g₂ * (γ z)⁻¹ * γ z = γ y * g₂
      exact inv_mul_cancel_right _ _
    have hprod2 : h₁.val * γ y = γ x * g₁ := by
      change γ x * g₁ * (γ y)⁻¹ * γ y = γ x * g₁
      exact inv_mul_cancel_right _ _
    rw [hprod1] at hA
    rw [hprod2] at hB
    simp only [F, hh₁₂, hz_eq, ha₀_step, map_sub, map_add]
    change a₀ h₁ + τ (π.subgroupComap S h₁) (a₀ h₂) + (b h₁.val h₂.val).val 1 +
        (b (h₁.val * h₂.val) (γ z)).val 1 - (b (γ x) (g₁ * g₂)).val 1 =
      a₀ h₁ + (b h₁.val (γ y)).val 1 - (b (γ x) g₁).val 1 +
        (τ (π.subgroupComap S h₁) (a₀ h₂) + τ (π.subgroupComap S h₁) ((b h₂.val (γ z)).val 1) -
          τ (π.subgroupComap S h₁) ((b (γ y) g₂).val 1)) +
        (b g₁ g₂).val (t x)
    have hsum : (b h₁.val h₂.val).val 1 + (b (h₁.val * h₂.val) (γ z)).val 1 +
        (b (γ x) g₁).val 1 + τ (π.subgroupComap S h₁) ((b (γ y) g₂).val 1) =
        (b h₁.val (γ y)).val 1 + τ (π.subgroupComap S h₁) ((b h₂.val (γ z)).val 1) +
        (b g₁ g₂).val (t x) + (b (γ x) (g₁ * g₂)).val 1 := by
      have h1 := congrArg₂ (· + ·) hA (congrArg₂ (· + ·) hB.symm hC)
      apply eq_of_sub_eq_zero
      have h0 := sub_eq_zero.mpr h1
      rw [← h0]
      abel
    apply eq_of_sub_eq_zero
    have hzero : (b h₁.val h₂.val).val 1 + (b (h₁.val * h₂.val) (γ z)).val 1 +
        (b (γ x) g₁).val 1 + τ (π.subgroupComap S h₁) ((b (γ y) g₂).val 1) -
        ((b h₁.val (γ y)).val 1 + τ (π.subgroupComap S h₁) ((b h₂.val (γ z)).val 1) +
        (b g₁ g₂).val (t x) + (b (γ x) (g₁ * g₂)).val 1) = 0 := sub_eq_zero.mpr hsum
    rw [← hzero]
    abel

theorem correct {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    (φ : D →* G) (ct : Continuous φ) (sur : Function.Surjective (π.comp φ))
    (lc : IsLocallyConstant π)
    (a : D → Representation.coindV S.subtype τ)
    (ha : OneClass (π.comp φ) (Representation.coind S.subtype τ) a) :
    let u := fun h : S.comap (π.comp φ) => (a h.val).val 1
    let r := fun h : S.comap (π.comp φ) => (⟨φ h.val, h.property⟩ : S.comap π)
    OneClass ((π.comp φ).subgroupComap S) τ u ∧
      ((∃ c, OneClass π (Representation.coind S.subtype τ) c ∧ ∀ g, c (φ g) = a g) ↔
       (∃ v, OneClass (π.subgroupComap S) τ v ∧
          ∃ w : W, ∀ h, v (r h) = u h + τ ((π.comp φ).subgroupComap S h) w - w)) := by
  classical
  have _ := ct
  intro u r
  have hu_one : OneClass ((π.comp φ).subgroupComap S) τ u := by
    refine ⟨IsLocallyConstant.comp (ha.1.comp_continuous continuous_subtype_val) fun v => v.val 1,
      fun g h => ?_⟩
    have heq := congrArg (fun v : Representation.coindV S.subtype τ => v.val 1) (ha.2 g.val h.val)
    change (a (g.val * h.val)).val 1 = (a g.val).val 1 + (a h.val).val (1 * π (φ g.val)) at heq
    rw [one_mul] at heq
    have hm := (Representation.mem_coindV _ _ _).mp (a h.val).property
      ((π.comp φ).subgroupComap S g) 1
    simp only [Subgroup.coe_subtype, mul_one] at hm
    change (a h.val).val (π (φ g.val)) = τ ((π.comp φ).subgroupComap S g) ((a h.val).val 1) at hm
    rw [hm] at heq
    exact heq
  refine ⟨hu_one, ?_⟩
  constructor
  · rintro ⟨c, ⟨hc_lc, hc_eq⟩, hcf⟩
    refine ⟨fun g : S.comap π => (c g.val).val 1, ⟨?_, ?_⟩, 0, fun h => ?_⟩
    · exact IsLocallyConstant.comp (hc_lc.comp_continuous continuous_subtype_val) fun v => v.val 1
    · intro g h
      have heq := congrArg (fun v : Representation.coindV S.subtype τ => v.val 1) (hc_eq g.val h.val)
      change (c (g.val * h.val)).val 1 = (c g.val).val 1 + (c h.val).val (1 * π g.val) at heq
      rw [one_mul] at heq
      have hm := (Representation.mem_coindV _ _ _).mp (c h.val).property (π.subgroupComap S g) 1
      simp only [Subgroup.coe_subtype, mul_one] at hm
      change (c h.val).val (π g.val) = τ (π.subgroupComap S g) ((c h.val).val 1) at hm
      rw [hm] at heq
      exact heq
    · simp only [map_zero, add_zero, sub_zero, r, u, hcf]
  · rintro ⟨v, ⟨hv_lc, hv_eq⟩, w, hvw⟩
    let v' : S.comap π → W := fun g => v g - τ (π.subgroupComap S g) w + w
    have hv'_lc : IsLocallyConstant v' := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g₀
      have hv_ev := (IsLocallyConstant.iff_eventually_eq (f := v)).mp hv_lc g₀
      have hπ_ev := (IsLocallyConstant.iff_eventually_eq
        (f := fun g : S.comap π => π g.val)).mp
        (lc.comp_continuous continuous_subtype_val) g₀
      exact (hv_ev.and hπ_ev).mono fun g ⟨hvg, hπg⟩ => by
        have hsub : π.subgroupComap S g = π.subgroupComap S g₀ := Subtype.ext hπg
        simp only [v', hvg, hsub]
    have hv'_eq : ∀ g h : S.comap π, v' (g * h) = v' g + τ (π.subgroupComap S g) (v' h) := by
      intro g h
      simp only [v', hv_eq g h, map_add, map_sub, ← mul_apply_eq_comp, ← map_mul]
      abel
    have hv'_r : ∀ h : S.comap (π.comp φ), v' (r h) = u h := fun h => by
      have hsub : π.subgroupComap S (r h) = (π.comp φ).subgroupComap S h := rfl
      simp only [v', hvw h, hsub]
      abel
    obtain ⟨s, t, hst, ht_inv, hs_inv⟩ := exists_rightCoset_decomp S
    have hγ_ex : ∀ x : H, ∃ d : D, π (φ d) = t x := fun x => sur (t x)
    choose γ₀ hγ₀ using hγ_ex
    let γ : H → D := fun x => γ₀ (t x)
    have hγ_pi : ∀ x : H, π (φ (γ x)) = t x := fun x => by
      have h1 : t (t x) = t x := by
        have h2 := ht_inv (s x) (t x)
        rw [← hst x] at h2
        exact h2.symm
      rw [hγ₀ (t x), h1]
    have hγ_inv : ∀ (q : S) (x : H), γ (q.val * x) = γ x := fun q x => by
      simp only [γ, ht_inv q x]
    have hprod_coset : ∀ (x : H) (g : G),
        (s x).val⁻¹ * (s (x * π g)).val = t x * π g * (t (x * π g))⁻¹ := fun x g => by
      have h1 : (s x).val * (t x * π g) = (s (x * π g)).val * t (x * π g) := by
        rw [← mul_assoc, ← hst x, ← hst (x * π g)]
      calc (s x).val⁻¹ * (s (x * π g)).val
          = (s x).val⁻¹ * ((s (x * π g)).val * t (x * π g)) * (t (x * π g))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel_right]
        _ = (s x).val⁻¹ * ((s x).val * (t x * π g)) * (t (x * π g))⁻¹ := by rw [h1]
        _ = t x * π g * (t (x * π g))⁻¹ := by rw [inv_mul_cancel_left]
    have hh_mem : ∀ (x : H) (g : G), φ (γ x) * g * (φ (γ (x * π g)))⁻¹ ∈ S.comap π := fun x g => by
      change π (φ (γ x) * g * (φ (γ (x * π g)))⁻¹) ∈ S
      rw [map_mul, map_mul, map_inv, hγ_pi, hγ_pi, ← hprod_coset x g]
      exact S.mul_mem (S.inv_mem (s x).property) (s (x * π g)).property
    let hEl (x : H) (g : G) : S.comap π := ⟨φ (γ x) * g * (φ (γ (x * π g)))⁻¹, hh_mem x g⟩
    have hs_mul : ∀ (x : H) (g : G), s x * π.subgroupComap S (hEl x g) = s (x * π g) := by
      intro x g
      apply Subtype.ext
      change (s x).val * π (φ (γ x) * g * (φ (γ (x * π g)))⁻¹) = (s (x * π g)).val
      rw [map_mul, map_mul, map_inv, hγ_pi, hγ_pi, ← hprod_coset x g, mul_inv_cancel_left]
    let F (x : H) (g : G) : W :=
      v' (hEl x g) + τ (π.subgroupComap S (hEl x g)) ((a (γ (x * π g))).val 1) - (a (γ x)).val 1
    have hF_inv : ∀ (q : S) (x : H) (g : G), F (q.val * x) g = F x g := fun q x g => by
      have hqx : γ (q.val * x * π g) = γ (x * π g) := by
        rw [mul_assoc, hγ_inv q (x * π g)]
      have hh : hEl (q.val * x) g = hEl x g := by
        apply Subtype.ext
        change φ (γ (q.val * x)) * g * (φ (γ (q.val * x * π g)))⁻¹ =
          φ (γ x) * g * (φ (γ (x * π g)))⁻¹
        rw [hγ_inv q x, hqx]
      simp only [F, hh, hγ_inv q x, hqx]
    let c : G → Representation.coindV S.subtype τ := fun g =>
      ⟨fun x => τ (s x) (F x g), (Representation.mem_coindV _ _ _).mpr fun q x => by
        change τ (s (q.val * x)) (F (q.val * x) g) = τ q (τ (s x) (F x g))
        rw [hs_inv q x, hF_inv q x g, map_mul, mul_apply_eq_comp]⟩
    have hc_lc : IsLocallyConstant c := by
      rw [isLocallyConstant_coindV_iff]
      intro x
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g₀
      have hπ : ∀ᶠ g in nhds g₀, π g = π g₀ :=
        (IsLocallyConstant.iff_eventually_eq (f := π)).mp lc g₀
      let hConst : G → G := fun g => φ (γ x) * g * (φ (γ (x * π g₀)))⁻¹
      have hhConst_cont : Continuous hConst :=
        (continuous_const.mul continuous_id).mul continuous_const
      have hopenS : IsOpen (S.comap π : Set G) := by
        have h1 : (S.comap π : Set G) = π ⁻¹' (S : Set H) := rfl
        rw [h1]
        exact lc (S : Set H)
      have hv'_ev : ∀ᶠ g in nhds g₀,
          ∃ hg : hConst g ∈ S.comap π, v' ⟨hConst g, hg⟩ = v' (hEl x g₀) := by
        have hnhds : hConst ⁻¹' (S.comap π : Set G) ∈ nhds g₀ :=
          (hopenS.preimage hhConst_cont).mem_nhds (hh_mem x g₀)
        have hv'_open : IsOpen ((v' ⁻¹' {v' (hEl x g₀)}) : Set (S.comap π)) :=
          hv'_lc {v' (hEl x g₀)}
        rw [isOpen_induced_iff] at hv'_open
        obtain ⟨U, hUopen, hUeq⟩ := hv'_open
        have hg₀U : hConst g₀ ∈ U := by
          have : hEl x g₀ ∈ Subtype.val ⁻¹' U := by
            rw [hUeq]; exact Set.mem_singleton _
          exact this
        have hUev : ∀ᶠ g in nhds g₀, hConst g ∈ U := (hUopen.preimage hhConst_cont).mem_nhds hg₀U
        exact (Filter.eventually_iff.mpr hnhds).and hUev |>.mono fun g ⟨hgS, hgU⟩ => by
          refine ⟨hgS, ?_⟩
          have : (⟨hConst g, hgS⟩ : S.comap π) ∈ Subtype.val ⁻¹' U := hgU
          rw [hUeq, Set.mem_preimage, Set.mem_singleton_iff] at this
          exact this
      exact (hπ.and hv'_ev).mono fun g ⟨hπg, ⟨hgS, hv'g⟩⟩ => by
        change τ (s x) (F x g) = τ (s x) (F x g₀)
        congr 1
        have hhEq : hEl x g = ⟨hConst g, hgS⟩ := by
          apply Subtype.ext
          change φ (γ x) * g * (φ (γ (x * π g)))⁻¹ = φ (γ x) * g * (φ (γ (x * π g₀)))⁻¹
          rw [hπg]
        have hπh : π.subgroupComap S (hEl x g) = π.subgroupComap S (hEl x g₀) := by
          apply Subtype.ext
          change π (φ (γ x) * g * (φ (γ (x * π g)))⁻¹) =
            π (φ (γ x) * g₀ * (φ (γ (x * π g₀)))⁻¹)
          simp only [map_mul, map_inv, hπg]
        simp only [F, hhEq, hv'g, hπg]
        rw [← hhEq, hπh]
    have hc_eq : ∀ g₁ g₂, c (g₁ * g₂) = c g₁ + Representation.coind S.subtype τ (π g₁) (c g₂) := by
      intro g₁ g₂
      apply Subtype.ext
      funext x
      change τ (s x) (F x (g₁ * g₂)) = τ (s x) (F x g₁) + τ (s (x * π g₁)) (F (x * π g₁) g₂)
      let y : H := x * π g₁
      let z : H := y * π g₂
      have hz_eq : x * π (g₁ * g₂) = z := by rw [map_mul, ← mul_assoc]
      let h₁ := hEl x g₁
      let h₂ := hEl y g₂
      have hh₁₂ : hEl x (g₁ * g₂) = h₁ * h₂ := by
        apply Subtype.ext
        change φ (γ x) * (g₁ * g₂) * (φ (γ (x * π (g₁ * g₂))))⁻¹ =
          (φ (γ x) * g₁ * (φ (γ y))⁻¹) * (φ (γ y) * g₂ * (φ (γ z))⁻¹)
        rw [hz_eq]
        simp only [mul_assoc, inv_mul_cancel_left]
      have hτs : τ (s y) (F y g₂) = τ (s x) (τ (π.subgroupComap S h₁) (F y g₂)) := by
        rw [← hs_mul x g₁, map_mul, mul_apply_eq_comp]
      rw [hτs, ← map_add]
      congr 1
      change v' (hEl x (g₁ * g₂)) +
          τ (π.subgroupComap S (hEl x (g₁ * g₂))) ((a (γ (x * π (g₁ * g₂)))).val 1) -
          (a (γ x)).val 1 =
        (v' h₁ + τ (π.subgroupComap S h₁) ((a (γ y)).val 1) - (a (γ x)).val 1) +
        τ (π.subgroupComap S h₁)
          (v' h₂ + τ (π.subgroupComap S h₂) ((a (γ z)).val 1) - (a (γ y)).val 1)
      rw [hh₁₂, hz_eq, hv'_eq h₁ h₂, map_mul, map_mul, mul_apply_eq_comp]
      simp only [map_add, map_sub]
      abel
    have hcf : ∀ d : D, c (φ d) = a d := by
      intro d
      apply Subtype.ext
      funext x
      change τ (s x) (F x (φ d)) = (a d).val x
      have ha_tx : (a d).val x = τ (s x) ((a d).val (t x)) := by
        have hm := (Representation.mem_coindV _ _ _).mp (a d).property (s x) (t x)
        rw [Subgroup.coe_subtype, ← hst x] at hm
        exact hm
      rw [ha_tx]
      congr 1
      let y : H := x * π (φ d)
      have hφd₁ : φ (γ x * d * (γ y)⁻¹) = φ (γ x) * φ d * (φ (γ y))⁻¹ := by
        rw [map_mul, map_mul, map_inv]
      let d₁ : S.comap (π.comp φ) :=
        ⟨γ x * d * (γ y)⁻¹, by
          change π (φ (γ x * d * (γ y)⁻¹)) ∈ S
          rw [hφd₁]
          exact hh_mem x (φ d)⟩
      have hrd₁ : r d₁ = hEl x (φ d) := Subtype.ext hφd₁
      have h1 : (a (γ x * d)).val 1 = (a (γ x)).val 1 + (a d).val (t x) := by
        have heq := congrArg (fun v : Representation.coindV S.subtype τ => v.val 1) (ha.2 (γ x) d)
        change (a (γ x * d)).val 1 = (a (γ x)).val 1 + (a d).val (1 * π (φ (γ x))) at heq
        rw [one_mul, hγ_pi] at heq
        exact heq
      have h2 : (a (γ x * d)).val 1 =
          u d₁ + τ (π.subgroupComap S (hEl x (φ d))) ((a (γ y)).val 1) := by
        have hmul : d₁.val * γ y = γ x * d := by
          change γ x * d * (γ y)⁻¹ * γ y = γ x * d
          exact inv_mul_cancel_right _ _
        have heq := congrArg (fun v : Representation.coindV S.subtype τ => v.val 1)
          (ha.2 d₁.val (γ y))
        rw [hmul] at heq
        change (a (γ x * d)).val 1 =
          (a d₁.val).val 1 + (a (γ y)).val (1 * π (φ d₁.val)) at heq
        rw [one_mul] at heq
        have hpi : π (φ d₁.val) = (π.subgroupComap S (hEl x (φ d))).val := by
          change π (φ (γ x * d * (γ y)⁻¹)) = π (φ (γ x) * φ d * (φ (γ y))⁻¹)
          rw [hφd₁]
        rw [hpi] at heq
        have hm := (Representation.mem_coindV _ _ _).mp (a (γ y)).property
          (π.subgroupComap S (hEl x (φ d))) 1
        simp only [Subgroup.coe_subtype, mul_one] at hm
        rw [hm] at heq
        exact heq
      simp only [F, ← hrd₁, hv'_r d₁]
      change u d₁ + τ (π.subgroupComap S (r d₁)) ((a (γ y)).val 1) - (a (γ x)).val 1 =
        (a d).val (t x)
      rw [hrd₁, ← h2, h1, add_sub_cancel_left]
    exact ⟨c, ⟨hc_lc, hc_eq⟩, hcf⟩

end Liuxiv.VerticalShapiro
