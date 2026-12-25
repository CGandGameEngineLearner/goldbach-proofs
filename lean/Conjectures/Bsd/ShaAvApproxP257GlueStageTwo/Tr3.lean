import Mathlib
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Tr1
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.AdelicN
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Budget

/-!
Sampling orbit points and transporting local differents, for platform actions.

Port of OAI `ShaAV/Seed/Ram/Sampling` and `ShaAV/Seed/Auxiliary/Pads`
(`localDiff_congr`, `localDiff_transport`).
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Tr

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Adelic
open Module Real

namespace Auxiliary

/-- The local different depends only on the absolute value. -/
theorem localDiff_congr (K : Amb) [NumberField K] {p : Nat.Primes} (e d : Pad p)
    (h : letI : Fact p.val.Prime := ⟨p.property⟩
      ∀ x, ‖e x‖ = ‖d x‖) :
    localDiff K e = localDiff K d := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  let σ := e.symm.trans d
  have hσ (x) : ‖σ x‖ = ‖x‖ := by
    rw [RingEquiv.trans_apply, ← h, RingEquiv.apply_symm_apply]
  let τ : FinEmb K p ≃ FinEmb K p :=
    { toFun := fun v => σ.toRingHom.comp v
      invFun := fun v => σ.symm.toRingHom.comp v
      left_inv := fun _ => RingHom.ext fun _ => σ.symm_apply_apply _
      right_inv := fun _ => RingHom.ext fun _ => σ.apply_symm_apply _ }
  have hd : padRes K d = τ (padRes K e) :=
    RingHom.ext fun x => congrArg d (e.symm_apply_apply (x : ℂ)).symm
  unfold localDiff localDiffAt
  simp only [finsum_eq_sum_of_fintype, hd]
  refine Fintype.sum_equiv τ _ _ fun v => ?_
  unfold padContact
  congr 2
  apply iSup_congr
  intro x
  change ‖padRes K e x - v x‖ = ‖σ _ - σ _‖
  rw [← map_sub, hσ]

/-- Transport under change of conjugate point or pad representative. -/
theorem localDiff_transport (K : Amb) [NumberField K] {p : Nat.Primes}
    {g : AutC} {e d : Pad p} (h : PadIso e d g) :
    localDiff (K.map g.toRingHom.toRatAlgHom) d = localDiff K e := by
  haveI := padsP
  exact (Pads.localDiff_map _ _ _).trans (localDiff_congr _ _ _ h)

end Auxiliary

namespace Action

variable {F K : Amb} {α : Type*} (A : SAV.Action F α) {x : α} {p : Nat.Primes}

variable [NumberField F]

theorem field_act_le (hx : A.Smooth x) (g : fixer F) (hg : Fixes g.val K) :
    ActionH.field A K (A.act g x) ≤ (ActionH.field A K x).map g.val.toRingHom.toRatAlgHom :=
  Defined.field_le (Defined.act (Smooth.defined_field hx K) g)
    (fun z hz => ⟨z, base_le_field A K x hz, (show Fixes g.val F from g.property) z hz⟩)
    (fun z hz => ⟨z, le_field A K x hz, hg z hz⟩)

variable {A}

theorem Smooth.field_act (hx : A.Smooth x) (g : fixer F) (hg : Fixes g.val K) :
    ActionH.field A K (A.act g x) =
      (ActionH.field A K x).map g.val.toRingHom.toRatAlgHom := by
  refine le_antisymm (field_act_le A hx g hg) ?_
  rintro _ ⟨z, hz, rfl⟩
  have h := field_act_le A (Smooth.act hx g) g⁻¹ (Fixes.inv hg)
  rw [act_inv_act] at h
  obtain ⟨w, hw, he⟩ := h hz
  change g.val.symm w = z at he
  change g.val z ∈ _
  rwa [← he, g.val.apply_symm_apply]

variable [NumberField K]

theorem diff_transport {L : Amb} [NumberField L] {g : AutC} {e d : Pad p}
    (hi : PadIso e d g) (he : L = K.map g.toRingHom.toRatAlgHom) :
    localDiff L d = localDiff K e := by
  subst L
  exact Auxiliary.localDiff_transport K hi

theorem exists_rep_localDiff (hK : F ≤ K) (hx : A.Smooth x)
    [NumberField (ActionH.field A K x)] (e : Pad p) :
    ∃ (d : Pad p) (y : α) (_ : NumberField (ActionH.field A K y)),
      IsRep K d ∧ y ∈ ActionH.orbit A K x ∧
      localDiff (ActionH.field A K y) d = localDiff (ActionH.field A K x) e ∧
      localDiff K d = localDiff K e := by
  obtain ⟨d, hd, g, hg, hi⟩ := toRep K e
  let t : fixer F := ⟨g, Fixes.mono hg hK⟩
  have := Smooth.numberField_field (Smooth.act hx t) K
  exact ⟨d, A.act t x, this, hd, ⟨t, hg, rfl⟩,
    diff_transport hi (Smooth.field_act hx t hg),
    diff_transport hi (Adelic.Fixes.map_eq hg).symm⟩

theorem unram_of_rep (hK : F ≤ K) (hx : A.Smooth x)
    [NumberField (ActionH.field A K x)] (hunram : Unram K p)
    (hall : ∀ e : Pad p, IsRep K e → ∀ y ∈ ActionH.orbit A K x,
      ∀ g : fixer F, g.val ∈ inertia e → A.act g y = y) :
    Unram (ActionH.field A K x) p := by
  haveI := padsP
  refine Pads.unram_iff.mpr fun e => ?_
  obtain ⟨d, y, _, hd, hy, he, _⟩ := exists_rep_localDiff hK hx e
  have hsm : A.Smooth y := by
    obtain ⟨g, _, rfl⟩ := hy
    exact Smooth.act hx g
  rw [← he]
  refine Pads.localDiff_eq.mpr fun g hg => ?_
  have hu := Approx.Pads.unram_iff_inertia.mp hunram d g hg
  exact (Smooth.fixes_field_iff hsm ⟨g, Fixes.mono hu hK⟩).mpr ⟨hu, hall d hd y hy _ hg⟩

/-- A frequency bound on orbit points for each representative implies
a frequency bound under embeddings of the field of the point itself. -/
theorem often (hK : F ≤ K) (hx : A.Smooth x)
    [NumberField (ActionH.field A K x)] (P : Pad p → α → Prop) {r : ℝ}
    (htransport : ∀ e d (g : fixer F), Fixes g.val K → PadIso e d g.val →
      ∀ y, P e y → P d (A.act g y))
    (hfreq : ∀ e, IsRep K e → r * (ActionH.orbit A K x).ncard ≤
      ({y ∈ ActionH.orbit A K x | P e y}).ncard) :
    SAV.Often (ActionH.field A K x) r (fun e => P e x) := by
  classical
  letI := (Smooth.finite_orbit hx K).fintype
  haveI : Nonempty (ActionH.orbit A K x) := ⟨⟨x, self_mem_orbit A K x⟩⟩
  have back (e : Pad p) (g : fixer F) (hg : Fixes g.val K)
      (y : α) (hy : P e (A.act g y)) : P (g.val.trans e) y := by
    have hi : PadIso (g.val.trans e) e g.val := fun _ => rfl
    have := htransport _ _ g⁻¹ (Fixes.inv hg) hi.inv _ hy
    rwa [act_inv_act] at this
  choose σ hσ hσ' using fun y : ActionH.orbit A K x => (mem_orbit A).mp y.property
  refine often_cover ?_ (fun y => (σ y).val) ?_
  · intro e g hg he
    have h := Fixes.mono hg (le_field A K x)
    let t : fixer F := ⟨g, Fixes.mono h hK⟩
    apply back e t h x
    rwa [Smooth.defined_field hx K t hg]
  intro e
  obtain ⟨d, hd, g, hg, hi⟩ := toRep K e
  let t : fixer F := ⟨g, Fixes.mono hg hK⟩
  let S := {y ∈ ActionH.orbit A K x | P d y}
  letI := ((Smooth.finite_orbit hx K).subset (show S ⊆ _ from fun _ h => h.1)).fintype
  let j : S ↪ ActionH.orbit A K x :=
    { toFun := fun y => ⟨A.act t⁻¹ y, act_mem_orbit A _ (Fixes.inv hg) y.property.1⟩
      inj' := fun _ _ h => Subtype.ext (act_injective A t⁻¹ (congrArg Subtype.val h)) }
  refine ⟨Finset.univ.map j, ?_, fun y hy => ?_⟩
  · rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact hfreq d hd
  · apply back _ _ (hσ y)
    rw [hσ']
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hy
    exact htransport _ _ t⁻¹ (Fixes.inv hg) hi.inv _ z.property.2

end Action

end Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Tr
