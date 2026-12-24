import Conjectures.Bsd.ClosureC08Persistence.Audit

/-!
Unconditional proof of `Conjectures.Bsd.RadcomC08Spine.Persistence`
(`L-bsd-closure-c08-persistence`).
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
OAI/NumberTheory/BSD/RADCOM/C08/Persist/Proof.lean and
OAI/NumberTheory/BSD/RADCOM/C08/Core/Rotor.lean.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureC08PersistenceAux

open Filter Set Topology MeasureTheory
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomC08Spine

section RotorLaw
variable [EvalTheory] {W : Coh} [W.Here] {P : GoodSet} {G : QGroup}

lemma rotor_law {R : Rotation (Coh.evalBase W P) G} (h : R.Haar) : (rotor R).Law where
  haar := h
  extended p := W.extended (some p.val)
  weight p := W.place_weight (some p.val)
  coprime _ _ hne := W.coprime (fun e => hne (Subtype.ext (Option.some.inj e)))
  local_eval _ ω _ := Coh.Place.Ev.local_full ω
  measurable _ _ U _ _ := (Coh.Place.continuous_len _ U).measurable
  integral _ _ U hl hu := ((W.place _).integral_len hl hu).trans (by
    change W.charge U / (W.place _).weight = _
    rw [W.place_weight, div_one])
  eval_mul _ ω _ _ _ ha hb hu := len_bundle_mul_cut ω ha hb hu
  eval_spec _ ω _ _ _ hx hh := Coh.Place.Ev.len_spec ω hh ((W.extended _).dom hx.toHost)
  eval_spec_mul _ ω _ _ _ _ _ hx hh hb hu :=
    Coh.Place.Ev.len_spec_mul ω hh ((W.extended _).dom hx.toHost) hb hu

end RotorLaw

section StrongFamily
variable [EvalTheory] {W V : Coh} [W.Here] [V.Here] {G : QGroup}
variable (F : Coh.Strong W V) [F.toMap.Here] {P : GoodSet} {R : Rotation (Coh.evalBase W P) G}

def restrictGerm (g : Germ (R.push F)) : Germ R where
  u := g.u.map fun i : ℝ × (Coh.evalBase V P).Site => (i.1, mapSite F.toMap i.2)
  z := g.z
  time := tendsto_map'_iff.mpr g.time
  tendsto := tendsto_map'_iff.mpr g.tendsto
  avoid A h := by
    rw [Ultrafilter.map_map] at h
    apply g.avoid (fun n => mapSite F.toMap ⁻¹' A n)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) (fun n => (map_measurePreserving_site F.toMap).measure_preimage_le _)

lemma leak_eq (g : Germ (R.push F)) {b : ℝ} (hb : 0 < b)
    {A : W.C.Ob} {x y : ℝ → W.G.Cut}
    (hx : ∀ n, W.Host A (x n)) (hy : ∀ n, W.Host A (y n)) :
    (rotor (R.push F)).leak g b (F.c.ob A) (fun n => F.g.cut (x n)) (fun n => F.g.cut (y n)) =
      (rotor R).leak (restrictGerm F g) b A x y := by
  unfold Rotor.leak limUnder
  simp only [restrictGerm, Ultrafilter.coe_map, Filter.map_map]
  refine congrArg (fun f => (Filter.map f g.u.toFilter).lim) (funext ?_)
  rintro ⟨n, p, ω⟩
  refine congrArg (· / pWeight p.val) ?_
  let r : RP := some p.val
  let h : ℝ := b * pWeight p.val
  have hh : 0 ≤ h := (mul_pos hb (pWeight_pos _)).le
  change (ω : (V.place r).Ev).len.gap
      ((V.place r).spec h (F.c.ob A) (F.g.cut (x n)))
      ((V.place r).spec h (F.c.ob A) (F.g.cut (y n))) =
    (F.toMap.eval r ω).len.gap ((W.place r).spec h A (x n)) ((W.place r).spec h A (y n))
  have u : (W.place r).spec h A (x n) ≤ ((W.place r).red h A).full :=
    (W.extended r).spec_le hh (hx n)
  have v : (W.place r).spec h A (y n) ≤ ((W.place r).red h A).full :=
    (W.extended r).spec_le hh (hy n)
  have l : (W.place r).Local ((W.place r).red h A) := local_red (W.place r) hh A
  rw [← (F.toMap.place r).spec hh (hx n), ← (F.toMap.place r).spec hh (hy n),
    LocLen.gap, LocLen.gap, ← cut_infT F.c u v,
    F.toMap.len_eval r ω l u, F.toMap.len_eval r ω l (inf_le_left.trans u)]

lemma miss_eq (g : Germ (R.push F)) {b : ℝ} (hb : 0 < b)
    {A : W.C.Ob} {x y : ℝ → W.G.Cut}
    (hx : ∀ n, W.Host A (x n)) (hy : ∀ n, W.Host A (y n)) :
    (rotor (R.push F)).miss g b (F.c.ob A) (fun n => F.g.cut (x n)) (fun n => F.g.cut (y n)) =
      (rotor R).miss (restrictGerm F g) b A x y :=
  congrArg₂ (· + ·) (leak_eq F g hb hx hy) (leak_eq F g hb hy hx)

lemma family {A : W.C.Ob} {x : Z G → W.G.Cut} (h : (rotor R).Family A x) :
    (rotor (R.push F)).Family (F.c.ob A) (fun z => F.g.cut (x z)) where
  neutral := strong_neutral F h.neutral
  visible z := map_visible F.toMap (h.visible z)
  continuous := by
    rw [Metric.continuous_iff]
    intro z ε hε
    obtain ⟨δ, hδ, hb⟩ := Metric.continuous_iff.mp h.continuous z ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩
    rw [map_dist_cut F.toMap (h.visible y).le (h.visible z).le]
    exact hb y hy
  cheap u := by
    have hn := strong_neutral F h.neutral
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.cheap u)
      (fun n => neutral_chargeDist_nonneg hn _) (fun n => ?_)
    refine neutral_le_chargeDist h.neutral fun Y hy => ?_
    rw [← map_dist_cut F.toMap (h.visible _).le hy.le, ← map_deg F.toMap hy]
    exact neutral_chargeDist_le hn _ (map_reg F.toMap hy)
  matching ε hε := by
    obtain ⟨δ, hδ, m⟩ := h.matching ε hε
    refine ⟨δ, hδ, fun g z b hb h' => ?_⟩
    rw [miss_eq F g hb (fun _ => (h.visible z).toHost)
      (fun n => (h.visible (z * g.z⁻¹ * Z.tau (-n))).toHost)]
    exact m (restrictGerm F g) z b hb h'

end StrongFamily

end Conjectures.Bsd.ClosureC08PersistenceAux

/-- Unconditional proof of `Conjectures.Bsd.RadcomC08Spine.Persistence`. -/
theorem Conjectures.Bsd.ClosureC08Persistence :
    Conjectures.Bsd.RadcomC08Spine.Persistence := by
  refine ⟨fun {_ _ _ _ _} F {_ _ _} R S _ hs compat => ?_⟩
  haveI : (Conjectures.Bsd.RadcomC08Spine.rotor S).Law :=
    Conjectures.Bsd.ClosureC08PersistenceAux.rotor_law hs
  have heq : S = R.push F := by
    cases S
    dsimp [Conjectures.Bsd.SeedC07.Rotation.push]
    congr 1
    exact funext fun p => funext (compat p)
  subst S
  have horb : ∀ {A x}, (Conjectures.Bsd.RadcomC08Spine.rotor R).action.Orbit A x →
      (Conjectures.Bsd.RadcomC08Spine.rotor (R.push F)).action.Orbit (F.c.ob A)
        (fun z => F.g.cut (x z)) :=
    fun h => Conjectures.Bsd.ClosureC08PersistenceAux.family F h
  refine ⟨fun h => horb h, fun hx => ?_, fun hx => ?_, fun hx z => ?_⟩
  · obtain ⟨x, hox, hx1⟩ := hx.hasOrbit
    exact ⟨⟨fun z => F.g.cut (x z), horb hox, congrArg F.g.cut hx1⟩⟩
  · obtain ⟨x, hox, hx1⟩ := hx.core.hasOrbit
    exact ⟨⟨⟨fun z => F.g.cut (x z), horb hox, congrArg F.g.cut hx1⟩⟩,
      Conjectures.Bsd.ClosureC08PersistenceAux.map_reg F.toMap hx.reg⟩
  · have htrR : (Conjectures.Bsd.RadcomC08Spine.rotor R).action.Orbit _
        ((Conjectures.Bsd.RadcomC08Spine.rotor R).action.tr _ _) ∧
        (Conjectures.Bsd.RadcomC08Spine.rotor R).action.tr _ _ 1 = _ :=
      Classical.epsilon_spec hx.hasOrbit
    have htrS : (Conjectures.Bsd.RadcomC08Spine.rotor (R.push F)).action.Orbit _
        ((Conjectures.Bsd.RadcomC08Spine.rotor (R.push F)).action.tr _ _) ∧
        (Conjectures.Bsd.RadcomC08Spine.rotor (R.push F)).action.tr _ _ 1 = _ :=
      Classical.epsilon_spec
        (p := fun y => (Conjectures.Bsd.RadcomC08Spine.rotor (R.push F)).action.Orbit _ y ∧ y 1 = _)
        ⟨fun z => F.g.cut _, horb htrR.1, congrArg F.g.cut htrR.2⟩
    exact congrFun (Conjectures.Bsd.ClosureC08PersistenceAux.r_family_unique
      htrS.1 (horb htrR.1) (htrS.2.trans (congrArg F.g.cut htrR.2).symm)) z
