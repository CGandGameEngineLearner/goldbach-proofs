import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book062
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Scenario
open Finset
open scoped Classical
variable {F N A : Type} [Field F] {a : Design} {x y : Wire}
  (w : Scenario F N A a x y) (j : Fin a.waves)

def leader (v u : w.V) : Prop :=
  w.π.mark u = (finProdFinEquiv.symm j).1 ∧ w.atlas.near (a.U + 1) u v

def loc (v : w.V) := if h : ∃ u, w.leader j v u then h.choose else v

theorem loc_of_leader {v u : w.V} (h : w.leader j v u) : w.loc j v = u := by
  have he : ∃ u, w.leader j v u := ⟨u, h⟩
  rw [loc, dite_eq_left he]
  exact w.π.injective_at (by omega) he.choose_spec.2.symm h.2.symm (he.choose_spec.1.trans h.1.symm)

theorem loc_near (v : w.V) : w.atlas.near (a.U + 1) (w.loc j v) v := by
  unfold loc
  split
  · rename_i h
    exact h.choose_spec.2
  · exact .refl _ _ _

structure Balanced (s : w.At j.val) (q : w.At (j.val + 1)) : Prop where
  energy : ∀ i, (∑ v ∈ univ.filter (fun v => w.loc j v = i), q.stage.energyCre a.chart a.H a.g v) ≤
    ∑ v ∈ univ.filter (fun v => w.loc j v = i), s.stage.energyCre a.chart a.H a.g v
  time : ∀ i, (∑ v ∈ univ.filter (fun v => w.loc j v = i), q.stage.timeCre a.chart a.H a.U v) ≤
    ∑ v ∈ univ.filter (fun v => w.loc j v = i), s.stage.timeCre a.chart a.H a.U v
  outside : ∀ v, (¬ ∃ u, w.leader j v u) →
    q.stage.energyCre a.chart a.H a.g v = s.stage.energyCre a.chart a.H a.g v ∧
    q.stage.timeCre a.chart a.H a.U v = s.stage.timeCre a.chart a.H a.U v

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Scenario
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere
open Surface.Local Finset Coloring
open scoped Classical

namespace Geometry.Credits

variable {I : Type} [Fintype I] {g ℓ D : ℕ} {a : Design}

def part (color : I → Fin a.R) (center : I) (j : Fin a.waves) : Finset I :=
  univ.filter fun i => color center = (finProdFinEquiv.symm j).1 ∨
    (i = center ∧ ∀ t, color t ≠ (finProdFinEquiv.symm j).1)

def localCheck (color : I → Fin a.R) (center : I)
    (z : I → Credits g ℓ D a.waves) (E M : ℕ) : Prop :=
  ((z center).power 0 ≤ E ∧ (z center).time 0 ≤ M) ∧
  ∀ j : Fin a.waves,
    (∑ i ∈ part color center j, (z i).power j.succ) ≤ ∑ i ∈ part color center j, ((z i).power j.castSucc + 1) ∧
    (∑ i ∈ part color center j, (z i).time j.succ) ≤ ∑ i ∈ part color center j, (z i).time j.castSucc

end Geometry.Credits

namespace Surface.Local.Scenario
open Geometry

variable {F N A : Type} [Field F] {a : Design} {x y : Wire}
  (w : Scenario F N A a x y) (v : w.V) {g ℓ D : ℕ}

abbrev Ball := ↥(w.atlas.ball (a.U + 1) v)

def central : w.Ball v := ⟨v, mem_filter_univ _ |>.mpr (.refl _ _ _)⟩

theorem card_ball : Fintype.card (w.Ball v) ≤ 2 ^ ((a.d + 1) * (a.U + 1)) := by
  have h (t : w.Ball v) := (w.atlas.around_iff _ _ _).mpr (mem_filter.mp t.property).2
  choose f hf using h
  have hi : Function.Injective f := by
    intro i j he
    exact Subtype.ext (w.atlas.coord.injective ((hf i).symm.trans (he ▸ hf j)))
  simpa [B] using Fintype.card_le_of_injective f hi

def checkAt (z : w.Ball v → Credits g ℓ D a.waves) (E M : ℕ) :=
  Credits.localCheck (a := a) (fun t => w.π.mark t.val) (w.central v) z E M

private theorem part_eq (j : Fin a.waves) :
    (Credits.part (a := a) (fun t : w.Ball v => w.π.mark t.val) (w.central v) j).image Subtype.val =
      region (w.loc j) v := by
  let color := (finProdFinEquiv.symm j).1
  have none : (∀ t : w.Ball v, w.π.mark t.val ≠ color) ↔ ¬ ∃ u, w.leader j v u := by
    constructor
    · rintro h ⟨u, hu, he⟩
      exact h ⟨u, mem_filter.mpr ⟨mem_univ _, he.symm⟩⟩ hu
    · exact fun h t ht => h ⟨t.val, ht, (mem_filter.mp t.property).2.symm⟩
  ext u
  simp only [mem_image, Credits.part, region, mem_filter_univ]
  constructor
  · rintro ⟨t, h|⟨rfl, h⟩, rfl⟩
    · exact w.loc_of_leader j ⟨h, (mem_filter.mp t.property).2⟩
    · exact dite_eq_right (none.mp h)
  · intro he
    have hnear := w.loc_near j u
    rw [he] at hnear
    let t : w.Ball v := ⟨u, mem_filter.mpr ⟨mem_univ _, hnear⟩⟩
    refine ⟨t, ?_, rfl⟩
    by_cases h : ∃ z, w.leader j u z
    · obtain ⟨z, hz⟩ := h
      have hz' : z = v := (w.loc_of_leader j hz).symm.trans he
      left
      exact hz' ▸ hz.1
    · have hu : u = v := by simpa [loc, h] using he
      right
      exact ⟨Subtype.ext hu, none.mpr (hu ▸ h)⟩

theorem check_iff (z : w.V → Credits g ℓ D a.waves) (E M : w.V → ℕ) :
    Credits.Check w.loc z E M ↔ ∀ v, w.checkAt v (fun t => z t.val) (E v) (M v) := by
  have he (v : w.V) (j : Fin a.waves) (f : w.V → ℕ) :
      (∑ t ∈ region (w.loc j) v, f t) =
        ∑ t ∈ Credits.part (a := a) (fun t : w.Ball v => w.π.mark t.val) (w.central v) j, f t.val := by
    rw [← part_eq, sum_image Subtype.val_injective.injOn]
  constructor
  · intro h v
    refine ⟨h.initial v, fun j => ?_⟩
    have hp := h.power j v
    have ht := h.time j v
    simp only [he, add_zero] at hp ht
    exact ⟨hp, ht⟩
  · intro h
    refine ⟨fun v => (h v).1, fun j v => ?_, fun j v => ?_⟩
    · simp only [he]; exact ((h v).2 j).1
    · simp only [he, add_zero]; exact ((h v).2 j).2

end Surface.Local.Scenario
end OAI.LinearAlgebra.MatrixExponent.Sphere
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open Finset
open scoped Classical

variable {F K N J L V E T X : Type} {r t q : ℕ}

private def Body.tally (b : Body F r t q K N) (P : ℕ) (f : Role → ℕ → ℕ) :=
  (b.rows.map fun u => f u.role (P * u.a + u.b)).sum

def Body.energyCre (b : Body F r t q K N) (P H g : ℕ) :=
  (1 + 2 * g) * b.tally P (Role.mobile (2 * P * H)) + b.tally P Role.collected

def Body.timeCre (b : Body F r t q K N) (P H U : ℕ) :=
  U * b.tally P Stage.collectorUnit + b.tally P (fun c _ => c.clock) +
    (b.ports.map fun e => P * e.2.2 / (2 * P * H)).sum

namespace Matches
variable {R : Reference J L N V E T X} {β : V ⊕ ℕ → K}
  {s : Stage F r t T V E X} {G : Record F r t V E K N} (h : Matches R.world β s G)
include h

private theorem tally (tag : E → Fin q × Fin q) (P : ℕ) (f : Role → ℕ → ℕ) (v : V) :
    (G.body tag v).tally P f = s.tally P f v := by
  symm
  apply congrArg List.sum
  exact image_match (h.rows v) fun _ _ ha => by simp only [energyOf, ha.left, ha.right, ha.role]

variable [Fintype V]

theorem energyCre (tag : E → Fin q × Fin q) (P H g : ℕ) (v : V) :
    (G.body tag v).energyCre P H g = s.energyCre P H g v := by
  rw [Body.energyCre, h.tally, h.tally]
  rfl

theorem timeCre {src dst : E → V} {g : ℕ} (hl : s.Layout src dst g)
    (tag : E → Fin q × Fin q) (P H U : ℕ) (v : V) :
    (G.body tag v).timeCre P H U = s.timeCre P H U v := by
  rw [Body.timeCre, Stage.timeCre, h.tally, h.tally]
  have hp : (s.scene.cell v).ports = G.ports v := by
    exact (h.ports v).trans (List.map_id _)
  have he : s.scene.level = G.level := funext h.level
  have hn := hl.unique v
  unfold Stage.ports at hn
  rw [Stage.edges, List.sum_toFinset _ hn, hp]
  simp only [Record.body, Stage.ledger, List.map_map, Function.comp_def, he]

end Matches

variable {R Q U M : ℕ}

def Metadata.energyCre (b : Metadata F r t R Q U M N) (P H g : ℕ) :=
  b.elim 0 (fun z => z.2.2.2.toBody.energyCre P H g)

def Metadata.timeCre (b : Metadata F r t R Q U M N) (P H U' : ℕ) :=
  b.elim 0 (fun z => z.2.2.2.toBody.timeCre P H U')

namespace Scenario
variable {A : Type} [Field F] {a : Design} {x y : Wire}
  (w : Scenario F N A a x y) {i j : ℕ}

theorem stored_energyCre (s : w.At i) (v : w.V) :
    Metadata.energyCre (w.stored s (w.atlas.coord v)).2 a.chart a.H a.g =
      s.stage.energyCre a.chart a.H a.g v := by
  rw [stored, Palette.records_at]
  exact s.match'.energyCre w.π.edge _ _ _ v

theorem stored_timeCre (s : w.At i) (v : w.V) :
    Metadata.timeCre (w.stored s (w.atlas.coord v)).2 a.chart a.H a.U =
      s.stage.timeCre a.chart a.H a.U v := by
  rw [stored, Palette.records_at]
  exact s.match'.timeCre s.layout w.π.edge _ _ _ v

variable {w} {menu : a.Menu F N A j} (c : w.Code i menu) (v : w.V)

theorem Code.energyCre :
    Metadata.energyCre (menu ((c.tape (w.atlas.coord v).1).2 (w.atlas.coord v).2)).2
      a.chart a.H a.g = c.frame.stage.energyCre a.chart a.H a.g v := by
  rw [c.read, w.stored_energyCre]

theorem Code.timeCre :
    Metadata.timeCre (menu ((c.tape (w.atlas.coord v).1).2 (w.atlas.coord v).2)).2
      a.chart a.H a.U = c.frame.stage.timeCre a.chart a.H a.U v := by
  rw [c.read, w.stored_timeCre]

end Scenario
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open Assembly Coloring
open scoped Classical

namespace Design
variable (a : Design) {F N A : Type} {e k : ℕ}

abbrev selectors (k : ℕ) := Format.vec a.m (.vec a.h (.addr k))
abbrev observed (e k : ℕ) := Fmt.wave a.d a.U (a.U + 1) (.addr e) (.addr k)
abbrev nextWidth (e k : ℕ) := (a.observed e k).width

theorem nextWidth_eq (e k : ℕ) :
    a.nextWidth e k = 2 ^ ((a.d + 1) * (a.U + 1)) * (2 ^ ((a.d + 1) * a.U) * (e + k)) := by
  simp only [nextWidth, observed, Fmt.wave, Fmt.view, Format.width_vec, Format.width_pair, Format.width_addr]

def number (S : Format) : S.obj ≃ B S.width :=
  S.code.trans (Fintype.equivOfCardEq (by simp [Format.width]))

variable [Field F] [Fintype F] [ExpChar F a.p]
variable (hF : a.M * (2 * a.D + 1) < Fintype.card F) (j : Fin a.waves) (menu : a.Menu F N A e)

def nextMenu (k : ℕ) : a.Menu F N A (a.nextWidth e k) := fun v =>
  let w := (number (a.observed e k)).symm v
  ((menu (w 0 0).1).1, route a.p a.l hF j a.g a.H (fun i u => (menu (w i u).1).2)
    (fun i => (w i 0).2.val))

def tariff (k : ℕ) (w : (a.observed e k).obj) :=
  charge a.p a.l hF j a.g a.H (fun i => (menu (w 0 i).1).2) (w 0 0).2.val

def around (v : (a.port e).obj) (z : (a.selectors k).obj) :=
  Fmt.around a.U (a.U + 1) (show (Fmt.waveIn a.m a.d a.h (.addr e) (.addr k)).obj from (v, z))

def update (v : (a.port e).obj) (z : (a.selectors k).obj) :=
  Fmt.update (D := .addr (a.nextWidth e k)) (number (a.observed e k)) (a.around v z)

end Design
namespace Scenario
variable {F N A : Type} [Field F] {a : Design} {e k i : ℕ} {x y : Wire}
    {menu : a.Menu F N A e} (w : Scenario F N A a x y)

theorem Code.around (s : w.Code i menu) (tape : (a.selectors k).obj) (v : B a.m × B a.h)
    (j : B ((a.d + 1) * (a.U + 1))) (l : B ((a.d + 1) * a.U)) :
    let u := w.atlas.around a.U (w.atlas.around (a.U + 1) v j) l
    ((a.around s.tape tape) v.1).2 v.2 j l = ((s.tape u.1).2 u.2, tape u.1 u.2) := by
  unfold Design.around Fmt.around Fmt.expand Fmt.zip Atlas.around
  simp only [s.host]

end Scenario
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Scenario
open Assembly Coloring Transcript
open scoped Classical

variable {F A N : Type} [Field F] [Fintype F] {a : Design} [ExpChar F a.p]
  {e k : ℕ} {x y : Wire} {menu : a.Menu F N A e}
  (w : Scenario F N A a x y) (hF : a.M * (2 * a.D + 1) < Fintype.card F)
  (j : Fin a.waves) (s : w.Code j.val menu)

abbrev actions := Frame.commands w.c a.p a.l hF j s.frame

abbrev Branch := Wave.Index (actions w hF j s)

def scalar (i : Branch w hF j s) := ∏ v, (actions w hF j s v).action.weight (i v)

variable (hk : Frame.budget F a.chart a.g a.H a.M a.D a.U ≤ 2 ^ k)

def selector : Selector (Branch w hF j s) (a.selectors k).obj :=
  (Frame.code w.c a.p a.l hF j s.frame hk).relabel (Equiv.curry _ _ _)

theorem weighted (tape : (a.selectors k).obj) :
    Fmt.weight (a.tariff hF j menu k) (a.around s.tape tape) =
      (((selector w hF j s hk)).read tape).elim 0 (scalar w hF j s) := by
  have h := Frame.charge_prod w.c a.p a.l hF j s.frame w.size hk (Function.uncurry tape)
  change _ = (((selector w hF j s hk)).read tape).elim 0 (scalar w hF j s) at h
  rw [← h, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun u _ => ?_
  have ha := s.around w tape (v, u)
  unfold Design.tariff
  simp only [ha, Atlas.around_zero, s.read, stored]
  rfl

private theorem read_next (i : Branch w hF j s) (v : B a.m × B a.h) :
    a.nextMenu hF j menu k (((a.update s.tape (((selector w hF j s hk)).write i)) v.1).2 v.2) =
      (w.header v, w.π.records w.c w.pos (Wave.update (actions w hF j s) s.frame.record i)
        (Wave.carryInfo (actions w hF j s) i (Frame.info w.size s.frame)) v) := by
  have hr := Frame.routed a.p a.l hF j w.c s.frame w.size hk i v
  have ha := s.around w (((selector w hF j s hk)).write i) v
  simp only [Design.nextMenu, Design.update, Fmt.update, Equiv.symm_apply_apply, ha,
    Atlas.around_zero, s.read, stored]
  exact congrArg (w.header v, ·) hr

theorem step :
    ∃ q : Branch w hF j s → w.Code (j.val + 1) (a.nextMenu hF j menu k),
      (∀ i, (q i).tape = a.update s.tape (((selector w hF j s hk)).write i)) ∧
      ∀ u v, w.eval s.frame u v = ∑ i, scalar w hF j s i * w.eval (q i).frame u v := by
  obtain ⟨keys, ext, hkeys⟩ := w.controls
  obtain ⟨q, hq, hinfo, he⟩ := Frame.advance w.c a.p a.l hF j s.frame hkeys w.room
  let out (i : Branch w hF j s) : w.Code (j.val + 1) (a.nextMenu hF j menu k) :=
    { frame := q i
      tape := a.update s.tape (((selector w hF j s hk)).write i)
      host := s.host
      read := by
        intro v
        rw [stored, hq, hinfo]
        exact read_next w hF j s hk i v }
  refine ⟨out, fun _ => rfl, fun u v => ?_⟩
  have h : s.frame.stage.value a.chart = ∑ i, scalar w hF j s i • (q i).stage.value a.chart := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact he x
  unfold eval
  simp only [h, map_sum, map_smul, smul_eq_mul]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Scenario
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Assembly Coloring
open scoped Classical
universe w
variable {F N A : Type} [Field F] [Fintype F] {a : Design} [ExpChar F a.p]
  {I : Type w} {e k u v n v' n' : ℕ} {x y : Wire} {L : Set (Table F)}

namespace Design
variable (a : Design) [ExpChar F a.p] (hF : a.M * (2 * a.D + 1) < Fintype.card F)
  (j : Fin a.waves) (menu : a.Menu F N A e) (k : ℕ)

def table := weightTable (D := .addr (a.nextWidth e k))
  (number (a.observed e k)) (a.tariff hF j menu k)

def cost (e k v n v' n' : ℕ) (Z : Format) :=
  waveCost a.m a.d a.h a.U (a.U + 1) v n v' n' (.addr e) (.addr k) (.addr (a.nextWidth e k)) +
    4 * (a.selectors k).width + 4 * Z.width

end Design

variable (family : I → Scenario F N A a x y) (Z : Format) (payload : I → Val x → Val y → Z.obj)
  (hF : a.M * (2 * a.D + 1) < Fintype.card F) (j : Fin a.waves) (menu : a.Menu F N A e)

theorem one_wave (hk : Frame.budget F a.chart a.g a.H a.M a.D a.U ≤ 2 ^ k)
    (unique : ∀ s i j, (family s).atlas.graph i j ≠ i →
      ∃! l, (family s).atlas.graph ((family s).atlas.graph i j) l = i)
    (hu : 3 ≤ u) (hU : 0 < a.U)
    (h₁ : Access F u L (a.m + (a.d + 1) * a.U) v n)
    (h₂ : Access F u L (a.m + (a.d + 1) * (a.U + 1)) v' n')
    (hv : 2 ^ a.h * (e + k) ≤ v) (hv' : 2 ^ a.h * (2 ^ ((a.d + 1) * a.U) * (e + k)) ≤ v')
    (hw : 2 * a.nextWidth e k ≤ u) (ht : a.table hF j menu k ∈ L) :
    Transforms F u L (snapshot family Z payload j.val menu)
      (snapshot family Z payload (j.val + 1) (a.nextMenu hF j menu k)) (a.cost e k v n v' n' Z) := by
  let X := snapshot family Z payload j.val menu
  let data (z : X.state × (a.selectors k).obj) :
      (Fmt.waveIn a.m a.d a.h (.addr e) (.addr k)).obj := (z.1.2.tape, z.2)
  have hs := computes_wave (D := .addr (a.nextWidth e k)) hu hU (Nat.succ_pos _) h₁ h₂
    (by simpa using hv) (by simpa [Fmt.view] using hv') (Design.number (a.observed e k))
    (a.tariff hF j menu k) (by simpa only [Format.width_addr, two_mul] using hw) ht data (by
      intro z
      change ∀ i j, _ → _
      simp only [data, z.1.2.host]
      exact unique z.1.1)
  obtain ⟨fn, hfn, he⟩ := hs
  let _ := Fintype.ofFinite (a.selectors k).obj
  have kernels := (Kernel.sum_hidden hu hfn).par (Map.circuit hu (Circuit.id F Z))
  refine ⟨_, kernels, ?_⟩
  rintro ⟨i, s⟩
  let w := family i
  let sel := w.selector hF j s hk
  obtain ⟨q, hq, hv⟩ := w.step hF j s hk
  refine ⟨w.Branch hF j s, inferInstance, fun z => ⟨i, q z⟩, w.scalar hF j s, hv, ?_⟩
  rintro a' b' ⟨v, z⟩
  have term (c : (a.selectors k).obj) : fn (s.tape, c) v =
      (sel.read c).elim 0 (fun k => if (q k).tape = v then w.scalar hF j s k else 0) := by
    have eq := he (⟨i, s⟩, c) v
    change fn (s.tape, c) v = @ite F (a.update s.tape c = v) (Classical.propDecidable _)
      (Fmt.weight (a.tariff hF j menu k) (a.around s.tape c)) 0 at eq
    rw [w.weighted hF j s hk] at eq
    change fn (s.tape, c) v = @ite F (a.update s.tape c = v) (Classical.propDecidable _)
      ((sel.read c).elim 0 _) 0 at eq
    cases h : sel.read c with
    | none => simpa only [h, Option.elim_none, ite_self] using eq
    | some k =>
      have hk := (sel.valid _ _).mp h
      simp only [h, Option.elim_some] at eq
      simp only [Option.elim_some]
      have et : (q k).tape = a.update s.tape c := by rw [hk]; exact hq k
      rw [et]
      by_cases he : a.update s.tape c = v <;> simpa [he] using eq
  change (∑ c, fn (s.tape, c) v) * (if payload i a' b' = z then 1 else 0) =
    ∑ k, @ite F (((q k).tape, payload i a' b') = (v, z))
      (Classical.propDecidable _) (w.scalar hF j s k) 0
  simp only [term, Transcript.Selector.sum, Finset.sum_mul, Prod.mk.injEq]
  by_cases h : payload i a' b' = z <;> simp [h]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open Assembly Coloring
open scoped Classical

namespace Design
variable (a : Design) {F N A : Type} {e k : ℕ}

def widthAt (e k : ℕ) : ℕ → ℕ
  | 0 => e
  | i + 1 => a.nextWidth (widthAt e k i) k

def factor := 2 ^ ((a.d + 1) * (a.U + 1)) * 2 ^ ((a.d + 1) * a.U) + 1

theorem width_bound (e k i : ℕ) : a.widthAt e k i + k ≤ a.factor ^ i * (e + k) := by
  induction i with
  | zero => simp [widthAt]
  | succ i ih =>
    rw [widthAt, nextWidth_eq, pow_succ', mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left a.factor ih)
    conv_rhs => rw [factor, add_mul, one_mul, mul_assoc]
    omega

def maxWidth (e k : ℕ) := a.factor ^ a.waves * (e + k)

theorem fits_width {i : ℕ} (h : i ≤ a.waves) : a.widthAt e k i + k ≤ a.maxWidth e k :=
  (a.width_bound _ _ _).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by unfold factor; omega) h))

def totalCost (e k v n v' n' : ℕ) (Z : Format) :=
  4 * ((a.port e).pair Z).width + ∑ i ∈ Finset.range a.waves, a.cost (a.widthAt e k i) k v n v' n' Z

variable [Field F] [Fintype F] [ExpChar F a.p] (hF : a.M * (2 * a.D + 1) < Fintype.card F)
  (menu : a.Menu F N A e) (k : ℕ)

def menuAt : (i : ℕ) → i ≤ a.waves → a.Menu F N A (a.widthAt e k i)
  | 0, _ => menu
  | i + 1, h => a.nextMenu hF ⟨i, h⟩ (menuAt i (Nat.le_of_succ_le h)) k

def calls := Finset.univ.image (fun j : Fin a.waves => a.table hF j (a.menuAt hF menu k j.val j.isLt.le) k)

theorem card_calls : (a.calls hF menu k).card ≤ a.waves := by
  exact Finset.card_image_le.trans_eq (Fintype.card_fin _)

end Design

universe w
variable {F N A : Type} [Field F] [Fintype F] {a : Design} [ExpChar F a.p]
  {I : Type w} {e k u v n v' n' : ℕ} {x y : Wire} {L : Set (Table F)}
  (family : I → Scenario F N A a x y) (Z : Format) (payload : I → Val x → Val y → Z.obj)
  (hF : a.M * (2 * a.D + 1) < Fintype.card F) (menu : a.Menu F N A e)

theorem all_waves (hk : Frame.budget F a.chart a.g a.H a.M a.D a.U ≤ 2 ^ k)
    (unique : ∀ s i j, (family s).atlas.graph i j ≠ i →
      ∃! l, (family s).atlas.graph ((family s).atlas.graph i j) l = i)
    (hu : 3 ≤ u) (hU : 0 < a.U)
    (h₁ : Access F u L (a.m + (a.d + 1) * a.U) v n)
    (h₂ : Access F u L (a.m + (a.d + 1) * (a.U + 1)) v' n')
    (hv : 2 ^ a.h * a.maxWidth e k ≤ v)
    (hv' : 2 ^ a.h * (2 ^ ((a.d + 1) * a.U) * a.maxWidth e k) ≤ v')
    (hw : 2 * a.maxWidth e k ≤ u) (ht : ↑(a.calls hF menu k) ⊆ L) :
    Transforms F u L (snapshot family Z payload 0 menu)
      (snapshot family Z payload a.waves (a.menuAt hF menu k a.waves le_rfl))
      (a.totalCost e k v n v' n' Z) := by
  suffices ∀ i (hi : i ≤ a.waves),
      Transforms F u L (snapshot family Z payload 0 menu)
        (snapshot family Z payload i (a.menuAt hF menu k i hi))
        (4 * ((a.port e).pair Z).width + ∑ j ∈ Finset.range i, a.cost (a.widthAt e k j) k v n v' n' Z)
      from this _ le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    exact Transforms.refl hu _
  | succ i ih =>
    intro hi
    have he := a.fits_width (e := e) (k := k) (Nat.le_of_succ_le hi)
    have hn : a.nextWidth (a.widthAt e k i) k ≤ a.maxWidth e k :=
      (Nat.le_add_right (a.widthAt e k (i + 1)) k).trans (a.fits_width hi)
    have call := ht (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨i, hi⟩ : Fin a.waves)))
    rw [Finset.sum_range_succ, ← add_assoc]
    exact (ih (Nat.le_of_succ_le hi)).comp (one_wave family Z payload hF ⟨i, hi⟩ _ hk unique hu hU h₁ h₂
      ((Nat.mul_le_mul_left _ he).trans hv)
      ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)).trans hv')
      ((Nat.mul_le_mul_left _ hn).trans hw) call)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open Assembly Coloring Rounds.Contraction
open BatchDescent.Phase.Poly (pow_sum)

structure Rates where
  m : ℕ
  h : ℕ
  X : ℕ
  Y : ℕ
  short : 10000 ≤ Y
  long : 1000 + 10 * m + 10 * Y ≤ X

namespace Rates
variable (a : Rates)
theorem incl : a.Y ≤ a.X := by have := a.long; omega
theorem two : 2 ≤ a.Y := by have := a.short; omega
theorem two' : 2 ≤ a.X := a.two.trans a.incl

def bound (b z i : ℕ) := b * a.X ^ i + (b * 2 ^ a.h + z) * a.Y ^ i
abbrev Paid (b z i n : ℕ) := n ≤ a.bound b z i
abbrev Row := a.Paid 1 0
abbrev Host := a.Paid (2 ^ a.m) 0

variable {a} {b z i j n l : ℕ}

theorem Paid.up (h : a.Paid b z i n) (e : i ≤ j) : a.Paid b z j n := by
  refine h.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ?_ e))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ?_ e)))
  · exact lt_of_lt_of_le (by decide) a.two'
  · exact lt_of_lt_of_le (by decide) a.two

theorem Paid.plus (h : a.Paid b z i n) (e : a.Paid b z j l) :
    a.Paid b z (max i j + 1) (n + l) := by
  refine (Nat.add_le_add h e).trans ?_
  unfold bound
  rw [add_add_add_comm, ←mul_add, ←mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (pow_sum a.two' ..)) (Nat.mul_le_mul_left _ (pow_sum a.two ..))

theorem Paid.times (h : a.Paid b z i n) (e : l ≤ a.Y) : a.Paid b z (i + 1) (l * n) := by
  refine (Nat.mul_le_mul e h).trans ?_
  unfold bound
  rw [mul_comm a.Y, add_mul, mul_assoc, mul_assoc, pow_succ, pow_succ]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a.incl)) _

theorem Paid.scale (h : a.Paid b z i n) (l : ℕ) (e : l ≤ 10000 := by decide) :
    a.Paid b z (i + 1) (l * n) := h.times (e.trans a.short)

theorem high (h : n ≤ a.X ^ i) : a.Row i n := by
  simpa only [Row, Paid, bound, one_mul, add_zero] using h.trans (Nat.le_add_right _ (2 ^ a.h * a.Y ^ i))

theorem low (h : n ≤ a.Y ^ i) : a.Row i (2 ^ a.h * n) := by
  simpa only [Row, Paid, bound, one_mul, add_zero] using
    (Nat.mul_le_mul_left (2 ^ a.h) h).trans (Nat.le_add_left _ (a.X ^ i))

theorem big (h : n ≤ a.X) : a.Row 1 n := high (by simpa using h)

theorem Row.hosts (h : a.Row i n) : a.Host i (2 ^ a.m * n) := by
  simpa only [Host, Paid, bound, one_mul, add_zero, mul_add, mul_assoc] using Nat.mul_le_mul_left (2 ^ a.m) h

theorem Row.fan (h : a.Row i n) (e : 2 ^ l ≤ a.Y) : a.Host (i + 1) (2 ^ (a.m + l) * n) := by
  simpa only [pow_add, mul_assoc] using Row.hosts (Paid.times h e)

theorem Host.carry (h : a.Host i n) : a.Paid (2 ^ a.m) z i (n + z) := by
  refine (Nat.add_le_add h (Nat.le_mul_of_pos_right z (pow_pos (lt_of_lt_of_le (by decide) a.two) i))).trans_eq ?_
  unfold bound
  rw [add_zero, add_mul, add_assoc]

variable (a) {F : Type} [Field F] (p : Prices F)

theorem fee (s v : ℕ) (hs : 2 ^ s ≤ a.Y) (hW : 1 + p.W ≤ a.Y) (hw : 1 + p.w ^ p.power ≤ a.X)
    (hv : a.Row i v) : a.Host (max i 1 + 4) (p.fee (a.m + s) v) := by
  have h := (((Row.fan (Paid.plus hv (big hw)) hs).times hW).scale 1000)
  unfold Prices.fee
  rw [mul_assoc, mul_assoc, add_assoc v]
  exact h

theorem gather (s v n : ℕ) (hs : 2 ^ s ≤ a.Y) (hv : a.Row 4 v) (hn : a.Host 8 n) :
    a.Host 205 (gatherCost a.m s v n) := by
  have lt := (Nat.lt_two_pow_self (n := s)).le.trans hs
  have hl := a.long
  have h₁ := Row.fan (high (Nat.pow_le_pow_left (show 100 + (a.m + s + 3 * a.m + 1) ≤ a.X by omega) 200)) hs
  have h₂ := Row.fan (Paid.plus (big (show a.m + s + 1 ≤ a.X by omega)) hv) hs
  have e := ((hn.scale 4).plus (h₁.scale 4)).plus (h₂.scale 1100)
  unfold gatherCost
  rw [mul_assoc 1100, add_right_comm (a.m + s) v 1]
  exact e.up (by decide)

theorem rows (d : ℕ) (A : Format) (hd : 2 ^ d ≤ a.Y) (hA : A.width ≤ a.Y ^ 4) :
    a.Host 5 (Fmt.rows a.m d a.h A).width := by
  rw [Fmt.width_rows]
  have hm := big (show a.m ≤ a.X by have := a.long; omega)
  exact Row.hosts ((Paid.times hm hd).plus (low hA))

theorem expand (d r v n : ℕ) (A : Format) (hd : 2 ^ d ≤ a.Y) (hs : 2 ^ ((d + 1) * r) ≤ a.Y)
    (hv : a.Row 4 v) (hn : a.Host 8 n) (hA : A.width ≤ a.Y ^ 4)
    (hB : (Fmt.view d r A).width ≤ a.Y ^ 4) :
    a.Host 206 (expandCost a.m d a.h r v n A) := by
  have ht : 100 + (a.m + 2 ^ ((d + 1) * r)) ≤ a.X := by have := a.long; omega
  have hb := Row.hosts (high (Nat.pow_le_pow_left ht 200))
  have hh := (a.rows d A hd hA).plus (a.rows d _ hd hB)
  exact ((hh.plus hb).scale 200).plus (a.gather _ _ _ hs hv hn)

theorem update (d : ℕ) (A D : Format) (hd : 2 ^ d ≤ a.Y)
    (hw : 1 + A.width + D.width ≤ a.Y ^ 4) : a.Host 5 (updateCost a.m d a.h A D) := by
  have hm := big (show a.m ≤ a.X by have := a.long; omega)
  exact Row.hosts (((Paid.times hm hd).scale 4).plus (low hw))

theorem wave (d r t v n v' n' : ℕ) (A C D : Format)
    (hd : 2 ^ d ≤ a.Y) (hr : 2 ^ ((d + 1) * r) ≤ a.Y) (ht : 2 ^ ((d + 1) * t) ≤ a.Y)
    (hv : a.Row 4 v) (hn : a.Host 8 n) (hv' : a.Row 4 v') (hn' : a.Host 8 n')
    (hw : 1 + (Fmt.wave d r t A C).width + D.width ≤ a.Y ^ 4) :
    a.Host 209 (waveCost a.m d a.h r t v n v' n' A C D) := by
  have h₂ : (Fmt.wave d r t A C).width ≤ a.Y ^ 4 := by omega
  have mono (s : ℕ) (B : Format) : B.width ≤ (Fmt.view d s B).width := by
    rw [Fmt.view, Format.width_vec]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have h₁ := (mono t (Fmt.view d r (A.pair C))).trans h₂
  have h₀ := (mono r (A.pair C)).trans h₁
  have hc := ((a.rows d _ hd h₀).scale 12).plus (a.expand d r _ _ _ hd hr hv hn h₀ h₁)
  exact (hc.plus (a.expand d t _ _ _ hd ht hv' hn' h₁ h₂)).plus (a.update d _ _ hd hw)

end Rates
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Assembly Coloring Rounds.Contraction
open scoped Classical
namespace Design
variable (a : Design) {F : Type} [Field F] (p : Prices F) (e k : ℕ)

abbrev hops := (a.d + 1) * (a.U + 1)
def payloadCap := 2 ^ a.h * (2 ^ a.hops * a.maxWidth e k)
def fees (r : ℕ) := p.fee (a.m + r) (a.payloadCap e k)
def price := a.totalCost e k (a.payloadCap e k) (a.fees p e k ((a.d + 1) * a.U))
  (a.payloadCap e k) (a.fees p e k a.hops)

theorem le_hops : (a.d + 1) * a.U ≤ a.hops := Nat.mul_le_mul_left _ (Nat.le_succ _)
theorem degree_le_hops : a.d ≤ a.hops :=
  (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem price_bound (Z : Format) (X Y : ℕ) (hs : 10000 ≤ Y) (hl : 1000 + 10 * a.m + 10 * Y ≤ X)
    (hW : 1 + p.W ≤ Y) (hw : 1 + p.w ^ p.power ≤ X) (ht : 2 ^ a.hops ≤ Y)
    (hb : 1 + 2 * a.maxWidth e k ≤ Y) (hN : a.waves ≤ Y) :
    a.price p e k Z ≤ 2 ^ a.m * X ^ 215 + (2 ^ (a.m + a.h) + Z.width) * Y ^ 215 := by
  let c : Rates := ⟨a.m, a.h, X, Y, hs, hl⟩
  let v := a.payloadCap e k
  let j := (a.d + 1) * a.U
  let n := a.fees p e k j
  let n' := a.fees p e k a.hops
  have hd := (Nat.pow_le_pow_right (by decide : 0 < 2) a.degree_le_hops).trans ht
  have hj := (Nat.pow_le_pow_right (by decide : 0 < 2) a.le_hops).trans ht
  have w₀ : e + k ≤ a.maxWidth e k := a.fits_width (Nat.zero_le _)
  have w₁ : Y ≤ Y ^ 4 := Nat.le_self_pow (by decide) _
  have hv : c.Row 4 v := by
    apply Rates.low
    change 2 ^ a.hops * a.maxWidth e k ≤ Y ^ 4
    refine (Nat.mul_le_mul ht (by omega : a.maxWidth e k ≤ Y)).trans ?_
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hn : c.Host 8 n := c.fee p _ _ hj hW hw hv
  have hn' : c.Host 8 n' := c.fee p _ _ ht hW hw hv
  have hz : c.Host 4 (a.selectors k).width := by
    rw [selectors, Format.width_vec, Format.width_vec, Format.width_addr]
    exact Rates.Row.hosts (Rates.low (by change k ≤ Y ^ 4; omega))
  have start : c.Paid (2 ^ a.m) Z.width 6 (4 * ((a.port e).pair Z).width) := by
    rw [Format.width_pair]
    have he := c.rows a.d (.addr e) hd (by rw [Format.width_addr]; change e ≤ Y ^ 4; omega)
    exact (Rates.Host.carry he).scale 4
  have one (i : ℕ) (hi : i ∈ Finset.range a.waves) :
      c.Paid (2 ^ a.m) Z.width 212 (a.cost (a.widthAt e k i) k v n v n' Z) := by
    let q := a.widthAt e k i
    let l := a.nextWidth q k
    have hq : l + k ≤ a.maxWidth e k := a.fits_width (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    have hr : 1 + (a.observed q k).width + (Format.addr l).width ≤ c.Y ^ 4 := by
      rw [Format.width_addr]
      change 1 + l + l ≤ Y ^ 4
      omega
    have he := c.wave a.d a.U (a.U + 1) v n v n' (.addr q) (.addr k) (.addr l)
      hd hj ht hv hn hv hn' hr
    have h' := Rates.Host.carry (z := Z.width) (he.plus (hz.scale 4))
    refine le_trans ?_ ((h'.scale 4).up (by decide))
    unfold cost
    change _ + 4 * Z.width ≤ 4 * (_ + Z.width)
    rw [mul_add]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by decide)) _
  have sum := Finset.sum_le_sum one
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  have hh : c.Paid (2 ^ a.m) Z.width 213
      (∑ i ∈ Finset.range a.waves, a.cost (a.widthAt e k i) k v n v n' Z) :=
    sum.trans (Rates.Paid.times (show c.Paid _ _ _ _ from le_rfl) hN)
  rw [pow_add]
  exact (start.plus hh).up (by decide)

end Design

universe w
variable {F N A : Type} [Field F] [Fintype F] {a : Design} [ExpChar F a.p]
  {I : Type w} {e k u : ℕ} {x y : Wire} {L : Set (Table F)}
  (family : I → Scenario F N A a x y) (Z : Format) (payload : I → Val x → Val y → Z.obj)
  (hF : a.M * (2 * a.D + 1) < Fintype.card F) (menu : a.Menu F N A e) (p : Prices F)

theorem priced_waves (hk : Frame.budget F a.chart a.g a.H a.M a.D a.U ≤ 2 ^ k)
    (unique : ∀ s i j, (family s).atlas.graph i j ≠ i →
      ∃! l, (family s).atlas.graph ((family s).atlas.graph i j) l = i)
    (hu : 3 ≤ u) (hU : 0 < a.U) (hw : a.m + a.hops ≤ p.w)
    (hb : 2 * a.maxWidth e k ≤ u) (ht : ↑(a.calls hF menu k) ⊆ L) :
    Transforms F u L (snapshot family Z payload 0 menu)
      (snapshot family Z payload a.waves (a.menuAt hF menu k a.waves le_rfl))
      (a.price p e k Z) := by
  have h₀ : 0 < a.m + (a.d + 1) * a.U := by positivity
  have h₁ := Nat.add_le_add_left a.le_hops a.m
  refine all_waves family Z payload hF menu hk unique hu hU
    (p.access hu h₀ (h₁.trans hw) _) (p.access hu (h₀.trans_le h₁) hw _) ?_ ?_ hb ht
  · exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) a.le_hops))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Scenario
open Assembly Coloring Transcript
open scoped Classical

variable {F A N : Type} [Field F] [Fintype F] {a : Design} [ExpChar F a.p]
  {e k : ℕ} {x y : Wire} {menu : a.Menu F N A e}
  (w : Scenario F N A a x y) (hF : a.M * (2 * a.D + 1) < Fintype.card F)
  (j : Fin a.waves) (s : w.Code j.val menu)
  (hk : Frame.budget F a.chart a.g a.H a.M a.D a.U ≤ 2 ^ k)

private theorem affected (i : Fin ((w.π.plan w.pos).count j)) (v : w.V)
    (h : ((actions w hF j s) i).affected w.atlas.src w.atlas.dst v) :
    w.leader j v ((w.π.plan w.pos).root j i) := by
  let u := (w.π.plan w.pos).root j i
  have hc : w.π.mark u = (finProdFinEquiv.symm j).1 := (w.π.mem_roots _ u).mp ⟨i, rfl⟩
  refine ⟨hc, ?_⟩
  rcases h with h | ⟨e, ⟨z, rfl⟩, he⟩
  · exact ((w.π.vertex_range le_rfl).mp h).mono (by omega)
  · have hh := (w.π.seam_spec a.U u z).1.near
    rcases he with rfl | rfl
    · exact hh.1
    · exact hh.2

private theorem body_next (i : Branch w hF j s) (q : w.Code (j.val + 1) (a.nextMenu hF j menu k))
    (he : q.tape = a.update s.tape (((selector w hF j s hk)).write i)) (v : w.V) :
    q.frame.record.body w.π.edge v = (Wave.update (actions w hF j s) s.frame.record i).body w.π.edge v := by
  let p := w.atlas.coord v
  have hr := Frame.routed a.p a.l hF j w.c s.frame w.size hk i p
  have ha := s.around w (((selector w hF j s hk)).write i) p
  have hn := q.read p
  rw [he] at hn
  unfold Design.nextMenu Design.update Fmt.update at hn
  simp only [Equiv.symm_apply_apply, ha, Atlas.around_zero, s.read, stored] at hn
  have hb := (congrArg Prod.snd hn).symm.trans hr
  rw [Palette.records_at, Palette.records_at] at hb
  exact congrArg (fun u => u.2.2.2.toBody) (Option.some.inj hb)

theorem balanced_of_tape (hP : 0 < a.chart) (hH : 0 < a.H)
    (i : Branch w hF j s) (q : w.Code (j.val + 1) (a.nextMenu hF j menu k))
    (he : q.tape = a.update s.tape (((selector w hF j s hk)).write i)) : w.Balanced j s.frame q.frame := by
  let f := s.frame
  have hp := Frame.prepared w.c a.p a.l hF j f
  obtain ⟨t, β, h, _⟩ := Wave.execute (actions w hF j s) hp.separate f.stage f.address (hp.inputs f.match')
    f.layout f.valid (fun y hy => w.room _ (f.reach.trans hy)) f.calm
  have hL : (t i).Layout w.atlas.src w.atlas.dst a.g :=
    ⟨f.layout.loopless, (h i).reach.ports_eq.symm ▸ f.layout.incident,
      (h i).reach.ports_eq.symm ▸ f.layout.unique, (h i).reach.ports_eq.symm ▸ f.layout.degree⟩
  have hm := hp.outputs f.match' (h i)
  have hb := body_next w hF j s hk i q he
  have heq v : q.frame.stage.energyCre a.chart a.H a.g v = (t i).energyCre a.chart a.H a.g v := by
    rw [← q.frame.match'.energyCre w.π.edge, ← hm.energyCre w.π.edge, hb]
  have htq v : q.frame.stage.timeCre a.chart a.H a.U v = (t i).timeCre a.chart a.H a.U v := by
    rw [← q.frame.match'.timeCre q.frame.layout w.π.edge, ← hm.timeCre hL w.π.edge, hb]
  have hreg := (h i).history.regional hP hH f.layout (w.loc j)
    (fun a => ⟨_, fun v hv => w.loc_of_leader j (affected w hF j s a v hv)⟩)
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [heq]
    exact hreg.1
  · simp_rw [htq]
    exact hreg.2.1
  · intro v hv
    rw [heq, htq]
    exact hreg.2.2 v (fun a ha => hv ⟨_, affected w hF j s a v ha⟩)

theorem step_balanced (hP : 0 < a.chart) (hH : 0 < a.H) :
    ∃ q : Branch w hF j s → w.Code (j.val + 1) (a.nextMenu hF j menu k),
      (∀ i, (q i).tape = a.update s.tape (((selector w hF j s hk)).write i)) ∧
      (∀ i, w.Balanced j s.frame (q i).frame) ∧
      ∀ u v, w.eval s.frame u v = ∑ i, scalar w hF j s i * w.eval (q i).frame u v := by
  obtain ⟨q, he, hq⟩ := step w hF j s hk
  exact ⟨q, he, fun i => balanced_of_tape w hF j s hk hP hH i (q i) (he i), hq⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Scenario
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Boot
open Coloring Neighborhood

abbrev own (d r s e k : ℕ) := Format.pair (.addr e)
  (.pair (.addr ((d + 1) * r + 1)) (.pair (.addr ((d + 1) * s + 1)) (.addr k)))
abbrev query (d r s e k : ℕ) := (own d r s e k).pair (.vec d (own d r s e k))
abbrev selectors (m h k : ℕ) := Format.vec m (.vec h (.addr k))
abbrev source (m d h e k : ℕ) := (Fmt.rows m d h (.addr e)).pair (selectors m h k)

def cost (m d h r s e k v n : ℕ) (Z : Format) :=
  paintCost m d r + paintCost m d s + gatherCost m d v n +
    500 * (Fmt.rows m d h (query d r s e k)).width + 4 * Z.width

variable {m d h e k : ℕ} (r s : ℕ)

def colored (z : (source m d h e k).obj) : (Fmt.rows m d h (own d r s e k)).obj :=
  let g i := (z.1 i).1
  fun i => (g i, fun j => ((z.1 i).2 j, tone g r i, tone g s i, z.2 i j))

def around (z : (source m d h e k).obj) : (Fmt.rows m d h (query d r s e k)).obj :=
  let b := colored r s z
  fun i => ((b i).1, fun j => ((b i).2 j, fun l => (b ((b i).1 l)).2 j))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Boot
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Assembly Coloring Routing.Private Sphere.Surface.Local SphereScale
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {g ℓ D T b d p l : ℕ}
    (S : Scheme F)

abbrev panelQuery (g ℓ D b d p l k : ℕ) :=
  Boot.query S.d (2 * D ^ 5 + 2) (horizon (D ^ 5) (design S g ℓ D b d p l).waves 0) S.ℓ k

def panelMenu (hK : Ready K ℓ D g (p ^ l) b d) (k : ℕ) :
    ((design S g ℓ D b d p l)).Menu F (B S.k) (B S.ℓ) ((panelQuery S g ℓ D b d p l) k).width := fun j =>
  let v := (Design.number ((panelQuery S g ℓ D b d p l) k)).symm j
  if live S v.1.1 then
    if h : v.1.2.2.2.val < Fintype.card (Shape (probes ℓ D) b d) then
      viewStart S hK v.1.1 v.1.2.1 v.1.2.2.1 (fun i => (v.2 i).1) (fun i => (v.2 i).2.1)
        (fun j => decide (j ≠ 0)) ((Fintype.equivFin _).symm ⟨_, h⟩)
    else (v.1.1, none)
  else (v.1.1, none)

def panelGuard (_sc : Scales g ℓ D T (p ^ l) b d) (k : ℕ) (v : ((panelQuery S g ℓ D b d p l) k).obj) : F :=
  if live S v.1.1 then
    if v.1.2.2.2.val < Fintype.card (Shape (probes ℓ D) b d) then 1 else 0
  else if v.1.2.2.2 = 0 then 1 else 0

def panelTable (sc : Scales g ℓ D T (p ^ l) b d) (k : ℕ) : Table F :=
  weightTable (D := .addr ((panelQuery S g ℓ D b d p l) k).width) (Design.number ((panelQuery S g ℓ D b d p l) k)) (panelGuard S sc k)

def panelAround (_sc : Scales g ℓ D T (p ^ l) b d) {k : ℕ} (z : S.format.obj)
    (c : (Boot.selectors S.m S.h k).obj) : (Fmt.rows S.m S.d S.h ((panelQuery S g ℓ D b d p l) k)).obj :=
  Boot.around (2 * D ^ 5 + 2) (horizon (D ^ 5) (Design.waves (design S g ℓ D b d p l)) 0) (z, c)

def panelTape (sc : Scales g ℓ D T (p ^ l) b d) {k : ℕ} (z : S.format.obj)
    (c : (Boot.selectors S.m S.h k).obj) :=
  Fmt.update (D := .addr ((panelQuery S g ℓ D b d p l) k).width) (Design.number ((panelQuery S g ℓ D b d p l) k)) (panelAround S sc z c)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Assembly Coloring Routing.Private Sphere.Surface.Local SphereScale Transcript Finset
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h g ℓ D T b d p l k : ℕ} {W : ℝ}
  (P : Input F x y h D T (d * b) g W) {S : Scheme F} {z : S.format.obj}
  (A : P.HostChart S z)

private theorem fits (hk : initialChoices ℓ D b d ≤ 2 ^ k) : Fintype.card (Shape (probes ℓ D) b d) ≤ 2 ^ k := by
  rw [card_shape]
  exact hk

def panelSelector (hk : initialChoices ℓ D b d ≤ 2 ^ k) :
    Selector (P.Occupied → (Shape (probes ℓ D) b d)) (Boot.selectors S.m S.h k).obj :=
  (Selector.scattered A.coord (fun _ => (Shape (probes ℓ D) b d)) (fun _ => fits hk)).relabel (Equiv.curry _ _ _)

omit [Field F] in
theorem panelSelector_at (hk : initialChoices ℓ D b d ≤ 2 ^ k) (s : P.Occupied → (Shape (probes ℓ D) b d)) (v : P.Occupied) :
    (((P.panelSelector A hk).write s) (A.coord v).1 (A.coord v).2).val =
      (Fintype.equivFin (Shape (probes ℓ D) b d) (s v)).val :=
  Selector.scatter_at A.coord (fun _ => (Shape (probes ℓ D) b d)) (fun _ => fits hk) s v

variable (sc : Scales g ℓ D T (p ^ l) b d) (hK : Ready K ℓ D g (p ^ l) b d)
  (s : P.Occupied → Shape (probes ℓ D) b d) {t : S.Presentation z P.diagram}
  (H : P.Placed t A.coord (fun i => (A.tone (2 * D ^ 5 + 2) i).val) (fun v => decide (v.2.2 ≠ 0)))
include H

theorem panelWeight (hk : initialChoices ℓ D b d ≤ 2 ^ k) (c : (Boot.selectors S.m S.h k).obj) :
    Fmt.weight (panelGuard S sc k) (panelAround S sc z c) =
      ((P.panelSelector A hk).read c).elim 0 (fun _ => 1) := by
  let w (v : B S.m × B S.h) := panelGuard S sc k (((panelAround S sc z c) v.1).2 v.2)
  have hw := Selector.scattered_weight A.coord (fun _ => (Shape (probes ℓ D) b d)) (fun _ => fits hk)
    (Function.uncurry c) (fun _ _ => (1 : F)) w (by
      intro j
      have hj := (H.live_iff (A.coord j)).mpr ⟨j, rfl⟩
      simp only [w, panelGuard, panelAround, Boot.around, Boot.colored, hj, ite_true, Function.uncurry]
      split_ifs <;> rfl)
    (by
      intro v hv
      have hv' := mt (H.live_iff v).mp hv
      simp only [w, panelGuard, panelAround, Boot.around, Boot.colored, hv', ite_false, Function.uncurry]
      split_ifs <;> rfl)
  simp only [prod_const_one, Fintype.prod_prod_type] at hw
  exact hw

def panelCode (hr : P.LocalRanks) (hk : initialChoices ℓ D b d ≤ 2 ^ k) :
    (P.localWorld A sc hK s).Code 0 (panelMenu S hK k) where
  frame := P.start A sc hK s
  tape := panelTape S sc z ((P.panelSelector A hk).write s)
  host _ := rfl
  read := by
    intro i
    simp only [panelTape, Fmt.update, panelMenu, Equiv.symm_apply_apply, panelAround, Boot.around, Boot.colored]
    by_cases hi : i ∈ Set.range A.coord
    · obtain ⟨j, rfl⟩ := hi
      have hj := (H.live_iff (A.coord j)).mpr ⟨j, rfl⟩
      simp only [hj, ite_true, P.panelSelector_at, Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
      exact (P.start_at A sc hK s H hr j).symm
    · rw [ite_eq_right (mt (H.live_iff i).mp hi)]
      exact (P.start_away A sc hK s i hi).symm

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open Assembly Coloring Rounds.Contraction

namespace Rates
variable (a : Rates)

def paintSize (d r : ℕ) :=
  let q := (d + 1) * r
  2 ^ ((Neighborhood.Check q).width + q + 1)

theorem paint (d r : ℕ) (hs : paintSize d r ≤ a.Y) :
    a.Host 213 (Neighborhood.paintCost a.m d r) := by
  let q := (d + 1) * r
  have ht : 2 ^ q ≤ a.Y :=
    (Nat.pow_le_pow_right (by decide) (by omega : q ≤ (Neighborhood.Check q).width + q + 1)).trans hs
  have hl := a.long
  have hx : 100 + (a.m + 2 ^ q) ≤ a.X := by omega
  have h₁ := Row.hosts (high (Nat.pow_le_pow_left hx 210))
  have h₂ := Row.hosts (Paid.scale (big (hs.trans a.incl)) 32)
  have h₃ : a.Host 1 (Neighborhood.Colors a.m q).width := by
    rw [Neighborhood.Colors, Format.width_vec, Format.width_addr]
    exact Row.hosts (big ((Nat.lt_two_pow_self (n := q)).trans_le (ht.trans a.incl)))
  exact ((h₁.scale 4).plus h₂).plus (h₃.scale 4)

end Rates

namespace Design
variable (a : Design) {F : Type} [Field F] (p : Prices F)

abbrev radius := 2 * a.U + 2
abbrev range := horizon a.U a.waves 0
abbrev own (e k : ℕ) := Boot.own a.d a.radius a.range e k
abbrev entryWidth (e k : ℕ) := (Boot.query a.d a.radius a.range e k).width
def entryCap (e k : ℕ) := 2 ^ a.h * (a.own e k).width
def entryCost (e k : ℕ) := Boot.cost a.m a.d a.h a.radius a.range e k
  (a.entryCap e k) (p.fee (a.m + a.d) (a.entryCap e k))

def coloringSize := Rates.paintSize a.d a.radius + Rates.paintSize a.d a.range

theorem entry_bound (e k : ℕ) (Z : Format) (X Y : ℕ)
    (hs : 10000 ≤ Y) (hl : 1000 + 10 * a.m + 10 * Y ≤ X)
    (hW : 1 + p.W ≤ Y) (hw : 1 + p.w ^ p.power ≤ X) (ht : 2 ^ a.d ≤ Y)
    (hb : a.entryWidth e k ≤ Y) (hc : a.coloringSize ≤ Y) :
    a.entryCost p e k Z ≤ 2 ^ a.m * X ^ 217 + (2 ^ (a.m + a.h) + Z.width) * Y ^ 217 := by
  let c : Rates := ⟨a.m, a.h, X, Y, hs, hl⟩
  let v := a.entryCap e k
  have he : a.entryWidth e k ≤ c.Y ^ 4 := hb.trans (Nat.le_self_pow (by decide) _)
  have hv : c.Row 4 v := by
    apply Rates.low
    refine le_trans ?_ he
    conv_rhs => rw [entryWidth, Boot.query, Format.width_pair]
    exact Nat.le_add_right ..
  have hf := c.fee p a.d v ht hW hw hv
  have hg := c.gather a.d v _ ht hv hf
  have hr := c.paint a.d a.radius ((Nat.le_add_right ..).trans hc)
  have hu := c.paint a.d a.range ((Nat.le_add_left ..).trans hc)
  have hrow := (c.rows a.d _ ht he).scale 500
  have h := Rates.Host.carry (z := Z.width) (((hr.plus hu).plus hg).plus hrow)
  rw [pow_add]
  refine le_trans ?_ (h.scale 4)
  unfold entryCost Boot.cost
  change _ + 4 * Z.width ≤ 4 * (_ + Z.width)
  rw [mul_add]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by decide)) _

end Design
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Design
open Assembly Coloring Rounds.Contraction
variable (a : Design) {F : Type} [Field F] (p : Prices F) (e k : ℕ)

abbrev lastWidth := a.widthAt (a.entryWidth e k) k a.waves

def arity := 3 + 2 * a.maxWidth (a.entryWidth e k) k

theorem entry_fits : 2 * a.entryWidth e k ≤ a.arity e k := by
  have h : a.entryWidth e k + k ≤ a.maxWidth (a.entryWidth e k) k := a.fits_width (Nat.zero_le _)
  unfold arity
  omega

theorem last_fits : a.lastWidth e k ≤ a.arity e k := by
  have h : a.lastWidth e k + k ≤ a.maxWidth (a.entryWidth e k) k := a.fits_width le_rfl
  unfold arity
  omega

def inflation := 10000 + a.coloringSize + 2 ^ a.hops + a.waves+
  2 * a.factor ^ a.waves * ((1 + 2 ^ a.d) * ((a.d + 1) * a.radius + (a.d + 1) * a.range + 2) + 1)

theorem arity_bound : a.arity e k ≤ a.inflation * (1 + e + k) := by
  have h₀ : a.entryWidth e k =
      (1 + 2 ^ a.d) * (e + (a.d + 1) * a.radius + (a.d + 1) * a.range + 2 + k) := by
    simp only [entryWidth, Boot.query, Boot.own, Format.width_pair, Format.width_vec, Format.width_addr]
    rw [Format.width_addr, Format.width_addr]
    ring
  have est (b c f x : ℕ) : 3 + 2 * (f * (b * (e + c + 2 + k) + k)) ≤
      (10000 + x + 2 * f * (b * (c + 2) + 1)) * (1 + e + k) := by ring_nf; omega
  unfold arity maxWidth inflation
  rw [h₀]
  simpa only [add_assoc] using est (1 + 2 ^ a.d) ((a.d + 1) * a.radius + (a.d + 1) * a.range)
    (a.factor ^ a.waves) (a.coloringSize + 2 ^ a.hops + a.waves)

def work (Z : Format) := a.entryCost p e k Z + a.price p (a.entryWidth e k) k Z

theorem work_split (Z : Format) :
    a.work p e k Z = a.work p e k (.addr 0) + (8 + 4 * a.waves) * Z.width := by
  simp only [work, entryCost, Boot.cost, price, totalCost, cost, Format.width_pair,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id]
  rw [Format.width_addr 0]
  ring

theorem work_bound (Z : Format) (X Y : ℕ) (hl : 1000 + 10 * a.m + 10 * Y ≤ X)
    (hW : 1 + p.W ≤ Y) (hw : 1 + p.w ^ p.power ≤ X) (hY : a.inflation * (1 + e + k) ≤ Y) :
    a.work p e k Z ≤ 2 ^ a.m * X ^ 218 + 2 ^ (a.m + a.h) * Y ^ 218 + (8 + 4 * a.waves) * Z.width := by
  rw [work_split]
  apply Nat.add_le_add_right
  have hi : a.inflation ≤ Y := (Nat.le_mul_of_pos_right _ (by omega)).trans hY
  have ha := (a.arity_bound e k).trans hY
  have h₀ := (a.entry_fits e k).trans ha
  have hs : 10000 ≤ Y ∧ a.coloringSize ≤ Y ∧ 2 ^ a.hops ≤ Y ∧ a.waves ≤ Y := by
    unfold inflation at hi
    generalize 2 ^ a.hops = z at hi ⊢
    omega
  let c : Rates := ⟨a.m, a.h, X, Y, hs.1, hl⟩
  have ht := (Nat.pow_le_pow_right (by decide : 0 < 2) a.degree_le_hops).trans hs.2.2.1
  have h₁ := a.entry_bound p e k (.addr 0) X Y hs.1 hl hW hw ht (by omega) hs.2.1
  have h₂ := a.price_bound p (a.entryWidth e k) k (.addr 0) X Y hs.1 hl hW hw hs.2.2.1
    (by unfold arity at ha; omega) hs.2.2.2
  rw [Format.width_addr, add_zero, pow_add] at h₁ h₂
  rw [pow_add]
  exact Rates.Paid.plus (show c.Host 217 _ from h₁) (show c.Host 215 _ from h₂)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Design
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Coloring Routing.Private Sphere.Surface.Local SphereScale
variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
    {a D T b d ℓ p l : ℕ} {θ L : ℝ}
    (P : Layer F x y) (B : P.template.Binning a D T (d * b) θ)
    (t : ∀ i, B.Trial (P.presents i) L)
    (sc : Scales ((4 * 5) ^ 300) ℓ D T (p ^ l) b d) (hK : SphereScale.Ready K ℓ D ((4 * 5) ^ 300) (p ^ l) b d)

abbrev panelRadius (D : ℕ) := 2 * D ^ 5 + 2

abbrev panelStates (ℓ : ℕ) := Σ i, ((t i).normal (panelRadius D)).Occupied → Shape (probes ℓ D) b d

abbrev panelWorld (i : P.panelStates B t ℓ) :=
  ((t i.1).normal (panelRadius D)).localWorld ((t i.1).atlas _) sc hK i.2

abbrev panelPort := B.Flags.pair (Fmt.payload B.target.m (P.groupedVolume B) P.height)

abbrev panelPayload (i : P.panelStates B t ℓ) (z : Val x) (w : Val y) : (P.panelPort B).obj :=
  ((P.masked B t (panelRadius D)).encode i.1 z w).2

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer

open Assembly Coloring Sphere.Surface.Local SphereScale
open scoped Classical
variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra K F] {x y : Wire}
    {a D T b d ℓ p l : ℕ} [ExpChar F p] {θ L : ℝ}
    (P : Layer F x y) (B : P.template.Binning a D T (d * b) θ)
    (t : ∀ i, B.Trial (P.presents i) L)

variable (sc : Scales (((4 * 5) ^ 300 : ℕ)) ℓ D T (p ^ l) b d) (hK : SphereScale.Ready K ℓ D (((4 * 5) ^ 300 : ℕ)) (p ^ l) b d)
    (hF : room ℓ D (((4 * 5) ^ 300 : ℕ)) *(2 * depth ℓ D (((4 * 5) ^ 300 : ℕ)) (p ^ l) (d * b) + 1) < Fintype.card F) (k : ℕ)

abbrev movedMenu := ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).menuAt hF (Input.panelMenu B.target hK k) k ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).waves le_rfl

abbrev moved : Snapshot.{1} F x y :=
  Sphere.Surface.Local.snapshot (P.panelWorld B t sc hK) (P.panelPort B) (P.panelPayload B t) ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).waves (P.movedMenu B hK hF k)

def motionCalls := insert (Input.panelTable B.target sc k) (((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).calls hF (Input.panelMenu B.target hK k) k)

theorem card_motionCalls : (P.motionCalls B sc hK hF k).card ≤ ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).waves + 1 :=
  (Finset.card_insert_le ..).trans (Nat.succ_le_succ (((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).card_calls ..))

variable {k} (q : Contraction.Prices F) {u : ℕ} {labels : Set (Table F)}

omit [Fintype F] [ExpChar F p] in
private theorem panelCity (i : P.panelStates B t ℓ) (v : Coloring.B B.target.m) (j : Coloring.B B.target.d) :
    (P.panelWorld B t sc hK i).atlas.graph v j ≠ v → ∃! l,
      (P.panelWorld B t sc hK i).atlas.graph ((P.panelWorld B t sc hK i).atlas.graph v j) l = v :=
  ((t i.1).atlas (panelRadius D)).reciprocal v j

omit [Field F] [Fintype F] [ExpChar F p] in
theorem panelWidth_eq (S : Scheme F) (G ℓ' D' b' d' p' l' k' : ℕ) :
    (Input.panelQuery S G ℓ' D' b' d' p' l' k').width =
    (Input.design S G ℓ' D' b' d' p' l').entryWidth S.ℓ k' := rfl

theorem movePanel (hk : Frame.budget F ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).chart ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).g ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).H ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).M ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).D ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).U ≤ 2 ^ k)
    (hw : B.target.m + ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).hops ≤ q.w) (hu : ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).arity B.target.ℓ k ≤ u)
    (ht : ↑(P.motionCalls B sc hK hF k) ⊆ labels) :
    Transforms F u labels
      (Sphere.Surface.Local.snapshot (P.panelWorld B t sc hK) (P.panelPort B) (P.panelPayload B t) 0
        (Input.panelMenu B.target hK k))
      (P.moved B t sc hK hF k) (((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).price q ((Input.panelQuery B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l k).width) k (P.panelPort B)) := by
  have ha : 3 ≤ u := (Nat.le_add_right ..).trans hu
  have hb : 2 * ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).maxWidth ((Input.panelQuery B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l k).width) k ≤ u := by
    rw [panelWidth_eq]
    exact (Nat.le_add_left ..).trans hu
  have ht' : ↑(((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).calls hF (Input.panelMenu B.target hK k) k) ⊆ labels := fun _ h => ht (Finset.mem_insert_of_mem h)
  have hu' : 0 < ((Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)).U := pow_pos sc.Dpos 5
  have h := priced_waves (a := (Input.design B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l)) (e := (Input.panelQuery B.target (((4 * 5) ^ 300 : ℕ)) ℓ D b d p l k).width) (k := k) (P.panelWorld B t sc hK) (P.panelPort B) (P.panelPayload B t)
    hF (Input.panelMenu B.target hK k) q hk (P.panelCity B t sc hK)
    ha hu' hw hb ht'
  exact h

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Scan
open Finset

abbrev Carry (I J : Type) [Fintype I] := Fin (Fintype.card I + 1) × (J → Bool)

def initial (I J : Type) [Fintype I] : Carry I J := (0, fun _ => false)

variable {I J : Type} [Fintype I]

def step (s : Carry I J) (d : I → Bool) (c : J → Bool) : Bool × Carry I J :=
  let n := s.1.val + ∑ i, (d i).toNat
  let b := decide (n % 2 = 1)
  (b, ⟨n / 2, by
    have h : (∑ i, (d i).toNat) ≤ Fintype.card I := by
      simpa using sum_le_sum (fun i (_ : i ∈ univ) => show (d i).toNat ≤ 1 by cases d i <;> decide)
    have := s.1.isLt
    unfold n
    omega⟩, fun j => if b = c j then s.2 j else b)

def column {A : Type} (l : A → ℕ) (t : ℕ) := fun i => (l i).testBit t

def run (l : I → ℕ) (c : J → ℕ) : ℕ → Carry I J
  | 0 => initial I J
  | t + 1 => (step (run l c t) (column l t) (column c t)).2

private theorem bitFromScan (x t : ℕ) : x.testBit t = decide (x / 2 ^ t % 2 = 1) := by
  simpa only [zero_add, Nat.testBit_zero] using Nat.testBit_add x 0 t

private theorem value (x t : ℕ) : (x.testBit t).toNat = x / 2 ^ t % 2 := by
  rw [bitFromScan]
  by_cases h : x / 2 ^ t % 2 = 1
  · simp [h]
  · have : x / 2 ^ t % 2 = 0 := by omega
    simp [this]

variable (l : I → ℕ) (c : J → ℕ)

private theorem split_sum (t : ℕ) :
    (∑ i, l i / 2 ^ t) = (∑ i, (column l t i).toNat) + 2 * (∑ i, l i / 2 ^ (t + 1)) := by
  rw [mul_sum, ←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [column, value, pow_succ, ←Nat.div_div_eq_div_mul]
  omega

theorem carry_eq (t : ℕ) : (∑ i, l i) / 2 ^ t = (run l c t).1.val + ∑ i, l i / 2 ^ t := by
  induction t with
  | zero => simp [run, initial]
  | succ t ih =>
    have hs := split_sum l t
    change (∑ i, l i) / 2 ^ (t + 1) =
      ((run l c t).1.val + ∑ i, (column l t i).toNat) / 2 + ∑ i, l i / 2 ^ (t + 1)
    conv_lhs => rw [pow_succ, ←Nat.div_div_eq_div_mul, ih, hs]
    omega

theorem digit (t : ℕ) :
    (step (run l c t) (column l t) (column c t)).1 = (∑ i, l i).testBit t := by
  rw [bitFromScan, carry_eq l c, split_sum l]
  unfold step
  dsimp only
  congr 2
  omega

private theorem extend (x y t : ℕ) :
    (if x.testBit t = y.testBit t then decide (y % 2 ^ t < x % 2 ^ t) else x.testBit t) =
      decide (y % 2 ^ (t + 1) < x % 2 ^ (t + 1)) := by
  have hx := Nat.mod_lt x (Nat.two_pow_pos t)
  have hy := Nat.mod_lt y (Nat.two_pow_pos t)
  rw [pow_succ, Nat.mod_mul, Nat.mod_mul, ←value x, ←value y]
  cases x.testBit t <;> cases y.testBit t <;> simp <;> omega

theorem compared (w : ℕ) (j : J) :
    (run l c w).2 j = decide (c j % 2 ^ w < (∑ i, l i) % 2 ^ w) := by
  induction w with
  | zero => simp [run, initial, Nat.mod_one]
  | succ t ih =>
    let b := (step (run l c t) (column l t) (column c t)).1
    change (if b = (c j).testBit t then (run l c t).2 j else b) = _
    rw [show b = (∑ i, l i).testBit t from digit l c t, ih]
    exact extend _ _ _

theorem greater (w : ℕ) (j : J) (h : ∑ i, l i < 2 ^ w) (h' : c j < 2 ^ w) :
    (run l c w).2 j = decide (c j < ∑ i, l i) := by
  rw [compared, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h']

end OAI.LinearAlgebra.MatrixExponent.Sphere.Scan
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Scan
open Finset Diagram

theorem packets {I : Type} [Fintype I] (n : I → ℕ) (R Q M : ℕ) (hp : 0 < R)
    (he : R * Q = ∑ i, padWidth R (n i)) (hQ : Q ≤ M) :
    (∑ i, (univ.filter fun t : Fin (M + 1) => t.val * R < n i).card) = Q := by
  choose k hk using fun i => dvd_padWidth hp (n i)
  have total : (∑ i, k i) = Q := by
    simp_rw [hk] at he
    rw [←mul_sum] at he
    exact Nat.eq_of_mul_eq_mul_left hp he.symm
  refine Eq.trans (sum_congr rfl fun i _ => ?_) total
  have hi : k i ≤ M :=
    (single_le_sum (fun j _ => Nat.zero_le (k j)) (mem_univ i)).trans (total.le.trans hQ)
  let b : Fin (M + 1) := ⟨k i, Nat.lt_succ_of_le hi⟩
  have lo := (le_padWidth R (n i)).trans_eq (hk i)
  have lt : R * k i < n i + R := by
    rw [←hk, padWidth]
    split_ifs with h
    · omega
    · have hn : n i % R ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
      omega
  rw [show (univ.filter fun t : Fin (M + 1) => t.val * R < n i) = Iio b by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_Iio]
    change t.val * R < n i ↔ t.val < k i
    rw [mul_comm t.val]
    constructor
    · exact fun h => Nat.lt_of_mul_lt_mul_left (h.trans_le lo)
    · intro h
      have hs := Nat.mul_le_mul_left R (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at hs
      omega]
  simp [b]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Scan
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme

open Coloring Finset
open scoped Classical
variable {F : Type} (S : Scheme F) (r : S.format.obj)

def skip (t : S.Span) :=
  ∑ i : B S.e with i < t.2 ∧ S.direction r (t.1, i) = S.direction r t, S.borderLen r (t.1, i)

theorem skip_gap {t u : S.Span} (hv : t.1 = u.1) (hd : S.direction r t = S.direction r u)
    (hlt : t.2 < u.2) : S.skip r t + S.borderLen r t ≤ S.skip r u := by
  obtain ⟨v, i⟩ := t
  obtain ⟨w, j⟩ := u
  change v = w at hv
  subst w
  change i < j at hlt
  let a (t : B S.e) := univ.filter (fun k => k < t ∧ S.direction r (v, k) = S.direction r (v, t))
  change (∑ k ∈ a i, S.borderLen r (v, k)) + S.borderLen r (v, i) ≤ ∑ k ∈ a j, S.borderLen r (v, k)
  rw [add_comm, ← sum_insert (f := fun k => S.borderLen r (v, k)) (show i ∉ a i by simp [a])]
  apply sum_le_sum_of_subset
  simp only [a, insert_subset_iff, mem_filter, mem_univ, true_and]
  refine ⟨⟨hlt, hd⟩, ?_⟩
  intro k hk
  simp only [mem_filter, mem_univ, true_and] at hk ⊢
  exact ⟨hk.1.trans hlt, hk.2.trans hd⟩

abbrev portIndex (z : S.Pin r) := (S.pattern r z.1.1).start z.1.1.2.2 z.1.2 + z.2.val

private theorem pin_lt {v : S.Vtx} {i j : B S.e} (hi : Fin (S.width r (v, i)))
    (hj : Fin (S.width r (v, j))) (h : S.direction r (v, i) = S.direction r (v, j)) (lt : i < j) :
    S.portIndex r ⟨(v, i), hi⟩ < S.portIndex r ⟨(v, j), hj⟩ := by
  have he := (S.pattern r v).start_left v.2.2 h lt
  exact ((Nat.add_lt_add_left hi.isLt _).trans_le he).trans_le (Nat.le_add_right ..)

private theorem sum_before {n : ℕ} (z : Fin n) :
    (∑ i : Fin n, if i.val < z.val then 1 else 0) = z.val := by
  rw [← sum_filter, ← card_eq_sum_ones, ← Fin.card_Iio z]
  congr 1
  ext i
  simp

private theorem count_span (v : S.Vtx) (j : B S.e) (t : Fin (S.width r (v, j)))
    (hj : S.peer r (v, j) = none) (i : B S.e) :
    (∑ k : Fin (S.width r (v, i)), if S.peer r (v, i) = none then
      if S.direction r (v, i) = S.direction r (v, j) ∧ S.portIndex r ⟨(v, i), k⟩ < S.portIndex r ⟨(v, j), t⟩
      then 1 else 0 else 0) =
      (if i < j ∧ S.direction r (v, i) = S.direction r (v, j) then S.borderLen r (v, i) else 0)
        + (if i = j then t.val else 0) := by
  rcases lt_trichotomy i j with ht|rfl|ht
  · by_cases hd : S.direction r (v, i) = S.direction r (v, j)
    · simp [ht, ht.ne, hd, S.pin_lt r _ t hd ht, borderLen]
    · simp [ht.ne, hd]
  · simp only [hj, ite_true, lt_self_iff_false, false_and, ite_false, zero_add, true_and, portIndex,
      Nat.add_lt_add_iff_left]
    exact sum_before t
  · by_cases hd : S.direction r (v, i) = S.direction r (v, j)
    · have hn (k) := (S.pin_lt r t k hd.symm ht).not_gt
      simp [ht.not_gt, ht.ne', hn]
    · simp [ht.ne', hd]

theorem skip_eq_card (z : S.exposed r) :
    Fintype.card {w : S.exposed r // w.val.1.1 = z.val.1.1 ∧ S.direction r w.val.1 = S.direction r z.val.1 ∧
      S.portIndex r w.val < S.portIndex r z.val} = S.skip r z.val.1 + z.val.2.val := by
  obtain ⟨⟨⟨v, j⟩, t⟩, hj⟩ := z
  let f (w : S.Pin r) := if w.1.1 = v ∧ S.direction r w.1 = S.direction r (v, j) ∧
    S.portIndex r w < S.portIndex r ⟨(v, j), t⟩ then 1 else 0
  rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter]
  change (∑ w : S.exposed r, f w.val) = S.skip r (v, j) + t.val
  rw [← sum_subtype (univ.filter (fun w : S.Pin r => S.peer r w.1 = none)) mem_filter_univ f,
    sum_filter, Fintype.sum_sigma, Fintype.sum_prod_type, sum_eq_single v]
  · simp only [f, true_and, S.count_span r v j t hj, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
      skip, sum_filter]
  · intro w _ hw
    simp [f, hw]
  · simp

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Packing Transcript
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {r : S.format.obj}
    {G : Diagram F x y} (p : S.Presentation r G) (h : p.Directed)

private theorem boundary_place (j : slots x ⊕ slots y) :
    (p.boundary j).val.1.1 = p.vertex (portEnd G j) := by
  cases j with
  | inl i => exact p.end_station (.inl (.inl i))
  | inr i => exact p.end_station (.inr (.inl i))

private theorem boundary_side (j : slots x ⊕ slots y) :
    S.direction r (((p.toOrdered h)).boundary j).val.1 = j.isRight := by
  have hh : ((p.toOrdered h)).Directed := by unfold Directed; rw [p.ordered_ends h]; exact h
  cases j with
  | inl i => exact hh (.inl (.inl i))
  | inr i => exact hh (.inr (.inl i))

private theorem wire_index (v : ((p.ordered h)).V) (i : Fin (((p.ordered h)).arity v)) :
    let e := ((p.ordered h)).endAt ⟨v, i⟩
    i.val = (if e.isRight then wd (((p.ordered h)).table v).1 else 0) +
      S.portIndex r (((p.toOrdered h)).ends e) := by
  let pos : ((p.ordered h)).Port v ≃ Fin (((p.ordered h)).arity v) := positions (.pair (((p.ordered h)).table v).1 (((p.ordered h)).table v).2.1)
  obtain ⟨j, rfl⟩ := pos.surjective i
  have ht : ((p.ordered h)).endAt ⟨v, pos j⟩ = ((p.ordered h)).portEquiv ⟨v, j⟩ := by
    change ((p.ordered h)).portEquiv ⟨v, pos.symm (pos j)⟩ = _
    rw [pos.symm_apply_apply]
  dsimp only
  rw [ht, ((p.toOrdered h)).toSeating.ends_at]
  let A := S.pattern r (p.vertex v)
  cases j with
  | inl t =>
    change _ = 0 + _
    rw [Nat.zero_add]
    exact A.position_left _ t
  | inr t =>
    exact congrArg (wd (((p.ordered h)).table v).1 + ·) (A.position_right _ t)

private theorem exterior_increasing {B : Type} (v : ((p.ordered h)).V) (d : Bool)
    (pick : Boundary x y ⊕ ((p.ordered h)).E → Option B) (f : B → ((p.ordered h)).End)
    (spec : ∀ e b, pick (((p.ordered h)).endWire e) = some b → e = f b) (side : ∀ b, (f b).isRight = d) :
    List.Pairwise (fun a b => S.portIndex r (((p.toOrdered h)).ends (f a)) < S.portIndex r (((p.toOrdered h)).ends (f b)))
      ((List.ofFn (((p.ordered h)).wireAt v)).filterMap pick) := by
  rw [List.pairwise_filterMap, List.pairwise_ofFn]
  intro i j hij a ha b hb
  rw [Diagram.wireAt_eq] at ha hb
  have hi := p.wire_index h v i
  have hj := p.wire_index h v j
  dsimp only at hi hj
  rw [spec _ _ ha, side] at hi
  rw [spec _ _ hb, side] at hj
  omega

omit [Field F] in
private theorem rank_index {n : ℕ} (f : Fin n → S.exposed r) (v : S.Vtx) (d : Bool)
    (here : ∀ j, (f j).val.1.1 = v) (dir : ∀ j, S.direction r (f j).val.1 = d)
    (onto : ∀ w : S.exposed r, w.val.1.1 = v → S.direction r w.val.1 = d → ∃ j, f j = w)
    (mono : StrictMono (fun j => S.portIndex r (f j).val)) (i : Fin n) :
    i.val = S.skip r (f i).val.1 + (f i).val.2.val := by
  let A := {w : S.exposed r // w.val.1.1 = (f i).val.1.1 ∧
    S.direction r w.val.1 = S.direction r (f i).val.1 ∧ S.portIndex r w.val < S.portIndex r (f i).val}
  let cast (j : Fin i.val) := Fin.castLE i.isLt.le j
  let g (j : Fin i.val) : A :=
    ⟨f (cast j), (here _).trans (here i).symm, (dir _).trans (dir i).symm, mono (show cast j < i from j.isLt)⟩
  have bij : Function.Bijective g := by
    constructor
    · intro a b he
      have e : f (cast a) = f (cast b) := congrArg Subtype.val he
      have eq : cast a = cast b := by apply mono.injective; dsimp only; rw [e]
      exact Fin.ext (congrArg (fun i : Fin n => i.val) eq)
    · rintro ⟨w, hv, hd, ht⟩
      obtain ⟨j, rfl⟩ := onto w (hv.trans (here i)) (hd.trans (dir i))
      have lt : j < i := mono.lt_iff_lt.mp ht
      exact ⟨⟨j.val, lt⟩, Subtype.ext rfl⟩
  exact (Fintype.card_fin _).symm.trans ((Fintype.card_congr (Equiv.ofBijective g bij)).trans (S.skip_eq_card r (f i)))

private theorem exterior_skip {B : Type} (v : ((p.ordered h)).V) (d : Bool)
    (push : B → slots x ⊕ slots y) (rows : List B)
    (side : ∀ b, (push b).isRight = d)
    (onto : ∀ c, c.isRight = d → ∃ b, push b = c)
    (mem : ∀ b, b ∈ rows ↔ portEnd ((p.ordered h)) (push b) = v)
    (incr : rows.Pairwise (fun a b => S.portIndex r (((p.toOrdered h)).boundary (push a)).val <
      S.portIndex r (((p.toOrdered h)).boundary (push b)).val)) (i : Fin rows.length) :
    let e := (((p.toOrdered h)).boundary (push (rows.get i))).val
    e.1.1 = p.vertex v ∧ S.direction r e.1 = d ∧ i.val = S.skip r e.1 + e.2.val := by
  let f (j : Fin rows.length) := ((p.toOrdered h)).boundary (push (rows.get j))
  have here (j : Fin rows.length) : (f j).val.1.1 = ((p.toOrdered h)).vertex v := by
    unfold f
    rw [boundary_place, (mem _).mp (rows.get_mem j)]
  have dir (j : Fin rows.length) : S.direction r (f j).val.1 = d :=
    (p.boundary_side h _).trans (side _)
  have mono : StrictMono (fun j => S.portIndex r (f j).val) :=
    fun _ _ h => (List.pairwise_iff_get.mp incr) _ _ h
  refine ⟨here i, dir i, rank_index f _ _ here dir ?_ mono i⟩
  intro w hv hd
  obtain ⟨c, rfl⟩ := ((p.toOrdered h)).boundary.surjective w
  obtain ⟨b, rfl⟩ := onto c ((p.boundary_side h c).symm.trans hd)
  have hb : b ∈ rows := (mem b).mpr (((p.toOrdered h)).vertex.injective ((boundary_place ((p.toOrdered h)) _).symm.trans hv))
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  exact ⟨j, rfl⟩

theorem skipLeft (v : ((p.ordered h)).V) (i : Fin (((p.ordered h)).extLeft v).length) :
    let e := (((p.toOrdered h)).boundary (.inl ((((p.ordered h)).extLeft v).get i))).val
    e.1.1 = p.vertex v ∧ S.direction r e.1 = false ∧ i.val = S.skip r e.1 + e.2.val := by
  refine p.exterior_skip h v false Sum.inl _ (fun _ => rfl) ?_ (((p.ordered h)).mem_extLeft v) ?_ i
  · rintro (a|b) <;> simp
  · apply p.exterior_increasing h v false Diagram.pickLeft (fun a => .inl (.inl a)) _ (fun _ => rfl)
    rintro ((a|e)|(b|e)) t <;> simp [Diagram.endWire, Diagram.pickLeft]

theorem skipRight (v : ((p.ordered h)).V) (i : Fin (((p.ordered h)).extRight v).length) :
    let e := (((p.toOrdered h)).boundary (.inr ((((p.ordered h)).extRight v).get i))).val
    e.1.1 = p.vertex v ∧ S.direction r e.1 = true ∧ i.val = S.skip r e.1 + e.2.val := by
  refine p.exterior_skip h v true Sum.inr _ (fun _ => rfl) ?_ (((p.ordered h)).mem_extRight v) ?_ i
  · rintro (a|b) <;> simp
  · apply p.exterior_increasing h v true Diagram.pickRight (fun a => .inr (.inl a)) _ (fun _ => rfl)
    rintro ((a|e)|(b|e)) t <;> simp [Diagram.endWire, Diagram.pickRight]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open Assembly Coloring Finset
open scoped Classical

theorem Assembly.Scheme.exteriorRead {F : Type} (S : Scheme F) (l : B S.ℓ) (i : B S.k) (b : Bool) :
    S.extWidth l (some i) b = ∑ j : B S.e,
      if (S.decode l).peer i j = none ∧ (S.decode l).direction i j = b then (S.decode l).width i j else 0 := by
  simp only [Scheme.extWidth, Option.elim_some, Fintype.card_subtype, card_filter, Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : (S.decode l).peer i j = none ∧ (S.decode l).direction i j = b <;> simp [h]

namespace Rounds.Input
variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}

private theorem incident_bits (P : Input F x y h D T r g W) (v : P.diagram.V) :
    r * (P.grid.uses v).card = (∑ e, if P.diagram.source e = v then 1 else 0) +
      ∑ e, if P.diagram.target e = v then 1 else 0 := by
  let hit (p : P.Edges × Fin r) := if P.grid.src p.1 = v ∨ P.grid.dst p.1 = v then 1 else 0
  have count : r * (P.grid.uses v).card = ∑ p, hit p := by
    rw [Fintype.sum_prod_type, Sphere.Grid.uses, card_filter, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : P.grid.src e = v ∨ P.grid.dst e = v <;> simp [hit, h]
  rw [count, ← P.packets.bits.sum_comp, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp only [hit, grid, P.packets.left, P.packets.right]
  by_cases he : P.diagram.source e = v
  · have ht : P.diagram.target e ≠ v := fun hh => P.loopless e (he.trans hh.symm)
    simp [he, ht]
  · simp [he]

variable [Field F] {S : Scheme F} {row : S.format.obj} (P : Input F x y S.h D T r g W)
  (pres : S.Presentation row P.diagram)

theorem packetRead (v : ((P.diagram)).V) :
    r * (P.grid.uses v).card = ∑ j : B S.e,
      if ((S.pattern row (pres.vertex v)).peer (pres.vertex v).2.2 j).isSome
      then S.width row (pres.vertex v, j) else 0 := by
  let f (i : ((P.diagram)).End) := if ((P.diagram)).station i = v ∧ (S.peer row (pres.toSeating.ends i).1).isSome then 1 else 0
  have hin (e : ((P.diagram)).E) : (S.peer row (pres.toSeating.ends (.inl (.inr e))).1).isSome := by
    rw [(pres.internal e).1]; rfl
  have hout (e : ((P.diagram)).E) : (S.peer row (pres.toSeating.ends (.inr (.inr e))).1).isSome := by
    rw [(pres.proper _ _ (pres.internal e).1).1]; rfl
  have ht : r * (P.grid.uses v).card = ∑ i, f i := by
    rw [incident_bits]
    simp only [Diagram.End, Fintype.sum_sum_type, f, pres.input, pres.output, hin, hout,
      Option.isSome_none, Bool.false_eq_true, and_false, and_true, ↓reduceIte, sum_const_zero, zero_add]
    rfl
  rw [ht, ← ((P.diagram)).portEquiv.sum_comp, Fintype.sum_sigma, Fintype.sum_eq_single v]
  · let c (t : S.LocalPin row (pres.vertex v)) := if (S.peer row (pres.vertex v, t.1)).isSome then 1 else 0
    have hc (t : ((P.diagram)).Port v) : f (((P.diagram)).portEquiv ⟨v, t⟩) = c (pres.pin v t) := by
      simp only [f, Diagram.station_port, true_and, pres.toSeating.ends_at]
      rfl
    simp only [hc]
    rw [(pres.pin v).sum_comp c, Fintype.sum_sigma]
    refine sum_congr rfl fun j _ => ?_
    cases hp : (S.pattern row (pres.vertex v)).peer (pres.vertex v).2.2 j <;>
      simp [c, Scheme.peer, hp]
  · intro u hu
    exact sum_eq_zero fun t _ => by simp [f, Diagram.station_port, hu]

end Rounds.Input
end OAI.LinearAlgebra.MatrixExponent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Finset
open scoped Classical

namespace Pattern
variable {F : Type} {d k e : ℕ} (A : Assembly.Pattern F d k e) (i : B k)

def total (b : (Bool × B d × B k)) := ∑ j, if A.target i j = some b.2 ∧ A.direction i j = b.1 then A.width i j else 0

private abbrev hit (b : (Bool × B d × B k)) (j : B e) := A.target i j = some b.2 ∧ A.direction i j = b.1

private theorem slice_total {b : (Bool × B d × B k)} {j : B e} (h : A.hit i b j) :
    Fintype.card (A.Slice i j) = A.total i b := by
  simp only [Slice, Fintype.card_subtype, card_filter, Fintype.sum_sigma, total, h.1, h.2]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : A.target i s = some b.2 ∧ A.direction i s = b.1 <;> simp [hs]

private def groupMarks (b : (Bool × B d × B k)) :=
  (univ.filter fun s => 0 < A.width i s ∧ A.hit i b s).image (A.mark i)

private theorem marks_eq {b : (Bool × B d × B k)} {j : B e} (h : A.hit i b j) :
    A.marks i j = A.groupMarks i b := by
  ext a
  simp only [marks, groupMarks, mem_image, mem_univ, mem_filter, true_and]
  constructor
  · rintro ⟨⟨⟨s, n⟩, ht, hd⟩, he⟩
    exact ⟨s, ⟨n.pos, ht.trans h.1, hd.trans h.2⟩, he⟩
  · rintro ⟨s, ⟨hs, ht, hd⟩, he⟩
    exact ⟨⟨⟨s, ⟨0, hs⟩⟩, ht.trans h.1.symm, hd.trans h.2.symm⟩, he⟩

private theorem mark_unique {s t : B e} (hd : A.direction i s = A.direction i t)
    (hm : A.mark i s = A.mark i t) : s = t := by
  unfold mark at hm
  rw [hd] at hm
  split_ifs at hm
  · exact congrArg Prod.snd hm
  · exact congrArg Prod.fst hm

private theorem extra_total (R : ℕ) (b : (Bool × B d × B k)) :
    (∑ j, if A.hit i b j then A.extra i j R else 0) = Diagram.padWidth R (A.total i b) - A.total i b := by
  by_cases hb : (A.groupMarks i b).Nonempty
  · have hp : pick (A.groupMarks i b) ∈ A.groupMarks i b := by rw [pick, dite_eq_left hb]; exact hb.choose_spec
    obtain ⟨j, hj, he⟩ := mem_image.mp hp
    obtain ⟨hw, hj⟩ := (mem_filter.mp hj).2
    rw [Fintype.sum_eq_single j]
    · rw [ite_eq_left hj, extra, marks_eq A i hj, ite_eq_left ⟨hw, by rw [hj.1]; rfl, he⟩, slice_total A i hj]
    · intro s hs
      by_cases ht : A.hit i b s
      · have hn : A.mark i s ≠ pick (A.marks i s) := by
          rw [marks_eq A i ht, ← he]
          exact fun hu => hs (mark_unique A i (ht.2.trans hj.2.symm) hu)
        simp [ht, extra, hn]
      · exact ite_eq_right ht
  · have zero {s} (hs : A.hit i b s) : A.width i s = 0 := Nat.eq_zero_of_not_pos fun hw =>
      hb ⟨_, mem_image_of_mem (A.mark i) (mem_filter.mpr ⟨mem_univ s, hw, hs⟩)⟩
    have ht : A.total i b = 0 := by
      unfold total
      exact sum_eq_zero fun j _ => by split_ifs with hj; exact zero hj; rfl
    rw [ht, Diagram.padWidth_zero, Nat.sub_self]
    refine sum_eq_zero fun j _ => ?_
    split_ifs with hj
    · simp [extra, zero hj]
    · rfl

private theorem regroup (f : B e → ℕ) :
    (∑ j, if (A.peer i j).isSome then f j else 0) = ∑ b : (Bool × B d × B k), ∑ j, if A.hit i b j then f j else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  cases ht : A.peer i j with
  | none => simp [hit, target, ht]
  | some p =>
    let b : (Bool × B d × B k) := (A.direction i j, p.1, p.2.1)
    have hb : A.hit i b j := by simp [hit, target, ht, b]
    rw [Fintype.sum_eq_single b]
    · rw [ite_eq_left hb]; rfl
    · intro c hc
      exact ite_eq_right fun he => hc (Prod.ext he.2.symm (Option.some.inj (he.1.symm.trans hb.1)))

variable [Zero F]

private theorem expanded (R : ℕ) :
    (∑ j, if ((A.padded R).peer i j).isSome then (A.padded R).width i j else 0) =
      ∑ j, if (A.peer i j).isSome then A.width i j + A.extra i j R else 0 := by
  rw [← (tag e).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  cases hp : A.peer i j <;> simp [padded, length, hp, add_comm]

theorem packetCount (A : Assembly.Pattern F d k e) (R : ℕ) (i : B k) :
    (∑ j, if ((A.padded R).peer i j).isSome then (A.padded R).width i j else 0) =
      ∑ b : (Bool × B d × B k), Diagram.padWidth R (A.total i b) := by
  rw [expanded, regroup]
  refine sum_congr rfl fun b _ => ?_
  calc
    _ = A.total i b + ∑ j, if A.hit i b j then A.extra i j R else 0 := by
      rw [total, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : A.hit i b j <;> simp only [h, hit, and_self, ↓reduceIte, add_zero]
    _ = _ := by rw [extra_total, Nat.add_sub_of_le (Diagram.le_padWidth R _)]

private theorem exterior (R : ℕ) (b : Bool) :
    (∑ j, if (A.padded R).peer i j = none ∧ (A.padded R).direction i j = b
      then (A.padded R).width i j else 0) =
    ∑ j, if A.peer i j = none ∧ A.direction i j = b then A.width i j else 0 := by
  rw [← (tag e).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  cases hp : A.peer i j <;> simp [padded, length, extra, target, hp]

end Pattern

theorem Scheme.padded_extWidth {F : Type} [Field F] (S : Scheme F) (R : ℕ) (l : B S.ℓ)
    (i : Option (B S.k)) (b : Bool) : (S.padded R).extWidth l i b = S.extWidth l i b := by
  cases i with
  | none => rfl
  | some i =>
    rw [Scheme.exteriorRead, Scheme.exteriorRead]
    exact (S.decode l).exterior i R b

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Boot
open Coloring Neighborhood
variable {F : Type} [Field F] {I : Type*} {u m d h r s e k v n : ℕ} {L : Set (Table F)}

private theorem map_colored (hu : 3 ≤ u) (hr : 0 < r) (hs : 0 < s) :
    Map F u L (source m d h e k) (Fmt.rows m d h (own d r s e k)) (colored r s) (paintCost m d r + paintCost m d s + 100 * ((Fmt.rows m d h (own d r s e k))).width) := by
  let X := ((source m d h e k)).pair ((Neighborhood.Rows m d).pair (Neighborhood.Rows m d))
  let Z := ((source m d h e k)).pair ((Colors m ((d + 1) * r)).pair (Colors m ((d + 1) * s)))
  let start : ((source m d h e k)).obj → X.obj := fun z => (z, fun i => (z.1 i).1, fun i => (z.1 i).1)
  let pin : X.pins → ((source m d h e k)).pins
    | .inl j => j
    | .inr (.inl (i, j)) => .inl (i, .inl j)
    | .inr (.inr (i, j)) => .inl (i, .inl j)
  have pre : Circuit F (source m d h e k) X start (((source m d h e k)).width + 2 * X.width) :=
    Circuit.project pin (by rintro x (j|⟨i, j⟩|⟨i, j⟩) <;> rfl)
  let finish : Z.obj → ((Fmt.rows m d h (own d r s e k))).obj := fun z i =>
    ((z.1.1 i).1, fun j => ((z.1.1 i).2 j, z.2.1 i, z.2.2 i, z.1.2 i j))
  let out : ((Fmt.rows m d h (own d r s e k))).pins → Z.pins
    | (i, .inl j) => .inl (.inl (i, .inl j))
    | (i, .inr (j, .inl k)) => .inl (.inl (i, .inr (j, k)))
    | (i, .inr (_, .inr (.inl k))) => .inr (.inl (i, k))
    | (i, .inr (_, .inr (.inr (.inl k)))) => .inr (.inr (i, k))
    | (i, .inr (j, .inr (.inr (.inr k)))) => .inl (.inr (i, j, k))
  have post : Circuit F Z (Fmt.rows m d h (own d r s e k)) finish (Z.width + 2 * ((Fmt.rows m d h (own d r s e k))).width) :=
    Circuit.project out (by rintro x ⟨i, j|⟨j, k|k|k|k⟩⟩ <;> rfl)
  have pair := (paint (L := L) m d r hr hu).par (paint m d s hs hu)
  have mid := (Map.circuit hu (Circuit.id F (source m d h e k))).par pair
  have comp := ((Map.circuit hu pre).comp mid).comp (Map.circuit hu post)
  have hw : ((source m d h e k)).width ≤ ((Fmt.rows m d h (own d r s e k))).width := by
    simp only [source, Fmt.rows, selectors, own, Format.width_pair, Format.width_vec, mul_add]
    omega
  have hx : X.width ≤ 3 * ((Fmt.rows m d h (own d r s e k))).width := by
    simp only [X, Format.width_pair] at hw ⊢
    have hp : (Neighborhood.Rows m d).width ≤ ((Fmt.rows m d h (own d r s e k))).width := by
      simp only [Neighborhood.Rows, Fmt.rows, Format.width_vec, Format.width_pair, mul_add]; omega
    omega
  have hz : Z.width ≤ 3 * ((Fmt.rows m d h (own d r s e k))).width := by
    have w (q : ℕ) : (Colors m q).width ≤ (Format.vec m (.vec h (.addr (q + 1)))).width := by
      simp only [Colors, Format.width_vec]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
    have h₁ := w ((d + 1) * r)
    have h₂ := w ((d + 1) * s)
    simp only [Z, Fmt.rows, own, Format.width_pair, Format.width_vec, mul_add] at *
    omega
  exact comp.mono (by omega)

private theorem computes_around (hu : 3 ≤ u) (hr : 0 < r) (hs : 0 < s)
    (ht : Access F u L (m + d) v n) (hv : 2 ^ h * ((own d r s e k)).width ≤ v)
    (z : I → ((source m d h e k)).obj) (sym : ∀ i, Fmt.Reciprocal (.vec h (.addr e)) (z i).1) :
    Assembly.Computes F u L (source m d h e k) (Fmt.rows m d h (query d r s e k)) z (around r s ∘ z) (fun _ => 1)
      (paintCost m d r + paintCost m d s + gatherCost m d v n + 200 * ((Fmt.rows m d h (query d r s e k))).width) := by
  let G := Format.vec h (own d r s e k)
  let V := Format.vec m (.vec d G)
  let X := ((Fmt.rows m d h (own d r s e k))).pair V
  let y := colored r s ∘ z
  have pre := Computes.of_map (x := z) (y := y) (map_colored (L := L) hu hr hs) (fun _ => rfl)
  have get := gather_neighbors G hu ht ((Format.width_vec _ _).le.trans hv) y (fun i => sym i)
  have stay := Computes.of_map (x := y) (Map.circuit (L := L) hu (Circuit.id F (Fmt.rows m d h (own d r s e k)))) (fun _ => rfl)
  have mid := pre.comp (Computes.pair hu stay get)
  let f : X.obj → ((Fmt.rows m d h (query d r s e k))).obj := fun x i => ((x.1 i).1, fun j => ((x.1 i).2 j, fun l => x.2 i l j))
  let pin : ((Fmt.rows m d h (query d r s e k))).pins → X.pins
    | (i, .inl j) => .inl (i, .inl j)
    | (i, .inr (j, .inl k)) => .inl (i, .inr (j, k))
    | (i, .inr (j, .inr (l, k))) => .inr (i, l, j, k)
  have hp : Circuit F X (Fmt.rows m d h (query d r s e k)) f (X.width + 2 * ((Fmt.rows m d h (query d r s e k))).width) :=
    Circuit.project pin (by rintro x ⟨i, j|⟨j, k|⟨l, k⟩⟩⟩ <;> rfl)
  have all := mid.comp (Computes.of_map (y := around r s ∘ z) (Map.circuit hu hp) (fun _ => rfl))
  simp only [mul_one] at all
  have hw : X.width = ((Fmt.rows m d h (query d r s e k))).width := by
    simp only [X, V, G, Fmt.rows, query, Format.width_pair, Format.width_vec]
    ring
  have hw' : ((Fmt.rows m d h (own d r s e k))).width ≤ X.width := by simp only [X, Format.width_pair]; omega
  exact all.mono (by omega)

theorem computes (hu : 3 ≤ u) (hr : 0 < r) (hs : 0 < s)
    (ht : Access F u L (m + d) v n) (hv : 2 ^ h * ((own d r s e k)).width ≤ v)
    (z : I → ((source m d h e k)).obj) (sym : ∀ i, Fmt.Reciprocal (.vec h (.addr e)) (z i).1)
    (f : ((query d r s e k)).obj → (Format.addr ((query d r s e k)).width).obj) (w : ((query d r s e k)).obj → F)
    (hw : 2 * ((query d r s e k)).width ≤ u) (hg : weightTable f w ∈ L) (Z : Format) :
    ∃ a, Assembly.Computes F u L (source m d h e k) (Fmt.rows m d h (.addr ((query d r s e k)).width))
      z (Fmt.update f ∘ around r s ∘ z) (Fmt.weight w ∘ around r s ∘ z) a ∧
      a + 4 * (selectors m h k).width + 4 * Z.width ≤ cost m d h r s e k v n Z := by
  have he := computes_around hu hr hs ht hv z sym
  have call := computes_update f w hu (by rw [Format.width_addr, ← two_mul]; exact hw) hg (around r s ∘ z)
  have hh := he.comp call
  simp only [one_mul] at hh
  refine ⟨_, hh, ?_⟩
  have hk : k + 1 ≤ ((query d r s e k)).width := by
    simp only [query, own, Format.width_pair, Format.width_vec, Format.width_addr]
    rw [Format.width_addr]
    omega
  have hk' := Nat.mul_le_mul_left (2 ^ m) (Nat.mul_le_mul_left (2 ^ h) hk)
  simp only [cost, updateCost, Fmt.rows, selectors, Format.width_pair, Format.width_vec, Format.width_addr,
    mul_add, mul_one] at hk' ⊢
  rw [mul_left_comm (2 ^ m) 4]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Boot
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly Coloring Routing.Private Sphere.Surface.Local SphereScale
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
    {a D T b d ℓ p l : ℕ} {θ L : ℝ}
    (P : Layer F x y) (B : P.template.Binning a D T (d * b) θ)
    (t : ∀ i, B.Trial (P.presents i) L)
    (sc : Scales ((4 * 5) ^ 300) ℓ D T (p ^ l) b d) (hK : SphereScale.Ready K ℓ D ((4 * 5) ^ 300) (p ^ l) b d)
    {k u v n : ℕ} {labels : Set (Table F)}

private theorem selector_sum {I : Type} [Fintype I] {A C Z : Format} [Fintype C.obj]
    (sel : Transcript.Selector I C.obj) (z : Z.obj) (fn : C.obj → A.obj → F)
    (out : C.obj → A.obj) (weight : C.obj → F)
    (he : ∀ c v, fn c v = if out c = v then weight c else 0)
    (hw : ∀ c, weight c = (sel.read c).elim 0 (fun _ => 1)) (u : (A.pair Z).obj) :
    (∑ c, fn c u.1) * (if z = u.2 then 1 else 0) =
      ∑ i, @ite F ((out (sel.write i), z) = u) (Classical.propDecidable _) 1 0 := by
  obtain ⟨q, w⟩ := u
  have term (c : C.obj) : fn c q =
      (sel.read c).elim 0 (fun i => if out (sel.write i) = q then 1 else 0) := by
    rw [he, hw]
    cases h : sel.read c with
    | none => simp
    | some i => rw [(sel.valid c i).mp h]; rfl
  simp only [term, Transcript.Selector.sum, Prod.mk.injEq]
  by_cases h : z = w <;> simp [h]

section Kernel
variable {g : ℕ} (S : Scheme F) (sc' : Scales g ℓ D T (p ^ l) b d) (Z : Format)

private theorem panel_kernel {J : Type*} (inp : J → S.format.obj)
    (recip : ∀ j, Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) (inp j))
    (choices : J → Type) [∀ i, Fintype (choices i)]
    (sel : ∀ i, Transcript.Selector (choices i) (Boot.selectors S.m S.h k).obj)
    (valid : ∀ i c, Fmt.weight (Input.panelGuard S sc' k) (Input.panelAround S sc' (inp i) c) =
        ((sel i).read c).elim 0 (fun _ => 1))
    (hu : 3 ≤ u) (ht : Access F u labels (S.m + S.d) v n)
    (hv : 2 ^ S.h * (Boot.own S.d (panelRadius D) (horizon (D ^ 5) (Design.waves (Input.design S g ℓ D b d p l)) 0) S.ℓ k).width ≤ v)
    (hw : 2 * ((Input.panelQuery S g ℓ D b d p l k)).width ≤ u) (hg : Input.panelTable S sc' k ∈ labels) :
    ∃ f, Kernel F u labels (S.format.pair Z) (((Design.port (Input.design S g ℓ D b d p l) (Format.width (Input.panelQuery S g ℓ D b d p l k)))).pair Z) f
      (Boot.cost S.m S.d S.h (panelRadius D) (horizon (D ^ 5) (Design.waves (Input.design S g ℓ D b d p l)) 0) S.ℓ k v n Z) ∧
      ∀ i w q, f (inp i, w) q = ∑ j, @ite F ((Input.panelTape S sc' (inp i) ((sel i).write j), w) = q)
        (Classical.propDecidable _) 1 0 := by
  let C := Boot.selectors S.m S.h k
  let z : J × C.obj → (Boot.source S.m S.d S.h S.ℓ k).obj := fun i => (inp i.1, i.2)
  have hr : 0 < (panelRadius D) := Nat.succ_pos _
  have hs : 0 < (horizon (D ^ 5) (Design.waves (Input.design S g ℓ D b d p l)) 0) := Nat.succ_pos _
  obtain ⟨_, ⟨f, hf, he⟩, hc⟩ := Boot.computes hu hr hs ht hv z
    (fun i => recip i.1) (Design.number (Input.panelQuery S g ℓ D b d p l k)) (Input.panelGuard S sc' k) hw hg Z
  let _ := Fintype.ofFinite C.obj
  have ker := (Kernel.sum_hidden (C := C) hu hf).par (Map.circuit hu (Circuit.id F Z))
  refine ⟨_, ker.mono hc, fun i w q => ?_⟩
  exact selector_sum (A := (Design.port (Input.design S g ℓ D b d p l) (Format.width (Input.panelQuery S g ℓ D b d p l k)))) (Z := Z) (C := C) (sel i)
    w (fun c => f (z (i, c))) (Input.panelTape S sc' (inp i))
    (fun c => Fmt.weight (Input.panelGuard S sc' k) (Input.panelAround S sc' (inp i) c))
    (fun c v => he (i, c) v) (valid i) q

end Kernel

theorem installPanel (hk : initialChoices ℓ D b d ≤ 2 ^ k) (hu : 3 ≤ u)
    (ht : Access F u labels (((B.target)).m + ((B.target)).d) v n) (hv : 2 ^ ((B.target)).h * (Boot.own ((B.target)).d (panelRadius D) (horizon (D ^ 5) (Design.waves (Input.design (B.target) ((4 * 5) ^ 300) ℓ D b d p l)) 0) ((B.target)).ℓ k).width ≤ v)
    (hw : 2 * ((Input.panelQuery (B.target) ((4 * 5) ^ 300) ℓ D b d p l k)).width ≤ u) (hg : Input.panelTable (B.target) sc k ∈ labels) :
    Transforms F u labels (P.masked B t (panelRadius D))
      (Sphere.Surface.Local.snapshot (P.panelWorld B t sc hK) (P.panelPort B) (P.panelPayload B t) 0 (Input.panelMenu (B.target) hK k))
      (Boot.cost ((B.target)).m ((B.target)).d ((B.target)).h (panelRadius D) (horizon (D ^ 5) (Design.waves (Input.design (B.target) ((4 * 5) ^ 300) ℓ D b d p l)) 0) ((B.target)).ℓ k v n (P.panelPort B)) := by
  have hr : 2 ≤ (panelRadius D) := Nat.le_add_left _ _
  let choices (i : P.State) := ((t i).normal (panelRadius D)).Occupied → Shape (probes ℓ D) b d
  let sel (i : P.State) := ((t i).normal (panelRadius D)).panelSelector ((t i).atlas (panelRadius D)) hk
  obtain ⟨f, hf, he⟩ := panel_kernel (B.target) sc (P.panelPort B) (fun i => B.data (P.data i))
    (fun i => ((t i).atlas (panelRadius D)).reciprocal) choices sel
    (fun i c => ((t i).normal (panelRadius D)).panelWeight ((t i).atlas (panelRadius D)) sc ((t i).placed (panelRadius D)) hk c)
    hu ht hv hw hg
  refine ⟨f, hf, fun i => ?_⟩
  let I := (t i).normal (panelRadius D)
  let H := (t i).atlas (panelRadius D)
  let next (s : I.Occupied → Shape (probes ℓ D) b d) :=
    I.panelCode H sc hK s ((t i).placed (panelRadius D)) ((t i).ranks (panelRadius D) hr) hk
  refine ⟨_, inferInstance, fun s => ⟨⟨i, s⟩, next s⟩, fun _ => 1, ?_, ?_⟩
  · intro z w
    simp only [one_mul]
    exact I.start_sum H sc hK z w
  · intro r w q
    refine (he i ((P.masked B t (panelRadius D)).encode i r w).2 q).trans ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Sphere.Surface.Local.snapshot, panelPayload, next, Input.panelCode]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end
end
