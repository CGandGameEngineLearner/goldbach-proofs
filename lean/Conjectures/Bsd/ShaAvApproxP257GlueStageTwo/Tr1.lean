import Mathlib
import Conjectures.Bsd.ShaAvCoarsePoincareDescent.M05PoincareDescent
import Conjectures.Bsd.ClosureShaAvApproxBaseV1.M03ApproxInterfaces
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Met2
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.SecN

/-!
Transport layer between the platform abelian-variety / action types
(`Conjectures.Bsd.ShaAvCoarseV1.SAV`) and the verbatim port living in
`Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV`, and the resulting action,
twist and field-of-definition API for platform objects.

Ports of OAI `ShaAV/Twist/{Action,Basic,Field,AV}`, `ShaAV/Torus/API`,
`ShaFiniteness/Pad/API`, `ShaAV/Seed/Volume/API`.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Tr

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvApproxBaseV1
open Module

/-! ## Structure conversions -/

def pvToL (X : SAV.PV) : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.PV :=
  { pts := X.pts, ι := X.ι, fin := X.fin, ord := X.ord, coord := X.coord
    coord_injective := X.coord_injective, normalized := X.normalized, cut := X.cut }

def pvToG (X : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.PV) : SAV.PV :=
  { pts := X.pts, ι := X.ι, fin := X.fin, ord := X.ord, coord := X.coord
    coord_injective := X.coord_injective, normalized := X.normalized, cut := X.cut }

def avToL (X : SAV.AV) : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.AV :=
  { toPV := pvToL X.toPV, add := X.add, irred := X.irred, reg_add := X.reg_add
    reg_neg := X.reg_neg }

def avToG (X : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.AV) : SAV.AV :=
  { toPV := pvToG X.toPV, add := X.add, irred := X.irred, reg_add := X.reg_add
    reg_neg := X.reg_neg }

def actToL {F : Amb} {α : Type*} (A : SAV.Action F α) :
    Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.Action F α :=
  { act := A.act, act_one := A.act_one, act_mul := A.act_mul }

def gactToL {F : Amb} {α : Type*} [AddCommGroup α] (A : SAV.GAction F α) :
    Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.GAction F α :=
  { toAction := actToL A.toAction, act_add := A.act_add }

def twistToL {F : Amb} {α : Type*} [AddCommGroup α] {A : SAV.GAction F α}
    (T : SAV.Twist A) : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.Twist (gactToL A) :=
  { toAction := actToL T.toAction, act_add_auto := T.act_add_auto
    smooth_zero := T.smooth_zero, ctr := T.ctr, cov := T.cov, defined_ctr := T.defined_ctr }

theorem pv_stable_toL {X : SAV.PV} {g : AutC} (h : X.Stable g) : (pvToL X).Stable g :=
  ⟨h.coord_act, h.coord_act_inv⟩

theorem stable_toL {X : SAV.AV} {g : AutC} (h : X.Stable g) : (avToL X).Stable g :=
  ⟨pv_stable_toL h.toStable, h.act_add⟩

theorem def_toL {X : SAV.AV} {F : Amb} (d : X.Defined F) : (avToL X).Defined F :=
  fun _ hg => stable_toL (d hg)

theorem torusL [h : SAV.TorusKit] : Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.TorusKit :=
  ⟨fun X => h.torus (avToG X)⟩

/-! ## The ramification interface from the port -/

theorem padsP : Pads := by
  have h := Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.pads
  exact
    { uniformizer := fun K _ _ e => h.uniformizer K e
      residue := fun hg _ hx hi => h.residue hg hx hi
      localDiff_nonneg := fun K _ _ e => h.localDiff_nonneg K e
      localDiff_le := fun hh => h.localDiff_le hh
      localDiff_eq := h.localDiff_eq
      localDiff_sup := fun K L _ _ _ e => h.localDiff_sup K L e
      localDiff_extension := @fun _ _ _ _ _ e hKL _ hd => h.localDiff_extension e hKL hd
      localDiff_map := fun K _ g _ e => h.localDiff_map K g e
      localDiff_galois := fun K _ _ _ e => by
        refine (h.localDiff_galois K e).trans ?_
        unfold Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits.diffLog
          diffLog
        rw [zero_sub, neg_div]
      unram_iff := h.unram_iff
      rdLog_sup := fun K L _ _ => h.rdLog_sup K L
      rdLog_le := fun S c hin hout => h.rdLog_le S c hin hout
      rdLog_map := fun K _ g => h.rdLog_map K g }

/-! ## Torus facts -/

section Torus

variable [SAV.TorusKit] (X : SAV.AV)

theorem g_pos_iff : 0 < X.g ↔ Nontrivial X.pts :=
  haveI := torusL
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.AV.g_pos_iff (avToL X)

theorem nsmul_surjective (n : ℕ) (hn : 0 < n) :
    Function.Surjective (fun x : X.pts => n • x) :=
  haveI := torusL
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.AV.nsmul_surjective (avToL X) n hn

end Torus

/-! ## Fields -/

section Fields

variable {g : AutC} {K L : Amb} {p : Nat.Primes}

theorem Fixes.mono (hg : Fixes g L) (e : K ≤ L) : Fixes g K :=
  fun x hx => hg x (e hx)

theorem Fixes.sup (hg : Fixes g K) (hg' : Fixes g L) : Fixes g (K ⊔ L) :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.Fixes.sup hg hg'

theorem Fixes.inv (hg : Fixes g K) : Fixes g⁻¹ K :=
  fun x hx => g.injective ((g.apply_symm_apply x).trans (hg x hx).symm)

theorem Fixes.mul {h : AutC} (hg : Fixes g K) (hh : Fixes h K) : Fixes (g * h) K :=
  fun x hx => (congrArg g (hh x hx)).trans (hg x hx)

theorem le_alg (K : Amb) [NumberField K] : K ≤ alg :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.le_alg K

theorem padQ_le (e : Pad p) : padQ e ≤ padAlg e :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.padQ_le e

theorem alg_le_padAlg (e : Pad p) : alg ≤ padAlg e :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.alg_le_padAlg e

theorem fixes_padQ_of_inertia {e : Pad p} (h : g ∈ inertia e) : Fixes g (padQ e) :=
  fun x hx => (show Fixes g (ur e) from h) x (le_sup_left (a := padQ e) hx)

end Fields

/-! ## Actions -/

namespace Action

variable {F K L : Amb} {α : Type*} {x y : α}

theorem act_inv_act (A : SAV.Action F α) (g : fixer F) (x : α) :
    A.act g⁻¹ (A.act g x) = x := by
  rw [← A.act_mul, inv_mul_cancel, A.act_one]

theorem act_act_inv (A : SAV.Action F α) (g : fixer F) (x : α) :
    A.act g (A.act g⁻¹ x) = x := by
  rw [← A.act_mul, mul_inv_cancel, A.act_one]

theorem act_injective (A : SAV.Action F α) (g : fixer F) : Function.Injective (A.act g) :=
  Function.LeftInverse.injective (act_inv_act A g)

theorem mem_orbit (A : SAV.Action F α) :
    y ∈ ActionH.orbit A K x ↔ ∃ g : fixer F, Fixes g.val K ∧ A.act g x = y :=
  Iff.rfl

theorem self_mem_orbit (A : SAV.Action F α) (K : Amb) (x : α) : x ∈ ActionH.orbit A K x :=
  ⟨1, fun _ _ => rfl, A.act_one x⟩

theorem act_mem_orbit (A : SAV.Action F α) (g : fixer F) (hg : Fixes g.val K)
    (h : y ∈ ActionH.orbit A K x) : A.act g y ∈ ActionH.orbit A K x := by
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨g * i, Fixes.mul hg hi, A.act_mul ..⟩

theorem orbit_mono (A : SAV.Action F α) (h : K ≤ L) :
    ActionH.orbit A L x ⊆ ActionH.orbit A K x := by
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g, Fixes.mono hg h, rfl⟩

theorem Defined.mono {A : SAV.Action F α} (hx : A.Defined K x) (h : K ≤ L) : A.Defined L x :=
  fun g hg => hx g (Fixes.mono hg h)

theorem Defined.act_eq {A : SAV.Action F α} (hx : A.Defined F x) (g : fixer F) :
    A.act g x = x :=
  hx g g.property

theorem Defined.smooth {A : SAV.Action F α} [NumberField K] (hx : A.Defined K x) :
    A.Smooth x :=
  ⟨K, inferInstance, hx⟩

theorem Defined.act {A : SAV.Action F α} (hx : A.Defined K x) (g : fixer F) :
    A.Defined (K.map g.val.toRingHom.toRatAlgHom) (A.act g x) :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.Action.Defined.act (A := actToL A) hx g

theorem Smooth.act {A : SAV.Action F α} (hx : A.Smooth x) (g : fixer F) :
    A.Smooth (A.act g x) :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.Action.Smooth.act (A := actToL A) hx g

theorem Smooth.alg {A : SAV.Action F α} (hx : A.Smooth x) : A.Defined alg x :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.Action.Smooth.alg (A := actToL A) hx

theorem Smooth.finite_orbit {A : SAV.Action F α} (hx : A.Smooth x) (K : Amb) :
    (ActionH.orbit A K x).Finite :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.Action.Smooth.finite_orbit (A := actToL A) hx K

theorem le_field (A : SAV.Action F α) (K : Amb) (x : α) : K ≤ ActionH.field A K x :=
  le_iInf fun _ => le_iInf fun _ => le_iInf fun h => le_iInf fun _ => h

theorem base_le_field (A : SAV.Action F α) (K : Amb) (x : α) : F ≤ ActionH.field A K x :=
  le_iInf fun _ => le_iInf fun h => le_iInf fun _ => le_iInf fun _ => h

theorem Defined.field_le {A : SAV.Action F α} (hx : A.Defined L x) (hF : F ≤ L) (hK : K ≤ L) :
    ActionH.field A K x ≤ L :=
  iInf_le_of_le L (iInf_le_of_le hF (iInf_le_of_le hK (iInf_le _ hx)))

section Smooth

variable [NumberField F] {A : SAV.Action F α}

theorem Smooth.numberField_field (hx : A.Smooth x) (K : Amb) [NumberField K] :
    NumberField (ActionH.field A K x) :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.Action.Smooth.numberField_field
    (A := actToL A) hx K

theorem Smooth.fixes_field_iff (hx : A.Smooth x) (g : fixer F) :
    Fixes g.val (ActionH.field A K x) ↔ Fixes g.val K ∧ A.act g x = x :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.Action.Smooth.fixes_field_iff
    (A := actToL A) hx g

theorem Smooth.defined_field (hx : A.Smooth x) (K : Amb) :
    A.Defined (ActionH.field A K x) x :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.Action.Smooth.defined_field
    (A := actToL A) hx K

theorem Smooth.field_le (hx : A.Smooth x) :
    ActionH.field A K x ≤ L ↔ F ≤ L ∧ K ≤ L ∧ A.Defined L x :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.Action.Smooth.field_le (A := actToL A) hx

theorem Smooth.finrank_field [NumberField K] (hx : A.Smooth x) (h : F ≤ K) :
    finrank ℚ (ActionH.field A K x) = (ActionH.orbit A K x).ncard * finrank ℚ K :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.Action.Smooth.finrank_field
    (A := actToL A) hx h

theorem Modest.smooth (hm : ActionH.Modest A) [NumberField K]
    (h : (ActionH.orbit A K x).Finite) : A.Smooth x :=
  hm _ (h.subset (orbit_mono A (le_alg _)))

end Smooth

end Action

/-! ## Additive actions and twists -/

namespace GAction

variable {F K : Amb} {α : Type*} [AddCommGroup α] (A : SAV.GAction F α)

theorem act_zero (g : fixer F) : A.act g 0 = 0 := (A.actHom g).map_zero

theorem act_neg (g : fixer F) (x : α) : A.act g (-x) = -A.act g x := (A.actHom g).map_neg _

theorem act_sub (g : fixer F) (x y : α) : A.act g (x - y) = A.act g x - A.act g y :=
  (A.actHom g).map_sub _ _

theorem act_nsmul (g : fixer F) (n : ℕ) (x : α) : A.act g (n • x) = n • A.act g x :=
  map_nsmul (A.actHom g) _ _

theorem defined_zero (K : Amb) : A.Defined K 0 := fun g _ => act_zero A g

theorem Defined.add {x y : α} (hx : A.Defined K x) (hy : A.Defined K y) :
    A.Defined K (x + y) :=
  fun g hg => by rw [A.act_add, hx g hg, hy g hg]

theorem Defined.sub {x y : α} (hx : A.Defined K x) (hy : A.Defined K y) :
    A.Defined K (x - y) :=
  fun g hg => by rw [act_sub, hx g hg, hy g hg]

theorem Defined.nsmul {x : α} (hx : A.Defined K x) (n : ℕ) : A.Defined K (n • x) :=
  fun g hg => by rw [act_nsmul, hx g hg]

end GAction

namespace Twist

variable {F K : Amb} {α : Type*} [AddCommGroup α] {A : SAV.GAction F α} (T : SAV.Twist A)
  {x y : α}

theorem act_apply (g : fixer F) (x : α) : T.act g x = T.coc g + A.act g x := by
  simpa only [zero_add, SAV.Twist.coc] using T.act_add_auto g 0 x

theorem act_sub_auto (g : fixer F) (x y : α) :
    T.act g (x - y) = T.act g x - A.act g y := by
  rw [sub_eq_add_neg, T.act_add_auto, GAction.act_neg, sub_eq_add_neg]

theorem sub_act (g : fixer F) (x y : α) :
    T.act g x - T.act g y = A.act g (x - y) := by
  rw [act_apply, act_apply, GAction.act_sub]
  abel

theorem defined_iff (h : T.Defined K 0) : T.Defined K x ↔ A.Defined K x :=
  forall_congr' fun g => forall_congr' fun hg => by
    rw [act_apply, show T.coc g = 0 from h g hg, zero_add]

theorem smooth_iff : T.Smooth x ↔ A.Smooth x :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.Twist.smooth_iff (twistToL T)

variable {T}

theorem Defined.add_auto (hx : T.Defined K x) (hy : A.Defined K y) : T.Defined K (x + y) :=
  fun g hg => by rw [T.act_add_auto, hx g hg, hy g hg]

theorem Defined.sub_auto (hx : T.Defined K x) (hy : A.Defined K y) : T.Defined K (x - y) :=
  fun g hg => by rw [act_sub_auto, hx g hg, hy g hg]

theorem Defined.sub_twist (hx : T.Defined K x) (hy : T.Defined K y) : A.Defined K (x - y) :=
  fun g hg => by rw [← sub_act, hx g hg, hy g hg]

variable (T)

theorem modest (hm : ActionH.Modest A.toAction) : ActionH.Modest T.toAction :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.Twist.modest (twistToL T) hm

theorem actAll_eq {g : AutC} (h : Fixes g F) : TwistH.actAll T g = T.act ⟨g, h⟩ := by
  unfold TwistH.actAll ActionH.actAll
  exact dite_eq_left h

theorem actAll_val (g : fixer F) : TwistH.actAll T g.val = T.act g :=
  actAll_eq T g.property

end Twist

theorem ActionH.actAll_val' {F : Amb} {α : Type*} (A : SAV.Action F α) (g : fixer F) :
    ActionH.actAll A g.val = A.act g := by
  unfold ActionH.actAll
  exact dite_eq_left g.property

/-! ## Coordinate action on an abelian variety -/

namespace AV

variable (X : SAV.AV) {F K : Amb} (d : X.Defined F)

theorem auto_act (g : fixer F) : (X.auto d).act g = X.toPV.act g.val := rfl

theorem auto_defined_of_le (h : F ≤ K) {x : X.pts} :
    (X.auto d).Defined K x ↔ X.toPV.Rat K x :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.AV.auto_defined_of_le (avToL X) (def_toL d) h

variable [NumberField F]

theorem auto_modest : ActionH.Modest (X.auto d).toAction :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.AV.auto_modest (avToL X) (def_toL d)

theorem auto_smooth_iff {x : X.pts} : (X.auto d).Smooth x ↔ X.toPV.Rat alg x :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.AV.auto_smooth_iff (avToL X) (def_toL d)

theorem algebraic' (X : SAV.AV) {F : Amb} [NumberField F] (d : X.Defined F) : X.Algebraic :=
  ⟨⟨F, inferInstance, d⟩⟩

end AV

/-! ## Volume API (OAI `Seed/Volume/API`) -/

namespace Volume

variable [NNData] {X : SAV.AV} {C : ℝ} {F K : Amb} [NumberField F] [NumberField K]
  {l : ℕ} {H : ℝ} {f : Fin (SAV.AV.g X) → X.pts → ℂ}

/-- Untwisted case with multiplier one. -/
theorem Bound.plain [X.Standard] (b : Volume.Bound X C) (d : X.Defined F)
    (le : F ≤ K) (hl : 0 < l) (hH : 1 ≤ H)
    (sp : sec X 1 l ≤ Submodule.span ℂ {p | SmallSec X 1 l X.toPV.act K H p})
    (hf : ∀ i, SmallSec X 1 l X.toPV.act K H (f i))
    (tr : Transverse X.toPV l f) :
    Volume.Report X C (X.auto d).toAction K l l H f := by
  have hb := b (X.auto d).toAction le (AV.auto_modest X d) (fun _ => AV.auto_smooth_iff X d)
    (act := X.toPV.act) (fun _ => rfl) Nat.one_pos hl hH sp hf
    (by simpa only [Adelic.AV.geo_one, one_pow, one_mul] using tr)
  simpa only [one_pow, one_mul] using hb

end Volume

end Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Tr
