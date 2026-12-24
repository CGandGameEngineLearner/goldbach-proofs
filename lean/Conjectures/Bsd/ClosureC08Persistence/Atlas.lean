import Conjectures.Bsd.ClosureC08Persistence.Germ
import Conjectures.Bsd.ClosureC08Persistence.Extra

/-!
Rank-cone ultralimits, window charts, `Rotor` observations, `Atlas`, and
`AtlasAPI` lemmas for `Conjectures.Bsd.ClosureC08Persistence`.
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C04/Lift/{RankConeExist,ValCone,ValConeAPI}.lean,
C08/Core/{Observation,Atlas,AtlasAPI}.lean.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureC08PersistenceAux

open Filter Set Topology MeasureTheory
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomC08Spine

/-! ### Self-contained rank-cone ultraproduct -/

section RankConeSection
universe u v

section ValSep
variable {L : Type u} [Lattice L] (v : Val L)

lemma val_d1_self (x : L) : v.d1 x x = 0 := by simp [Val.d1, Val.gap]

lemma val_d1_comm (x y : L) : v.d1 x y = v.d1 y x := add_comm _ _

lemma val_gap_triangle (x y z : L) : v.gap x z ≤ v.gap x y + v.gap y z := by
  have heq : (x ⊓ y) ⊓ (y ⊓ z) = x ⊓ y ⊓ z := by
    apply le_antisymm
    · exact le_inf inf_le_left (inf_le_right.trans inf_le_right)
    · exact le_inf (inf_le_left) (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
  have h1 : v (x ⊓ y ⊓ z) + v (x ⊓ y ⊔ y ⊓ z) = v (x ⊓ y) + v (y ⊓ z) := by
    rw [← heq]; exact v.add (x ⊓ y) (y ⊓ z)
  have h2 : v (x ⊓ y ⊓ z) ≤ v (x ⊓ z) := v.mono (inf_le_inf_right z inf_le_left)
  have h3 : v (x ⊓ y ⊔ y ⊓ z) ≤ v y := v.mono (sup_le inf_le_right inf_le_left)
  unfold Val.gap
  linarith

lemma val_d1_triangle (x y z : L) : v.d1 x z ≤ v.d1 x y + v.d1 y z := by
  unfold Val.d1
  linarith [val_gap_triangle v x y z, val_gap_triangle v z y x]

lemma val_gap_of_le {x y : L} (h : x ≤ y) : v.gap x y = 0 := by
  rw [Val.gap, inf_of_le_left h, sub_self]

lemma val_d1_of_le {x y : L} (h : x ≤ y) : v.d1 x y = v y - v x := by
  rw [Val.d1, val_gap_of_le v h, zero_add, Val.gap, inf_of_le_right h]

lemma val_abs_sub_le_d1 (x y : L) : |v x - v y| ≤ v.d1 x y := by
  have h1 : v x - v y ≤ v.gap x y := sub_le_sub_left (v.mono inf_le_right) _
  have h2 : v y - v x ≤ v.gap y x := sub_le_sub_left (v.mono inf_le_right) _
  have gn1 : 0 ≤ v.gap x y := sub_nonneg.mpr (v.mono inf_le_left)
  have gn2 : 0 ≤ v.gap y x := sub_nonneg.mpr (v.mono inf_le_left)
  exact abs_sub_le_iff.mpr ⟨by unfold Val.d1; linarith, by unfold Val.d1; linarith⟩

lemma val_gap_sup_right (x y z : L) : v.gap (x ⊔ z) (y ⊔ z) ≤ v.gap x y := by
  have ha := v.add x z
  have hb := v.add (x ⊓ y) z
  have hc : v (x ⊓ z) ≤ v ((x ⊓ y) ⊔ z) → True := fun _ => trivial
  have hd : v (x ⊓ y) + v ((x ⊔ z) ⊓ (y ⊔ z)) = v ((x ⊓ y) ⊔ ((x ⊔ z) ⊓ (y ⊔ z))) +
      v (x ⊓ y ⊓ ((x ⊔ z) ⊓ (y ⊔ z))) := by
    have := v.add (x ⊓ y) ((x ⊔ z) ⊓ (y ⊔ z)); linarith
  have he1 : x ⊓ y ⊓ ((x ⊔ z) ⊓ (y ⊔ z)) = x ⊓ y :=
    inf_of_le_left (le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left))
  have he2 : x ⊓ y ⊔ z ≤ (x ⊔ z) ⊓ (y ⊔ z) :=
    le_inf (sup_le_sup_right inf_le_left z) (sup_le_sup_right inf_le_right z)
  have hxz : x ⊓ z ≤ (x ⊓ y) ⊔ z := inf_le_right.trans le_sup_right
  have hm1 := v.mono (show (x ⊓ y) ⊔ z ≤ (x ⊔ z) ⊓ (y ⊔ z) from he2)
  have hm2 : v (x ⊓ z) ≥ v (x ⊓ y ⊓ z) := v.mono (inf_le_inf_right z inf_le_left)
  have hx := v.add x z
  have hy := v.add (x ⊓ y) z
  have hs : v (x ⊔ z) - v ((x ⊔ z) ⊓ (y ⊔ z)) ≤ v (x ⊔ z) - v ((x ⊓ y) ⊔ z) :=
    sub_le_sub_left hm1 _
  have he3 : x ⊓ y ⊓ z = (x ⊓ y) ⊓ z := rfl
  unfold Val.gap; linarith

lemma val_gap_inf_right (x y z : L) : v.gap (x ⊓ z) (y ⊓ z) ≤ v.gap x y := by
  have he1 : (x ⊓ z) ⊓ (y ⊓ z) = (x ⊓ y) ⊓ z := by
    apply le_antisymm
    · exact le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
        (inf_le_left.trans inf_le_right)
    · exact le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
        (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
  have ha := v.add (x ⊓ z) (x ⊓ y)
  have hb : (x ⊓ z) ⊓ (x ⊓ y) = (x ⊓ y) ⊓ z := by
    apply le_antisymm
    · exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
    · exact le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right) inf_le_left
  have hc : (x ⊓ z) ⊔ (x ⊓ y) ≤ x := sup_le inf_le_left inf_le_left
  have hm := v.mono hc
  rw [hb] at ha
  unfold Val.gap
  rw [he1]
  linarith

lemma val_d1_sup_le (x y z w : L) : v.d1 (x ⊔ y) (z ⊔ w) ≤ v.d1 x z + v.d1 y w := by
  have h1 : v.d1 (x ⊔ y) (z ⊔ y) ≤ v.d1 x z :=
    by unfold Val.d1; linarith [val_gap_sup_right v x z y, val_gap_sup_right v z x y]
  have h2 : v.d1 (z ⊔ y) (z ⊔ w) ≤ v.d1 y w := by
    rw [sup_comm z y, sup_comm z w]
    exact add_le_add (val_gap_sup_right v y w z) (val_gap_sup_right v w y z)
  exact (val_d1_triangle v _ _ _).trans (by linarith)

lemma val_d1_inf_le (x y z w : L) : v.d1 (x ⊓ y) (z ⊓ w) ≤ v.d1 x z + v.d1 y w := by
  have h1 : v.d1 (x ⊓ y) (z ⊓ y) ≤ v.d1 x z :=
    by unfold Val.d1; linarith [val_gap_inf_right v x z y, val_gap_inf_right v z x y]
  have h2 : v.d1 (z ⊓ y) (z ⊓ w) ≤ v.d1 y w := by
    rw [inf_comm z y, inf_comm z w]
    exact add_le_add (val_gap_inf_right v y w z) (val_gap_inf_right v w y z)
  exact (val_d1_triangle v _ _ _).trans (by linarith)

def valSetoid : Setoid L where
  r x y := v.d1 x y ≤ 0
  iseqv := {
    refl := fun x => (val_d1_self v x).le
    symm := fun h => (val_d1_comm v _ _).le.trans h
    trans := fun h h' => (val_d1_triangle v _ _ _).trans (add_nonpos h h')
  }

def ValQ := Quotient (valSetoid v)
def valMk (x : L) : ValQ v := Quotient.mk _ x

lemma valMk_surj : Function.Surjective (valMk v) := Quotient.mk_surjective

def valQMax : Max (ValQ v) := ⟨Quotient.map₂ (· ⊔ ·)
  (fun {_ _} h {_ _} h' => (val_d1_sup_le v _ _ _ _).trans (add_nonpos h h'))⟩

def valQMin : Min (ValQ v) := ⟨Quotient.map₂ (· ⊓ ·)
  (fun {_ _} h {_ _} h' => (val_d1_inf_le v _ _ _ _).trans (add_nonpos h h'))⟩

def valQLattice : Lattice (ValQ v) :=
  letI := valQMax v
  letI := valQMin v
  Lattice.mk'
    (Quotient.ind₂ fun a b => congrArg (valMk v) (sup_comm a b))
    (fun x y z => Quotient.inductionOn₃ x y z fun a b c => congrArg (valMk v) (sup_assoc a b c))
    (Quotient.ind₂ fun a b => congrArg (valMk v) (inf_comm a b))
    (fun x y z => Quotient.inductionOn₃ x y z fun a b c => congrArg (valMk v) (inf_assoc a b c))
    (Quotient.ind₂ fun a b => congrArg (valMk v) (@sup_inf_self _ _ a b))
    (Quotient.ind₂ fun a b => congrArg (valMk v) (@inf_sup_self _ _ a b))

lemma valQ_strictMono :
    letI := valQLattice v
    letI : Len (ValQ v) := ⟨Quotient.lift v fun x y h =>
      sub_eq_zero.mp (abs_nonpos_iff.mp ((val_abs_sub_le_d1 v x y).trans h))⟩
    StrictMono (len : ValQ v → ℝ) := by
  letI := valQLattice v
  letI : Len (ValQ v) := ⟨Quotient.lift v fun x y h =>
    sub_eq_zero.mp (abs_nonpos_iff.mp ((val_abs_sub_le_d1 v x y).trans h))⟩
  intro x y h
  obtain ⟨x, rfl⟩ := valMk_surj v x
  obtain ⟨y, rfl⟩ := valMk_surj v y
  have e : valMk v (x ⊓ y) = valMk v x := inf_eq_left.mpr h.le
  rw [← e]
  change v (x ⊓ y) < v y
  by_contra! hle
  apply h.ne
  rw [← e]
  apply Quotient.sound
  change v.d1 (x ⊓ y) y ≤ 0
  rw [val_d1_of_le v inf_le_right]
  exact sub_nonpos.mpr hle

lemma exists_val_sep [BoundedOrder L] :
    ∃ (M : Type u) (_ : ValLat M) (_ : BoundedOrder M) (f : BoundedLatticeHom L M),
      Strict M ∧ Function.Surjective f ∧ ∀ x, len (f x) = v x := by
  letI := valQLattice v
  letI : Len (ValQ v) := ⟨Quotient.lift v fun x y h =>
    sub_eq_zero.mp (abs_nonpos_iff.mp ((val_abs_sub_le_d1 v x y).trans h))⟩
  have sm := valQ_strictMono v
  letI : ValLat (ValQ v) := ⟨sm.monotone, Quotient.ind₂ fun a b => v.add a b⟩
  letI : Strict (ValQ v) := ⟨sm⟩
  letI : BoundedOrder (ValQ v) := {
    top := valMk v ⊤
    bot := valMk v ⊥
    le_top := fun x => by
      obtain ⟨x, rfl⟩ := valMk_surj v x
      exact inf_eq_left.mp (congrArg (valMk v) (inf_top_eq x))
    bot_le := fun x => by
      obtain ⟨x, rfl⟩ := valMk_surj v x
      exact sup_eq_right.mp (congrArg (valMk v) (bot_sup_eq x))
  }
  exact ⟨ValQ v, inferInstance, inferInstance,
    { toFun := valMk v
      map_sup' := fun _ _ => rfl
      map_inf' := fun _ _ => rfl
      map_top' := rfl
      map_bot' := rfl },
    inferInstance, valMk_surj v, fun _ => rfl⟩

end ValSep

lemma valLat_d1_self {L : Type*} [ValLat L] (x : L) : d1 x x = 0 := by
  simp [d1, gap]
lemma valLat_d1_comm {L : Type*} [ValLat L] (x y : L) : d1 x y = d1 y x := add_comm _ _
lemma valLat_d1_triangle {L : Type*} [ValLat L] (x y z : L) : d1 x z ≤ d1 x y + d1 y z :=
  val_d1_triangle (lenVal L) x y z
lemma valLat_gap_of_le {L : Type*} [ValLat L] {x y : L} (h : x ≤ y) : gap x y = 0 :=
  val_gap_of_le (lenVal L) h
lemma valLat_d1_eq_zero {L : Type*} [ValLat L] [Strict L] {x y : L} :
    d1 x y = 0 ↔ x = y := by
  constructor
  · intro h
    have g1 : 0 ≤ gap x y := sub_nonneg.mpr (len_mono inf_le_left)
    have g2 : 0 ≤ gap y x := sub_nonneg.mpr (len_mono inf_le_left)
    have g1' : len (x ⊓ y) ≤ len x := len_mono inf_le_left
    have g2' : len (x ⊓ y) ≤ len y := len_mono inf_le_right
    have e1 : len (x ⊓ y) = len x := by
      unfold d1 gap at h; rw [inf_comm y x] at h; linarith
    have e2 : len (x ⊓ y) = len y := by
      unfold d1 gap at h; rw [inf_comm y x] at h; linarith
    have h1 : x ⊓ y = x := (inf_le_left : x ⊓ y ≤ x).eq_or_lt.resolve_right
      fun lt => (strictMono_len lt).ne e1
    have h2 : x ⊓ y = y := (inf_le_right : x ⊓ y ≤ y).eq_or_lt.resolve_right
      fun lt => (strictMono_len lt).ne e2
    exact h1.symm.trans h2
  · rintro rfl; exact valLat_d1_self x
lemma valLat_gap_eq_zero {L : Type*} [ValLat L] [Strict L] {x y : L} :
    gap x y = 0 ↔ x ≤ y := by
  constructor
  · intro h
    have e : len (x ⊓ y) = len x := by unfold gap at h; linarith
    have eq : x ⊓ y = x := (inf_le_left : x ⊓ y ≤ x).eq_or_lt.resolve_right
      fun lt => (strictMono_len lt).ne e
    exact eq ▸ inf_le_right
  · exact valLat_gap_of_le
lemma valLat_le_of_gap {L : Type*} [ValLat L] [Strict L] {x y : L} (h : gap x y ≤ 0) :
    x ≤ y :=
  valLat_gap_eq_zero.mp (le_antisymm h (sub_nonneg.mpr (len_mono inf_le_left)))

structure LimChart {ι : Type 1} {C : Sheet}
    (u : Ultrafilter ι) (ℓ : ι → C.LocLen) (d : ι → ℝ) where
  top : ι → C.Cut
  Lat : Type 1
  [vl : ValLat Lat]
  [bo : BoundedOrder Lat]
  [st : Strict Lat]
  [ms : MetricSpace Lat]
  dist_eq_d1 (x y : Lat) : dist x y = d1 x y
  lim : (ι → C.Cut) → Lat
  tendsto_len {x} : x ≤ top →
    Tendsto (fun i => ℓ i (x i) / d i) u.toFilter (𝓝 (len (lim x)))
  surj (X : Lat) : ∃ x ≤ top, lim x = X
  lim_top : lim top = ⊤
  lim_inf {x y} : x ≤ top → y ≤ top → lim (x ⊓ y) = lim x ⊓ lim y
  lim_sup {x y} : x ≤ top → y ≤ top → lim (x ⊔ y) = lim x ⊔ lim y

lemma exists_limChart {ι : Type 1} {C : Sheet} (u : Ultrafilter ι)
    (ℓ : ι → C.LocLen) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (T : ι → C.Cut)
    (hl : ∀ i, (ℓ i).Local (T i)) (r : ℝ) (hr : ∀ i, ℓ i (T i) / d i ≤ r) :
    ∃ c : LimChart u ℓ d, c.top = T := by
  let t (i : ι) : (ℓ i).Dom := ⟨T i, hl i⟩
  let L (i : ι) : Type 1 := Set.Iic (t i)
  have hval_ex (x : ∀ i, L i) :
      ∃ z : ℝ, Tendsto (fun i => ℓ i (x i).val.val / d i) u.toFilter (𝓝 z) := by
    have he : ∀ᶠ i in u.toFilter, ℓ i (x i).val.val / d i ∈ Set.Icc 0 r :=
      .of_forall fun i =>
        ⟨div_nonneg ((ℓ i).nonneg ((hl i).of_le (x i).prop)) (hd i).le,
         (div_le_div_of_nonneg_right ((ℓ i).mono (hl i) (x i).prop) (hd i).le).trans (hr i)⟩
    obtain ⟨z, -, hz⟩ := isCompact_Icc.ultrafilter_le_nhds' (s := Set.Icc 0 r)
      (u.map fun i => ℓ i (x i).val.val / d i) he
    exact ⟨z, hz⟩
  choose vf hvf using hval_ex
  let v : Val (∀ i, L i) := {
    eval := vf
    mono := fun {x y} h => le_of_tendsto_of_tendsto' (hvf x) (hvf y) fun i =>
      div_le_div_of_nonneg_right ((ℓ i).mono ((hl i).of_le (y i).prop) (h i)) (hd i).le
    add := fun x y => by
      apply tendsto_nhds_unique ((hvf (x ⊓ y)).add (hvf (x ⊔ y)))
      refine ((hvf x).add (hvf y)).congr fun i => ?_
      rw [← add_div, ← add_div]
      exact congrArg (· / d i) ((ℓ i).val ((hl i).of_le (x i).prop) ((hl i).of_le (y i).prop)).symm
  }
  obtain ⟨M, vlM, boM, f, stM, surjM, hfM⟩ := exists_val_sep v
  letI : MetricSpace M := {
    dist := d1
    dist_self := valLat_d1_self
    dist_comm := valLat_d1_comm
    dist_triangle := valLat_d1_triangle
    eq_of_dist_eq_zero := valLat_d1_eq_zero.mp
  }
  let valFn (z : ∀ i, L i) (i : ι) : C.Cut := (z i).val.val
  have hval (z : ∀ i, L i) : valFn z ≤ T := fun i => (z i).prop
  have extFn : Function.Injective valFn :=
    fun _ _ e => funext fun i => Subtype.ext (LocLen.Dom.ext (congrFun e i))
  let clip (x : ι → C.Cut) (i : ι) : L i :=
    ⟨⟨x i ⊓ T i, (hl i).inf_right⟩, show x i ⊓ T i ≤ T i from inf_le_right⟩
  have eClip {x : ι → C.Cut} (le : x ≤ T) : valFn (clip x) = x :=
    funext fun i => inf_of_le_left (le i)
  refine ⟨{
    top := T
    Lat := M
    vl := vlM
    bo := boM
    st := stM
    ms := inferInstance
    dist_eq_d1 := fun _ _ => rfl
    lim := fun x => f (clip x)
    tendsto_len := fun {x} hx => by
      have ht : Tendsto (fun i => ℓ i (clip x i).val.val / d i) u.toFilter (𝓝 (len (f (clip x)))) :=
        (hfM (clip x)).symm ▸ hvf (clip x)
      exact ht.congr fun i => by rw [show (clip x i).val.val = x i from congrFun (eClip hx) i]
    surj := fun X => by
      obtain ⟨z, rfl⟩ := surjM X
      exact ⟨valFn z, hval z, congrArg f (extFn (eClip (hval z)))⟩
    lim_top := by
      have hct : clip T = ⊤ := extFn (eClip le_rfl)
      change f (clip T) = ⊤
      rw [hct]
      exact map_top f
    lim_inf := fun {x y} hx hy => by
      have hci : clip (x ⊓ y) = clip x ⊓ clip y :=
        extFn ((eClip (inf_le_left.trans hx)).trans (congrArg₂ (· ⊓ ·) (eClip hx).symm (eClip hy).symm))
      change f (clip (x ⊓ y)) = f (clip x) ⊓ f (clip y)
      rw [hci]
      exact map_inf f (clip x) (clip y)
    lim_sup := fun {x y} hx hy => by
      have hcs : clip (x ⊔ y) = clip x ⊔ clip y :=
        extFn ((eClip (sup_le hx hy)).trans (congrArg₂ (· ⊔ ·) (eClip hx).symm (eClip hy).symm))
      change f (clip (x ⊔ y)) = f (clip x) ⊔ f (clip y)
      rw [hcs]
      exact map_sup f (clip x) (clip y)
  }, rfl⟩

lemma limChart_mono {ι : Type 1} {C : Sheet} {u : Ultrafilter ι}
    {ℓ : ι → C.LocLen} {d : ι → ℝ} (c : LimChart u ℓ d) {x y : ι → C.Cut}
    (hy : y ≤ c.top) (h : x ≤ y) :
    letI := c.vl; c.lim x ≤ c.lim y := by
  letI := c.vl
  exact inf_eq_left.mp ((c.lim_inf (h.trans hy) hy).symm.trans (congrArg c.lim (inf_of_le_left h)))

lemma limChart_tendsto_gap {ι : Type 1} {C : Sheet} {u : Ultrafilter ι}
    {ℓ : ι → C.LocLen} {d : ι → ℝ} (c : LimChart u ℓ d) {x y : ι → C.Cut}
    (hx : x ≤ c.top) (hy : y ≤ c.top) :
    letI := c.vl
    Tendsto (fun i => (ℓ i).gap (x i) (y i) / d i) u.toFilter (𝓝 (gap (c.lim x) (c.lim y))) := by
  letI := c.vl
  change Tendsto _ _ (𝓝 (len (c.lim x) - len (c.lim x ⊓ c.lim y)))
  rw [← c.lim_inf hx hy]
  refine ((c.tendsto_len hx).sub (c.tendsto_len (inf_le_left.trans hx))).congr fun i => ?_
  rw [← sub_div]; rfl

end RankConeSection

/-! ### `Rotor` observations and `Atlas` -/

section RotorObs
variable {W : Coh} {G : QGroup} (R : Rotor W G)

def dropObs (s : R.base.Site) (b : ℝ) (A : W.C.Ob) (X Y : W.G.Cut) : ℝ :=
  (R.eval s.1 s.2).gap (R.spec s.1 b A X) (R.spec s.1 b A Y) / pWeight s.1.val

def discObs (s : R.base.Site) (b : ℝ) (A : W.C.Ob) (X Y : W.G.Cut) : ℝ :=
  b * gap X Y - dropObs R s b A X Y

abbrev rStrip (p : R.base.good) (b : ℝ) := (R.v p).red (R.duration p b)

def ulen (u : Ultrafilter ℝ) (x : ℝ → W.G.Cut) : ℝ :=
  limUnder u.toFilter (fun n => len (x n))

def ugap (u : Ultrafilter ℝ) (x y : ℝ → W.G.Cut) : ℝ :=
  ulen u x - ulen u (x ⊓ y)

def udist (u : Ultrafilter ℝ) (x y : ℝ → W.G.Cut) : ℝ :=
  ugap u x y + ugap u y x

def disc (g : Germ R.rotation) (b : ℝ) (A : W.C.Ob) (x y : ℝ → W.G.Cut) : ℝ :=
  b * ugap (germU g) x y - R.leak g b A x y

lemma r_duration_nonneg (p : R.base.good) {b : ℝ} (hb : 0 < b) : 0 ≤ R.duration p b :=
  mul_nonneg hb.le (pWeight_pos _).le

lemma ulen_const (u : Ultrafilter ℝ) (X : W.G.Cut) : ulen (W := W) u (fun _ => X) = len X :=
  tendsto_const_nhds.limUnder_eq

lemma ugap_const (u : Ultrafilter ℝ) (X Y : W.G.Cut) :
    ugap (W := W) u (fun _ => X) (fun _ => Y) = gap X Y :=
  congrArg₂ (· - ·) (ulen_const u X) (ulen_const u (X ⊓ Y))

lemma udist_const (u : Ultrafilter ℝ) (X Y : W.G.Cut) :
    udist (W := W) u (fun _ => X) (fun _ => Y) = dist X Y := by
  rw [udist, ugap_const, ugap_const]
  exact (Cut.dist_eq X Y).symm

lemma vis_tendsto_ulen {A : W.C.Ob} {x : ℝ → W.G.Cut} (hx : ∀ n, W.Visible A (x n))
    (u : Ultrafilter ℝ) :
    Tendsto (fun n => len (x n)) u.toFilter (𝓝 (ulen u x)) := by
  obtain ⟨_, -, h⟩ := isCompact_Icc.ultrafilter_le_nhds' (s := Set.Icc 0 (W.r A))
    (u.map fun n => len (x n))
    (show ∀ᶠ n in u.toFilter, len (x n) ∈ Set.Icc 0 (W.r A) from
      .of_forall fun n => ⟨Cut.len_nonneg _, len_mono (hx n).le⟩)
  have ht : Tendsto (fun n => len (x n)) u.toFilter _ := h
  rwa [ulen, ht.limUnder_eq]

lemma vis_tendsto_ugap {A : W.C.Ob} {x y : ℝ → W.G.Cut}
    (hx : ∀ n, W.Visible A (x n)) (hy : ∀ n, W.Visible A (y n))
    (u : Ultrafilter ℝ) :
    Tendsto (fun n => gap (x n) (y n)) u.toFilter (𝓝 (ugap u x y)) :=
  (vis_tendsto_ulen hx u).sub (vis_tendsto_ulen (fun n => vis_inf (hx n) (hy n)) u)

lemma vis_tendsto_udist {A : W.C.Ob} {x y : ℝ → W.G.Cut}
    (hx : ∀ n, W.Visible A (x n)) (hy : ∀ n, W.Visible A (y n))
    (u : Ultrafilter ℝ) :
    Tendsto (fun n => dist (x n) (y n)) u.toFilter (𝓝 (udist u x y)) :=
  ((vis_tendsto_ugap hx hy u).add (vis_tendsto_ugap hy hx u)).congr fun n =>
    (Cut.dist_eq (x n) (y n)).symm

lemma vis_ugap_eq_sup {A : W.C.Ob} {x y : ℝ → W.G.Cut}
    (hx : ∀ n, W.Visible A (x n)) (hy : ∀ n, W.Visible A (y n))
    (u : Ultrafilter ℝ) :
    ugap u x y = ulen u (x ⊔ y) - ulen u y :=
  tendsto_nhds_unique
    ((vis_tendsto_ugap hx hy u).congr fun n => by
      have hv := len_val (x n) (y n); unfold gap; linarith)
    ((vis_tendsto_ulen (fun n => vis_sup (hx n) (hy n)) u).sub (vis_tendsto_ulen hy u))

variable [W.Strict] [R.Law]

lemma r_scaled_spec (p : R.base.good) {b : ℝ} (hb : 0 < b) (ω : R.base.Ω p)
    {A : W.C.Ob} {X : W.G.Cut} (hx : W.Visible A X) :
    R.eval p ω (R.spec p b A X) / pWeight p.val = b * len X := by
  rw [Rotor.spec, Rotor.Law.eval_spec (R := R) p ω hx (r_duration_nonneg R p hb),
    Rotor.duration, div_eq_iff (pWeight_pos _).ne']
  ring

lemma r_strip_local (p : R.base.good) {b : ℝ} (hb : 0 < b) (ω : R.base.Ω p) (A : W.C.Ob) :
    (R.eval p ω).Local (rStrip R p b A).full :=
  Rotor.Law.local_eval (R := R) p ω (local_red (R.v p) (r_duration_nonneg R p hb) A)

lemma r_scaled_strip (p : R.base.good) {b : ℝ} (hb : 0 < b) (ω : R.base.Ω p)
    {A : W.C.Ob} (a : W.Bundle A) :
    R.eval p ω (rStrip R p b A).full / pWeight p.val = b * W.r A := by
  rw [← spec_full (Rotor.Law.extended (R := R) p) (r_duration_nonneg R p hb) a]
  exact r_scaled_spec R p hb ω ⟨(bundle_reg_full a).toHost, subset_closure (bundle_reg_full a)⟩

lemma r_spec_le (p : R.base.good) {b : ℝ} (hb : 0 < b)
    {A : W.C.Ob} {X : W.G.Cut} (hx : W.Visible A X) :
    R.spec p b A X ≤ (rStrip R p b A).full :=
  (Rotor.Law.extended (R := R) p).spec_le (r_duration_nonneg R p hb) hx.toHost

lemma r_spec_local (p : R.base.good) {b : ℝ} (hb : 0 < b) (ω : R.base.Ω p)
    {A : W.C.Ob} {X : W.G.Cut} (hx : W.Visible A X) :
    (R.eval p ω).Local (R.spec p b A X) :=
  (r_strip_local R p hb ω A).of_le (r_spec_le R p hb hx)

lemma r_spec_mono (p : R.base.good) {b : ℝ} (hb : 0 < b)
    {A : W.C.Ob} {X Y : W.G.Cut} (hx : W.Visible A X) (hy : W.Visible A Y) (h : X ≤ Y) :
    R.spec p b A X ≤ R.spec p b A Y := by
  have he := Rotor.Law.extended (R := R) p
  have hm := he.map_spec (r_duration_nonneg R p hb) hx.toHost hy.toHost
    (show Arr.On A.id A A from ⟨rfl, rfl⟩)
    (by rw [arr_idT W.η, Ob.map_id, inf_of_le_left hx.le]; exact h)
  rw [redArr_id, Ob.map_id, inf_of_le_left (he.spec_le (r_duration_nonneg R p hb) hx.toHost)] at hm
  exact hm

lemma r_dropObs_nonneg {b : ℝ} (hb : 0 < b) (s : R.base.Site)
    {A : W.C.Ob} {X : W.G.Cut} (hx : W.Visible A X) (Y : W.G.Cut) :
    0 ≤ dropObs R s b A X Y := by
  refine div_nonneg ?_ (pWeight_pos _).le
  unfold LocLen.gap
  exact sub_nonneg.mpr ((R.eval s.1 s.2).mono (r_spec_local R s.1 hb s.2 hx) inf_le_left)

lemma r_discObs_eq {b : ℝ} (hb : 0 < b) (s : R.base.Site)
    {A : W.C.Ob} {X Y : W.G.Cut} (hx : W.Visible A X) (hy : W.Visible A Y) :
    discObs R s b A X Y = (R.eval s.1 s.2 (R.spec s.1 b A X ⊓ R.spec s.1 b A Y) -
      R.eval s.1 s.2 (R.spec s.1 b A (X ⊓ Y))) / pWeight s.1.val := by
  rw [discObs, gap, mul_sub, ← r_scaled_spec R s.1 hb s.2 hx,
    ← r_scaled_spec R s.1 hb s.2 (vis_inf hx hy), dropObs, LocLen.gap]
  ring

lemma r_discObs_nonneg {b : ℝ} (hb : 0 < b) (s : R.base.Site)
    {A : W.C.Ob} {X Y : W.G.Cut} (hx : W.Visible A X) (hy : W.Visible A Y) :
    0 ≤ discObs R s b A X Y := by
  rw [r_discObs_eq R hb s hx hy]
  refine div_nonneg (sub_nonneg.mpr ((R.eval s.1 s.2).mono
    (r_spec_local R s.1 hb s.2 hx).inf_left ?_)) (pWeight_pos _).le
  exact le_inf (r_spec_mono R s.1 hb (vis_inf hx hy) hx inf_le_left)
    (r_spec_mono R s.1 hb (vis_inf hx hy) hy inf_le_right)

lemma r_scaled_gap_le {b : ℝ} (hb : 0 < b) {A : W.C.Ob} {X : W.G.Cut}
    (hx : W.Visible A X) (Y : W.G.Cut) :
    b * gap X Y ≤ b * W.r A :=
  mul_le_mul_of_nonneg_left (le_trans (sub_le_self _ (Cut.len_nonneg _)) (len_mono hx.le)) hb.le

lemma r_discObs_le {b : ℝ} (hb : 0 < b) (s : R.base.Site)
    {A : W.C.Ob} {X : W.G.Cut} (hx : W.Visible A X) (Y : W.G.Cut) :
    discObs R s b A X Y ≤ b * W.r A :=
  (sub_le_self _ (r_dropObs_nonneg R hb s hx Y)).trans (r_scaled_gap_le hb hx Y)

lemma r_dropObs_le {b : ℝ} (hb : 0 < b) (s : R.base.Site)
    {A : W.C.Ob} {X Y : W.G.Cut} (hx : W.Visible A X) (hy : W.Visible A Y) :
    dropObs R s b A X Y ≤ b * W.r A :=
  (sub_nonneg.mp (r_discObs_nonneg R hb s hx hy)).trans (r_scaled_gap_le hb hx Y)

lemma r_tendsto_dropObs {b : ℝ} (hb : 0 < b) (g : Germ R.rotation)
    {A : W.C.Ob} {x y : ℝ → W.G.Cut}
    (hx : ∀ n, W.Visible A (x n)) (hy : ∀ n, W.Visible A (y n)) :
    Tendsto (fun i => dropObs R i.2 b A (x i.1) (y i.1))
      g.u.toFilter (𝓝 (R.leak g b A x y)) := by
  have h : ∀ᶠ i in g.u.toFilter,
      dropObs R i.2 b A (x i.1) (y i.1) ∈ Set.Icc 0 (b * W.r A) :=
    .of_forall fun _ => ⟨r_dropObs_nonneg R hb _ (hx _) _, r_dropObs_le R hb _ (hx _) (hy _)⟩
  obtain ⟨_, -, h'⟩ := isCompact_Icc.ultrafilter_le_nhds' (s := Set.Icc 0 (b * W.r A))
    (g.u.map fun i : ℝ × R.base.Site => dropObs R i.2 b A (x i.1) (y i.1)) h
  have ht : Tendsto (fun i => dropObs R i.2 b A (x i.1) (y i.1)) g.u.toFilter _ := h'
  have heq : R.leak g b A x y = _ := ht.limUnder_eq
  change Tendsto _ _ (𝓝 (limUnder g.u.toFilter fun i => dropObs R i.2 b A (x i.1) (y i.1)))
  rwa [ht.limUnder_eq]

lemma r_tendsto_discObs {b : ℝ} (hb : 0 < b) (g : Germ R.rotation)
    {A : W.C.Ob} {x y : ℝ → W.G.Cut}
    (hx : ∀ n, W.Visible A (x n)) (hy : ∀ n, W.Visible A (y n)) :
    Tendsto (fun i => discObs R i.2 b A (x i.1) (y i.1))
      g.u.toFilter (𝓝 (disc R g b A x y)) :=
  (((vis_tendsto_ugap hx hy (germU g)).comp (germ_tendsto_U g)).const_mul b).sub
    (r_tendsto_dropObs R hb g hx hy)

/-! ### Chart pin API for a fixed germ, scale, and object -/

abbrev WChart (R : Rotor W G) (g : Germ R.rotation) :=
  LimChart g.u (fun i => R.eval i.2.1 i.2.2) (fun i => pWeight i.2.1.val)

lemma exists_wChart (g : Germ R.rotation) {b : ℝ} (hb : 0 < b) {A : W.C.Ob} (a : W.Bundle A) :
    ∃ c : WChart R g, c.top = fun i => (rStrip R i.2.1 b A).full :=
  exists_limChart g.u (fun i => R.eval i.2.1 i.2.2) (fun i => pWeight i.2.1.val)
    (fun _ => pWeight_pos _) (fun i => (rStrip R i.2.1 b A).full)
    (fun _ => r_strip_local R _ hb _ _) _ (fun _ => (r_scaled_strip R _ hb _ a).le)

section PinAPI
variable {R} (g : Germ R.rotation) {b : ℝ} (hb : 0 < b) {A : W.C.Ob}
  (c : WChart R g) (hc : c.top = fun i => (rStrip R i.2.1 b A).full)
include hb hc

def cPin (x : ℝ → W.G.Cut) : c.Lat :=
  c.lim (fun i => R.spec i.2.1 b A (x i.1))

lemma cPin_le {x : ℝ → W.G.Cut} (hx : ∀ n, W.Visible A (x n)) :
    (fun i => R.spec i.2.1 b A (x i.1)) ≤ c.top := by
  rw [hc]; exact fun _ => r_spec_le R _ hb (hx _)

lemma cPin_mono {x y : ℝ → W.G.Cut}
    (hx : ∀ n, W.Visible A (x n)) (hy : ∀ n, W.Visible A (y n)) (h : x ≤ y) :
    letI := c.vl; cPin g c (b := b) (A := A) x ≤ cPin g c (b := b) (A := A) y :=
  limChart_mono c (cPin_le g hb c hc hy) (fun _ => r_spec_mono R _ hb (hx _) (hy _) (h _))

lemma cPin_len {x : ℝ → W.G.Cut} (hx : ∀ n, W.Visible A (x n)) :
    letI := c.vl; len (cPin g c (b := b) (A := A) x) = b * ulen (germU g) x := by
  letI := c.vl
  apply tendsto_nhds_unique (c.tendsto_len (cPin_le g hb c hc hx))
  refine (((vis_tendsto_ulen hx (germU g)).comp (germ_tendsto_U g)).const_mul b).congr fun _ => ?_
  exact (r_scaled_spec R _ hb _ (hx _)).symm

lemma cPin_gap {x y : ℝ → W.G.Cut}
    (hx : ∀ n, W.Visible A (x n)) (hy : ∀ n, W.Visible A (y n)) :
    letI := c.vl; gap (cPin g c (b := b) (A := A) x) (cPin g c (b := b) (A := A) y) =
      R.leak g b A x y := by
  letI := c.vl
  exact tendsto_nhds_unique
    (limChart_tendsto_gap c (cPin_le g hb c hc hx) (cPin_le g hb c hc hy))
    (r_tendsto_dropObs R hb g hx hy)

lemma cPin_dist {x y : ℝ → W.G.Cut}
    (hx : ∀ n, W.Visible A (x n)) (hy : ∀ n, W.Visible A (y n)) :
    letI := c.ms; dist (cPin g c (b := b) (A := A) x) (cPin g c (b := b) (A := A) y) =
      R.miss g b A x y := by
  letI := c.ms
  letI := c.vl
  rw [c.dist_eq_d1, d1, cPin_gap g hb c hc hx hy, cPin_gap g hb c hc hy hx, Rotor.miss]

lemma cPin_inf_le {x y : ℝ → W.G.Cut}
    (hx : ∀ n, W.Visible A (x n)) (hy : ∀ n, W.Visible A (y n)) :
    letI := c.vl
    cPin g c (b := b) (A := A) (x ⊓ y) ≤
      cPin g c (b := b) (A := A) x ⊓ cPin g c (b := b) (A := A) y := by
  letI := c.vl
  exact le_inf
    (cPin_mono g hb c hc (fun n => vis_inf (hx n) (hy n)) hx inf_le_left)
    (cPin_mono g hb c hc (fun n => vis_inf (hx n) (hy n)) hy inf_le_right)

lemma cPin_le_sup {x y : ℝ → W.G.Cut}
    (hx : ∀ n, W.Visible A (x n)) (hy : ∀ n, W.Visible A (y n)) :
    letI := c.vl
    cPin g c (b := b) (A := A) x ⊔ cPin g c (b := b) (A := A) y ≤
      cPin g c (b := b) (A := A) (x ⊔ y) := by
  letI := c.vl
  exact sup_le
    (cPin_mono g hb c hc hx (fun n => vis_sup (hx n) (hy n)) le_sup_left)
    (cPin_mono g hb c hc hy (fun n => vis_sup (hx n) (hy n)) le_sup_right)

lemma cPin_disc_eq_gap_inf {x y : ℝ → W.G.Cut}
    (hx : ∀ n, W.Visible A (x n)) (hy : ∀ n, W.Visible A (y n)) :
    letI := c.vl
    disc R g b A x y =
      gap (cPin g c (b := b) (A := A) x ⊓ cPin g c (b := b) (A := A) y)
        (cPin g c (b := b) (A := A) (x ⊓ y)) := by
  letI := c.vl
  have hle := cPin_inf_le (A := A) g hb c hc hx hy
  unfold gap
  rw [inf_of_le_right hle, disc, ← cPin_gap g hb c hc hx hy, gap, ugap,
    cPin_len g hb c hc hx, cPin_len g hb c hc (x := x ⊓ y) (fun n => vis_inf (hx n) (hy n))]
  ring

lemma cPin_disc_eq_gap_sup {x y : ℝ → W.G.Cut}
    (hx : ∀ n, W.Visible A (x n)) (hy : ∀ n, W.Visible A (y n)) :
    letI := c.vl
    disc R g b A x y =
      gap (cPin g c (b := b) (A := A) (x ⊔ y))
        (cPin g c (b := b) (A := A) x ⊔ cPin g c (b := b) (A := A) y) := by
  letI := c.vl
  have hle : cPin g c (b := b) (A := A) x ⊔ cPin g c (b := b) (A := A) y ≤
      cPin g c (b := b) (A := A) (x ⊔ y) := cPin_le_sup (A := A) g hb c hc hx hy
  have hlen_gap : gap (cPin g c (b := b) (A := A) x) (cPin g c (b := b) (A := A) y) =
      len (cPin g c (b := b) (A := A) x ⊔ cPin g c (b := b) (A := A) y) -
        len (cPin g c (b := b) (A := A) y) := by
    have hv := len_val (cPin g c (b := b) (A := A) x) (cPin g c (b := b) (A := A) y)
    unfold gap; linarith
  unfold gap
  rw [inf_of_le_right hle, disc, ← cPin_gap g hb c hc hx hy, hlen_gap,
    vis_ugap_eq_sup hx hy, cPin_len g hb c hc hy,
    cPin_len g hb c hc (x := x ⊔ y) (fun n => vis_sup (hx n) (hy n))]
  ring

lemma cPin_disc_nonneg {x y : ℝ → W.G.Cut}
    (hx : ∀ n, W.Visible A (x n)) (hy : ∀ n, W.Visible A (y n)) :
    0 ≤ disc R g b A x y := by
  letI := c.vl
  rw [cPin_disc_eq_gap_inf g hb c hc hx hy]
  exact sub_nonneg.mpr (len_mono inf_le_left)

lemma cPin_dist_le {x y : ℝ → W.G.Cut}
    (hx : ∀ n, W.Visible A (x n)) (hy : ∀ n, W.Visible A (y n)) :
    letI := c.ms
    dist (cPin g c (b := b) (A := A) x) (cPin g c (b := b) (A := A) y) ≤
      b * udist (germU g) x y := by
  letI := c.ms
  rw [cPin_dist g hb c hc hx hy, Rotor.miss, udist, mul_add]
  exact add_le_add
    (sub_nonneg.mp (cPin_disc_nonneg g hb c hc hx hy))
    (sub_nonneg.mp (cPin_disc_nonneg g hb c hc hy hx))

lemma cPin_eq_of_close {x y : ℝ → W.G.Cut}
    (hx : ∀ n, W.Visible A (x n)) (hy : ∀ n, W.Visible A (y n))
    (h : Tendsto (fun n => dist (x n) (y n)) (germU g).toFilter (𝓝 0)) :
    cPin g c (b := b) (A := A) x = cPin g c (b := b) (A := A) y := by
  letI := c.ms
  have hh := cPin_dist_le g hb c hc hx hy
  rw [tendsto_nhds_unique (vis_tendsto_udist hx hy (germU g)) h, mul_zero] at hh
  exact dist_le_zero.mp hh

lemma cPin_disc_eq_of_close {x y x' y' : ℝ → W.G.Cut}
    (hx : ∀ n, W.Visible A (x n)) (hy : ∀ n, W.Visible A (y n))
    (hx' : ∀ n, W.Visible A (x' n)) (hy' : ∀ n, W.Visible A (y' n))
    (ex : Tendsto (fun n => dist (x n) (x' n)) (germU g).toFilter (𝓝 0))
    (ey : Tendsto (fun n => dist (y n) (y' n)) (germU g).toFilter (𝓝 0)) :
    disc R g b A x y = disc R g b A x' y' := by
  letI := c.vl
  rw [cPin_disc_eq_gap_inf g hb c hc hx hy, cPin_disc_eq_gap_inf g hb c hc hx' hy',
    cPin_eq_of_close g hb c hc hx hx' ex, cPin_eq_of_close g hb c hc hy hy' ey,
    cPin_eq_of_close g hb c hc (x := x ⊓ y) (y := x' ⊓ y')
      (fun n => vis_inf (hx n) (hy n))
      (fun n => vis_inf (hx' n) (hy' n)) ?_]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => dist_inf_le (x n) (y n) (x' n) (y' n))
    (by have h1 := ex.add ey; rwa [add_zero] at h1)

lemma cPin_inf_of_disc {x y : ℝ → W.G.Cut}
    (hx : ∀ n, W.Visible A (x n)) (hy : ∀ n, W.Visible A (y n))
    (e : disc R g b A x y = 0) :
    letI := c.vl
    cPin g c (b := b) (A := A) (x ⊓ y) =
      cPin g c (b := b) (A := A) x ⊓ cPin g c (b := b) (A := A) y := by
  letI := c.vl
  letI := c.st
  rw [cPin_disc_eq_gap_inf g hb c hc hx hy, valLat_gap_eq_zero] at e
  exact le_antisymm (cPin_inf_le g hb c hc hx hy) e

lemma cPin_sup_of_disc {x y : ℝ → W.G.Cut}
    (hx : ∀ n, W.Visible A (x n)) (hy : ∀ n, W.Visible A (y n))
    (e : disc R g b A x y = 0) :
    letI := c.vl
    cPin g c (b := b) (A := A) (x ⊔ y) =
      cPin g c (b := b) (A := A) x ⊔ cPin g c (b := b) (A := A) y := by
  letI := c.vl
  letI := c.st
  rw [cPin_disc_eq_gap_sup g hb c hc hx hy, valLat_gap_eq_zero] at e
  exact le_antisymm e (cPin_le_sup (A := A) g hb c hc hx hy)

lemma cPin_tendsto_const {ι : Type*} {l : Filter ι} {v : ι → W.G.Cut} {X : W.G.Cut}
    (hv : ∀ i, W.Visible A (v i)) (hX : W.Visible A X) (ht : Tendsto v l (𝓝 X)) :
    letI := c.ms
    Tendsto (fun i => cPin g c (b := b) (A := A) (fun _ => v i)) l
      (𝓝 (cPin g c (b := b) (A := A) (fun _ => X))) := by
  letI := c.ms
  have h (i : ι) := cPin_dist_le g hb c hc (fun _ => hv i) (fun _ => hX)
  simp only [udist_const] at h
  rw [tendsto_iff_dist_tendsto_zero] at ht ⊢
  exact squeeze_zero (fun _ => dist_nonneg) h (by have h1 := ht.const_mul b; rwa [mul_zero] at h1)

lemma cPin_tendsto_disc_const {ι : Type*} {l : Filter ι} {v w : ι → W.G.Cut}
    {X Y : W.G.Cut}
    (hv : ∀ i, W.Visible A (v i)) (hw : ∀ i, W.Visible A (w i))
    (hX : W.Visible A X) (hY : W.Visible A Y)
    (tv : Tendsto v l (𝓝 X)) (tw : Tendsto w l (𝓝 Y)) :
    Tendsto (fun i => disc R g b A (fun _ => v i) (fun _ => w i)) l
      (𝓝 (disc R g b A (fun _ => X) (fun _ => Y))) := by
  letI := c.ms
  letI := c.vl
  have hlip_len : ∀ p q : c.Lat, |len p - len q| ≤ dist p q := fun p q => by
    rw [c.dist_eq_d1]; exact val_abs_sub_le_d1 (lenVal c.Lat) p q
  have hlen_t : ∀ {r : ι → c.Lat} {r0 : c.Lat}, Tendsto r l (𝓝 r0) →
      Tendsto (fun i => len (r i)) l (𝓝 (len r0)) := fun hr =>
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun i => by rw [Real.dist_eq]; exact hlip_len _ _)
      (tendsto_iff_dist_tendsto_zero.mp hr))
  have hinf_c : ∀ {p q : ι → c.Lat} {p0 q0 : c.Lat},
      Tendsto p l (𝓝 p0) → Tendsto q l (𝓝 q0) →
      Tendsto (fun i => p i ⊓ q i) l (𝓝 (p0 ⊓ q0)) := fun hp hq =>
    tendsto_iff_dist_tendsto_zero.mpr <| by
      have h1 := (tendsto_iff_dist_tendsto_zero.mp hp).add
        (tendsto_iff_dist_tendsto_zero.mp hq)
      rw [add_zero] at h1
      refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h1
      rw [c.dist_eq_d1, c.dist_eq_d1, c.dist_eq_d1]
      exact val_d1_inf_le (lenVal c.Lat) _ _ _ _
  have hpt := hinf_c (cPin_tendsto_const g hb c hc hv hX tv)
    (cPin_tendsto_const g hb c hc hw hY tw)
  have htinf : Tendsto (fun i => v i ⊓ w i) l (𝓝 (X ⊓ Y)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun i => dist_inf_le (v i) (w i) X Y)
      (by
        have h1 := (tendsto_iff_dist_tendsto_zero.mp tv).add
          (tendsto_iff_dist_tendsto_zero.mp tw)
        rwa [add_zero] at h1))
  have hq := cPin_tendsto_const g hb c hc (fun i => vis_inf (hv i) (hw i)) (vis_inf hX hY) htinf
  rw [cPin_disc_eq_gap_inf g hb c hc (fun _ => hX) (fun _ => hY)]
  exact ((hlen_t hpt).sub (hlen_t (hinf_c hpt hq))).congr
    fun i => (cPin_disc_eq_gap_inf g hb c hc (fun _ => hv i) (fun _ => hw i)).symm

end PinAPI

end RotorObs

end Conjectures.Bsd.ClosureC08PersistenceAux
