import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5b1.ARProofB

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- HW.EN.Registers -/
noncomputable section FromHWENRegisters

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.Ent

open Filter Topology

structure Scale where

  idx : Type

  ul : Ultrafilter idx

  weight : idx → ℝ
  nonneg : ∀ i, 0 ≤ weight i

namespace Scale

variable (s : Scale)

abbrev l : Filter s.idx := s.ul

def cost (x : s.idx → Type) (i : s.idx) : ℝ :=
  s.weight i * Real.log (Nat.card (x i))

lemma cost_nonneg (x : s.idx → Type) (i : s.idx) : 0 ≤ s.cost x i := by
  unfold cost
  refine mul_nonneg (s.nonneg i) ?_
  rcases Nat.eq_zero_or_pos (Nat.card (x i)) with h | h
  · simp [h]
  · exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt h)

abbrev single : Scale where
  idx := Unit
  ul := pure ()
  weight _ := 1
  nonneg _ := by positivity

end Scale

structure Reg (s : Scale) where

  carrier : s.idx → Type
  [group : ∀ i, AddCommGroup (carrier i)]
  [finite : ∀ i, Finite (carrier i)]
  bd : ∃ M : ℝ, ∀ᶠ i in s.l, s.cost carrier i ≤ M

instance regGroup {c : Scale} (A : Reg c) (i) : AddCommGroup (A.carrier i) := A.group i
instance regFinite {c : Scale} (A : Reg c) (i) : Finite (A.carrier i) := A.finite i

variable {s : Scale}

instance : CoeFun (Reg s) (fun _ => s.idx → Type) := ⟨Reg.carrier⟩

namespace Reg

variable (A B : Reg s)

def rate : ℝ := s.l.limUnder (s.cost A)

lemma tendsto_rate : Tendsto (s.cost A) s.l (𝓝 A.rate) := by
  apply tendsto_nhds_limUnder
  obtain ⟨M, h⟩ := A.bd
  let u := s.ul.map (s.cost A)
  have h' : Set.Icc 0 M ∈ (u : Filter ℝ) :=
    show ∀ᶠ i in s.l, s.cost A i ∈ Set.Icc 0 M from
    h.mono (fun i hi => ⟨s.cost_nonneg _ _, hi⟩)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds u (le_principal_iff.mpr h')
  exact ⟨x, hx⟩

lemma rate_nonneg : 0 ≤ A.rate :=
  ge_of_tendsto' A.tendsto_rate (s.cost_nonneg _)

lemma rate_single (A : Reg Scale.single) :
    A.rate = Real.log (Nat.card (A ())) := by
  refine tendsto_nhds_unique A.tendsto_rate ?_
  refine tendsto_const_nhds.congr' <| Eventually.of_forall ?_
  rintro ⟨⟩
  simp [Scale.cost, Scale.single]

abbrev of (α : Type) [AddCommGroup α] [Finite α] : Reg Scale.single where
  carrier _ := α
  bd := by
    exact ⟨Real.log (Nat.card α), by simp [Scale.cost, Scale.single]⟩

abbrev comp (i : s.idx) : Reg Scale.single := of (A i)

abbrev anyGroup (α : Type) [Nonempty α] [Finite α] : AddCommGroup α := by
  haveI : NeZero (Nat.card α) := ⟨Nat.card_pos.ne'⟩
  exact (Finite.equivFin α).addCommGroup

abbrev unit (s : Scale) : Reg s where
  carrier _ := Unit
  bd := ⟨0, by simp [Scale.cost]⟩

@[simp] lemma rate_unit : (unit s).rate = 0 := by
  refine tendsto_nhds_unique (unit s).tendsto_rate ?_
  refine tendsto_const_nhds.congr' <| Eventually.of_forall ?_
  intro i
  simp [Scale.cost]

lemma cost_prod (i : s.idx) :
    s.cost (fun i => A i × B i) i = s.cost A i + s.cost B i := by
  unfold Scale.cost
  rw [Nat.card_prod, Nat.cast_mul, Real.log_mul, mul_add]
  all_goals exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

abbrev prod : Reg s where
  carrier i := A i × B i
  bd := by
    obtain ⟨M, h⟩ := A.bd
    obtain ⟨N, k⟩ := B.bd
    use M + N
    filter_upwards [h, k] with i hi ki
    rw [cost_prod]
    exact add_le_add hi ki

end Reg

@[simp] lemma Reg.rate_prod (A B : Reg s) : ((Reg.prod A B)).rate = A.rate + B.rate :=
  tendsto_nhds_unique ((Reg.prod A B)).tendsto_rate <|
    (A.tendsto_rate.add B.tendsto_rate).congr' <|
      Eventually.of_forall fun i => (A.cost_prod B i).symm

abbrev Value (A B : Reg s) := ∀ i, A i → B i

abbrev Gate (A B : Reg s) := ∀ i, A i ≃ B i

abbrev RHom (A B : Reg s) := ∀ i, A i →+ B i

abbrev RIso (A B : Reg s) := ∀ i, A i ≃+ B i

variable {A B C D : Reg s}

namespace Gate

lemma rate_eq (g : Gate A B) : A.rate = B.rate := by
  unfold Reg.rate
  congr 1
  exact funext fun i => by unfold Scale.cost; rw [Nat.card_congr (g i)]

def refl (A : Reg s) : Gate A A := fun _ => Equiv.refl _

def symm (g : Gate A B) : Gate B A := fun i => (g i).symm

def trans (g : Gate A B) (h : Gate B C) : Gate A C :=
  fun i => (g i).trans (h i)

def prod (g : Gate A B) (h : Gate C D) : Gate ((Reg.prod A C)) ((Reg.prod B D)) :=
  fun i => Equiv.prodCongr (g i) (h i)

def swap (A B : Reg s) : Gate ((Reg.prod A B)) ((Reg.prod B A)) :=
  fun _ => Equiv.prodComm _ _

def assoc (A B C : Reg s) : Gate ((Reg.prod (((Reg.prod A B))) C)) ((Reg.prod A (Reg.prod B C))) :=
  fun _ => Equiv.prodAssoc _ _ _

def runit (A : Reg s) : Gate ((Reg.prod A (Reg.unit s))) A :=
  fun _ => Equiv.prodPUnit _

def shuffle {a b c d : Type} :
    ((a × b) × c × d) ≃ ((a × c) × b × d) where
  toFun x := ((x.1.1, x.2.1), x.1.2, x.2.2)
  invFun x := ((x.1.1, x.2.1), x.1.2, x.2.2)

def ctrlProd {a b c : Type} (f : a → (b ≃ c)) :
    a × b ≃ a × c where
  toFun x := (x.1, f x.1 x.2)
  invFun x := (x.1, (f x.1).symm x.2)
  left_inv := by intro; simp
  right_inv := by intro; simp

@[simp] lemma ctrlProd_apply {a b c : Type} (f : a → (b ≃ c)) (x : a × b) :
    ctrlProd f x = (x.1, f x.1 x.2) := rfl

@[simp] lemma ctrlProd_symm_apply {a b c : Type} (f : a → (b ≃ c)) (x : a × c) :
    (ctrlProd f).symm x = (x.1, (f x.1).symm x.2) := rfl

@[simp] lemma shuffle_apply {a b c d : Type} (x : (a × b) × c × d) :
    shuffle x = ((x.1.1, x.2.1), x.1.2, x.2.2) := rfl

@[simp] lemma shuffle_symm_apply {a b c d : Type} (x : (a × c) × b × d) :
    (@shuffle a b c d).symm x = ((x.1.1, x.2.1), x.1.2, x.2.2) := rfl

def inter (A B C D : Reg s) :
    Gate ((Reg.prod (((Reg.prod A B))) (Reg.prod C D))) ((Reg.prod (((Reg.prod A C))) (Reg.prod B D))) :=
  fun _ => shuffle

def ctrl (f : ∀ i, A i → (B i ≃ C i)) :
    Gate ((Reg.prod A B)) ((Reg.prod A C)) :=
  fun i => ctrlProd (f i)

def shear (f : Value A B) : Gate ((Reg.prod A B)) ((Reg.prod A B)) :=
  ctrl fun i a => Equiv.addRight (f i a)

def val (g : Gate A B) : Value A B := fun i => g i

@[simp] lemma refl_eval (A : Reg s) (i : s.idx) :
    refl A i = Equiv.refl _ := rfl
@[simp] lemma symm_eval (g : Gate A B) (i : s.idx) :
    g.symm i = (g i).symm := rfl
@[simp] lemma trans_eval (g : Gate A B) (h : Gate B C) (i : s.idx) :
    g.trans h i = (g i).trans (h i) := rfl
@[simp] lemma prod_eval (g : Gate A B) (h : Gate C D) (i : s.idx) :
    g.prod h i = Equiv.prodCongr (g i) (h i) := rfl
@[simp] lemma swap_eval (A B : Reg s) (i : s.idx) :
    swap A B i = Equiv.prodComm _ _ := rfl
@[simp] lemma assoc_eval (A B C : Reg s) (i : s.idx) :
    assoc A B C i = Equiv.prodAssoc _ _ _ := rfl
@[simp] lemma runit_eval (A : Reg s) (i : s.idx) :
    runit A i = Equiv.prodPUnit _ := rfl
@[simp] lemma inter_eval (A B C D : Reg s) (i : s.idx) :
    inter A B C D i = shuffle := rfl
@[simp] lemma ctrl_eval (f : ∀ i, A i → (B i ≃ C i)) (i : s.idx) :
    ctrl f i = ctrlProd (f i) := rfl
@[simp] lemma shear_eval (f : Value A B) (i : s.idx) :
    shear f i = ctrlProd (fun a => Equiv.addRight (f i a)) := rfl

end Gate

namespace Value

def id (A : Reg s) : Value A A := fun _ a => a

end Value

def RHom.val (f : RHom A B) : Value A B := fun i => f i

def RIso.gate (f : RIso A B) : Gate A B := fun i => (f i).toEquiv

def RIso.hom (f : RIso A B) : RHom A B := fun i => (f i).toAddMonoidHom

@[simp] lemma Value.id_apply (A : Reg s) (i : s.idx) (a : A i) : Value.id A i a = a := rfl

@[simp] lemma Gate.val_apply (g : Gate A B) (i : s.idx) :
    g.val i = (g i : A i → B i) := rfl

@[simp] lemma RHom.val_apply (f : RHom A B) (i : s.idx) :
    f.val i = (f i : A i → B i) := rfl

@[simp] lemma RIso.gate_apply (f : RIso A B) (i : s.idx) :
    f.gate i = (f i).toEquiv := rfl

@[simp] lemma RIso.hom_apply (f : RIso A B) (i : s.idx) :
    f.hom i = (f i).toAddMonoidHom := rfl

end Conjectures.Bsd.SeedC03.HeckeWeil.Ent

end
end
end FromHWENRegisters

/- HW.EN.Geometry -/
noncomputable section FromHWENGeometry

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.Ent

open AR

structure Geo (s : Scale) where

  Pt : Reg s → Type 1
  [axial : ∀ A, Axial (Pt A)]
  rate_eq (A) : Axis.rate (Pt A) = A.rate

  on : ∀ {A B}, Gate A B → Pt A → Pt B

  cross : ∀ {A B}, Pt A → Pt B → Pt ((Reg.prod A B))
  on_refl {A} (x : Pt A) : on (Gate.refl _) x = x
  on_trans {A B C} (g : Gate A B) (h : Gate B C) (x : Pt A) :
    on (g.trans h) x = on h (on g x)
  dist_on {A B} (g : Gate A B) (x x' : Pt A) :
    dist (on g x) (on g x') = dist x x'
  dist_cross {A B} (x x' : Pt A) (y y' : Pt B) :
    dist (cross x y) (cross x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2
  on_prod {A B C D} (g : Gate A B) (h : Gate C D) (x : Pt A) (y : Pt C) :
    on (g.prod h) (cross x y) = cross (on g x) (on h y)
  on_swap {A B} (x : Pt A) (y : Pt B) :
    on (Gate.swap _ _) (cross x y) = cross y x
  on_assoc {A B C} (x : Pt A) (y : Pt B) (z : Pt C) :
    on (Gate.assoc _ _ _) (cross (cross x y) z) = cross x (cross y z)
  on_anchor {A B} (g : Gate A B) (t) :
    on g (anchor t) = anchor t
  cross_anchor (A B t) :
    cross (anchor t : Pt A) (anchor t : Pt B) = anchor t
  control {A B} (f : ∀ i, A.carrier i → (B.carrier i ≃ B.carrier i)) {t u : ℝ} (h : u ≤ t) :
    on (Gate.ctrl (A := A) (B := B) (C := B) f)
      (cross (anchor t) (anchor u)) = cross (anchor t) (anchor u)

instance geoAxis {c : Scale} (G : Geo c) (A : Reg c) : Axial (G.Pt A) := G.axial A

variable {s : Scale}

instance : CoeFun (Geo s) (fun _ => Reg s → Type 1) := ⟨Geo.Pt⟩

variable {A B : Reg s} {G : Geo s}

def Gate.act (g : Gate A B) (x : G A) : G B := G.on g x

def tensor (x : G A) (y : G B) : G ((Reg.prod A B)) := G.cross x y

abbrev anch (G : Geo s) (A : Reg s) (t : ℝ) : G A := anchor t

def Gate.disp (g : Gate A A) (x : G A) : ℝ := dist x (g.act x)

def disp (x : G A) (f : Value A B) (y : G B) : ℝ :=
  (Gate.shear f).disp ((tensor x y))

def Emit (x : G A) (f : Value A B) (y : G B) : Prop :=
  (Gate.shear f).act ((tensor x y)) = (tensor x y)

def Lower (x : G A) (t : ℝ) : Prop :=
  Emit x (Value.id _) (anchor t)

def Upper (x : G A) (t : ℝ) : Prop :=
  Emit (anchor t) (Value.id _) x

def split (x : G ((Reg.prod A B))) : G A × G B :=
  letI : Nonempty (G A × G B) := ⟨(0, 0)⟩
  Classical.epsilon fun p =>
    ∀ a b, dist x ((tensor p.1 p.2)) ≤ dist x ((tensor a b))

class ProjLaw (G : Geo s) : Prop where
  spectator {A B C : Reg s} (x : G ((Reg.prod A B))) (y : G C) :
    split ((Gate.assoc _ _ _).act ((tensor x y))) =
      ((split x).1, (tensor ((split x).2) y))

class GroupLaw (G : Geo s) : Prop extends ProjLaw G where
  split_prod {A B C D : Reg s} (x : G ((Reg.prod A B))) (y : G ((Reg.prod C D))) :
    split ((Gate.inter _ _ _ _).act ((tensor x y))) =
      ((tensor ((split x).1) ((split y).1)), (tensor ((split x).2) ((split y).2)))

class EA (G : Geo s) : Prop where
  bound {A B C : Reg s} (x : G A) (f : Value A B)
    (p : ∀ i, B i → (C i ≃ C i)) (t : ℝ) :
    (Gate.ctrl (fun i a => p i (f i a))).disp ((tensor x (anch G C t))) ≤
      16 * disp x f (anchor t)

class Conical (G : Geo s) where

  scale : ∀ {A}, ℝ → G A → G A
  nonpos {A t} (ht : t ≤ 0) (x : G A) : scale t x = 0
  one {A : Reg s} (x : G A) : scale 1 x = x
  mul {A t r} (ht : 0 ≤ t) (hr : 0 ≤ r) (x : G A) :
    scale (t * r) x = scale t (scale r x)
  dist_scale {A t} (ht : 0 ≤ t) (x y : G A) :
    dist (scale t x) (scale t y) = t * dist x y
  radial {A t r} (ht : 0 ≤ t) (hr : 0 ≤ r) (x : G A) :
    dist (scale t x) (scale r x) = |t - r| * size x

instance [Conical G] : AxialCone (G A) where
  toAxial := Geo.axial G A
  dil := Conical.scale
  dil_nonpos := Conical.nonpos
  dil_one := Conical.one
  dil_mul := Conical.mul
  dist_dil := Conical.dist_scale
  dist_dil_self := Conical.radial

def IsEmitter (x : G A) : Prop :=
  Emit x (Value.id _) x ∧ ∃ a b : ℝ, Lower x a ∧ Upper x b

structure Em (G : Geo s) (A : Reg s) where

  val : G A
  mem : val ∈ closure {x | IsEmitter x}

instance : CoeOut (Em G A) (G A) := ⟨Em.val⟩

def IsEmitter.em {x : G A} (hx : IsEmitter x) : Em G A := ⟨x, subset_closure hx⟩

@[simp] lemma IsEmitter.val_em {x : G A} (hx : IsEmitter x) :
    hx.em.val = x := rfl

end Conjectures.Bsd.SeedC03.HeckeWeil.Ent

end
end
end FromHWENGeometry

/- HW.EN.Tensor -/
noncomputable section FromHWENTensor

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.Ent

open Filter Topology Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT AR
open scoped unitInterval

variable {s : Scale} {G : Geo s} {A B C D : Reg s}

namespace Gate
variable (g : Gate A B) (h : Gate B C) (x x' : G A) (y : G B) (t : ℝ)

lemma ext {g h : Gate A B} (he : ∀ i a, g i a = h i a) : g = h :=
  funext fun i => Equiv.ext (he i)

@[simp] lemma act_refl : (refl A).act x = x := G.on_refl x

@[simp] lemma act_trans : (g.trans h).act x = h.act (g.act x) := G.on_trans ..

@[simp] lemma dist_act : dist (g.act x) (g.act x') = dist x x' := G.dist_on ..

lemma isometry_act : Isometry (g.act (G := G)) := Isometry.of_dist_eq g.dist_act

lemma continuous_act : Continuous (g.act (G := G)) := g.isometry_act.continuous

lemma act_injective : Function.Injective (g.act (G := G)) := g.isometry_act.injective

@[simp] lemma act_inj : g.act x = g.act x' ↔ x = x' := g.act_injective.eq_iff

@[simp] lemma symm_act_act : g.symm.act (g.act x) = x := by
  rw [← act_trans, show g.trans g.symm = refl A from ext (by simp), act_refl]

@[simp] lemma symm_symm : g.symm.symm = g := rfl

@[simp] lemma act_symm_act : g.act (g.symm.act y) = y := g.symm.symm_act_act _

lemma act_eq_iff : g.act x = y ↔ x = g.symm.act y := by
  rw [← g.act_inj x (g.symm.act y), act_symm_act]

lemma dist_act_eq : dist (g.act x) y = dist x (g.symm.act y) := by
  rw [← g.dist_act x, act_symm_act]

@[simp] lemma act_anchor : g.act (anch G A t) = anchor t := G.on_anchor ..

@[simp] lemma act_zero : g.act (0 : G A) = 0 := by
  simpa only [anch, anchor_zero] using g.act_anchor (G := G) 0

@[simp] lemma size_act : size (g.act x) = size x := by simp [size, dist_act_eq]

@[simp] lemma pair_act : pair (g.act x) (g.act x') = pair x x' := by simp [pair]

@[simp] lemma len_act : len (g.act x) = len x := by
  simpa using g.pair_act x (anchor 1)

lemma act_shift : g.act (shift x t) = shift (g.act x) t := by
  apply pair_ext
  intro y
  rw [← g.act_symm_act y, pair_act, pair_shift_left, pair_shift_left, pair_act, g.len_act]

lemma act_chord (r : I) : g.act (chord x x' r) = chord (g.act x) (g.act x') r :=
  g.isometry_act.map_chord ..

lemma act_halfChord : g.act (halfChord x x') = halfChord (g.act x) (g.act x') :=
  g.act_chord ..

lemma act_dil [Conical G] : g.act (dil t x) = dil t (g.act x) := by
  rcases le_total t 0 with ht | ht
  · simp [dil_nonpos ht]
  apply pair_ext
  intro y
  rw [← g.act_symm_act y, pair_act, pair_dil_left ht, pair_dil_left ht, pair_act]

lemma act_cadd [Conical G] :
    g.act (cadd x x') = cadd (g.act x) (g.act x') := by
  rw [cadd, cadd, act_dil, act_halfChord]

end Gate

section
variable (x x' : G A) (y y' : G B)

lemma dist_sq_tensor :
    dist ((tensor x y)) ((tensor x' y')) ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := G.dist_cross ..

lemma dist_tensor_le :
    dist ((tensor x y)) ((tensor x' y')) ≤ dist x x' + dist y y' := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [dist_sq_tensor, add_sq]
  have : 0 ≤ 2 * dist x x' * dist y y' := by positivity
  linarith

lemma lipschitz_tensor :
    LipschitzWith 2 (Function.uncurry tensor : (G A × G B) → _) := by
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x, y⟩ ⟨x', y'⟩
  refine (dist_tensor_le ..).trans ?_
  push_cast
  rw [Prod.dist_eq, two_mul]
  exact add_le_add (le_max_left ..) (le_max_right ..)

lemma dist_left_le :
    dist x x' ≤ dist ((tensor x y)) ((tensor x' y')) := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [dist_sq_tensor]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma dist_right_le :
    dist y y' ≤ dist ((tensor x y)) ((tensor x' y')) := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [dist_sq_tensor]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma antilipschitz_tensor :
    AntilipschitzWith 1 (Function.uncurry tensor : (G A × G B) → _) := by
  apply AntilipschitzWith.of_le_mul_dist
  rintro ⟨x, y⟩ ⟨x', y'⟩
  push_cast
  rw [one_mul, Prod.dist_eq]
  exact max_le (dist_left_le ..) (dist_right_le ..)

lemma closedEmbedding_tensor :
    Topology.IsClosedEmbedding (Function.uncurry tensor : (G A × G B) → _) :=
  antilipschitz_tensor.isClosedEmbedding lipschitz_tensor.uniformContinuous

@[simp] lemma tensor_inj :
    (tensor x y) = (tensor x' y') ↔ x = x' ∧ y = y' :=
  (closedEmbedding_tensor.injective.eq_iff (a := (x, y)) (b := (x', y'))).trans (by simp)

@[simp] lemma dist_tensor_left : dist ((tensor x y)) ((tensor x' y)) = dist x x' := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp [dist_sq_tensor]

@[simp] lemma dist_tensor_right : dist ((tensor x y)) ((tensor x y')) = dist y y' := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp [dist_sq_tensor]

@[simp] lemma tensor_anchor (t : ℝ) :
    (tensor (anch G A t) (anch G B t)) = anchor t := G.cross_anchor ..

@[simp] lemma tensor_zero :
    (tensor (0 : G A) (0 : G B)) = 0 := by
  simpa only [anch, anchor_zero] using tensor_anchor (G := G) (A := A) (B := B) 0

lemma size_sq_tensor :
    size ((tensor x y)) ^ 2 = size x ^ 2 + size y ^ 2 := by
  rw [size, ← tensor_zero, dist_sq_tensor]; rfl

@[simp] lemma pair_tensor :
    pair ((tensor x y)) ((tensor x' y')) = pair x x' + pair y y' := by
  simp only [pair, dist_sq_tensor, size_sq_tensor]; ring

@[simp] lemma len_tensor : len ((tensor x y)) = len x + len y := by
  simpa using pair_tensor x (anchor 1) y (anchor 1)

lemma shift_tensor (t : ℝ) : shift ((tensor x y)) t = (tensor (shift x t) (shift y t)) := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [dist_sq_shift, dist_sq_tensor, dist_sq_shift_right, dist_sq_shift_right]
  simp only [len_tensor, dist_self, len_shift, G.rate_eq, Reg.rate_prod]
  ring

lemma chord_tensor (r : I) :
    chord ((tensor x y)) ((tensor x' y')) r = (tensor (chord x x' r) (chord y y' r)) := by
  have h := unitInterval.nonneg r
  have := unitInterval.one_minus_nonneg r
  symm
  apply eq_chord <;> apply le_of_sq_le_sq _ (by positivity) <;>
    rw [dist_sq_tensor, mul_pow, dist_sq_tensor]
  · rw [dist_chord_left, dist_chord_left]; exact le_of_eq (by ring)
  · rw [dist_chord_right, dist_chord_right]; exact le_of_eq (by ring)

lemma halfChord_tensor :
    halfChord ((tensor x y)) ((tensor x' y')) = (tensor (halfChord x x') (halfChord y y')) :=
  chord_tensor ..

lemma dil_tensor [Conical G] (t : ℝ) :
    dil t ((tensor x y)) = (tensor (dil t x) (dil t y)) := by
  rcases le_total t 0 with ht | ht
  · simp [dil_nonpos ht]
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  have P : pair (dil t ((tensor x y))) ((tensor (dil t x) (dil t y))) =
      t * (t * size x ^ 2 + t * size y ^ 2) := by
    simp [pair_dil_left ht, pair_dil_right ht]
  rw [pair, size_dil ht, mul_pow, size_sq_tensor, size_sq_tensor, size_dil ht, size_dil ht] at P
  linarith

lemma cadd_tensor [Conical G] :
    cadd ((tensor x y)) ((tensor x' y')) = (tensor (cadd x x') (cadd y y')) := by
  rw [cadd, halfChord_tensor, dil_tensor]; rfl

end

lemma continuous_tensor :
    Continuous (fun p : G A × G B => (tensor p.1 p.2)) :=
  lipschitz_tensor.continuous

lemma tendsto_tensor {ι : Type*} {l : Filter ι}
    {x : ι → G A} {y : ι → G B} {a : G A} {b : G B}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun i => (tensor (x i) (y i))) l (𝓝 ((tensor a b))) :=
  tendsto_op tensor continuous_tensor hx hy

lemma continuous_tensor_comp {ι : Type*} [TopologicalSpace ι]
    {x : ι → G A} {y : ι → G B}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun i => (tensor (x i) (y i))) :=
  continuous_op tensor continuous_tensor hx hy

namespace Gate
variable (x : G A) (y : G B) (z : G C) (w : G D)

@[simp] lemma act_prod (g : Gate A C) (h : Gate B D) :
    (g.prod h).act ((tensor x y)) = (tensor (g.act x) (h.act y)) := G.on_prod ..

@[simp] lemma act_swap : (swap A B).act ((tensor x y)) = (tensor y x) := G.on_swap ..

@[simp] lemma act_assoc :
    (assoc A B C).act ((tensor (((tensor x y))) z)) = (tensor x (tensor y z)) := G.on_assoc ..

@[simp] lemma act_assoc_symm :
    (assoc A B C).symm.act ((tensor x (tensor y z))) = (tensor (((tensor x y))) z) := by
  rw [← act_assoc, symm_act_act]

def last (A B C : Reg s) :
    Gate ((Reg.prod (((Reg.prod A B))) C)) ((Reg.prod (((Reg.prod A C))) B)) :=
  ((assoc A B C).trans ((refl _).prod (swap _ _))).trans (assoc _ _ _).symm

def first (A B C : Reg s) :
    Gate ((Reg.prod A (Reg.prod B C))) ((Reg.prod B (Reg.prod A C))) :=
  ((assoc A B C).symm.trans ((swap _ _).prod (refl _))).trans (assoc _ _ _)

@[simp] lemma last_apply (i) (p) :
    last A B C i p = ((p.1.1, p.2), p.1.2) := rfl

@[simp] lemma first_apply (i) (p) :
    first A B C i p = (p.2.1, p.1, p.2.2) := rfl

@[simp] lemma act_last :
    (last A B C).act ((tensor (((tensor x y))) z)) = (tensor (((tensor x z))) y) := by simp [last]

@[simp] lemma act_first :
    (first A B C).act ((tensor x (tensor y z))) = (tensor y (tensor x z)) := by simp [first]

@[simp] lemma act_inter :
    (inter A B C D).act ((tensor (((tensor x y))) (tensor z w))) = (tensor (((tensor x z))) (tensor y w)) := by
  change ((((assoc A B _).trans ((refl _).prod (first B C D))).trans
    (assoc _ _ _).symm).act _) = _
  rw [act_trans, act_trans, act_assoc, act_prod, act_refl, act_first, act_assoc_symm]

@[simp] lemma symm_last : (last A B C).symm = last A C B := rfl
@[simp] lemma symm_first : (first A B C).symm = first B A C := rfl
@[simp] lemma symm_inter : (inter A B C D).symm = inter A C B D := rfl
@[simp] lemma symm_swap : (swap A B).symm = swap B A := rfl
@[simp] lemma symm_refl : (refl A).symm = refl A := rfl

lemma symm_prod (g : Gate A C) (h : Gate B D) :
    (g.prod h).symm = g.symm.prod h.symm := rfl

lemma symm_trans (g : Gate A B) (h : Gate B C) :
    (g.trans h).symm = h.symm.trans g.symm := rfl

instance : Subsingleton (G (Reg.unit s)) where
  allEq x y := by
    have h := act_swap x y
    rw [show swap _ _ = refl _ from rfl, act_refl, tensor_inj] at h
    exact h.1

@[simp] lemma act_runit (u : G (Reg.unit s)) :
    (runit A).act ((tensor x u)) = x := by
  obtain rfl : u = 0 := Subsingleton.elim _ _
  let I' := Reg.unit s
  have h : (runit A).prod (refl I') =
      (assoc A I' I').trans ((refl A).prod (runit I')) := rfl
  have e := congrArg (fun g => g.act ((tensor (((tensor x 0))) 0))) h
  simpa [I'] using e

@[simp] lemma act_runit_symm :
    (runit A).symm.act x = (tensor x 0) := by
  rw [act_eq_iff, symm_symm, act_runit]

end Gate

end Conjectures.Bsd.SeedC03.HeckeWeil.Ent

end
end
end FromHWENTensor

/- HW.EN.Circuit -/
noncomputable section FromHWENCircuit

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.Ent

variable {s : Scale} {G : Geo s} {A B C D : Reg s}

def Trip (x : G A) (g : Gate A B) (y : G B) (r : ℝ) : Prop :=
  dist y (g.act x) ≤ r

namespace Trip
variable {x : G A} {y : G B} {z : G C} {w : G D} {g : Gate A B} {r s' : ℝ}

lemma zero_iff : Trip x g y 0 ↔ g.act x = y := by simp [Trip, eq_comm]

lemma exact (e : g.act x = y) : Trip x g y 0 := zero_iff.mpr e

lemma mono (t : Trip x g y r) (h : r ≤ s') : Trip x g y s' := le_trans t h

lemma symm (t : Trip x g y r) : Trip y g.symm x r := by
  rw [Trip, ← Gate.dist_act_eq, dist_comm]; exact t

lemma trans {h : Gate B C} (t : Trip x g y r) (u : Trip y h z s') :
    Trip x (g.trans h) z (r + s') := by
  rw [Trip, Gate.act_trans, add_comm]
  refine (dist_triangle _ (h.act y) _).trans (add_le_add u ?_)
  rw [Gate.dist_act]; exact t

lemma ten {h : Gate C D} (t : Trip x g y r) (u : Trip z h w s') :
    Trip ((tensor x z)) (g.prod h) ((tensor y w)) (r + s') := by
  rw [Trip, Gate.act_prod]
  exact (dist_tensor_le ..).trans (add_le_add t u)

lemma left (t : Trip x g y r) (z : G C) :
    Trip ((tensor x z)) (g.prod (.refl _)) ((tensor y z)) r := by simpa [Trip] using t

lemma right (t : Trip x g y r) (z : G C) :
    Trip ((tensor z x)) ((Gate.refl _).prod g) ((tensor z y)) r := by simpa [Trip] using t

lemma id (x : G A) : Trip x (.refl _) x 0 := exact (Gate.act_refl x)

lemma pay (x : G A) (y : G A) : Trip x (.refl _) y (dist x y) := by
  rw [Trip, Gate.act_refl, dist_comm]

lemma act (g : Gate A B) (x : G A) : Trip x g (g.act x) 0 := exact rfl

lemma zero (g : Gate A B) : Trip (0 : G A) g (0 : G B) 0 := exact g.act_zero

lemma anchor (g : Gate A B) (t : ℝ) : Trip (anch G A t) g (anch G B t) 0 :=
  exact (g.act_anchor _)

lemma move (g : Gate A A) (x : G A) : Trip x g x (g.disp x) := le_rfl

lemma shear (x : G A) (f : Value A B) (y : G B) :
    Trip ((tensor x y)) (.shear f) ((tensor x y)) (disp x f y) := le_rfl

lemma assoc : Trip ((tensor (((tensor x y))) z)) (.assoc _ _ _) ((tensor x (tensor y z))) 0 :=
  exact (Gate.act_assoc ..)

lemma assoc' : Trip ((tensor x (tensor y z))) (Gate.assoc _ _ _).symm ((tensor (((tensor x y))) z)) 0 :=
  assoc.symm

lemma swap : Trip ((tensor x y)) (.swap _ _) ((tensor y x)) 0 := exact (Gate.act_swap ..)

lemma last : Trip ((tensor (((tensor x y))) z)) (.last _ _ _) ((tensor (((tensor x z))) y)) 0 :=
  exact (Gate.act_last ..)

lemma first : Trip ((tensor x (tensor y z))) (.first _ _ _) ((tensor y (tensor x z))) 0 :=
  exact (Gate.act_first ..)

lemma inter :
    Trip ((tensor (((tensor x y))) (tensor z w))) (.inter _ _ _ _) ((tensor (((tensor x z))) (tensor y w))) 0 :=
  exact (Gate.act_inter ..)

lemma ctrl (p : ∀ i, A i → (B i ≃ B i)) {u t : ℝ} (h : u ≤ t) :
    Trip ((tensor (anch G A t) (anch G B u))) (.ctrl p) ((tensor (anch G A t) (anch G B u))) 0 :=
  exact (G.control p h)

lemma finish {h : Gate A B} (t : Trip x h y r) (cost : r ≤ s') (gate : h = g) :
    Trip x g y s' := gate ▸ t.mono cost

lemma close {h : Gate A B} (t : Trip x h y r) (cost : r ≤ 0) (gate : h = g) :
    g.act x = y := zero_iff.mp (t.finish cost gate)

lemma strip (z : G C) (t : Trip ((tensor x z)) (g.prod (.refl _)) ((tensor y z)) r) :
    Trip x g y r := by simpa [Trip] using t

lemma strip' (z : G C) (t : Trip ((tensor z x)) ((Gate.refl _).prod g) ((tensor z y)) r) :
    Trip x g y r := by simpa [Trip] using t

lemma stripEq (z : G C) (t : Trip ((tensor x z)) (g.prod (.refl _)) ((tensor y z)) 0) :
    g.act x = y := zero_iff.mp (strip _ t)

end Trip

lemma Emit.trip {x : G A} {y : G B} {f : Value A B} (h : Emit x f y) :
    Trip ((tensor x y)) (.shear f) ((tensor x y)) 0 := Trip.exact h

end Conjectures.Bsd.SeedC03.HeckeWeil.Ent

end
end
end FromHWENCircuit

/- HW.EN.Value -/
noncomputable section FromHWENValue

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.Ent

open Filter Topology

variable {s : Scale} {A B C D : Reg s}

namespace Value

def comp (g : Value B C) (f : Value A B) : Value A C :=
  fun i a => g i (f i a)

def pair (f : Value A B) (g : Value A C) : Value A ((Reg.prod B C)) :=
  fun i a => (f i a, g i a)

def prod (f : Value A B) (g : Value C D) : Value ((Reg.prod A C)) ((Reg.prod B D)) :=
  fun i x => (f i x.1, g i x.2)

def fst (A B : Reg s) : Value ((Reg.prod A B)) A := fun _ => Prod.fst

def snd (A B : Reg s) : Value ((Reg.prod A B)) B := fun _ => Prod.snd

def inl (A B : Reg s) : Value A ((Reg.prod A B)) := fun _ a => (a, 0)

def inr (A B : Reg s) : Value B ((Reg.prod A B)) := fun _ b => (0, b)

def row (f : Value A C) (g : Value B C) : Value ((Reg.prod A B)) C :=
  fun i x => f i x.1 + g i x.2

def err (f : Value A B) : Value ((Reg.prod A A)) B :=
  fun i x => f i (x.1 + x.2) - f i x.1 - f i x.2

end Value

namespace Value

@[simp] lemma comp_apply (g : Value B C) (f : Value A B) (i) (a) :
    ((Value.comp g f)) i a = g i (f i a) := rfl

@[simp] lemma pair_apply (f : Value A B) (g : Value A C) (i) (a) :
    f.pair g i a = (f i a, g i a) := rfl

@[simp] lemma prod_apply (f : Value A B) (g : Value C D) (i) (x) :
    f.prod g i x = (f i x.1, g i x.2) := rfl

@[simp] lemma fst_apply (A B : Reg s) (i) (x) : fst A B i x = x.1 := rfl
@[simp] lemma snd_apply (A B : Reg s) (i) (x) : snd A B i x = x.2 := rfl
@[simp] lemma inl_apply (A B : Reg s) (i) (a) : inl A B i a = (a, 0) := rfl
@[simp] lemma inr_apply (A B : Reg s) (i) (b) : inr A B i b = (0, b) := rfl

@[simp] lemma row_apply (f : Value A C) (g : Value B C) (i) (x) :
    f.row g i x = f i x.1 + g i x.2 := rfl

@[simp] lemma err_apply (f : Value A B) (i) (x) :
    f.err i x = f i (x.1 + x.2) - f i x.1 - f i x.2 := rfl

@[simp] lemma id_comp (f : Value A B) : (Value.comp (id _) f) = f := rfl
@[simp] lemma comp_id (f : Value A B) : (Value.comp f (id _)) = f := rfl

lemma comp_assoc (g : Value C D) (f : Value B C) (h : Value A B) :
    (Value.comp (((Value.comp g f))) h) = (Value.comp g (Value.comp f h)) := rfl

end Value

def Tiny (f : Value A B) : Prop :=
  Tendsto (s.cost (fun i => Set.range (f i))) s.l (𝓝 0)

def Quasi (f : Value A B) : Prop := Tiny f.err

structure Onto (f : Value A B) : Prop where
  quasi : Quasi f
  section_exists : ∃ σ : Value B A, Tiny ((Value.comp f σ) - Value.id _)

structure MonoMap (f : Value A B) : Prop where
  quasi : Quasi f
  decoder_exists : ∃ g : Value B A, Tiny ((Value.comp g f) - Value.id _)

def Balanced (f : Value A B) : Prop :=
  ∀ i, ∀ b : B i, Nat.card {a // f i a = b} * Nat.card (B i) = Nat.card (A i)

end Conjectures.Bsd.SeedC03.HeckeWeil.Ent

end
end
end FromHWENValue

/- HW.EN.Shear -/
noncomputable section FromHWENShear

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.Ent

open Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT AR
open scoped unitInterval

variable {s : Scale} {G : Geo s} {A B C D : Reg s}

namespace Gate
variable (g h : Gate A A) (x y : G A)

lemma disp_nonneg : 0 ≤ g.disp x := dist_nonneg
lemma disp_eq_zero : g.disp x = 0 ↔ g.act x = x := by rw [disp, dist_eq_zero, eq_comm]
lemma continuous_disp : Continuous (g.disp (G := G)) := continuous_id.dist g.continuous_act

@[simp] lemma disp_symm : g.symm.disp x = g.disp x := by
  rw [disp, ← dist_act_eq, dist_comm]; rfl

lemma disp_trans : (g.trans h).disp x ≤ g.disp x + h.disp x :=
  (Trip.trans (Trip.move g x) (Trip.move h x))

lemma disp_le : g.disp x ≤ g.disp y + 2 * dist x y := by
  apply ((Trip.trans (Trip.trans (Trip.pay x y) (.move g y)) ((Trip.pay x y).symm))).finish
  · linarith
  · rfl

lemma disp_congr (p : Gate A B) (k : Gate B B) (comm : g.trans p = p.trans k)
    (y : G B) (e : p.act x = y) :
    g.disp x = k.disp y := by
  rw [← e, disp, ← p.dist_act, ← act_trans, comm, act_trans]; rfl

@[simp] lemma disp_prod_left (y : G B) :
    (g.prod (.refl B)).disp ((tensor x y)) = g.disp x := by simp [disp]

@[simp] lemma disp_prod_right (y : G B) :
    ((refl B).prod g).disp ((tensor y x)) = g.disp x := by simp [disp]

@[simp] lemma disp_shift (t : ℝ) : g.disp (shift x t) = g.disp x := by simp [disp, act_shift]

lemma disp_chord (r : I) :
    g.disp (chord x y r) ≤ (1 - (r : ℝ)) * g.disp x + r * g.disp y := by
  rw [disp, act_chord]; exact dist_chord_le ..

lemma disp_dil [Conical G] {t : ℝ} (ht : 0 ≤ t) : g.disp (dil t x) = t * g.disp x := by
  rw [disp, act_dil, dist_dil ht]; rfl

@[simp] lemma shear_zero : shear (0 : Value A B) = refl _ := ext (by simp)

lemma shear_add (f k : Value A B) :
    shear (f + k) = (shear f).trans (shear k) := ext (by simp [add_assoc])

lemma shear_neg (f : Value A B) :
    shear (-f) = (shear f).symm := ext (by simp)

end Gate

section
variable (x : G A) (f g : Value A B) (y : G B)

lemma disp_nonneg : 0 ≤ disp x f y := dist_nonneg

@[simp] lemma disp_eq_zero : disp x f y = 0 ↔ Emit x f y := Gate.disp_eq_zero ..

@[simp] lemma disp_nonpos : disp x f y ≤ 0 ↔ Emit x f y := by
  rw [← disp_eq_zero, le_antisymm_iff, and_iff_left (disp_nonneg ..)]

lemma continuous_disp {ι : Type*} [TopologicalSpace ι]
    {x : ι → G A} {y : ι → G B} (hx : Continuous x) (hy : Continuous y) :
    Continuous fun i => disp (x i) f (y i) :=
  (Gate.shear f).continuous_disp.comp (continuous_tensor_comp hx hy)

lemma disp_le (x' : G A) (y' : G B) :
    disp x f y ≤ disp x' f y' + 2 * (dist x x' + dist y y') :=
  le_trans (Gate.disp_le _ _ ((tensor x' y')))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (dist_tensor_le ..) (by norm_num)))

lemma disp_continuous_both : Continuous (fun p : G A × G B => disp p.1 f p.2) :=
  continuous_disp f continuous_fst continuous_snd

lemma isClosed_emit :
    IsClosed {p : G A × G B | Emit p.1 f p.2} := by
  simp only [← disp_eq_zero]
  exact isClosed_eq (disp_continuous_both f) continuous_const

@[simp] lemma disp_zero : disp x 0 y = 0 := by
  rw [disp, Gate.shear_zero, Gate.disp, Gate.act_refl, dist_self]

@[simp] lemma emit_zero : Emit x 0 y := (disp_eq_zero ..).mp (disp_zero ..)

lemma disp_add : disp x (f + g) y ≤ disp x f y + disp x g y := by
  rw [disp, Gate.shear_add]; exact Gate.disp_trans ..

@[simp] lemma disp_neg : disp x (-f) y = disp x f y := by
  rw [disp, Gate.shear_neg, Gate.disp_symm]; rfl

lemma disp_sub : disp x (f - g) y ≤ disp x f y + disp x g y := by
  simpa only [sub_eq_add_neg, disp_neg] using disp_add x f (-g) y

@[simp] lemma disp_shift (t : ℝ) : disp (shift x t) f (shift y t) = disp x f y := by
  rw [disp, ← shift_tensor, Gate.disp_shift]; rfl

lemma disp_chord (x' : G A) (y' : G B) (r : I) :
    disp (chord x x' r) f (chord y y' r) ≤ (1 - (r : ℝ)) * disp x f y + r * disp x' f y' := by
  rw [disp, ← chord_tensor]; exact Gate.disp_chord ..

lemma disp_dil [Conical G] {t : ℝ} (ht : 0 ≤ t) :
    disp (dil t x) f (dil t y) = t * disp x f y := by
  rw [disp, ← dil_tensor, Gate.disp_dil _ _ ht]; rfl

end

lemma disp_act (p : Gate A B) (x : G A) (f : Value B C) (z : G C) :
    disp (p.act x) f z = disp x ((Value.comp f p.val)) z :=
  (Gate.disp_congr (.shear ((Value.comp f p.val))) _ (p.prod (.refl _)) (.shear f) (Gate.ext fun _ _ => rfl)
    _ (by simp)).symm

lemma disp_iso (p : RIso B C) (x : G A) (f : Value A B) (y : G B) :
    disp x ((Value.comp p.hom.val f)) (p.gate.act y) = disp x f y := by
  symm
  apply Gate.disp_congr _ _ ((Gate.refl _).prod p.gate)
  · exact Gate.ext (by simp)
  · simp

section
variable (x : G A) (f : Value A B) (y : G B) (z : G C)

@[simp] lemma disp_fst :
    disp ((tensor x z)) ((Value.comp f (Value.fst _ _))) y = disp x f y := by
  rw [disp, disp, ← Gate.disp_prod_left _ ((tensor x y)) z]
  apply Gate.disp_congr _ _ (.last _ _ _)
  · rfl
  · simp

@[simp] lemma disp_snd :
    disp ((tensor z x)) ((Value.comp f (Value.snd _ _))) y = disp x f y := by
  rw [disp, disp, ← Gate.disp_prod_right _ ((tensor x y)) z]
  apply Gate.disp_congr _ _ (.assoc _ _ _)
  · rfl
  · simp

@[simp] lemma disp_inl :
    disp x ((Value.comp (Value.inl _ _) f)) ((tensor y z)) = disp x f y := by
  rw [disp, disp, ← Gate.disp_prod_left _ ((tensor x y)) z]
  apply Gate.disp_congr _ _ (Gate.assoc _ _ _).symm
  · exact Gate.ext (by simp)
  · simp

@[simp] lemma disp_inr :
    disp x ((Value.comp (Value.inr _ _) f)) ((tensor z y)) = disp x f y := by
  rw [disp, disp, ← Gate.disp_prod_right _ ((tensor x y)) z]
  apply Gate.disp_congr _ _ (.first _ _ _)
  · exact Gate.ext (by simp [Gate.first])
  · simp

lemma disp_row (g : Value C B) :
    disp ((tensor x z)) (f.row g) y ≤ disp x f y + disp z g y := by
  simpa only [disp_fst, disp_snd] using!
    disp_add ((tensor x z)) ((Value.comp f (Value.fst _ _))) ((Value.comp g (Value.snd _ _))) y

lemma disp_pair (g : Value A C) :
    disp x (f.pair g) ((tensor y z)) ≤ disp x f y + disp x g z := by
  have e : f.pair g = ((Value.comp (Value.inl _ _) f)) + ((Value.comp (Value.inr _ _) g)) := by
    funext i a; simp
  rw [e]
  apply (disp_add ..).trans
  simp

lemma disp_comp (g : Value B C)
    (hg : ∀ i a b, g i (a + b) = g i a + g i b) :
    disp x ((Value.comp g f)) z ≤ 2 * (disp x f y + disp y g z) := by

  apply Trip.strip y
  have u := (Trip.shear x f y).left z
  have v := (Trip.trans (Trip.trans Trip.assoc ((Trip.shear y g z).right x)) .assoc')
  apply ((Trip.trans (Trip.trans (Trip.trans (Trip.trans (Trip.trans .last u) v) u.symm) v.symm) .last)).finish
  · exact le_of_eq (by ring)
  · apply Gate.ext
    rintro i ⟨⟨a, c⟩, b⟩
    have e : c + (g i b + g i (f i a)) + -g i b = c + g i (f i a) := by abel
    simpa [Gate.last, hg, -Equiv.addRight_add] using e

end

section
variable {x x' : G A} {f g : Value A B} {y y' : G B} {z : G C}
variable (h : Emit x f y)
include h
namespace Emit

lemma disp : Ent.disp x f y = 0 := (disp_eq_zero ..).mpr h

lemma add (h' : Emit x g y) : Emit x (f + g) y :=
  (disp_nonpos ..).mp ((disp_add ..).trans (by rw [h.disp, h'.disp, zero_add]))

lemma neg : Emit x (-f) y :=
  (disp_eq_zero ..).mp ((disp_neg ..).trans h.disp)

lemma sub (h' : Emit x g y) : Emit x (f - g) y := by rw [sub_eq_add_neg]; exact h.add h'.neg

lemma nsmul (n : ℕ) : Emit x (n • f) y := by
  induction n with
  | zero => rw [zero_smul]; exact emit_zero ..
  | succ n ih => rw [succ_nsmul]; exact ih.add h

lemma shift (t : ℝ) : Emit (shift x t) f (shift y t) :=
  (disp_eq_zero ..).mp ((disp_shift ..).trans h.disp)

lemma chord (h' : Emit x' f y') (r : I) :
    Emit (chord x x' r) f (chord y y' r) :=
  (disp_nonpos ..).mp ((disp_chord ..).trans (by simp [h.disp, h'.disp]))

lemma halfChord (h' : Emit x' f y') : Emit (halfChord x x') f (halfChord y y') :=
  h.chord h' _

lemma dil [Conical G] (t : ℝ) : Emit (dil t x) f (dil t y) := by
  rw [← dil_max_zero t x, ← dil_max_zero t y,
    ← disp_eq_zero, disp_dil _ _ _ (le_max_right ..), h.disp, mul_zero]

lemma cadd [Conical G] (h' : Emit x' f y') : Emit (cadd x x') f (cadd y y') :=
  (h.halfChord h').dil _

lemma act (p : Gate A C) : Emit (p.act x) ((Value.comp f p.symm.val)) y := by
  rw [← disp_eq_zero, disp_act,
    show (Value.comp (((Value.comp f p.symm.val))) p.val) = f from by funext; simp]
  exact h.disp

lemma iso (p : RIso B C) : Emit x ((Value.comp p.hom.val f)) (p.gate.act y) :=
  (disp_eq_zero ..).mp ((disp_iso ..).trans h.disp)

lemma fst (z : G C) : Emit ((tensor x z)) ((Value.comp f (Value.fst _ _))) y :=
  (disp_eq_zero ..).mp ((disp_fst ..).trans h.disp)

lemma snd (z : G C) : Emit ((tensor z x)) ((Value.comp f (Value.snd _ _))) y :=
  (disp_eq_zero ..).mp ((disp_snd ..).trans h.disp)

lemma inl (z : G C) : Emit x ((Value.comp (Value.inl _ _) f)) ((tensor y z)) :=
  (disp_eq_zero ..).mp ((disp_inl ..).trans h.disp)

lemma inr (z : G C) : Emit x ((Value.comp (Value.inr _ _) f)) ((tensor z y)) :=
  (disp_eq_zero ..).mp ((disp_inr ..).trans h.disp)

lemma row {f' : Value C B} (h' : Emit z f' y) :
    Emit ((tensor x z)) (f.row f') y :=
  (disp_nonpos ..).mp ((disp_row ..).trans (by rw [h.disp, h'.disp, zero_add]))

lemma pair {f' : Value A C} (h' : Emit x f' z) :
    Emit x (f.pair f') ((tensor y z)) :=
  (disp_nonpos ..).mp ((disp_pair ..).trans (by rw [h.disp, h'.disp, zero_add]))

lemma prod {f' : Value C D} {w : G D} (h' : Emit z f' w) :
    Emit ((tensor x z)) (f.prod f') ((tensor y w)) :=
  (h.fst z).pair (h'.snd x)

lemma comp {f' : Value B C} (h' : Emit y f' z)
    (add : ∀ i a b, f' i (a + b) = f' i a + f' i b) :
    Emit x ((Value.comp f' f)) z :=
  (disp_nonpos ..).mp ((disp_comp x f y z f' add).trans (by simp [h.disp, h'.disp]))

lemma trans (h' : Emit y (Value.id _) y') : Emit x f y' :=
  h.comp h' (by intros; rfl)

end Emit

end

@[simp] lemma emit_shift_iff (x : G A) (f : Value A B) (y : G B) (t : ℝ) :
    Emit (shift x t) f (shift y t) ↔ Emit x f y := by
  rw [← disp_eq_zero, disp_shift, disp_eq_zero]

lemma emit_act_iff (p : Gate A B) (x : G A) (f : Value B C) (z : G C) :
    Emit (p.act x) f z ↔ Emit x ((Value.comp f p.val)) z := by
  rw [← disp_eq_zero, disp_act, disp_eq_zero]

@[simp] lemma emit_origin (f : Value A B) : Emit (0 : G A) f 0 := by simp [Emit]

lemma emit_anchor (f : Value A B) {t u : ℝ} (h : u ≤ t) :
    Emit (anch G A t) f (anchor u) := G.control _ h

end Conjectures.Bsd.SeedC03.HeckeWeil.Ent

end
end
end FromHWENShear

/- HW.EN.Single -/
noncomputable section FromHWENSingle

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.Ent

open AR Equiv

namespace OneTable

variable {G : Geo .single} {A B C : Reg .single}

abbrev Table (B C : Reg .single) : Reg .single :=
  @Reg.of (B () → Perm (C ())) (Reg.anyGroup _) inferInstance

abbrev Pad (B C : Reg .single) := (Reg.prod B (Table B C))

abbrev All (A B C : Reg .single) := (Reg.prod A (Reg.prod C (Pad B C)))

def encode (B C : Reg .single) : Gate ((Reg.prod C (Pad B C))) ((Reg.prod C (Pad B C))) := fun _ => {
  toFun := fun (c, z, k) => (c, z, fun b => k (b - z))
  invFun := fun (c, z, k) => (c, z, fun b => k (b + z))
  left_inv := by intro; simp
  right_inv := by intro; simp
}

def readZ (B C : Reg .single) : Gate ((Reg.prod C (Pad B C))) ((Reg.prod C (Pad B C))) := fun _ => {
  toFun := fun (c, z, k) => (k z c, z, k)
  invFun := fun (c, z, k) => ((k z).symm c, z, k)
  left_inv := by intro; simp
  right_inv := by intro; simp
}

def update (p : B () → Perm (C ())) : Gate ((Reg.prod C (Pad B C))) ((Reg.prod C (Pad B C))) := fun _ => {
  toFun := fun (c, z, k) => (c, z, fun b => p b * k b)
  invFun := fun (c, z, k) => (c, z, fun b => (p b)⁻¹ * k b)
  left_inv := by intro; simp
  right_inv := by intro; simp
}

def readU (u : Value A B) : Gate (All A B C) (All A B C) := fun i => {
  toFun := fun (a, c, z, k) => (a, k (u i a) c, z, k)
  invFun := fun (a, c, z, k) => (a, (k (u i a)).symm c, z, k)
  left_inv := by intro; simp
  right_inv := by intro; simp
}

lemma read (C : Reg .single) (x : G A) (u : Value A B) (t : ℝ) :
    Trip ((tensor x (anchor t))) (readU (C := C) u) ((tensor x (anchor t))) (2 * disp x u (anchor t)) := by
  let v := (Value.comp (Value.inr C _) (((Value.comp (Value.inl _ (Table B C)) u))))
  have cost : disp x v (anchor t) = disp x u (anchor t) := by
    dsimp [v]
    rw [← tensor_anchor, disp_inr, anch, ← tensor_anchor, disp_inl]
  have e := (Trip.trans ((Trip.anchor (encode B C) t).right x) (.shear x v (anchor t)))
  apply ((Trip.trans (Trip.trans e ((Trip.anchor (readZ B C) t).right x)) e.symm)).finish
  · rw [cost]; exact le_of_eq (by ring)
  · apply Gate.ext
    simp [v, encode, readZ, readU]

lemma control (x : G A) (u : Value A B)
    (p : ∀ i, B i → Perm (C i)) (t : ℝ) :
    (Gate.ctrl (fun i a => p i (u i a))).disp ((tensor x (anchor t))) ≤ 4 * disp x u (anchor t) := by
  apply Trip.strip (anch G (Pad B C) t)
  have r := read C x u t
  have advance := (Trip.anchor (update (B := B) (C := C) (p ())) t).right x
  have h := (Trip.trans (Trip.trans (Trip.trans r.symm advance) r) advance.symm)
  unfold anch at h
  rw [← tensor_anchor] at h
  apply ((Trip.trans (Trip.trans .assoc h) .assoc')).finish
  · exact le_of_eq (by ring)
  · apply Gate.ext
    rintro ⟨⟩
    simp [readU, update]

end OneTable

instance (G : Geo .single) : EA G where
  bound x f p t := (OneTable.control x f p t).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (disp_nonneg ..))

end Conjectures.Bsd.SeedC03.HeckeWeil.Ent

end
end
end FromHWENSingle
