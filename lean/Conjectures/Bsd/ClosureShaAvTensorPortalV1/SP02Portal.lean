import Conjectures.Bsd.ClosureShaAvTensorPortalV1.T02Tensor
import Conjectures.Bsd.ClosureShaAvTensorPortalV1.SP01Portal


section














section
noncomputable section

namespace Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage

variable {A : Type 2}

structure Presentation (T : A → Type 1) [∀ i, AddCommGroup (T i)] where
  adm (i) : AddSubgroup (T i) → Prop
  wt (i) : AddSubgroup (T i) → ℝ
  wire (i j) : AddSubgroup (T i →+ T j)
  id (i) : AddMonoidHom.id _ ∈ wire i i
  comp {i j k} {f g} : g ∈ wire j k → f ∈ wire i j → g.comp f ∈ wire i k
  adm_bot (i) : adm i ⊥
  adm_top (i) : adm i ⊤
  adm_inf {i U V} : adm i U → adm i V → adm i (U ⊓ V)
  adm_sup {i U V} : adm i U → adm i V → adm i (U ⊔ V)
  wt_bot (i) : wt i ⊥ = 0
  wt_mono {i U V} : adm i U → adm i V → U ≤ V → wt i U ≤ wt i V
  wt_val {i U V} : adm i U → adm i V → wt i (U ⊓ V) + wt i (U ⊔ V) = wt i U + wt i V
  adm_map {i j f U} : f ∈ wire i j → adm i U → adm j (U.map f)
  adm_comap {i j f V} : f ∈ wire i j → adm j V → adm i (V.comap f)
  wt_map {i j f U} : f ∈ wire i j → adm i U →
    wt j (U.map f) + wt i (U ⊓ f.ker) = wt i U

  has : Nonempty A
  sub {i U} : adm i U → ∃ j, ∃ f ∈ wire j i, Function.Injective f ∧ f.range = U
  quo {i U} : adm i U → ∃ j, ∃ f ∈ wire i j, Function.Surjective f ∧ f.ker = U
  prod (i j) : ∃ k, ∃ p ∈ wire k i, ∃ q ∈ wire k j, ∃ l ∈ wire i k, ∃ r ∈ wire j k,
    (∀ x y, p (l x + r y) = x ∧ q (l x + r y) = y) ∧ ∀ z, l (p z) + r (q z) = z

variable {T : A → Type 1} [∀ i, AddCommGroup (T i)]
  {α β γ : Type 1} [AddCommGroup α] [AddCommGroup β] [AddCommGroup γ]

namespace Presentation

structure Mark (T : A → Type 1) [∀ i, AddCommGroup (T i)]
    (α : Type 1) [AddCommGroup α] where
  index : A
  e : T index ≃+ α

variable (P : Presentation T) (x : Mark T α) (y : Mark T β) (z : Mark T γ)

def Mark.pull (U : AddSubgroup α) : AddSubgroup (T x.index) :=
  U.comap x.e

def Mark.unwrap (f : α →+ β) : T x.index →+ T y.index :=
  (y.e.symm : _ →+ _).comp (f.comp x.e)

theorem Mark.unwrap_apply (f) (u) :
    x.unwrap y f u = y.e.symm (f (x.e u)) := rfl

theorem Mark.pull_bot : x.pull ⊥ = ⊥ := by
  rw [pull, AddSubgroup.comap_equiv_eq_map_symm, AddSubgroup.map_bot]

theorem Mark.pull_sup (U V) : x.pull (U ⊔ V) = x.pull U ⊔ x.pull V := by
  simp [pull, AddSubgroup.comap_equiv_eq_map_symm, AddSubgroup.map_sup]

theorem Mark.pull_map (f) (U) :
    y.pull (U.map f) = (x.pull U).map (x.unwrap y f) := by
  ext b
  rw [pull, AddSubgroup.mem_comap, AddSubgroup.mem_map, x.e.surjective.exists,
    AddSubgroup.mem_map]
  simp [pull, unwrap_apply, y.e.symm_apply_eq]

theorem Mark.pull_comap (f : α →+ β) (V) :
    x.pull (V.comap f) = (y.pull V).comap (x.unwrap y f) := by
  ext; simp [pull, unwrap_apply]

theorem Mark.pull_ker (f : α →+ β) :
    x.pull f.ker = (x.unwrap y f).ker := by
  ext; simp [pull, unwrap_apply]

theorem mem_of {f} (hf : f ∈ P.wire x.index y.index) {g}
    (h : ∀ a, g (x.e a) = y.e (f a)) :
    x.unwrap y g ∈ P.wire x.index y.index := by
  have : x.unwrap y g = f := by ext; simp [Mark.unwrap_apply, h]
  rwa [this]

def spool : AddSubgroup (α →+ β) :=
  { carrier := {f | x.unwrap y f ∈ P.wire x.index y.index}
    zero_mem' := P.mem_of x y ((P.wire ..).zero_mem) (by simp), add_mem' := fun {f g} hf hg => by
      dsimp only [Set.mem_ofPred_eq] at *
      exact P.mem_of x y ((P.wire ..).add_mem hf hg) (by simp [Mark.unwrap_apply])
    neg_mem' := fun {f} hf => by
      dsimp only [Set.mem_ofPred_eq] at *
      exact P.mem_of x y ((P.wire ..).neg_mem hf) (by simp [Mark.unwrap_apply]) }

theorem spool_comp {f g} (hg : g ∈ P.spool y z) (hf : f ∈ P.spool x y) :
    g.comp f ∈ P.spool x z := by
  change x.unwrap y f ∈ P.wire .. at hf
  change y.unwrap z g ∈ P.wire .. at hg
  exact P.mem_of x z (P.comp hg hf) (by simp [Mark.unwrap_apply])

theorem mark_sub (U) (h : P.adm x.index (x.pull U)) :
    ∃ w : Mark T U, U.subtype ∈ P.spool w x := by
  obtain ⟨j, f, hf, m, k⟩ := P.sub h
  let g : T j →+ α := (x.e : _ →+ _).comp f
  have mg : Function.Injective g := x.e.injective.comp m
  have rg : U = g.range := by
    ext a
    obtain ⟨a, rfl⟩ := x.e.surjective a
    change a ∈ x.pull U ↔ _
    simp [← k, g]
  subst U
  refine ⟨⟨j, AddMonoidHom.ofInjective mg⟩, ?_⟩
  apply P.mem_of _ _ hf
  intro; rfl

theorem mark_quo (U) (h : P.adm x.index (x.pull U)) :
    ∃ w : Mark T (α ⧸ U), QuotientAddGroup.mk' U ∈ P.spool x w := by
  obtain ⟨j, f, hf, m, k⟩ := P.quo h
  let g : α →+ T j := f.comp x.e.symm
  have mg : Function.Surjective g := m.comp x.e.symm.surjective
  have kg : U = g.ker := by
    ext a
    obtain ⟨a, rfl⟩ := x.e.surjective a
    change a ∈ x.pull U ↔ _
    simp [← k, g]
  subst U
  let e := QuotientAddGroup.quotientKerEquivOfSurjective g mg
  refine ⟨⟨j, e.symm⟩, ?_⟩
  apply P.mem_of _ _ hf
  intro u
  apply e.injective
  change g (x.e u) = e (e.symm (f u))
  simp [g]

theorem mark_prod :
    ∃ w : Mark T (α × β),
      AddMonoidHom.fst _ _ ∈ P.spool w x ∧ AddMonoidHom.snd _ _ ∈ P.spool w y ∧
      AddMonoidHom.inl _ _ ∈ P.spool x w ∧ AddMonoidHom.inr _ _ ∈ P.spool y w := by
  obtain ⟨k, p, hp, q, hq, l, hl, r, hr, s, t⟩ := P.prod x.index y.index
  let e : T k ≃+ T x.index × T y.index := {
    __ := p.prod q
    toFun := fun z => (p z, q z)
    invFun := fun a => l a.1 + r a.2
    left_inv z := t z
    right_inv := fun (a, b) => by dsimp; rw [(s a b).1, (s a b).2]
  }
  refine ⟨⟨k, e.trans (x.e.prodCongr y.e)⟩, ?_, ?_, ?_, ?_⟩
  · apply P.mem_of _ _ hp; intro; rfl
  · apply P.mem_of _ _ hq; intro; rfl
  · apply P.mem_of _ _ hl
    intro u
    change (x.e u, 0) = (x.e (p (l u)), y.e (q (l u)))
    have h := s u 0
    simp only [map_zero, add_zero] at h
    rw [h.1, h.2, map_zero]
  · apply P.mem_of _ _ hr
    intro u
    change (0, y.e u) = (x.e (p (r u)), y.e (q (r u)))
    have h := s 0 u
    simp only [map_zero, zero_add] at h
    rw [h.1, h.2, map_zero]

variable {ι : Type}

private theorem pi_aux (a : ι → A) (d : Finset ι) :
    ∃ k, ∃ f : ∀ i, T k →+ T (a i),
      (∀ i, f i ∈ P.wire k (a i)) ∧
      (∀ u v, (∀ i ∈ d, f i u = f i v) → u = v) ∧
      (∀ y : ∀ i, T (a i), ∃ u, ∀ i ∈ d, f i u = y i) := by
  classical
  induction d using Finset.induction_on with
  | empty =>
    obtain ⟨j⟩ := P.has
    obtain ⟨k, f, _, hf, e⟩ := P.sub (P.adm_bot j)
    have h u : f u = 0 :=
      AddSubgroup.mem_bot.mp (e ▸ (show f u ∈ f.range from ⟨_, rfl⟩))
    exact ⟨k, fun _ => 0, fun _ => (P.wire ..).zero_mem,
      fun u v _ => hf (by rw [h, h]), fun _ => ⟨0, by simp⟩⟩
  | insert i d hi ih =>
    obtain ⟨k, f, hf, inj, sur⟩ := ih
    obtain ⟨k', p, hp, q, hq, l, _, r, _, s, t⟩ := P.prod (a i) k
    let g : ∀ j, T k' →+ T (a j) :=
      Function.update (fun j => (f j).comp q) i p
    have gi : g i = p := Function.update_self ..
    have gd j (h : j ∈ d) : g j = (f j).comp q :=
      Function.update_of_ne (by rintro rfl; contradiction) ..

    refine ⟨k', g, ?_, ?_, ?_⟩
    · intro j
      by_cases e : j = i
      · rwa [e, gi]
      rw [show g j = (f j).comp q from Function.update_of_ne e ..]
      exact P.comp (hf _) hq
    · intro u v h
      have hp' := h i (by simp)
      rw [gi] at hp'
      have hq' : q u = q v :=
        inj _ _ fun j hj => by simpa [gd j hj] using h j (by simp [hj])
      rw [← t u, hp', hq', t]
    · intro y
      obtain ⟨v, hv⟩ := sur y
      refine ⟨l (y i) + r v, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | h
      · rw [gi]; exact (s ..).1
      · rw [gd j h, AddMonoidHom.comp_apply, (s ..).2, hv j h]

theorem mark_pi [Finite ι] {α : ι → Type 1} [∀ i, AddCommGroup (α i)]
    (m : ∀ i, Mark T (α i)) :
    ∃ w : Mark T (∀ i, α i), ∀ i, Pi.evalAddMonoidHom α i ∈ P.spool w (m i) := by
  let := Fintype.ofFinite ι
  obtain ⟨k, f, hf, inj, sur⟩ := P.pi_aux (fun i => (m i).index) Finset.univ
  let g : T k →+ ∀ i, α i := {
    toFun := fun u i => (m i).e (f i u)
    map_zero' := funext fun i => by simp
    map_add' := fun _ _ => funext fun i => by simp
  }
  have gi : Function.Injective g :=
    fun _ _ h => inj _ _ fun i _ => (m i).e.injective (congrFun h i)
  have gs : Function.Surjective g := by
    intro y
    obtain ⟨v, hv⟩ := sur (fun i => (m i).e.symm (y i))
    exact ⟨v, funext fun i =>
      ((m i).e.eq_symm_apply).mp (hv _ (Finset.mem_univ i))⟩
  refine ⟨⟨k, AddEquiv.ofBijective g ⟨gi, gs⟩⟩, fun i => ?_⟩
  apply P.mem_of _ _ (hf i)
  intro; rfl

def stage : Stage where
  Mark := Mark T
  adm x U := P.adm x.index (x.pull U)
  wt x U := P.wt x.index (x.pull U)
  wire := P.spool
  mp x y := (P.mark_prod x y).choose
  mPi m := (P.mark_pi m).choose
  ms x U h := (P.mark_sub x U h).choose
  mq x U h := (P.mark_quo x U h).choose
  mt x e := ⟨_, x.e.trans e⟩
  adm_bot x := by rw [x.pull_bot]; exact P.adm_bot _
  adm_top _ := P.adm_top _
  adm_inf _ := P.adm_inf
  adm_sup x _ _ hu hv := by rw [x.pull_sup]; exact P.adm_sup hu hv
  wt_bot x := by rw [x.pull_bot, P.wt_bot]
  wt_mono _ _ _ hu hv h := P.wt_mono hu hv (AddSubgroup.comap_mono h)
  wt_val x _ _ hu hv := by rw [x.pull_sup]; exact P.wt_val hu hv
  adm_map {α β _ _ x y _ _} f u := by
    rw [y.pull_map (x := x)]
    exact P.adm_map f u
  adm_comap {α β _ _ x y _ _} f v := by
    rw [x.pull_comap y]
    exact P.adm_comap f v
  wt_map {α β _ _ x y f U} hf hu := by
    rw [Mark.pull_map x y]
    change _ + P.wt _ (x.pull U ⊓ x.pull f.ker) = _
    rw [x.pull_ker y]
    exact P.wt_map hf hu
  wid x := by apply P.mem_of _ _ (P.id _); intro; rfl
  wcomp := P.spool_comp _ _ _
  wpair {α β γ _ _ _ x y z f g} hf hg := by
    have h := (P.mark_prod y z).choose_spec.2.2
    rw [show f.prod g =
      (AddMonoidHom.inl β γ).comp f + (AddMonoidHom.inr β γ).comp g by ext <;> simp]
    exact (P.spool ..).add_mem (P.spool_comp _ _ _ h.1 hf) (P.spool_comp _ _ _ h.2 hg)
  wfst x y := (P.mark_prod x y).choose_spec.1
  wsnd x y := (P.mark_prod x y).choose_spec.2.1
  weval m := (P.mark_pi m).choose_spec
  wincl x U h := (P.mark_sub x U h).choose_spec
  wproj x U h := (P.mark_quo x U h).choose_spec
  wtrans x e := by apply P.mem_of x ⟨_, x.e.trans e⟩ (P.id _); intro; rfl

def obj (i : A) : P.stage.Obj :=
  ⟨T i, ⟨i, AddEquiv.refl _⟩⟩

theorem adm_obj (i) (U : AddSubgroup (T i)) :
    P.stage.adm (P.obj i).mark U ↔ P.adm i U := Iff.rfl

theorem wt_obj (i) (U : AddSubgroup (T i)) :
    P.stage.wt (P.obj i).mark U = P.wt i U := rfl

theorem hom {i j f} (h : f ∈ P.wire i j) : Obj.IsHom (P.obj i) (P.obj j) f :=
  Obj.IsHom.wire h

def tag (X : P.stage.Obj) : Mark T X := X.mark

def iso (X : P.stage.Obj) : Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso (P.obj (P.tag X).index) X :=
  have hf : (P.tag X).e.toAddMonoidHom ∈ P.stage.wire (P.obj _).mark X.mark :=
    P.mem_of (P.tag (P.obj (P.tag X).index)) (P.tag X) (P.id _) (fun _ => rfl)
  ⟨⟨_, Obj.IsHom.wire hf⟩, (P.tag X).e.injective, (P.tag X).e.surjective⟩

theorem cover (X : P.stage.Obj) : ∃ i, Nonempty (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso (P.obj i) X) :=
  ⟨_, ⟨P.iso X⟩⟩

end Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Presentation
end
end
end


section











section
noncomputable section

open Conjectures.Bsd.ShaAvTensorV1.AR
namespace Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage

open Obj

structure Motion (H : Stage) where
  
  unit : ℝ
  pos : 0 < unit
  Semi : ℝ → (X Y : H.Obj) → (X → Y) → Prop
  zero {X Y f} : Semi 0 X Y f ↔ IsHom X Y f
  comp {s t X Y Z f g} : Semi s X Y f → Semi t Y Z g →
    Semi (s+t) X Z (fun x => g (f x))
  tw (s : ℝ) (X : H.Obj) : H.Mark X
  push (s) (X) : Semi s X ⟨_, tw s X⟩ (fun x => x)
  pull (s) (X) : Semi (-s) ⟨_, tw s X⟩ X (fun x => x)
  tw_adm (s) (X) (U) : H.adm (tw s X) U ↔ H.adm X.mark U
  tw_wt (s) (X) : H.wt (tw s X) ⊤ = X.vol


def trivialMotion (H : Stage) (u : ℝ) (hu : 0 < u) : H.Motion where
  unit := u
  pos := hu
  Semi _ X Y := IsHom X Y
  zero := .rfl
  comp hf hg := hg.comp hf
  tw _ X := X.mark
  push _ X := IsHom.id X
  pull _ X := IsHom.id X
  tw_adm _ _ _ := .rfl
  tw_wt _ _ := rfl

namespace Motion

variable {H : Stage} {X Y Z : H.Obj} {M : H.Motion} {s : ℝ}

def twist (M : H.Motion) (s : ℝ) (X : H.Obj) : H.Obj :=
  ⟨X, M.tw s X⟩

theorem vol_twist : (M.twist s X).vol = X.vol := M.tw_wt s X

theorem twist_cut {P : X → Prop} :
    (M.twist s X).IsCut P ↔ X.IsCut P :=
  ⟨fun ⟨U,h⟩ => ⟨⟨_, (M.tw_adm ..).mp U.adm⟩, h⟩,
   fun ⟨U,h⟩ => ⟨⟨_, (M.tw_adm ..).mpr U.adm⟩, h⟩⟩

theorem Semi.pre {g} (hg : M.Semi s Y Z g) {f} (hf : IsHom X Y f) :
    M.Semi s X Z (fun x => g (f x)) :=
  zero_add s ▸ M.comp (M.zero.mpr hf) hg

theorem Semi.post {f} (hf : M.Semi s X Y f) {g} (hg : IsHom Y Z g) :
    M.Semi s X Z (fun x => g (f x)) := add_zero s ▸ M.comp hf (M.zero.mpr hg)


theorem as_src {f} : M.Semi s X Y f ↔ IsHom (M.twist s X) Y f :=
  ⟨fun h => M.zero.mp (neg_add_cancel s ▸ without_expected_type M.comp (M.pull s X) h),
   fun h => (M.push s X).post h⟩

theorem as_tgt {f} : M.Semi s X Y f ↔ IsHom X (M.twist (-s) Y) f :=
  ⟨fun h => M.zero.mp (add_neg_cancel s ▸ without_expected_type M.comp h (M.push (-s) Y)),
   fun h => by simpa only [neg_neg] using (M.pull (-s) Y).pre h⟩

theorem of_inj {f : X → Y} (g : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom Y Z)) (hg : Function.Injective g)
    (h : M.Semi s X Z (fun x => g (f x))) : M.Semi s X Y f :=
  as_src.mpr (IsHom.of_comp_injective g hg (as_src.mp h))

theorem of_surj {g : Y → Z} (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y)) (hf : Function.Surjective f)
    (h : M.Semi s X Z (fun x => g (f x))) : M.Semi s Y Z g :=
  as_tgt.mpr (IsHom.of_comp_surjective f hf (as_tgt.mp h))

theorem Semi.prod {f g} (hf : M.Semi s X Y f) (hg : M.Semi s X Z g) :
    M.Semi s X ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod Y Z)) (fun x => (f x, g x)) :=
  as_src.mpr ((as_src.mp hf).prod (as_src.mp hg))


theorem Semi.pi {ι : Type} [Finite ι] {A : ι → H.Obj} {f : X → H.pi A}
    (h : ∀ i, M.Semi s X (A i) (fun x => f x i)) :
    M.Semi s X (H.pi A) f :=
  as_src.mpr (IsHom.pi fun i => as_src.mp (h i))

theorem Semi.image {f} (hf : M.Semi s X Y f) {P} (h : X.IsCut P) :
    Y.IsCut (fun y => ∃ x, P x ∧ f x = y) :=
  twist_cut.mp (h.image (as_tgt.mp hf))

theorem Semi.vol_eq {f} (hf : M.Semi s X Y f) (h : Function.Bijective f) :
    X.vol = Y.vol :=
  (M.vol_twist).symm.trans (Hom.vol_eq (f := ⟨_, as_src.mp hf⟩) h)

end Motion
end Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage
end
end
end


section











section
noncomputable section

namespace Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage
open Obj

structure MotionSeed (H : Stage) where
  Seed : ℝ → (X Y : H.Obj) → (X → Y) → Prop
  zero {X Y f} : Seed 0 X Y f → IsHom X Y f
  wire {X Y : H.Obj} {f} : f ∈ H.wire X.mark Y.mark → Seed 0 X Y f
  comp {s t X Y Z f g} : Seed s X Y f → Seed t Y Z g →
    Seed (s+t) X Z (fun x => g (f x))
  tw (s : ℝ) (X : H.Obj) : H.Mark X
  push (s) (X) : Seed s X ⟨_, tw s X⟩ (fun x => x)
  pull (s) (X) : Seed (-s) ⟨_, tw s X⟩ X (fun x => x)
  adm (s) (X) (U) : H.adm (tw s X) U ↔ H.adm X.mark U
  vol (s) (X) : H.wt (tw s X) ⊤ = X.vol

namespace MotionSeed
variable {H : Stage} (P : H.MotionSeed)
variable {s t : ℝ} {X Y Z : H.Obj}

def twist (s : ℝ) (X : H.Obj) : H.Obj := ⟨_, P.tw s X⟩

theorem hom_of {f} (h : P.Seed s X Y f) : IsHom (P.twist s X) Y f :=
  P.zero (by simpa using! P.comp (P.pull s X) h)

theorem twist_wire (s) {f} (h : f ∈ H.wire X.mark Y.mark) :
    IsHom (P.twist s X) (P.twist s Y) f :=
  P.hom_of (by simpa using! P.comp (P.wire (X := X) (Y := Y) h) (P.push s Y))

theorem twist_hom (s) {f} (h : IsHom X Y f) :
    IsHom (P.twist s X) (P.twist s Y) f := by
  have hp : IsHom (P.twist s ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y))) (P.twist s X) Prod.fst :=
    without_expected_type P.twist_wire (X := (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y)) (Y := X) s (H.wfst ..)
  have hq : IsHom (P.twist s ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y))) (P.twist s Y) Prod.snd :=
    without_expected_type P.twist_wire (X := (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y)) (Y := Y) s (H.wsnd ..)
  have back : IsHom (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod (P.twist s X) (P.twist s Y)) (P.twist s ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y))) (fun z => z) :=
    IsHom.of_comp_injective ⟨_, hp.prod hq⟩ (fun _ _ e => e) (IsHom.id _)
  have hg : (P.twist s ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod X Y))).IsCut (fun p => f p.1 = p.2) := by
    obtain ⟨U,hU⟩ := h
    exact ⟨⟨_, (P.adm ..).mpr U.adm⟩, hU⟩
  exact without_expected_type hg.comp back

def motion (u : ℝ) (hu : 0 < u) : H.Motion where
  unit := u
  pos := hu
  Semi s X Y := IsHom (P.twist s X) Y
  zero {X Y f} := by
    have go : IsHom X (P.twist 0 X) (fun x => x) := P.zero (P.push 0 X)
    have back : IsHom (P.twist 0 X) X (fun x => x) := P.zero (by simpa using! P.pull 0 X)
    exact ⟨fun h => without_expected_type h.comp go, fun h => without_expected_type h.comp back⟩
  comp {s t X Y Z f g} hf hg := by
    have k : IsHom (P.twist (s+t) X) (P.twist t (P.twist s X)) (fun x => x) :=
      P.hom_of (P.comp (P.push s X) (P.push t (P.twist s X)))
    exact without_expected_type hg.comp ((P.twist_hom t hf).comp k)
  tw := P.tw
  push s X := P.hom_of (P.push s X)
  pull s X := P.hom_of (P.pull s X)
  tw_adm := P.adm
  tw_wt := P.vol

theorem semi (u hu) {f} (h : P.Seed s X Y f) :
    (P.motion u hu).Semi s X Y f := P.hom_of h

end MotionSeed
end Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage
end
end
end


section












section
noncomputable section

open Filter Conjectures.Bsd.ShaAvTensorV1.AR
namespace Conjectures.Bsd.ShaAvStagePortalV1.SF
open Stage Stage.Obj

variable {I : Type}


abbrev ObFam (C : I → Stage) := ∀ i, (C i).Obj

abbrev ObFam.Arrow {C : I → Stage} (X Y : ObFam C) := ∀ i, Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom (X i) (Y i)
abbrev ObFam.Cuts {C : I → Stage} (X : ObFam C) := ∀ i, (X i).Cut

abbrev ScoreScale.Fits (s : ScoreScale I) {C : I → Stage} (X : ObFam C) :=
  s.Bound fun i => (X i).vol




structure StagePortal (s : ScoreScale I) (C : I → Stage) (D : Stage) where
  base (X : ObFam C) : s.Fits X → D.Obj
  transCut {X} (h : s.Fits X) : X.Cuts → (base X h).Cut
  transMap {X Y} (h : s.Fits X) (k : s.Fits Y) : X.Arrow Y → Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom (base X h) (base Y k)

  transCut_top {X} (h : s.Fits X) :
    transCut h (fun _ => ⊤) = ⊤
  transCut_bot {X} (h : s.Fits X) :
    transCut h (fun _ => ⊥) = ⊥
  transCut_inf {X} (h : s.Fits X) (U V : X.Cuts) :
    transCut h (fun i => U i ⊓ V i) = transCut h U ⊓ transCut h V
  transCut_sup {X} (h : s.Fits X) (U V : X.Cuts) :
    transCut h (fun i => U i ⊔ V i) = transCut h U ⊔ transCut h V
  transCut_len {X} (h : s.Fits X) (U : X.Cuts) :
    s.Reads (fun i => len (U i)) (len (transCut h U))
  transMap_id {X} (h : s.Fits X) :
    transMap h h (fun i => (X i).id) = (base X h).id
  transMap_add {X Y} (h : s.Fits X) (k : s.Fits Y) (f g : X.Arrow Y) :
    transMap h k (fun i => f i + g i) = transMap h k f + transMap h k g
  transMap_comp {X Y Z} (h : s.Fits X) (k : s.Fits Y) (d : s.Fits Z)
    (g : Y.Arrow Z) (f : X.Arrow Y) :
    transMap h d (fun i => (g i).comp (f i)) = (transMap k d g).comp (transMap h k f)
  transCut_map {X Y} (h : s.Fits X) (k : s.Fits Y) (f : X.Arrow Y) (U : X.Cuts) :
    transCut k (fun i => (f i).map (U i)) = (transMap h k f).map (transCut h U)

  transCut_comap {X Y} (h : s.Fits X) (k : s.Fits Y) (f : X.Arrow Y) (V : Y.Cuts) :
    transCut h (fun i => (f i).comap (V i)) = (transMap h k f).comap (transCut k V)
  transCut_surj {X} (h : s.Fits X) : Function.Surjective (transCut h)
  covers (x : D.Obj) : ∃ X h, Nonempty (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso (base X h) x)

namespace StagePortal

variable {s : ScoreScale I} {C : I → Stage} {D : Stage} (P : StagePortal s C D)



structure Link (X : ObFam C) (x : D.Obj) where
  bound : s.Fits X
  iso : Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso (P.base X bound) x

def root {X : ObFam C} (h : s.Fits X) : P.Link X (P.base X h) :=
  ⟨h, Iso.refl _⟩

theorem has {X : ObFam C} (h : s.Fits X) : ∃ x, Nonempty (P.Link X x) :=
  ⟨_, ⟨P.root h⟩⟩

theorem lift (x : D.Obj) : ∃ X, Nonempty (P.Link X x) := by
  obtain ⟨X,h,⟨e⟩⟩ := P.covers x
  exact ⟨X, ⟨⟨h, e⟩⟩⟩

namespace Link

variable {P} {X Y : ObFam C} {x y : D.Obj}
variable (l : P.Link X x) (m : P.Link Y y)

def cut (U : X.Cuts) : x.Cut :=
  l.iso.symm.hom.comap (P.transCut l.bound U)

def map (f : X.Arrow Y) : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom x y) :=
  (m.iso.hom.comp (P.transMap l.bound m.bound f)).comp l.iso.symm.hom

def relink (e : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso x y)) : P.Link X y :=
  ⟨l.bound, l.iso.trans e⟩

end Link



structure Swing (M : ∀ i, (C i).Motion) (N : D.Motion) where
  mapSemi {X Y x y} (l : P.Link X x) (m : P.Link Y y)
    (s : ℝ) (f : ∀ i, X i → Y i) (hf : ∀ i, (M i).Semi s _ _ (f i)) : x →+ y
  semi {X Y x y} (l : P.Link X x) (m : P.Link Y y) (s f hf) :
    N.Semi s x y (mapSemi l m s f hf)
  mapSemi_zero {X Y x y} (l : P.Link X x) (m : P.Link Y y) (f : X.Arrow Y) :
    mapSemi l m 0 (fun i => f i) (fun i => (M i).zero.mpr (f i).isHom) = (l.map m f).toAdd
  mapSemi_comp {X Y Z x y z} (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)
    (s t : ℝ) (f : ∀ i, X i → Y i) (hf : ∀ i, (M i).Semi s _ _ (f i))
    (g : ∀ i, Y i → Z i) (hg : ∀ i, (M i).Semi t _ _ (g i)) :
    mapSemi l n (s+t) (fun i a => g i (f i a)) (fun i => without_expected_type (M i).comp (hf i) (hg i)) =
      (mapSemi m n t g hg).comp (mapSemi l m s f hf)

end StagePortal


class StagePortalTheory : Prop where
  motion {I : Type} (s : ScoreScale I) {C : I → Stage} [∀ i, (C i).Bounded]
    (M : ∀ i, (C i).Motion) (u : ℝ) (hu : 0 < u) :
    ∃ (D : Stage) (P : StagePortal s C D) (N : D.Motion),
      D.Bounded ∧ D.Strict ∧ (s.Free → D.Full) ∧ N.unit = u ∧ Nonempty (P.Swing M N)

theorem StagePortalTheory.create [StagePortalTheory] (s : ScoreScale I)
    (C : I → Stage) [∀ i, (C i).Bounded] :
    ∃ D : Stage, D.Bounded ∧ D.Strict ∧ (s.Free → D.Full) ∧ Nonempty (StagePortal s C D) := by
  obtain ⟨D,P,N,h,k,m,-⟩ :=
    StagePortalTheory.motion s (fun i => (C i).trivialMotion 1 one_pos) 1 one_pos
  exact ⟨D, h, k, m, ⟨P⟩⟩

end Conjectures.Bsd.ShaAvStagePortalV1.SF
end
end
end


section




section
noncomputable section

open Filter Conjectures.Bsd.ShaAvTensorV1.AR
namespace Conjectures.Bsd.ShaAvStagePortalV1.SF.StagePortal.Link
open Stage Stage.Obj

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage} {P : StagePortal s C D}
variable {X Y Z : ObFam C} {x y z : D.Obj}
variable (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)

theorem iso_mem_cut {a} {U : X.Cuts} :
    l.iso a ∈ l.cut U ↔ a ∈ P.transCut l.bound U := by
  simp [cut, Hom.mem_comap, Iso.hom_apply, Iso.symm_apply_apply]

theorem cut_eq_map (U : X.Cuts) :
    l.cut U = l.iso.hom.map (P.transCut l.bound U) := by
  have : l.iso.hom.comap (l.cut U) = P.transCut l.bound U :=
    Cut.ext fun _ => l.iso_mem_cut
  rw [← this, Hom.map_comap_of_surjective l.iso.surjective]

theorem cut_surj : Function.Surjective l.cut := by
  intro V
  obtain ⟨U,hU⟩ := P.transCut_surj l.bound (l.iso.hom.comap V)
  exact ⟨U, by rw [l.cut_eq_map, hU, Hom.map_comap_of_surjective l.iso.surjective]⟩

theorem reads_len (U : X.Cuts) : s.Reads (fun i => len (U i)) (len (l.cut U)) := by
  rw [cut_eq_map, Hom.len_map_of_injective l.iso.injective]
  exact P.transCut_len ..

theorem cut_top : l.cut (fun _ => ⊤) = ⊤ := by
  rw [cut, P.transCut_top, Hom.comap_top]

theorem cut_bot : l.cut (fun _ => ⊥) = ⊥ := by
  rw [cut_eq_map, P.transCut_bot, Hom.map_bot]

theorem cut_inf (U V : X.Cuts) :
    l.cut (fun i => U i ⊓ V i) = l.cut U ⊓ l.cut V := by
  unfold cut
  rw [P.transCut_inf, Hom.comap_inf]

theorem cut_sup (U V : X.Cuts) :
    l.cut (fun i => U i ⊔ V i) = l.cut U ⊔ l.cut V := by
  simp_rw [cut_eq_map, P.transCut_sup, Hom.map_sup]

theorem cut_mono {U V : X.Cuts} (h : ∀ i, U i ≤ V i) : l.cut U ≤ l.cut V := by
  rw [← inf_eq_left, ← cut_inf]
  exact congrArg _ (funext fun i => inf_eq_left.mpr (h i))

theorem reads_gap (U V : X.Cuts) :
    s.Reads (fun i => gap (U i) (V i)) (gap (l.cut U) (l.cut V)) := by
  rw [gap, ← cut_inf]
  exact (l.reads_len _).sub (l.reads_len _)

include l in
theorem reads_vol : s.Reads (fun i => (X i).vol) x.vol := by
  have := l.reads_len (fun _ => ⊤)
  rwa [l.cut_top] at this

theorem map_iso_apply (f : X.Arrow Y) (a) :
    l.map m f (l.iso a) = m.iso (P.transMap l.bound m.bound f a) := by
  simp [map, Hom.comp_apply, Iso.hom_apply, Iso.symm_apply_apply]

theorem map_comp (g : Y.Arrow Z) (f : X.Arrow Y) :
    l.map n (fun i => (g i).comp (f i)) = (m.map n g).comp (l.map m f) := by
  apply Hom.ext; intro a
  obtain ⟨a,rfl⟩ := l.iso.surjective a
  simp [map_iso_apply, Hom.comp_apply, P.transMap_comp l.bound m.bound]

theorem map_comp_apply (g : Y.Arrow Z) (f : X.Arrow Y) (a) :
    l.map n (fun i => (g i).comp (f i)) a = m.map n g (l.map m f a) := by
  rw [l.map_comp m]
  rfl

theorem map_add (f g : X.Arrow Y) :
    l.map m (fun i => f i + g i) = l.map m f + l.map m g := by
  apply Hom.ext; intro a
  obtain ⟨a,rfl⟩ := l.iso.surjective a
  simp [map_iso_apply, Hom.add_apply, P.transMap_add]

theorem map_zero : l.map m (fun _ => 0) = 0 := by
  have := l.map_add m (fun _ => 0) (fun _ => 0)
  simpa using this

theorem map_neg (f : X.Arrow Y) :
    l.map m (fun i => - f i) = - l.map m f := by
  rw [eq_neg_iff_add_eq_zero, ← map_add]
  simpa [add_neg_cancel] using l.map_zero m

theorem map_sub (f g : X.Arrow Y) :
    l.map m (fun i => f i - g i) = l.map m f - l.map m g := by
  simp [sub_eq_add_neg, map_add, map_neg]

theorem map_sum {κ : Type*} (f : κ → X.Arrow Y) (t : Finset κ) :
    l.map m (fun i => ∑ j ∈ t, f j i) = ∑ j ∈ t, l.map m (f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact l.map_zero m
  | insert j t hj ih => simp_rw [Finset.sum_insert hj, map_add, ih]

theorem map_id : l.map l (fun i => (X i).id) = x.id := by
  apply Hom.ext; intro a
  obtain ⟨a,rfl⟩ := l.iso.surjective a
  simp [map_iso_apply, Obj.id_apply, P.transMap_id]

theorem map_relink (e : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso x y)) :
    l.map (l.relink e) (fun i => (X i).id) = e.hom := by
  apply Hom.ext; intro a
  obtain ⟨a,rfl⟩ := l.iso.surjective a
  rw [map_iso_apply, P.transMap_id]
  rfl

theorem ext {l l' : P.Link X x}
    (h : l.map l' (fun i => (X i).id) = x.id) : l = l' := by
  have : l.iso = l'.iso := by
    apply Iso.ext; intro a
    rw [← Obj.id_apply (l.iso a), ← h, map_iso_apply, P.transMap_id]
    rfl
  cases l; cases l'; cases this; rfl

theorem relink_map (f : X.Arrow Y) (e : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso y z)) :
    l.map (m.relink e) f = e.hom.comp (l.map m f) := by
  rw [← m.map_relink e, ← map_comp]
  rfl

theorem cut_map (f : X.Arrow Y) (U : X.Cuts) :
    m.cut (fun i => (f i).map (U i)) = (l.map m f).map (l.cut U) := by
  rw [cut_eq_map, P.transCut_map l.bound, ← Hom.comp_map, cut_eq_map, ← Hom.comp_map]
  congr 1
  apply Hom.ext; intro a
  exact (l.map_iso_apply m f a).symm

theorem cut_comap (f : X.Arrow Y) (V : Y.Cuts) :
    l.cut (fun i => (f i).comap (V i)) = (l.map m f).comap (m.cut V) := by
  apply Cut.ext; intro a
  obtain ⟨a,rfl⟩ := l.iso.surjective a
  rw [iso_mem_cut, Hom.mem_comap, map_iso_apply, iso_mem_cut,
      P.transCut_comap _ m.bound, Hom.mem_comap]

theorem cut_range (f : X.Arrow Y) :
    m.cut (fun i => (f i).range) = (l.map m f).range := by
  change m.cut (fun i => (f i).map ⊤) = (l.map m f).map ⊤
  rw [l.cut_map m f (fun _ => ⊤), l.cut_top]

theorem cut_ker (f : X.Arrow Y) :
    l.cut (fun i => (f i).ker) = (l.map m f).ker := by
  change l.cut (fun i => (f i).comap ⊥) = (l.map m f).comap ⊥
  rw [l.cut_comap m f (fun _ => ⊥), m.cut_bot]

theorem injective {f : X.Arrow Y} (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (l.map m f) := by
  rw [← Hom.ker_eq_bot, ← cut_ker, ← l.cut_bot]
  exact congrArg l.cut (funext fun i => Hom.ker_eq_bot.mpr (hf i))

theorem surjective {f : X.Arrow Y} (hf : ∀ i, Function.Surjective (f i)) :
    Function.Surjective (l.map m f) := by
  rw [← Hom.range_eq_top, ← cut_range, ← m.cut_top]
  exact congrArg m.cut (funext fun i => Hom.range_eq_top.mpr (hf i))

theorem bijective {f : X.Arrow Y} (hf : ∀ i, Function.Bijective (f i)) :
    Function.Bijective (l.map m f) :=
  ⟨l.injective m fun i => (hf i).1, l.surjective m fun i => (hf i).2⟩

def mapIso (e : ∀ i, Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso (X i) (Y i)) : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso x y) :=
  ⟨l.map m (fun i => (e i).hom), l.bijective m fun i => (e i).bijective⟩

theorem mapIso_hom (e : ∀ i, Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso (X i) (Y i)) :
    (l.mapIso m e).hom = l.map m (fun i => (e i).hom) := rfl

def compare (l' : P.Link X y) : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso x y) :=
  l.mapIso l' (fun _ => Iso.refl _)

theorem compare_hom (l' : P.Link X y) :
    (l.compare l').hom = l.map l' (fun i => (X i).id) := rfl

theorem cut_relink (U : X.Cuts) (e : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso x y)) :
    (l.relink e).cut U = e.hom.map (l.cut U) := by
  rw [← l.map_relink e, ← cut_map]
  simp [Hom.id_map]

section
variable [D.Strict]

theorem cut_le_iff {U V : X.Cuts} :
    l.cut U ≤ l.cut V ↔ s.Reads (fun i => gap (U i) (V i)) 0 := by
  rw [← gap_eq_zero]
  exact ⟨fun h => h ▸ l.reads_gap U V, (l.reads_gap U V).unique⟩

theorem cut_mono' {U V : X.Cuts} (h : ∀ᶠ i in s.filter, U i ≤ V i) :
    l.cut U ≤ l.cut V :=
  l.cut_le_iff.mpr <| s.reads_zero.congr' <| h.mono fun _ hi => by
    rw [gap, inf_eq_left.mpr hi, sub_self]

theorem cut_congr' {U V : X.Cuts} (h : ∀ᶠ i in s.filter, U i = V i) :
    l.cut U = l.cut V :=
  le_antisymm (l.cut_mono' (h.mono fun _ => Eq.le)) (l.cut_mono' (h.mono fun _ => Eq.ge))

theorem map_congr' {f g : X.Arrow Y} (h : ∀ᶠ i in s.filter, f i = g i) :
    l.map m f = l.map m g := by
  have hk : (l.map m f - l.map m g).ker = ⊤ := by
    rw [← map_sub, ← cut_ker, ← l.cut_top]
    refine l.cut_congr' (h.mono fun i hi => ?_)
    apply Cut.ext; intro a; simp [Hom.mem_ker, hi, Cut.mem_top, Hom.zero_apply]
  apply Hom.ext; intro a
  have : a ∈ (l.map m f - l.map m g).ker := hk.symm ▸ Cut.mem_top
  simpa [Hom.mem_ker, Hom.sub_apply, sub_eq_zero] using this

theorem injective' {f : X.Arrow Y} (hf : ∀ᶠ i in s.filter, Function.Injective (f i)) :
    Function.Injective (l.map m f) := by
  rw [← Hom.ker_eq_bot, ← cut_ker, ← l.cut_bot]
  exact l.cut_congr' (hf.mono fun _ => Hom.ker_eq_bot.mpr)

theorem surjective' {f : X.Arrow Y} (hf : ∀ᶠ i in s.filter, Function.Surjective (f i)) :
    Function.Surjective (l.map m f) := by
  rw [← Hom.range_eq_top, ← cut_range, ← m.cut_top]
  exact m.cut_congr' (hf.mono fun _ => Hom.range_eq_top.mpr)

end

end Conjectures.Bsd.ShaAvStagePortalV1.SF.StagePortal.Link
end
end
end


section
















section
noncomputable section

open Filter Conjectures.Bsd.ShaAvTensorV1.AR
namespace Conjectures.Bsd.ShaAvStagePortalV1.SF.StagePortal
open Stage Stage.Obj

variable {I : Type} {s : ScoreScale I} {C : I → Stage}


structure Forest (s : ScoreScale I) (C : I → Stage) where
  M : ∀ i, (C i).Motion
  J : Type 1
  S : J → ObFam C
  cover (X : ObFam C) : ∃ j, Nonempty (∀ i, Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Iso (S j i) (X i))

namespace Forest

theorem exists_of_bounded (s : ScoreScale I) [∀ i, (C i).Bounded]
    (M : ∀ i, (C i).Motion) : ∃ F : Forest s C, F.M = M := by
  choose J Y h using fun i => Bounded.skeleton (C := C i)
  refine ⟨⟨M, ∀ i, J i, fun j i => Y i (j i), ?_⟩, rfl⟩
  intro X
  choose j hj using fun i => h i (X i)
  exact ⟨j, ⟨fun i => (hj i).some.symm⟩⟩

variable (F : Forest s C)

structure Edge (j k : F.J) where
  f : (F.S k).Arrow (F.S j)
  epic : s.Reads (fun i => gap ⊤ (f i).range) 0

inductive Path : F.J → Type 1
  | root (j) : Path j
  | step {j k} (p : Path j) (e : F.Edge j k) : Path k

structure Node where
  j : F.J
  p : F.Path j

namespace Node

variable {F}

def child (a : F.Node) {k} (e : F.Edge a.j k) : F.Node := ⟨_, a.p.step e⟩

def Next (a b : F.Node) : Prop :=
  ∃ k, ∃ e : F.Edge a.j k, b = a.child e

instance : Preorder F.Node where
  le := Relation.ReflTransGen Next
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

theorem le_child (a : F.Node) {k} (e : F.Edge a.j k) : a ≤ a.child e :=
  Relation.ReflTransGen.single ⟨_, e, rfl⟩

theorem induction {a : F.Node} {P : F.Node → Prop}
    (ha : P a)
    (step : ∀ b ≥ a, P b → ∀ k (e : F.Edge b.j k), P (b.child e)) :
    ∀ b ≥ a, P b := by
  intro b h
  change Relation.ReflTransGen Next a b at h
  induction h with
  | refl => exact ha
  | tail h g ih =>
    obtain ⟨k,e,rfl⟩ := g
    exact step _ h ih k e

end Node

def filter : Filter F.Node where
  sets := {u | ∀ a, ∃ b ≥ a, ∀ c ≥ b, c ∈ u}
  univ_sets _ := ⟨_, le_rfl, fun _ _ => trivial⟩
  sets_of_superset h h' a :=
    let ⟨b,hb,j⟩ := h a
    ⟨b, hb, fun c hc => h' (j c hc)⟩
  inter_sets h h' a :=
    let ⟨b,hb,j⟩ := h a
    let ⟨d,hd,j'⟩ := h' b
    ⟨d, hb.trans hd, fun c hc => ⟨j c (hd.trans hc), j' c hc⟩⟩

theorem eventually {p : F.Node → Prop} :
    (∀ᶠ a in F.filter, p a) ↔ ∀ a, ∃ b ≥ a, ∀ c ≥ b, p c := Iff.rfl


abbrev DataAt (X : ObFam C) (a : F.Node) := ∀ i, F.S a.j i → X i


def Compat {X : ObFam C} (x : ∀ a, F.DataAt X a) (a : F.Node) : Prop :=
  ∀ (k) (e : F.Edge a.j k) i v, x (a.child e) i v = x a i (e.f i v)

abbrev restrictData {X : ObFam C} {a : F.Node} (v : F.DataAt X a)
    {k} (e : F.Edge a.j k) : F.DataAt X (a.child e) := fun i w => v i (e.f i w)

theorem section_rec (D : F.Node → Type 1)
    (base : ∀ j, D ⟨_, .root j⟩)
    (step : ∀ (a : F.Node) (k) (e : F.Edge a.j k), D a → D (a.child e)) :
    ∃ x : ∀ a, D a,
      (∀ j, x ⟨_, .root j⟩ = base j) ∧
      ∀ a k (e : F.Edge a.j k), x (a.child e) = step a k e (x a) :=
  ⟨fun a => Path.rec (motive := fun j p => D ⟨j,p⟩) base
    (fun p e => step ⟨_,p⟩ _ e) a.p, fun _ => rfl, fun _ _ _ => rfl⟩




theorem patch {X : ObFam C} (P : ∀ a, F.DataAt X a → Prop)
    (exists_loc : ∀ a, ∃ b ≥ a, ∃ v, P b v)
    (persists : ∀ᶠ a in F.filter, ∀ v, P a v →
      ∀ k (e : F.Edge a.j k), P (a.child e) (F.restrictData v e)) :
    ∃ x : ∀ a, F.DataAt X a, ∀ᶠ a in F.filter, P a (x a) ∧ F.Compat x a := by
  classical
  let fixAt (a) (v) :=
    if P a v then v else if h : ∃ v, P a v then h.choose else v
  have spec a v (h : ∃ v, P a v) : P a (fixAt a v) := by
    dsimp only [fixAt]
    rw [dite_eq_left h]; split
    · assumption
    · exact h.choose_spec
  obtain ⟨x,xroot,xstep⟩ := F.section_rec (F.DataAt X) (fun _ => fixAt _ 0)
    (fun _ _ e v => fixAt _ (F.restrictData v e))
  have xp a (h : ∃ v, P a v) : P a (x a) := by
    rcases a with ⟨j,p⟩
    cases p with
    | root => rw [xroot]; exact spec _ _ h
    | step p e =>
      change P _ (x ((Node.mk _ p).child e))
      rw [xstep]; exact spec _ _ h
  refine ⟨x, F.eventually.mpr fun a => ?_⟩
  obtain ⟨a',haa,H⟩ := F.eventually.mp persists a
  obtain ⟨b,hb,v,hv⟩ := exists_loc a'
  have pk : ∀ c ≥ b, P c (x c) := by
    refine Node.induction (xp b ⟨v,hv⟩) fun c hc ih k e => ?_
    exact xp _ ⟨_, H _ (hb.trans hc) _ ih k e⟩
  refine ⟨b, haa.trans hb, fun c hc => ⟨pk c hc, fun k e i w => ?_⟩⟩
  rw [xstep]
  dsimp only [fixAt]
  rw [ite_eq_left (H c (hb.trans hc) _ (pk c hc) k e)]

end Forest
end Conjectures.Bsd.ShaAvStagePortalV1.SF.StagePortal
end
end
end


section












section
noncomputable section

open Filter Conjectures.Bsd.ShaAvTensorV1.AR
namespace Conjectures.Bsd.ShaAvStagePortalV1.SF.StagePortal
open Stage Stage.Obj

variable {I : Type} {s : ScoreScale I} {C : I → Stage}

namespace Forest

variable (F : Forest s C)
variable {X Y Z : ObFam C}

abbrev Maps (X Y : ObFam C) := ∀ i, X i → Y i

def Semi (r : ℝ) (f : Maps X Y) : Prop :=
  ∀ i, (F.M i).Semi r (X i) (Y i) (f i)

theorem semi_zero (r : ℝ) (X Y : ObFam C) : F.Semi r (0 : Maps X Y) :=
  fun _ => Motion.as_src.mpr IsHom.zero

theorem semi_arrow (f : X.Arrow Y) : F.Semi 0 (fun i => (f i : X i → Y i)) :=
  fun i => (F.M i).zero.mpr (f i).isHom

def sections (X : ObFam C) : AddSubgroup (ℝ → ∀ a, F.DataAt X a) :=
  { carrier := {x | ∀ t, ∀ᶠ a in F.filter, F.Semi t (x t a) ∧ F.Compat (x t) a}
    zero_mem' := fun t => Eventually.of_forall fun _ => ⟨F.semi_zero _ _ _, fun _ _ _ _ => rfl⟩, add_mem' := fun {x y} hx hy t => by
      filter_upwards [hx t, hy t] with a g h
      exact ⟨fun i => Motion.as_src.mpr
        ((Motion.as_src.mp (g.1 i)).add (Motion.as_src.mp (h.1 i))),
        fun k e i w => congrArg₂ (· + ·) (g.2 k e i w) (h.2 k e i w)⟩
    neg_mem' := fun {x} hx t => (hx t).mono fun a h =>
      ⟨fun i => Motion.as_src.mpr (Motion.as_src.mp (h.1 i)).neg,
        fun k e i w => congrArg Neg.neg (h.2 k e i w)⟩ }

abbrev Repr (X : ObFam C) := ↥(F.sections X)

def inCut (U : X.Cuts) : AddSubgroup (F.Repr X) :=
  { carrier := {x | ∀ t, ∀ᶠ a in F.filter, ∀ i w, x.val t a i w ∈ U i}
    zero_mem' := fun _ => Eventually.of_forall fun _ i _ => (U i).zero_mem, add_mem' := fun hx hy t => ((hx t).and (hy t)).mono fun _ h i w =>
      (U i).add_mem (h.1 i w) (h.2 i w)
    neg_mem' := fun hx t => (hx t).mono fun _ h i w => (U i).neg_mem (h i w) }


def Point (X : ObFam C) :=
  F.Repr X ⧸ F.inCut (fun _ => ⊥)

instance : AddCommGroup (F.Point X) := by unfold Point; infer_instance

def classOf : F.Repr X →+ F.Point X := QuotientAddGroup.mk' _

theorem classOf_surj : Function.Surjective (F.classOf (X := X)) :=
  QuotientAddGroup.mk'_surjective _

theorem classOf_eq_zero (x : F.Repr X) : F.classOf x = 0 ↔
    ∀ t, ∀ᶠ a in F.filter, ∀ i w, x.val t a i w = 0 :=
  QuotientAddGroup.eq_zero_iff x

theorem classOf_eq (x y : F.Repr X) : F.classOf x = F.classOf y ↔
    ∀ t, ∀ᶠ a in F.filter, ∀ i w, x.val t a i w = y.val t a i w := by
  rw [← sub_eq_zero, ← map_sub, classOf_eq_zero]
  simp [sub_eq_zero]


def cut (U : X.Cuts) : AddSubgroup (F.Point X) :=
  (F.inCut U).map F.classOf

theorem mem_cut {U : X.Cuts} {x : F.Repr X} :
    F.classOf x ∈ F.cut U ↔ ∀ t, ∀ᶠ a in F.filter, ∀ i w, x.val t a i w ∈ U i := by
  constructor
  · rintro ⟨y,hy,e⟩ t
    filter_upwards [hy t, (F.classOf_eq ..).mp e t] with a h k i w
    rw [← k]; exact h i w
  · exact fun h => ⟨_, h, rfl⟩

theorem cut_top (X : ObFam C) : F.cut (X := X) (fun _ => ⊤) = ⊤ := by
  ext x; obtain ⟨x,rfl⟩ := F.classOf_surj x; exact ⟨fun _ => trivial, fun _ => (F.mem_cut ..).mpr fun _ => Eventually.of_forall fun _ _ _ => Cut.mem_top⟩

theorem cut_bot (X : ObFam C) : F.cut (X := X) (fun _ => ⊥) = ⊥ := by
  ext x; obtain ⟨x,rfl⟩ := F.classOf_surj x; simp [mem_cut, classOf_eq_zero, Cut.mem_bot]

theorem cut_inf (U V : X.Cuts) :
    F.cut (fun i => U i ⊓ V i) = F.cut U ⊓ F.cut V := by
  ext x; obtain ⟨x,rfl⟩ := F.classOf_surj x
  simp [mem_cut, Cut.mem_inf, forall_and, eventually_and]

theorem cut_mono {U V : X.Cuts} (h : ∀ i, U i ≤ V i) :
    F.cut U ≤ F.cut V := by
  rw [← inf_eq_left, ← cut_inf]
  exact congrArg F.cut (funext fun i => inf_eq_left.mpr (h i))


def actRep (r : ℝ) (f : Maps X Y) (hf : F.Semi r f) : F.Repr X →+ F.Repr Y where
  toFun x := ⟨fun t a i w => f i (x.val (t-r) a i w), fun t => (x.property (t-r)).mono
    fun _ h => ⟨fun i => by simpa only [sub_add_cancel] using (F.M i).comp (h.1 i) (hf i),
      fun k e i w => congrArg (f i) (h.2 k e i w)⟩⟩
  map_zero' := Subtype.ext <| funext fun _ => funext fun _ => funext fun i => funext fun _ =>
    map_zero (⟨_, Motion.as_src.mp (hf i)⟩ : Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom _ (Y i))
  map_add' _ _ := Subtype.ext <| funext fun _ => funext fun _ => funext fun i => funext fun _ =>
    map_add (⟨_, Motion.as_src.mp (hf i)⟩ : Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom _ (Y i)) _ _

theorem actRep_apply (r : ℝ) (f : Maps X Y) hf x t a i w :
    (F.actRep r f hf x).val t a i w = f i (x.val (t-r) a i w) := rfl


def act (r : ℝ) (f : Maps X Y) (hf : F.Semi r f) :
    F.Point X →+ F.Point Y :=
  QuotientAddGroup.lift _ (F.classOf.comp (F.actRep r f hf)) fun x hx =>
    (F.classOf_eq_zero _).mpr fun t => (hx (t-r)).mono fun _ h i w => by
      rw [actRep_apply, Cut.mem_bot.mp (h i w)]
      exact map_zero (⟨_, Motion.as_src.mp (hf i)⟩ : Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom _ (Y i))

theorem act_class (r : ℝ) (f : Maps X Y) hf x :
    F.act r f hf (F.classOf x) = F.classOf (F.actRep r f hf x) := rfl

theorem act_comp (r r' : ℝ) (f : Maps X Y) (hf : F.Semi r f)
    (g : Maps Y Z) (hg : F.Semi r' g) :
    (F.act r' g hg).comp (F.act r f hf) =
      F.act (r+r') (fun i x => g i (f i x)) (fun i => (F.M i).comp (hf i) (hg i)) := by
  ext x; obtain ⟨x,rfl⟩ := F.classOf_surj x
  simp [act_class, classOf_eq, actRep_apply, add_comm r r', ← sub_sub]


def map (f : X.Arrow Y) := F.act 0 _ (F.semi_arrow f)

theorem cut_comap (f : X.Arrow Y) (V : Y.Cuts) :
    F.cut (fun i => (f i).comap (V i)) = (F.cut V).comap (F.map f) := by
  ext x; obtain ⟨x,rfl⟩ := F.classOf_surj x
  simp [mem_cut, map, act_class, actRep_apply, Hom.mem_comap]

theorem map_id (X : ObFam C) :
    F.map (fun i => (X i).id) = AddMonoidHom.id _ := by
  ext x; obtain ⟨x,rfl⟩ := F.classOf_surj x
  simp [map, act_class, classOf_eq, actRep_apply, Obj.id_apply]

theorem act_congr {r r' : ℝ} {f g : Maps X Y} {hf hg}
    (e : r = r') (e' : f = g) : F.act r f hf = F.act r' g hg := by
  subst r'; subst g; congr

theorem map_comp (g : Y.Arrow Z) (f : X.Arrow Y) :
    F.map (fun i => (g i).comp (f i)) = (F.map g).comp (F.map f) := by
  unfold map; rw [act_comp]; exact F.act_congr (zero_add _).symm rfl

theorem map_add_map (f g : X.Arrow Y) :
    F.map (fun i => f i + g i) = F.map f + F.map g := by
  ext x; obtain ⟨x,rfl⟩ := F.classOf_surj x
  rw [AddMonoidHom.add_apply, map, map, map, act_class, act_class, act_class,
    ← map_add, classOf_eq]
  exact fun _ => Eventually.of_forall fun _ _ _ => rfl

theorem map_zero_map (X Y : ObFam C) :
    F.map (X := X) (Y := Y) (fun _ => 0) = 0 := by
  simpa using (F.map_add_map (X := X) (Y := Y) (fun _ => 0) (fun _ => 0)).symm

theorem map_neg_map (f : X.Arrow Y) :
    F.map (fun i => - f i) = - F.map f := by
  rw [eq_neg_iff_add_eq_zero, ← map_add_map]; simp [map_zero_map]

theorem mem_cut_act (r : ℝ) (f : Maps X Y) hf {U : X.Cuts} {V : Y.Cuts}
    (h : ∀ i x, f i x ∈ V i ↔ x ∈ U i) (x : F.Point X) :
    F.act r f hf x ∈ F.cut V ↔ x ∈ F.cut U := by
  obtain ⟨x,rfl⟩ := F.classOf_surj x
  simp only [act_class, mem_cut, actRep_apply, h]
  exact ⟨fun h t => by simpa using h (t+r), fun h t => h _⟩

end Forest
end Conjectures.Bsd.ShaAvStagePortalV1.SF.StagePortal
end
end
end


section












section
noncomputable section

open Filter Conjectures.Bsd.ShaAvTensorV1.AR
namespace Conjectures.Bsd.ShaAvStagePortalV1.SF.StagePortal
open Stage Stage.Obj

variable {I : Type} {s : ScoreScale I} {C : I → Stage}

namespace Forest

section
variable {H : Stage} (M : H.Motion) {X Y S : H.Obj} (t : ℝ)

def twistCut (U : X.Cut) : (M.twist t X).Cut :=
  ⟨U.sg, (M.tw_adm ..).mpr U.adm⟩

theorem len_twistCut (U : X.Cut) : len (twistCut M t U) = len U := by
  have h : M.Semi t U.sub (twistCut M t U).sub (fun x => x) :=
    Motion.of_inj (twistCut M t U).incl (Cut.incl_injective _)
      (without_expected_type (M.push t X).pre U.incl.isHom)
  simpa [Cut.vol_sub] using (h.vol_eq Function.bijective_id).symm

private theorem refine_single (U : X.Cut) (V : Y.Cut) (f : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom X Y))
    (g : S → Y) (hg : M.Semi t S Y g) (hv : ∀ w, g w ∈ V) :
    ∃ (W : H.Obj) (p : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom W S)) (x : W → X),
      gap ⊤ p.range ≤ gap V (f.map U) ∧
      M.Semi t W X x ∧
      ∀ w, x w ∈ U ∧ f (x w) = g (p w) := by
  let T := M.twist t S
  let g' : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom T Y) := ⟨g, Motion.as_src.mp hg⟩
  have h : ((Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod T X)).IsCut (fun p => p.2 ∈ U ∧ f p.2 = g' p.1) :=
    (U.isCut.comp (IsHom.snd T X)).and <|
      (f.isHom.comp (IsHom.snd ..)).eq (g'.isHom.comp (IsHom.fst ..))
  let R := h.cut.sub
  let W := M.twist (-t) R
  have back : M.Semi t W R (fun w => w) := by
    simpa only [neg_neg] using! M.pull (-t) R
  let p' : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom R T) := (fst ..).comp h.cut.incl
  have hp : IsHom W S p' := by
    apply M.zero.mp
    simpa only [add_neg_cancel] using! M.comp (back.post p'.isHom) (M.pull t S)
  let p : (Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.Hom W S) := ⟨_, hp⟩
  refine ⟨W, p, _, ?_, back.post ((snd ..).comp h.cut.incl).isHom, fun w => w.2⟩
  have hr : g'.comap (f.map U) ≤ twistCut M t p.range := by
    intro a ha
    obtain ⟨b,hb,e⟩ := Hom.mem_map.mp (Hom.mem_comap.mp ha)
    exact ⟨⟨(a,b), hb, e⟩, Cut.mem_top, rfl⟩
  calc
    gap ⊤ p.range = gap ⊤ (twistCut M t p.range) := by
      simp [gap_eq, len_twistCut]
      exact (M.vol_twist (s := t) (X := S)).symm
    _ ≤ gap ⊤ (g'.comap (f.map U)) := gap_anti_right _ hr
    _ ≤ _ := by
      rw [← Hom.gap_map]
      exact gap_mono_left (Hom.map_le.mpr fun _ _ => hv _) _

end

theorem null_mono {x y : I → ℝ} (h : s.Reads x 0) (h₀ : ∀ i, 0 ≤ y i)
    (h₁ : ∀ i, y i ≤ x i) : s.Reads y 0 := by
  have k := (h.bound.mono h₀ h₁).reads
  have e := le_antisymm (k.le h h₁) (k.nonneg h₀)
  rwa [← e]

variable (F : Forest s C) {X Y : ObFam C}

private theorem refine_family (U : X.Cuts) (V : Y.Cuts) (f : X.Arrow Y)
    (hv : s.Reads (fun i => gap (V i) ((f i).map (U i))) 0)
    (t : ℝ) (j : F.J) (g : Maps (F.S j) Y) (hg : F.Semi t g)
    (h : ∀ i w, g i w ∈ V i) :
    ∃ (k : F.J) (e : F.Edge j k) (x : Maps (F.S k) X),
      F.Semi t x ∧ ∀ i w, x i w ∈ U i ∧ f i (x i w) = g i (e.f i w) := by
  choose W p x hp hx H using fun i =>
    refine_single (F.M i) t (U i) (V i) (f i) (g i) (hg i) (h i)
  obtain ⟨k,⟨b⟩⟩ := F.cover W
  refine ⟨k, ⟨fun i => (p i).comp (b i).hom, ?_⟩, fun i w => x i (b i w),
    fun i => without_expected_type (hx i).pre (b i).hom.isHom,
    fun i w => H i (b i w)⟩
  refine null_mono hv (fun i => gap_nonneg ..) fun i => ?_
  rw [← Hom.map_top, Hom.comp_map, Hom.map_top, Hom.range_eq_top.mpr (b i).surjective]
  exact hp i

theorem lift_le (U : X.Cuts) (V : Y.Cuts) (f : X.Arrow Y)
    (hv : s.Reads (fun i => gap (V i) ((f i).map (U i))) 0) :
    F.cut V ≤ (F.cut U).map (F.map f) := by
  intro y hy
  obtain ⟨y,rfl⟩ := F.classOf_surj y
  let P (t : ℝ) a (x : F.DataAt X a) :=
    F.Semi t x ∧ ∀ i w, x i w ∈ U i ∧ f i (x i w) = y.val t a i w
  have patched t : ∃ x, ∀ᶠ a in F.filter, P t a (x a) ∧ F.Compat x a := by
    apply F.patch
    · intro a
      obtain ⟨b,hb,H⟩ :=
        F.eventually.mp ((y.property t).and (F.mem_cut.mp hy t)) a
      obtain ⟨⟨hg,hc⟩,h⟩ := H b le_rfl
      obtain ⟨k,e,x,hx,j⟩ := F.refine_family U V f hv t _ _ hg h
      exact ⟨_, hb.trans (b.le_child e), x, hx, fun i w => by rw [hc k e]; exact j i w⟩
    · filter_upwards [y.property t] with a h x hx k e
      exact ⟨fun i => (hx.1 i).pre (e.f i).isHom,
        fun i w => by rw [h.2 k e]; exact hx.2 i _⟩
  choose x hx using patched
  let x' : F.Repr X := ⟨x, fun t => (hx t).mono fun _ h => ⟨h.1.1, h.2⟩⟩
  refine ⟨F.classOf x', F.mem_cut.mpr fun t =>
    (hx t).mono fun _ h i w => (h.1.2 i w).1, ?_⟩
  rw [map, act_class, classOf_eq]
  exact fun t => (hx t).mono fun _ h i w => by
    rw [actRep_apply, sub_zero]; exact (h.1.2 i w).2

theorem cut_map (f : X.Arrow Y) (U : X.Cuts) :
    F.cut (fun i => (f i).map (U i)) = (F.cut U).map (F.map f) := by
  refine le_antisymm (F.lift_le _ _ _ (by simpa [gap_self] using s.reads_zero)) ?_
  rw [AddSubgroup.map_le_iff_le_comap, ← cut_comap]
  exact F.cut_mono (fun i => (f i).gc.le_u_l _)

theorem cut_le {U V : X.Cuts} (h : s.Reads (fun i => gap (U i) (V i)) 0) :
    F.cut U ≤ F.cut V := by
  simpa [map_id] using F.lift_le V U (fun i => (X i).id) (by simpa [Hom.id_map] using h)

theorem cut_sup (U V : X.Cuts) :
    F.cut (fun i => U i ⊔ V i) = F.cut U ⊔ F.cut V := by
  apply le_antisymm _ (sup_le (F.cut_mono fun _ => le_sup_left)
    (F.cut_mono fun _ => le_sup_right))
  let Z : ObFam C := fun i => Conjectures.Bsd.ShaAvStagePortalV1.SF.Stage.Obj.prod (X i) (X i)
  let W : Z.Cuts := fun i => (U i).prod (V i)
  let p : Z.Arrow X := fun _ => fst ..; let q : Z.Arrow X := fun _ => snd ..
  let f : Z.Arrow X := fun i => p i + q i
  have h i : U i ⊔ V i ≤ (f i).map (W i) := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Cut.mem_sup.mp hx
    exact Hom.mem_map.mpr ⟨(a,b), ⟨ha, hb⟩, rfl⟩
  refine (F.cut_mono h).trans ?_
  rw [cut_map, show F.map f = _ from F.map_add_map p q]
  rintro _ ⟨z,hz,rfl⟩
  have hp : F.cut W ≤ (F.cut U).comap (F.map p) := by
    rw [← cut_comap]; exact F.cut_mono fun i _ h => h.1
  have hq : F.cut W ≤ (F.cut V).comap (F.map q) := by
    rw [← cut_comap]; exact F.cut_mono fun i _ h => h.2
  exact AddSubgroup.mem_sup.mpr ⟨F.map p z, hp hz, F.map q z, hq hz, rfl⟩

end Forest
end Conjectures.Bsd.ShaAvStagePortalV1.SF.StagePortal
end
end
end


section











section
noncomputable section

open Filter Conjectures.Bsd.ShaAvTensorV1.AR
namespace Conjectures.Bsd.ShaAvStagePortalV1.SF.StagePortal
open Stage Stage.Obj

variable {I : Type} {s : ScoreScale I} {C : I → Stage}

namespace Forest

variable (F : Forest s C) {X Y Z : ObFam C}

def Epic (f : X.Arrow Y) : Prop := s.Reads (fun i => gap ⊤ (f i).range) 0

theorem epic_comp {f : X.Arrow Y} {g : Y.Arrow Z}
    (hf : Epic (s := s) f) (hg : Epic (s := s) g) :
    Epic (s := s) (fun i => (g i).comp (f i)) := by
  unfold Epic at *
  have h := hg.add hf; rw [add_zero] at h
  refine null_mono h (fun i => gap_nonneg ..) fun i => ?_
  refine (gap_triangle _ (g i).range _).trans (add_le_add le_rfl ?_)
  rw [← Hom.map_top, ← Hom.map_top, Hom.gap_map, Hom.comp_map]
  exact gap_anti_right _ ((g i).gc.le_u_l _)

theorem generic_proj (X : ObFam C) :
    ∃ (a : F.Node) (p : ∀ b : F.Node, (F.S b.j).Arrow X),
      (∀ b ≥ a, Epic (s := s) (p b)) ∧
      ∀ b k (e : F.Edge b.j k), p (b.child e) = fun i => (p b i).comp (e.f i) := by
  classical
  obtain ⟨j,⟨g⟩⟩ := F.cover X
  let base : ∀ j, (F.S j).Arrow X :=
    Function.update (fun _ _ => 0) j (fun i => (g i).hom)
  obtain ⟨p,hp,h⟩ := F.section_rec (fun b => (F.S b.j).Arrow X) base
    (fun _ _ e f i => (f i).comp (e.f i))
  refine ⟨⟨j, .root j⟩, p, Node.induction ?_ ?_, h⟩
  · have hb : base j = _ := Function.update_self ..
    rw [hp, hb]
    refine s.reads_zero.congr fun i => ?_
    rw [Hom.range_eq_top.mpr (g i).surjective, gap_self]
  · intro b _ ih k e
    rw [h]
    exact epic_comp e.epic ih

theorem null_of_top (V : X.Cuts) (h : F.cut V = ⊤) :
    s.Reads (fun i => gap ⊤ (V i)) 0 := by
  classical
  obtain ⟨a,p,hp,hc⟩ := F.generic_proj X
  let x : F.Repr X := ⟨fun t => if t = 0 then fun b i => p b i else 0, by
    intro t
    dsimp only
    split
    · rename_i ht; subst t
      exact Eventually.of_forall fun b =>
        ⟨F.semi_arrow (p b), fun k e i w => by dsimp; rw [hc]; rfl⟩
    · exact Eventually.of_forall fun _ => ⟨F.semi_zero _ _ _, fun _ _ _ _ => rfl⟩⟩
  have hx : F.classOf x ∈ F.cut V := h.symm ▸ trivial
  obtain ⟨b,hb,k⟩ := F.eventually.mp (F.mem_cut.mp hx 0) a
  have e i : (p b i).range ≤ V i :=
    Hom.map_le.mpr fun w _ => by simpa [x] using k b le_rfl i w
  exact null_mono (hp b hb) (fun i => gap_nonneg ..) (fun i => gap_anti_right _ (e i))

theorem cut_le_iff (U V : X.Cuts) :
    F.cut U ≤ F.cut V ↔ s.Reads (fun i => gap (U i) (V i)) 0 := by
  refine ⟨fun h => ?_, F.cut_le⟩
  let A : ObFam C := fun i => (U i).sub
  let f : A.Arrow X := fun i => (U i).incl
  have hw : F.cut (fun i => (f i).comap (V i)) = ⊤ := by
    rw [cut_comap, ← top_le_iff, ← F.cut_top A, ← AddSubgroup.map_le_iff_le_comap,
      ← cut_map]
    have hfU : (fun i => (f i).map ⊤) = U := funext fun i => Cut.range_incl (U i)
    simpa [hfU] using h
  exact (F.null_of_top _ hw).congr fun i => by
    rw [← Hom.gap_map]
    change gap ((U i).incl.range) (V i) = gap (U i) (V i)
    rw [Cut.range_incl]

end Forest
end Conjectures.Bsd.ShaAvStagePortalV1.SF.StagePortal
end
end
end
