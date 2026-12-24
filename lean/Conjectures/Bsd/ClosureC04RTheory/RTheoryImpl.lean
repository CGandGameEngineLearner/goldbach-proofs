import Mathlib
import Conjectures.Bsd.ClosureC04RTheory.Compat
import Conjectures.Bsd.ClosureC04RTheory.BalancedSub
import Conjectures.Bsd.ClosureC04RTheory.SatimBalanced
import Conjectures.Bsd.ClosureC04RTheory.SlotDegreeRigidity

section
/- Adapted from openai/math (Apache-2.0), OpenAI contributors,
   revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/BSD/RADCOM/Cat/Builder/{Raw,RawBasic,RawSheet,RawAPI}.lean
   Changes: port to the verified BSD declarations and their explicit operations. -/

noncomputable section

namespace Conjectures.Bsd.SeedC03.Builder

structure Raw (O : Type 1) (E : O → Type 1) [∀ A, AddCommGroup (E A)] where
  zero : O
  plus : O → O → O
  pair (A B) : E A × E B ≃+ E (plus A B)
  wire (A B) : AddSubgroup (E A →+ E B)
  good {A} : AddSubgroup (E A) → Prop

  zero_subsingleton : Subsingleton (E zero)
  wire_id (A) : AddMonoidHom.id _ ∈ wire A A
  wire_comp {A B C} {f : E B →+ E C} {g : E A →+ E B}
      (hf : f ∈ wire B C) (hg : g ∈ wire A B) :
    f.comp g ∈ wire A C
  wire_inl (A B) :
    (pair A B).toAddMonoidHom.comp (AddMonoidHom.inl _ _) ∈ wire A (plus A B)
  wire_inr (A B) :
    (pair A B).toAddMonoidHom.comp (AddMonoidHom.inr _ _) ∈ wire B (plus A B)
  wire_fst (A B) :
    (AddMonoidHom.fst _ _).comp (pair A B).symm.toAddMonoidHom ∈ wire (plus A B) A
  wire_snd (A B) :
    (AddMonoidHom.snd _ _).comp (pair A B).symm.toAddMonoidHom ∈ wire (plus A B) B

  good_top (A) : good (⊤ : AddSubgroup (E A))
  good_bot (A) : good (⊥ : AddSubgroup (E A))
  good_inf {A} {U V : AddSubgroup (E A)} (hu : good U) (hv : good V) :
    good (U ⊓ V)
  good_map {A B} {f : E A →+ E B} {U : AddSubgroup (E A)}
      (hf : f ∈ wire A B) (hu : good U) : good (U.map f)
  good_comap {A B} {f : E A →+ E B} {V : AddSubgroup (E B)}
      (hf : f ∈ wire A B) (hv : good V) : good (V.comap f)

end Conjectures.Bsd.SeedC03.Builder

end

noncomputable section

namespace Conjectures.Bsd.SeedC03.Builder

namespace Raw
variable {O : Type 1} {E : O → Type 1} [∀ A, AddCommGroup (E A)] (r : Raw O E)
variable {A B C : O}

def inl (A B) : E A →+ E (r.plus A B) :=
  (r.pair A B).toAddMonoidHom.comp (AddMonoidHom.inl _ _)

def inr (A B) : E B →+ E (r.plus A B) :=
  (r.pair A B).toAddMonoidHom.comp (AddMonoidHom.inr _ _)

def fst (A B) : E (r.plus A B) →+ E A :=
  (AddMonoidHom.fst _ _).comp (r.pair A B).symm.toAddMonoidHom

def snd (A B) : E (r.plus A B) →+ E B :=
  (AddMonoidHom.snd _ _).comp (r.pair A B).symm.toAddMonoidHom

def both (f : E C →+ E A) (g : E C →+ E B) : E C →+ E (r.plus A B) :=
  (r.pair A B).toAddMonoidHom.comp (f.prod g)

theorem inl_apply (A B) (x) : r.inl A B x = r.pair A B (x, 0) := rfl
theorem inr_apply (A B) (y) : r.inr A B y = r.pair A B (0, y) := rfl
theorem both_apply (f : E C →+ E A) (g : E C →+ E B) (z) :
    r.both f g z = r.pair A B (f z, g z) := rfl

@[simp] theorem fst_pair (A B) (z) : r.fst A B (r.pair A B z) = z.1 :=
  congrArg Prod.fst ((r.pair A B).symm_apply_apply z)

@[simp] theorem snd_pair (A B) (z) : r.snd A B (r.pair A B z) = z.2 :=
  congrArg Prod.snd ((r.pair A B).symm_apply_apply z)

@[simp] theorem pair_fst_snd (A B) (x) :
    r.pair A B (r.fst A B x, r.snd A B x) = x :=
  (r.pair A B).apply_symm_apply x

theorem inl_add_inr (A B) (x y) :
    r.inl A B x + r.inr A B y = r.pair A B (x, y) := by
  rw [inl_apply, inr_apply, ← map_add]
  simp

theorem inl_wire (A B) : r.inl A B ∈ r.wire _ _ := r.wire_inl A B
theorem inr_wire (A B) : r.inr A B ∈ r.wire _ _ := r.wire_inr A B
theorem fst_wire (A B) : r.fst A B ∈ r.wire _ _ := r.wire_fst A B
theorem snd_wire (A B) : r.snd A B ∈ r.wire _ _ := r.wire_snd A B

theorem both_wire {f : E C →+ E A} {g : E C →+ E B}
    (hf : f ∈ r.wire C A) (hg : g ∈ r.wire C B) :
    r.both f g ∈ r.wire _ _ := by
  have h : r.both f g = (r.inl A B).comp f + (r.inr A B).comp g := by
    ext
    simp [both_apply, inl_add_inr]
  rw [h]
  exact (r.wire _ _).add_mem (r.wire_comp (r.inl_wire ..) hf) (r.wire_comp (r.inr_wire ..) hg)

def PP (p : E A → Prop) : Prop := ∃ U, r.good U ∧ ∀ x, p x ↔ x ∈ U

theorem pp_iff (U : AddSubgroup (E A)) : r.PP (· ∈ U) ↔ r.good U := by
  refine ⟨?_, fun h => ⟨U,h,fun _ => .rfl⟩⟩
  rintro ⟨V,hv,e⟩
  exact (show U = V from SetLike.ext e) ▸ hv

theorem pp_mem {U : AddSubgroup (E B)} (h : r.good U)
    {f} (hf : f ∈ r.wire A B) : r.PP (fun x => f x ∈ U) :=
  ⟨_, r.good_comap hf h, fun _ => .rfl⟩

variable {r}

theorem PP.congr {p q : E A → Prop} (hp : r.PP p) (e : ∀ x, p x ↔ q x) : r.PP q :=
  (show p = q from funext fun x => propext (e x)) ▸ hp

theorem PP.and {p q : E A → Prop} (hp : r.PP p) (hq : r.PP q) :
    r.PP (fun x => p x ∧ q x) := by
  obtain ⟨U,hu,ep⟩ := hp
  obtain ⟨V,hv,eq⟩ := hq
  exact ⟨_, r.good_inf hu hv, fun x => and_congr (ep x) (eq x)⟩

variable (r)

theorem pp_ex (p : E A → E B → Prop)
    (h : r.PP (fun z => p (r.fst A B z) (r.snd A B z))) :
    r.PP (fun x => ∃ y, p x y) := by
  obtain ⟨U,hu,e⟩ := h
  refine ⟨_, r.good_map (r.fst_wire A B) hu, fun x => ?_⟩
  constructor
  · rintro ⟨y,hxy⟩
    exact ⟨r.pair A B (x, y), (e _).mp (by simpa), by simp⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_, (e z).mpr hz⟩

theorem good_sup {U V : AddSubgroup (E A)} (hu : r.good U) (hv : r.good V) :
    r.good (U ⊔ V) := by
  rw [← pp_iff]
  refine (r.pp_ex (fun x y => y ∈ U ∧ x - y ∈ V)
    ((r.pp_mem hu (r.snd_wire ..)).and
      (r.pp_mem hv ((r.wire _ _).sub_mem (r.fst_wire ..) (r.snd_wire ..))))).congr ?_
  intro x
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨y,hy,hv⟩
    exact ⟨y,hy,_,hv,add_sub_cancel y x⟩
  · rintro ⟨y,hy,z,hz,rfl⟩
    exact ⟨y,hy,by simpa⟩

def graph (f : E A →+ E B) : AddSubgroup (E (r.plus A B)) :=
  (⊥ : AddSubgroup (E B)).comap (f.comp (r.fst A B) - r.snd A B)

theorem mem_graph (f : E A →+ E B) (z) :
    z ∈ r.graph f ↔ f (r.fst A B z) = r.snd A B z := sub_eq_zero

@[simp] theorem pair_mem_graph (f : E A →+ E B) (x y) :
    r.pair A B (x, y) ∈ r.graph f ↔ f x = y := by simp [mem_graph]

theorem graph_eq_map (f : E A →+ E B) :
    r.graph f = (⊤ : AddSubgroup (E A)).map (r.both (AddMonoidHom.id _) f) := by
  ext z
  constructor
  · intro hz
    refine ⟨r.fst A B z, trivial, ?_⟩
    simp [both_apply, (r.mem_graph f z).mp hz]
  · rintro ⟨x,_,rfl⟩
    simp [both_apply]

def Admits (f : E A →+ E B) : Prop := r.good (r.graph f)

theorem admits_wire {f} (hf : f ∈ r.wire A B) : r.Admits f :=
  r.good_comap ((r.wire _ _).sub_mem (r.wire_comp hf (r.fst_wire A B)) (r.snd_wire A B))
    (r.good_bot _)

theorem admits_id (A) : r.Admits (AddMonoidHom.id (E A)) := r.admits_wire (r.wire_id A)

theorem admits_zero (A B) : r.Admits (0 : E A →+ E B) :=
  r.admits_wire (r.wire A B).zero_mem

variable {r}
namespace Admits
variable {f : E A →+ E B}

theorem pp (hf : r.Admits f) {p q}
    (hp : p ∈ r.wire C A) (hq : q ∈ r.wire C B) :
    r.PP (fun x => f (p x) = q x) :=
  (r.pp_mem hf (r.both_wire hp hq)).congr fun _ => r.pair_mem_graph ..

theorem map (hf : r.Admits f) {U} (hu : r.good U) : r.good (U.map f) :=
  (r.pp_iff _).mp <|
    r.pp_ex (fun y x => x ∈ U ∧ f x = y)
      ((r.pp_mem hu (r.snd_wire ..)).and (hf.pp (r.snd_wire ..) (r.fst_wire ..)))

theorem comap (hf : r.Admits f) {V} (hv : r.good V) : r.good (V.comap f) := by
  rw [← pp_iff]
  refine (r.pp_ex (fun x y => f x = y ∧ y ∈ V)
    ((hf.pp (r.fst_wire ..) (r.snd_wire ..)).and (r.pp_mem hv (r.snd_wire ..)))).congr ?_
  intro x
  simp

theorem neg (hf : r.Admits f) : r.Admits (-f) := by
  rw [Admits, ← pp_iff]
  refine (hf.pp (r.fst_wire ..) ((r.wire _ _).neg_mem (r.snd_wire ..))).congr ?_
  intro z
  rw [mem_graph]
  exact neg_eq_iff_eq_neg.symm

theorem add (hf : r.Admits f) {g : E A →+ E B} (hg : r.Admits g) :
    r.Admits (f + g) := by
  rw [Admits, ← pp_iff]
  refine (r.pp_ex (fun z y =>
    f (r.fst A B z) = y ∧ g (r.fst A B z) = r.snd A B z - y) ?_).congr ?_
  · have hp := r.wire_comp (r.fst_wire A B) (r.fst_wire _ B)
    have hq := r.wire_comp (r.snd_wire A B) (r.fst_wire _ B)
    exact (hf.pp hp (r.snd_wire ..)).and
      (hg.pp hp ((r.wire _ _).sub_mem hq (r.snd_wire ..)))
  · intro z
    simp [mem_graph, eq_sub_iff_add_eq, add_comm]

theorem comp (hf : r.Admits f) {g : E C →+ E A} (hg : r.Admits g) :
    r.Admits (f.comp g) := by
  rw [Admits, ← pp_iff]
  refine (r.pp_ex (fun z y =>
    g (r.fst C B z) = y ∧ f y = r.snd C B z) ?_).congr ?_
  · exact (hg.pp (r.wire_comp (r.fst_wire ..) (r.fst_wire ..)) (r.snd_wire ..)).and
      (hf.pp (r.snd_wire ..) (r.wire_comp (r.snd_wire ..) (r.fst_wire ..)))
  · intro z
    simp [mem_graph]

end Admits
end Raw

end Conjectures.Bsd.SeedC03.Builder

end

noncomputable section

namespace Conjectures.Bsd.SeedC03.Builder

namespace Raw
variable {O : Type 1} {E : O → Type 1} [∀ A, AddCommGroup (E A)] (r : Raw O E)
variable {A B C : O}

abbrev Amb (_r : Raw O E) := ∀ A, E A

open Classical in
def inj (A) : E A →+ r.Amb := AddMonoidHom.single E A

def atObj (A) : r.Amb →+ E A := Pi.evalAddMonoidHom E A

def pr (A : O) : r.Amb →+ r.Amb := (r.inj A).comp (r.atObj A)

def embed (U : AddSubgroup (E A)) : AddSubgroup r.Amb := U.map (r.inj A)

def down (A) (U : AddSubgroup r.Amb) : AddSubgroup (E A) := U.map (r.atObj A)

def fiber (A : O) : AddSubgroup r.Amb := r.embed (⊤ : AddSubgroup (E A))

theorem pr_apply (A x) : r.pr A x = r.inj A (r.atObj A x) := rfl

theorem amb_ext {x y : r.Amb} (h : ∀ A, r.atObj A x = r.atObj A y) : x = y := funext h

open Classical in
@[simp] theorem atObj_inj (A x) : r.atObj A (r.inj A x) = x := Pi.single_eq_same A x

open Classical in
theorem atObj_inj_ne (h : A ≠ B) (x) : r.atObj A (r.inj B x) = 0 :=
  Pi.single_eq_of_ne h x

theorem inj_injective (A) : Function.Injective (r.inj A) :=
  Function.LeftInverse.injective (r.atObj_inj A)

@[simp] theorem inj_mem_embed (U : AddSubgroup (E A)) (x) :
    r.inj A x ∈ r.embed U ↔ x ∈ U := by
  simp [embed, AddSubgroup.mem_map, (r.inj_injective A).eq_iff]

theorem inj_mem (A x) : r.inj A x ∈ r.fiber A := ⟨x, trivial, rfl⟩

theorem pr_self (A) {x} (hx : x ∈ r.fiber A) : r.pr A x = x := by
  obtain ⟨x,_,rfl⟩ := hx
  rw [pr_apply, atObj_inj]

theorem pr_ne (e : A ≠ B) {x} (hx : x ∈ r.fiber B) : r.pr A x = 0 := by
  obtain ⟨x,_,rfl⟩ := hx
  rw [pr_apply, atObj_inj_ne _ e, map_zero]

@[simp] theorem down_embed (U : AddSubgroup (E A)) : r.down A (r.embed U) = U := by
  have e : (r.atObj A).comp (r.inj A) = AddMonoidHom.id _ := by ext; simp
  simp [down, embed, AddSubgroup.map_map, e]

theorem down_embed_ne (e : A ≠ B) (U : AddSubgroup (E B)) :
    r.down A (r.embed U) = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨_,⟨x,_,rfl⟩,rfl⟩
  exact r.atObj_inj_ne e x

theorem fiber_zero : r.fiber r.zero = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨x,_,rfl⟩
  rw [r.zero_subsingleton.allEq x 0, map_zero]
  rfl

structure Adm (U : AddSubgroup r.Amb) : Prop where
  closed : ∀ A, ∀ x ∈ U, r.pr A x ∈ U
  down_good : ∀ A, r.good (r.down A U)
  small : ∃ s : Finset O, ∀ x ∈ U, ∀ A ∉ s, r.atObj A x = 0

theorem adm_embed {U : AddSubgroup (E A)} (h : r.good U) : r.Adm (r.embed U) where
  closed B := by
    rintro _ ⟨x,hx,rfl⟩
    rw [pr_apply]
    by_cases e : B = A
    · subst B
      simpa
    · rw [atObj_inj_ne _ e, map_zero]
      exact AddSubgroup.zero_mem _
  down_good B := by
    by_cases e : B = A
    · subst B
      simpa
    · rw [down_embed_ne _ e]
      exact r.good_bot B
  small := by
    refine ⟨{A},?_⟩
    rintro _ ⟨x,_,rfl⟩ B e
    exact r.atObj_inj_ne (by simpa using e) x

theorem adm_bot : r.Adm ⊥ := by
  simpa [embed] using r.adm_embed (r.good_bot r.zero)

namespace Adm
variable {r} {U V : AddSubgroup r.Amb}

theorem mem_down (h : r.Adm U) (A x) : x ∈ r.down A U ↔ r.inj A x ∈ U := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact h.closed A x hx
  · intro hx
    exact ⟨_, hx, r.atObj_inj A x⟩

theorem finite (h : r.Adm U) :
    ∃ s : Finset O, ∀ x ∈ U, ∑ A ∈ s, r.pr A x = x := by
  obtain ⟨s,hs⟩ := h.small
  refine ⟨s, fun x hx => r.amb_ext fun A => ?_⟩
  rw [map_sum, Finset.sum_eq_single A]
  · simp [pr_apply]
  · exact fun _ _ e => r.atObj_inj_ne (Ne.symm e) _
  · intro ha
    exact (r.atObj_inj A _).trans (hs x hx A ha)

theorem down_inf (hu : r.Adm U) (hv : r.Adm V) (A) :
    r.down A (U ⊓ V) = r.down A U ⊓ r.down A V := by
  ext x
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ⟨⟨y,h.1,rfl⟩, ⟨y,h.2,rfl⟩⟩
  · rintro ⟨u,v⟩
    exact ⟨r.inj A x, ⟨(hu.mem_down ..).mp u, (hv.mem_down ..).mp v⟩, r.atObj_inj A x⟩

theorem inf (hu : r.Adm U) (hv : r.Adm V) : r.Adm (U ⊓ V) where
  closed A x hx := ⟨hu.closed A x hx.1, hv.closed A x hx.2⟩
  down_good A := by
    rw [hu.down_inf hv]
    exact r.good_inf (hu.down_good A) (hv.down_good A)
  small := by
    obtain ⟨s,hs⟩ := hu.small
    exact ⟨s, fun x hx => hs x hx.1⟩

theorem sup (hu : r.Adm U) (hv : r.Adm V) : r.Adm (U ⊔ V) where
  closed A x hx := by
    obtain ⟨y,hy,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hx
    exact AddSubgroup.mem_sup.mpr
      ⟨_, hu.closed A y hy, _, hv.closed A z hz, (map_add ..).symm⟩
  down_good A := by
    rw [down, AddSubgroup.map_sup]
    exact r.good_sup (hu.down_good A) (hv.down_good A)
  small := by
    classical
    obtain ⟨s,hs⟩ := hu.small
    obtain ⟨t,ht⟩ := hv.small
    refine ⟨s ∪ t, fun x hx A ha => ?_⟩
    obtain ⟨y,hy,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hx
    rw [Finset.mem_union, not_or] at ha
    rw [map_add, hs y hy A ha.1, ht z hz A ha.2, add_zero]

end Adm

def block (f : E A →+ E B) : r.Amb →+ r.Amb :=
  (r.inj B).comp (f.comp (r.atObj A))

theorem block_apply (f : E A →+ E B) (x) :
    r.block f x = r.inj B (f (r.atObj A x)) := rfl

theorem block_id (A) : r.block (AddMonoidHom.id (E A)) = r.pr A := rfl

theorem block_zero (A B) : r.block (0 : E A →+ E B) = 0 := by
  apply AddMonoidHom.ext; simp [block_apply]

theorem block_add (f g : E A →+ E B) : r.block (f + g) = r.block f + r.block g := by
  apply AddMonoidHom.ext; simp [block_apply]

theorem block_neg (f : E A →+ E B) : r.block (-f) = -r.block f := by
  apply AddMonoidHom.ext; simp [block_apply]

theorem block_comp (f : E B →+ E C) (g : E A →+ E B) :
    r.block (f.comp g) = (r.block f).comp (r.block g) := by
  apply AddMonoidHom.ext; simp [block_apply]

def entry (A B) (g : r.Amb →+ r.Amb) : E A →+ E B :=
  (r.atObj B).comp (g.comp (r.inj A))

@[simp] theorem entry_block (f : E A →+ E B) : r.entry A B (r.block f) = f := by
  ext; simp [entry, block_apply]

theorem block_entry (A B) (g : r.Amb →+ r.Amb)
    (hs : ∀ x, g (r.pr A x) = g x) (ht : ∀ x, g x ∈ r.fiber B) :
    r.block (r.entry A B g) = g := by
  apply AddMonoidHom.ext
  intro x
  exact (r.pr_self B (ht (r.pr A x))).trans (hs x)

theorem map_block (U) (f : E A →+ E B) :
    AddSubgroup.map (r.block f) U = r.embed ((r.down A U).map f) := by
  rw [embed, down, AddSubgroup.map_map _ f, AddSubgroup.map_map]
  rfl

theorem comap_block {V} (hv : r.Adm V) (f : E A →+ E B) :
    r.fiber A ⊓ V.comap (r.block f) = r.embed ((r.down B V).comap f) := by
  ext x
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨r.atObj A x, (hv.mem_down ..).mpr hy, r.pr_self A hx⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨r.inj_mem A x, ?_⟩
    change r.block f (r.inj A x) ∈ V
    rw [block_apply, atObj_inj]
    exact (hv.mem_down ..).mp hx

theorem block_pair (A B) (x y) :
    r.block (r.inl A B) x + r.block (r.inr A B) y =
      r.inj _ (r.pair A B (r.atObj A x, r.atObj B y)) := by
  rw [block_apply, block_apply, ← map_add, inl_add_inr]

theorem block_graph (f : E A →+ E B) :
    (r.fiber A).map (r.block (r.inl A B) + (r.block (r.inr A B)).comp (r.block f)) =
      r.embed (r.graph f) := by
  have e : r.inl A B + (r.inr A B).comp f = r.both (AddMonoidHom.id _) f := by
    ext; simp [both_apply, inl_add_inr]
  rw [← block_comp, ← block_add, e, map_block, fiber, down_embed, graph_eq_map]

def arrows (A B : O) : AddSubgroup (r.Amb →+ r.Amb) where
  toAddSubmonoid := {
    toAddSubsemigroup := ⟨{g | ∃ f : E A →+ E B, r.Admits f ∧ r.block f = g}, by
        rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
        exact ⟨_, hf.add hg, r.block_add f g⟩⟩
    zero_mem' := ⟨_, r.admits_zero A B, r.block_zero A B⟩ }
  neg_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨_, hf.neg, r.block_neg f⟩

theorem graph_rule (A B) (g : r.Amb →+ r.Amb)
    (hs : ∀ x, g (r.pr A x) = g x) (ht : ∀ x, g x ∈ r.fiber B)
    (h : r.Adm ((r.fiber A).map (r.block (r.inl A B) + (r.block (r.inr A B)).comp g))) :
    g ∈ r.arrows A B := by
  have e := r.block_entry A B g hs ht
  refine ⟨_, ?_, e⟩
  rw [← e, block_graph] at h
  simpa [Admits] using h.down_good (r.plus A B)

def sheet : Sheet where
  Ob := O
  El := r.Amb
  adm := r.Adm
  fiber := r.fiber
  pr := r.pr
  arrows := r.arrows
  zero := r.zero
  plus := r.plus
  fst A B := r.block (r.fst A B)
  snd A B := r.block (r.snd A B)
  inl A B := r.block (r.inl A B)
  inr A B := r.block (r.inr A B)
  adm_bot := r.adm_bot
  adm_inf := Adm.inf
  adm_sup := Adm.sup
  adm_fiber A := r.adm_embed (r.good_top A)
  pr_mem A x := r.inj_mem A _
  pr_self := r.pr_self
  pr_ne e hx := r.pr_ne e hx
  adm_closed := Adm.closed
  adm_finite := Adm.finite
  src_rule := by
    rintro A B _ ⟨f,_,rfl⟩ x
    simp [block_apply, pr_apply]
  tgt_rule := by
    rintro A B _ ⟨f,_,rfl⟩ x
    exact r.inj_mem _ _
  adm_map := by
    rintro A B _ U ⟨f,hf,rfl⟩ hu
    rw [map_block]
    exact r.adm_embed (hf.map (hu.down_good A))
  adm_comap := by
    rintro A B _ V ⟨f,hf,rfl⟩ hv
    rw [comap_block _ hv]
    exact r.adm_embed (hf.comap (hv.down_good B))
  id_rule A := ⟨_, r.admits_id A, r.block_id A⟩
  comp_rule := by
    rintro A B C _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_, hg.comp hf, r.block_comp g f⟩
  fiber_zero := r.fiber_zero
  fst_rule A B := ⟨_, r.admits_wire (r.fst_wire A B), rfl⟩
  snd_rule A B := ⟨_, r.admits_wire (r.snd_wire A B), rfl⟩
  inl_rule A B := ⟨_, r.admits_wire (r.inl_wire A B), rfl⟩
  inr_rule A B := ⟨_, r.admits_wire (r.inr_wire A B), rfl⟩
  fst_pair A B x y := by rw [block_pair, block_apply, atObj_inj, fst_pair]; rfl
  snd_pair A B x y := by rw [block_pair, block_apply, atObj_inj, snd_pair]; rfl
  pair_fst_snd A B z := by
    rw [block_pair]
    simp [block_apply, pr_apply]
  graph_rule := r.graph_rule

end Raw

end Conjectures.Bsd.SeedC03.Builder

end

noncomputable section

namespace Conjectures.Bsd.SeedC03.Builder

namespace Raw
variable {O : Type 1} {E : O → Type 1} [∀ A, AddCommGroup (E A)] (r : Raw O E)
variable {A B C : O}

open Sheet

def obj (A : O) : r.sheet.Ob := A

def lab (X : r.sheet.Ob) : O := X

@[simp] theorem lab_obj (A) : r.lab (r.obj A) = A := rfl
@[simp] theorem obj_lab (X) : r.obj (r.lab X) = X := rfl

theorem obj_injective : Function.Injective r.obj := fun _ _ h => h
theorem obj_surjective : Function.Surjective r.obj := fun X => ⟨r.lab X, rfl⟩

@[simp] theorem obj_inj (A B) : r.obj A = r.obj B ↔ A = B := .rfl
theorem obj_zero : r.obj r.zero = 0 := rfl
theorem obj_plus (A B) : r.obj (r.plus A B) = HasPlus.plus (r.obj A) (r.obj B) := rfl

def single (A) : E A →+ r.sheet.El := r.inj A

def eval (A) : r.sheet.El →+ E A := r.atObj A

@[simp] theorem eval_single (A x) : r.eval A (r.single A x) = x := r.atObj_inj A x

theorem eval_single_ne (h : A ≠ B) (x) : r.eval A (r.single B x) = 0 := r.atObj_inj_ne h x

theorem single_injective (A) : Function.Injective (r.single A) := r.inj_injective A

@[simp] theorem single_inj (A x y) : r.single A x = r.single A y ↔ x = y :=
  (r.single_injective A).eq_iff

@[simp] theorem single_mem (A x) : r.single A x ∈ (r.obj A).full := r.inj_mem A x

theorem single_eval (A x) : r.single A (r.eval A x) = (r.obj A).id x := rfl

theorem single_eval_of_mem {x} (hx : x ∈ (r.obj A).full) :
    r.single A (r.eval A x) = x := Ob.id_apply hx

theorem mem_full (A x) : x ∈ (r.obj A).full ↔ ∃ y, r.single A y = x :=
  ⟨fun h => ⟨_, r.single_eval_of_mem h⟩, by rintro ⟨y,rfl⟩; exact r.single_mem A y⟩

theorem eval_ext {x y} (h : ∀ A, r.eval A x = r.eval A y) : x = y := r.amb_ext h

theorem obj_zip (A B x y) :
    (r.obj A).zip (r.obj B) x y = r.single _ (r.pair A B (r.eval A x, r.eval B y)) :=
  r.block_pair A B x y

theorem single_pair (A B x y) : r.single _ (r.pair A B (x, y)) =
    (r.obj A).zip (r.obj B) (r.single A x) (r.single B y) := by
  simp [obj_zip]

def cut (U : AddSubgroup (E A)) (h : r.good U) : r.sheet.Cut :=
  ⟨r.embed U, r.adm_embed h⟩

def piece (A) (U : r.sheet.Cut) : AddSubgroup (E A) := r.down A U.sg

section Cuts
variable (U V : AddSubgroup (E A))

theorem mem_cut (h : r.good U) (x) :
    x ∈ r.cut U h ↔ ∃ y ∈ U, r.single A y = x := .rfl

@[simp] theorem single_mem_cut (h : r.good U) (x) :
    r.single A x ∈ r.cut U h ↔ x ∈ U := r.inj_mem_embed U x

theorem cut_le {U : AddSubgroup (E A)} (h : r.good U) :
    r.cut U h ≤ (r.obj A).full := AddSubgroup.map_mono le_top

@[simp] theorem cut_top (A) : r.cut _ (r.good_top A) = (r.obj A).full := rfl

@[simp] theorem cut_bot (A) : r.cut _ (r.good_bot A) = ⊥ :=
  Cut.sg_injective (AddSubgroup.map_bot (r.single A))

theorem cut_inf (hu : r.good U) (hv : r.good V) :
    r.cut _ (r.good_inf hu hv) = r.cut U hu ⊓ r.cut V hv :=
  Cut.sg_injective (AddSubgroup.map_inf U V _ (r.single_injective A))

theorem cut_sup (hu : r.good U) (hv : r.good V) :
    r.cut _ (r.good_sup hu hv) = r.cut U hu ⊔ r.cut V hv :=
  Cut.sg_injective (AddSubgroup.map_sup U V (r.single A))

theorem cut_congr {U V : AddSubgroup (E A)} {hu : r.good U} {hv : r.good V}
    (e : U = V) : r.cut U hu = r.cut V hv := by subst e; rfl

theorem piece_good (A S) : r.good (r.piece A S) :=
  (show r.Adm S.sg from S.adm).down_good A

theorem mem_piece (A S x) : x ∈ r.piece A S ↔ r.single A x ∈ S :=
  (show r.Adm S.sg from S.adm).mem_down A x

theorem eval_mem_piece (A) {S x} (hx : x ∈ S) : r.eval A x ∈ r.piece A S := ⟨x,hx,rfl⟩

theorem piece_mono (A) : Monotone (r.piece A) := fun _ _ h => AddSubgroup.map_mono h

@[simp] theorem piece_bot (A) : r.piece A ⊥ = ⊥ := AddSubgroup.map_bot (r.eval A)

theorem piece_inf (A S T) : r.piece A (S ⊓ T) = r.piece A S ⊓ r.piece A T :=
  (show r.Adm S.sg from S.adm).down_inf T.adm A

theorem piece_sup (A S T) : r.piece A (S ⊔ T) = r.piece A S ⊔ r.piece A T :=
  AddSubgroup.map_sup S.sg T.sg (r.eval A)

@[simp] theorem piece_cut (h : r.good U) : r.piece A (r.cut U h) = U := r.down_embed U

theorem piece_cut_ne (e : B ≠ A) (h : r.good U) :
    r.piece B (r.cut U h) = ⊥ := r.down_embed_ne e U

@[simp] theorem piece_full (A) : r.piece A (r.obj A).full = ⊤ :=
  r.piece_cut _ (r.good_top A)

theorem cut_le_iff (h : r.good U) (S) : r.cut U h ≤ S ↔ U ≤ r.piece A S := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · simpa using r.piece_mono A e
  · rintro _ ⟨x,hx,rfl⟩
    exact (r.mem_piece A S x).mp (e hx)

@[simp] theorem cut_le_cut (hu : r.good U) (hv : r.good V) :
    r.cut U hu ≤ r.cut V hv ↔ U ≤ V := by rw [cut_le_iff, piece_cut]

@[simp] theorem cut_inj (hu : r.good U) (hv : r.good V) :
    r.cut U hu = r.cut V hv ↔ U = V := by simp [le_antisymm_iff]

theorem cut_piece (A S) :
    r.cut _ (r.piece_good A S) = S ⊓ (r.obj A).full := by
  refine le_antisymm (le_inf ((r.cut_le_iff ..).mpr le_rfl) (r.cut_le _)) ?_
  rintro x ⟨hx,xa⟩
  exact ⟨_, r.eval_mem_piece A hx, r.single_eval_of_mem xa⟩

theorem cut_piece_of_le {S} (h : S ≤ (r.obj A).full) :
    r.cut _ (r.piece_good A S) = S := (r.cut_piece A S).trans (inf_eq_left.mpr h)

theorem exists_cut {S} (h : S ≤ (r.obj A).full) :
    ∃ (U : AddSubgroup (E A)) (hu : r.good U), r.cut U hu = S :=
  ⟨_, _, r.cut_piece_of_le h⟩

end Cuts

def arrow (f : E A →+ E B) (h : r.Admits f) : r.sheet.Arr :=
  ⟨r.obj A, r.obj B, r.block f, ⟨f,h,rfl⟩⟩

abbrev wireArr (f : E A →+ E B) (h : f ∈ r.wire A B) : r.sheet.Arr :=
  r.arrow f (r.admits_wire h)

def hom (A B) (f : r.sheet.Arr) : E A →+ E B := r.entry A B f.run

section Arrows
variable (f : E A →+ E B) (hf : r.Admits f)

@[simp] theorem src_arrow : (r.arrow f hf).src = r.obj A := rfl
@[simp] theorem tgt_arrow : (r.arrow f hf).tgt = r.obj B := rfl
theorem arrow_on : Arr.On (r.arrow f hf) (r.obj A) (r.obj B) := ⟨rfl,rfl⟩

theorem arrow_apply (x) : r.arrow f hf x = r.single B (f (r.eval A x)) := rfl

@[simp] theorem arrow_single (x) :
    r.arrow f hf (r.single A x) = r.single B (f x) := by simp [arrow_apply]

theorem arrow_congr {f g : E A →+ E B} {hf : r.Admits f} {hg : r.Admits g}
    (e : f = g) : r.arrow f hf = r.arrow g hg := by subst e; rfl

@[simp] theorem arrow_id (A) :
    r.arrow _ (r.admits_id A) = (r.obj A).id := rfl

@[simp] theorem arrow_zero (A B) :
    r.arrow _ (r.admits_zero A B) = (r.obj A).zero (r.obj B) :=
  Arr.ext rfl rfl fun _ => map_zero (r.single B)

theorem arrow_add (g : E A →+ E B) (hg : r.Admits g) :
    r.arrow _ (hf.add hg) = r.arrow f hf + r.arrow g hg := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [Arr.add_apply ((r.arrow_on f hf).par (r.arrow_on g hg))]
  simp [arrow_apply]

theorem arrow_comp (g : E C →+ E A) (hg : r.Admits g) :
    r.arrow _ (hf.comp hg) = Arr.comp (r.arrow f hf) (r.arrow g hg) := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [Arr.comp_apply, arrow_apply, arrow_apply, arrow_apply, eval_single, AddMonoidHom.comp_apply]

@[simp] theorem arrow_fst (A B) :
    r.arrow _ (r.admits_wire (r.fst_wire A B)) = (r.obj A).fst (r.obj B) := rfl

@[simp] theorem arrow_snd (A B) :
    r.arrow _ (r.admits_wire (r.snd_wire A B)) = (r.obj A).snd (r.obj B) := rfl

@[simp] theorem arrow_inl (A B) :
    r.arrow _ (r.admits_wire (r.inl_wire A B)) = (r.obj A).inl (r.obj B) := rfl

@[simp] theorem arrow_inr (A B) :
    r.arrow _ (r.admits_wire (r.inr_wire A B)) = (r.obj A).inr (r.obj B) := rfl

theorem hom_apply (A B a x) : r.hom A B a x = r.eval B (a (r.single A x)) := rfl

@[simp] theorem hom_arrow : r.hom A B (r.arrow f hf) = f := r.entry_block f

@[simp] theorem arrow_inj (g : E A →+ E B) (hg : r.Admits g) :
    r.arrow f hf = r.arrow g hg ↔ f = g :=
  ⟨fun e => by simpa using congrArg (r.hom A B) e, fun e => r.arrow_congr e⟩

theorem exists_arrow {a} (ha : Arr.On a (r.obj A) (r.obj B)) :
    ∃ (f : E A →+ E B) (hf : r.Admits f), r.arrow f hf = a := by
  have h : a.run ∈ r.sheet.arrows (r.obj A) (r.obj B) := by
    rw [← ha.src, ← ha.tgt]
    exact a.good
  obtain ⟨f,hf,e⟩ := h
  exact ⟨f,hf, Arr.ext ha.src.symm ha.tgt.symm (DFunLike.congr_fun e)⟩

theorem admits_hom (A B a) : r.Admits (r.hom A B a) := by
  obtain ⟨f,hf,e⟩ := r.exists_arrow
    (a := Arr.comp (r.obj B).id (Arr.comp a (r.obj A).id)) (A := A) (B := B) ⟨rfl,rfl⟩
  suffices r.hom A B a = f from this ▸ hf
  ext x
  apply r.single_injective
  rw [← r.arrow_single f hf, e, Arr.comp_apply, Arr.comp_apply, Ob.id_apply (r.single_mem ..)]
  rfl

theorem arrow_hom_of_on {a} (ha : Arr.On a (r.obj A) (r.obj B)) :
    r.arrow _ (r.admits_hom A B a) = a := by
  obtain ⟨f,hf,rfl⟩ := r.exists_arrow ha
  exact r.arrow_congr (r.hom_arrow f hf)

theorem arrow_hom (A B a) :
    r.arrow _ (r.admits_hom A B a) = Arr.comp (r.obj B).id (Arr.comp a (r.obj A).id) :=
  Arr.ext rfl rfl fun _ => rfl

theorem map_arrow (S) :
    (r.arrow f hf).map S = r.cut _ (hf.map (r.piece_good A S)) :=
  Cut.sg_injective (r.map_block S.sg f)

theorem comap_arrow (T) :
    (r.arrow f hf).comap T = r.cut _ (hf.comap (r.piece_good B T)) :=
  Cut.sg_injective (r.comap_block T.adm f)

theorem cut_map (U) (hu : r.good U) :
    r.cut _ (hf.map hu) = (r.arrow f hf).map (r.cut U hu) := by
  rw [map_arrow]
  exact r.cut_congr (by simp)

theorem cut_comap (V) (hv : r.good V) :
    r.cut _ (hf.comap hv) = (r.arrow f hf).comap (r.cut V hv) := by
  rw [comap_arrow]
  exact r.cut_congr (by simp)

theorem piece_map {a} (ha : Arr.On a (r.obj A) (r.obj B)) (S) :
    r.piece B (a.map S) = (r.piece A S).map (r.hom A B a) := by
  obtain ⟨f,hf,rfl⟩ := r.exists_arrow ha
  rw [map_arrow, piece_cut, hom_arrow]

theorem piece_comap {a} (ha : Arr.On a (r.obj A) (r.obj B)) (T) :
    r.piece A (a.comap T) = (r.piece B T).comap (r.hom A B a) := by
  obtain ⟨f,hf,rfl⟩ := r.exists_arrow ha
  rw [comap_arrow, piece_cut, hom_arrow]

end Arrows
end Raw
end Conjectures.Bsd.SeedC03.Builder
end
end

section
/- Adapted from openai/math, OpenAI contributors, Apache-2.0,
   revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM/C04/Exact/Proof/{Regular,Balanced}.lean. We derive strict
   saturation using the projection of the larger cut, and reuse the
   verified BSub splitting argument in the quotient direction. -/
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04
open Filter Topology BStage BSub RNeutral Conjectures.Bsd.C04RTheoryKB
noncomputable section
namespace ExactD
variable {W : Coh} [W.Here] {P : GoodSet} {F G : W.C.RF} {U : SlotV → W.C.Cut}

theorem exactSat {A : W.C.Ob} {T V : W.C.Cut}
    (ht : T ≤ A.full) (hv : V ≤ T) (e : W.η.cut T = W.η.cut V)
    (d : W.charge T ≤ W.charge V) : T = V := by
  let q := A.proj V
  have hq : T ≤ q.src.full := by rw [Ob.src_proj]; exact ht
  have hk : q.ker = V := Ob.ker_proj (hv.trans ht)
  have hg := cutMapEqBot W.η q hq (by rw [hk,e])
  have hc := W.charge.map q hq
  rw [hk,inf_eq_right.mpr hv] at hc
  have hr : W.Tor (q.tgt.sub (q.map T)) := by
    change W.r _ = 0
    rw [rankSub W _ (q.map_le_full T),hg]
    exact (Sheet.Length.charge W.G).zero
  have z : (q.tgt.sub (q.map T)).full = ⊥ := by
    by_contra ne
    have h := W.tor_pos hr ne
    change 0 < W.charge.obj (q.tgt.sub (q.map T)) at h
    rw [Charge.obj_sub _ _ _ (q.map_le_full T)] at h
    linarith
  have he : q.map T = ⊥ := by
    rw [← Ob.im_incl (q.map_le_full T),Arr.im,Ob.src_incl,z,Arr.map_bot]
  exact le_antisymm ((leKerOfMap q hq he).trans hk.le) hv

variable [Conjectures.Bsd.C04RTheoryCompat.SlotTheory] [Conjectures.Bsd.C04RTheoryCompat.SlotAffine] [W.KD P]

theorem quotient (f : F.IsRF P) (h : Conjectures.Bsd.RadcomC06Faithful.Balanced W F U) : (Q F U).IsRF P := by
  obtain ⟨l,r⟩ := weak f h
  refine ⟨r,fun B => ?_⟩
  by_cases z : F.ρ = 0
  · have e := rSplit h
    rw [z,eq_comm,add_eq_zero_iff_of_nonneg (nonnegR _) (nonnegR _)] at e
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop B.mass] with w hw
    have k := defectPos r B w hw
    have a := r.toRFLaws.valid.eval B w
    have b : W.Bundle ((Q F U).eval B w).tgt := by rw [a.tgt]; exact r.bundle_S B w
    have nn := chargeNonpos W (r.tape.neutral w)
      (show ((Q F U).eval B w).ker ≤ ((Q F U).T w).full by rw [← a.src]; exact Arr.ker_le_full _)
    refine le_antisymm k ?_
    rw [Table.defect,slot_zero r.toSharpRF e.2,zero_add,Table.evalKer,Coh.deg,
      (sat_kernel (r.tape.bundle w) b a.src).1]
    exact nn
  have sum (w : ℝ) : (F.sub U).defect B w + (Q F U).defect B w = F.defect B w := by
    have d : W.d (F.S B w) = W.d ((F.sub U).S B w) + W.d ((Q F U).S B w) := splitD h (.slot B w)
    apply mul_right_cancel₀ z
    unfold Table.defect
    linear_combination Coh.deg_evalKer_prop l f.toWeakRF B w +
      Coh.deg_evalKer_prop r f.toWeakRF B w - F.ρ * d - W.deg (F.T w) (F.evalKer B w) * rSplit h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (f.full B)
    ((eventually_ge_atTop B.mass).mono (defectPos r B)) ?_
  filter_upwards [eventually_ge_atTop B.mass] with w hw
  rw [← sum w]
  exact le_add_of_nonneg_left (defectPos l B w hw)

theorem degreeEq (f : F.IsRF P) (g : G.IsRF P) (e : F.ρ = G.ρ) (i : SlotV) :
    W.d (F.obj i) = W.d (G.obj i) := by
  by_cases z : F.ρ = 0
  · have u := full_zero (bunF f i) (by rw [rankF f,z,zero_mul])
    have v := full_zero (bunF g i) (by rw [rankF g,← e,z,zero_mul])
    rw [Coh.d,Coh.d,u,v]
  · apply mul_right_cancel₀ z
    simpa only [← e] using Conjectures.Bsd.C04RTheoryImpl_SlotDegreeRigidity f g i

theorem image (f : F.IsRF P) (g : G.IsRF P) {m : SlotV → W.C.Arr} (h : F.IsHom G m) :
    Conjectures.Bsd.RadcomC06Faithful.Balanced W G (fun i => (m i).im) := by
  let K i := (m i).ker
  let V i := W.sat (G.obj i) (W.η.cut (m i).im)
  have k : Conjectures.Bsd.RadcomC06Faithful.Balanced W F K := ClosureP15RKernelBalanced h f.toWeakRF g.toWeakRF
  have u : Conjectures.Bsd.RadcomC06Faithful.Balanced W G V := Conjectures.Bsd.C04RTheoryImpl_SatimBalanced h f.toWeakRF g.toWeakRF
  have spec (i) : W.η.cut (V i) = W.η.cut (m i).im :=
    (show W.Saturated (G.obj i) (V i) ∧ W.η.cut (V i) = W.η.cut (m i).im from
      Classical.epsilon_spec (existsSaturated W (G.obj i)
        (show (m i).im ≤ (G.obj i).full by rw [← (h.on i).tgt];exact (m i).im_le_full))).2
  have he (i) : W.r ((Q F K).obj i) = W.r ((G.sub V).obj i) := by
    have a := rankSplit W (m i)
    rw [(h.on i).src] at a
    rw [Table.obj_sub,rankSub W _ (u.le i),spec]
    exact add_right_cancel ((rankQuot W _ (k.le i)).trans a.symm)
  have E : V = fun i => (m i).im := by
    funext i
    apply exactSat (W:=W) (u.le i) (leOfSaturated W (u.saturated i)
      (by rw [← (h.on i).tgt];exact (m i).im_le_full) (spec i).ge) (spec i)
    have a := degreeEq (quotient f k) (finish g u) (he (.tape 1)) i
    change W.charge.obj ((F.obj i).quot (K i)) = W.charge.obj ((G.obj i).sub (V i)) at a
    rw [Charge.obj_quot _ _ _ (k.le i),Charge.obj_sub _ _ _ (u.le i)] at a
    have b := chargeKerAdd W.charge (m i)
    rw [(h.on i).src] at b
    rw [← a,Charge.obj,← b]
    exact (add_sub_cancel_right _ _).le
  rw [← E]
  exact u
end ExactD
end

section
/- Adapted from openai/math (Apache-2.0), OpenAI contributors,
   revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/BSD/RADCOM/Cat/Diagram/{Basic,BuildRaw,BuildTrack}.lean, C04/Exact/Proof/Regular.lean
   Changes: port to the verified BSD declarations and their explicit operations. -/
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04
open Filter Topology BStage BSub RNeutral Conjectures.Bsd.C04RTheoryKB
noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet.Table
open Arr Ob
variable {C : Sheet} {N : Net} {X Y Z : C.Table N} {f g : N.V → C.Arr}

theorem Valid.isHom_id (hx : X.Valid) : X.IsHom X fun i => (X.obj i).id where
  on i := ⟨rfl,rfl⟩
  comm e := by rw [id_comp (hx.tgt e),comp_id (hx.src e)]

theorem Valid.isHom_zero (hx : X.Valid) (hy : Y.Valid) :
    X.IsHom Y fun i => (X.obj i).zero (Y.obj i) where
  on i := ⟨rfl,rfl⟩
  comm e := by rw [zero_comp,comp_zero,hx.src,hy.tgt]

theorem IsHom.comp (hg : Y.IsHom Z g) (hf : X.IsHom Y f) :
    X.IsHom Z fun i => (g i).comp (f i) where
  on i := ⟨(hf.on i).src,(hg.on i).tgt⟩
  comm e := by rw [comp_assoc,hf.comm,← comp_assoc,hg.comm,comp_assoc]

theorem IsHom.neg (hf : X.IsHom Y f) : X.IsHom Y fun i => -f i where
  on i := ⟨(hf.on i).src,(hf.on i).tgt⟩
  comm e := by rw [neg_comp,comp_neg,hf.comm]

theorem IsHom.par (hf : X.IsHom Y f) (hg : X.IsHom Y g) (i) : (f i).Par (g i) :=
  ⟨(hf.on i).src.trans (hg.on i).src.symm,(hf.on i).tgt.trans (hg.on i).tgt.symm⟩

theorem IsHom.add (hf : X.IsHom Y f) (hg : X.IsHom Y g) :
    X.IsHom Y fun i => f i + g i where
  on i := ⟨(hf.on i).src,(hf.on i).tgt⟩
  comm e := by rw [add_comp (hf.par hg _),comp_add _ (hf.par hg _),hf.comm,hg.comm]

theorem Valid.isHom_inl (hx : X.Valid) (hy : Y.Valid) :
    X.IsHom (HasPlus.plus X Y) fun i => (X.obj i).inl (Y.obj i) where
  on i := ⟨rfl,rfl⟩
  comm e := by erw [arr_plus, plus_inl (hx.src e) (hy.src e), hx.tgt, hy.tgt]

theorem Valid.isHom_inr (hx : X.Valid) (hy : Y.Valid) :
    Y.IsHom (HasPlus.plus X Y) fun i => (X.obj i).inr (Y.obj i) where
  on i := ⟨rfl,rfl⟩
  comm e := by erw [arr_plus, plus_inr (hx.src e) (hy.src e), hx.tgt, hy.tgt]

theorem Valid.isHom_fst (hx : X.Valid) (hy : Y.Valid) :
    (HasPlus.plus X Y).IsHom X fun i => (X.obj i).fst (Y.obj i) where
  on i := ⟨rfl,rfl⟩
  comm e := by erw [arr_plus, fst_plus (hx.tgt e) (hy.tgt e), hx.src, hy.src]

theorem Valid.isHom_snd (hx : X.Valid) (hy : Y.Valid) :
    (HasPlus.plus X Y).IsHom Y fun i => (X.obj i).snd (Y.obj i) where
  on i := ⟨rfl,rfl⟩
  comm e := by erw [arr_plus, snd_plus (hx.tgt e) (hy.tgt e), hx.src, hy.src]

theorem IsHom.inverse [C.Tensor] (h : X.IsHom Y f) (hx : X.Valid) (hy : Y.Valid)
    (m : ∀ i, (f i).Iso) : Y.IsHom X fun i => (f i).inv where
  on i := ⟨(src_inv _).trans (h.on i).tgt,(tgt_inv _).trans (h.on i).src⟩
  comm e := by
    have hci (i : N.V) : Arr.comp (f i) (f i).inv = (f i).tgt.id :=
      Conjectures.Bsd.C04RTheoryCompat.comp_into (m i).1 rfl (by rw [Ob.im_id, (m i).2])
    refine (m (N.tgt e)).1.cancel (by rw [tgt_comp,tgt_inv]) (by rw [tgt_comp,hx.tgt,(h.on _).src]) ?_
    rw [← comp_assoc, hci _, (h.on _).tgt, id_comp (hy.tgt e),
      ← comp_assoc, h.comm, comp_assoc, hci _, (h.on _).tgt, comp_id (hy.src e)]
end Conjectures.Bsd.SeedC03.Sheet.Table

namespace ExactD
open Arr Ob Table
variable {W : Coh} [W.Here] {P : GoodSet} {F G : W.C.RF}
  {U V : SlotV → W.C.Cut} {f : SlotV → W.C.Arr}
variable [Conjectures.Bsd.C04RTheoryCompat.SlotTheory] [Conjectures.Bsd.C04RTheoryCompat.SlotAffine] [W.KD P]

theorem bmap (a : F.IsRF P) (b : G.IsRF P) (h : F.IsHom G f)
    (k : Conjectures.Bsd.RadcomC06Faithful.Balanced W F U) : Conjectures.Bsd.RadcomC06Faithful.Balanced W G (fun i => (f i).map (U i)) := by
  have d := image (finish a k) b (h.comp (homL a.toRFLaws.valid k.toIsCut))
  simp only [im_comp,Table.incl_apply,fun i => im_incl (k.le i)] at d
  exact d

theorem bcomap (a : F.IsRF P) (b : G.IsRF P) (h : F.IsHom G f)
    (k : Conjectures.Bsd.RadcomC06Faithful.Balanced W G U) : Conjectures.Bsd.RadcomC06Faithful.Balanced W F (fun i => (f i).comap (U i)) := by
  have d := ClosureP15RKernelBalanced ((homQ b.toRFLaws.valid k.toIsCut).comp h)
    a.toWeakRF (quotient b k).toWeakRF
  have eq (i) : ((BSub.π G U i).comp (f i)).ker = (f i).comap (U i) := by
    rw [BSub.π,ker_comp ((h.on i).tgt.trans (src_proj ..).symm),ker_proj (k.le i)]
  simp only [eq] at d
  exact d

theorem binf (a : F.IsRF P) (u : Conjectures.Bsd.RadcomC06Faithful.Balanced W F U) (v : Conjectures.Bsd.RadcomC06Faithful.Balanced W F V) :
    Conjectures.Bsd.RadcomC06Faithful.Balanced W F (fun i => U i ⊓ V i) := by
  have k := homL a.toRFLaws.valid u.toIsCut
  have l := finish a u
  have d := bmap l a k (bcomap l a k v)
  simp only [Arr.map_comap,Table.incl_apply,fun i => im_incl (u.le i)] at d
  exact d

class Ops (W : Coh) [W.Here] (P : GoodSet) : Prop where
  zero : (0 : W.C.RF).IsRF P
  plus {X Y : W.C.RF} : X.IsRF P → Y.IsRF P → (HasPlus.plus X Y).IsRF P

abbrev D (W : Coh) [W.Here] (P : GoodSet) := {X : W.C.RF // X.IsRF P}

variable [Ops W P] {X Y : D W P}
def sumD (X Y : D W P) : D W P :=
  ⟨HasPlus.plus X.val Y.val, Ops.plus X.property Y.property⟩

def empty (W : Coh) [W.Here] (P : GoodSet) [Ops W P] : D W P :=
  ⟨0, Ops.zero⟩

abbrev E (X : D W P) := ∀ i, (X.val.obj i).full.sg

lemma emem (x : E X) (i) : (x i).val ∈ (X.val.obj i).full := (x i).property

lemma lift (i) {z} (hz : z ∈ (X.val.obj i).full) :
    ∃ x : E X, (x i).val = z := by
  classical
  exact ⟨Function.update 0 i ⟨z, hz⟩, by simp⟩

def pair (X Y : D W P) : E X × E Y ≃+ E (sumD X Y) where
  toFun z i := ⟨(X.val.obj i).zip (Y.val.obj i) (z.1 i).val (z.2 i).val,
    zip_mem _ _⟩
  invFun p :=
    (fun i => ⟨(X.val.obj i).fst (Y.val.obj i) (p i).val, fst_mem ..⟩,
     fun i => ⟨(X.val.obj i).snd (Y.val.obj i) (p i).val, snd_mem ..⟩)
  left_inv z := by
    apply Prod.ext
    · funext i; apply Subtype.ext
      dsimp
      rw [fst_zip, id_apply (emem ..)]
    · funext i; apply Subtype.ext
      dsimp
      rw [snd_zip, id_apply (emem ..)]
  right_inv p := by
    funext i; apply Subtype.ext
    exact unzip _ (emem p i)
  map_add' z z' := by
    funext i; apply Subtype.ext
    exact zip_add (z.1 i).val (z'.1 i).val (z.2 i).val (z'.2 i).val

structure Wire (g : E X →+ E Y) (f : SlotV → W.C.Arr) : Prop where
  hom : X.val.IsHom Y.val f
  eq (x : E X) (i) : (g x i).val = f i (x i).val

structure Good (S : AddSubgroup (E X)) (U : SlotV → W.C.Cut) : Prop where
  cut : Conjectures.Bsd.RadcomC06Faithful.Balanced W X.val U
  mem (x : E X) : x ∈ S ↔ ∀ i, (x i).val ∈ U i

def encode (h : X.val.IsHom Y.val f) : E X →+ E Y where
  toFun x i := ⟨f i (x i).val, by
    change _ ∈ (Y.val.obj i).full
    rw [← (h.on i).tgt]
    exact Arr.apply_mem ..⟩
  map_zero' := funext fun i => Subtype.ext (map_zero (f i).run)
  map_add' _ _ := funext fun i => Subtype.ext (map_add (f i).run ..)

lemma wire_encode (h : X.val.IsHom Y.val f) : Wire (encode h) f := ⟨h, fun _ _ => rfl⟩

lemma Wire.id (X : D W P) :
    Wire (AddMonoidHom.id (E X)) (fun i => (X.val.obj i).id) where
  hom := X.property.toRFLaws.valid.isHom_id
  eq x i := (id_apply (emem x i)).symm

lemma Wire.comp {Z : D W P} {a : E Y →+ E Z} {b : E X →+ E Y} {g}
    (ha : Wire a f) (hb : Wire b g) : Wire (a.comp b) (fun i => (f i).comp (g i)) where
  hom := ha.hom.comp hb.hom
  eq x i := by rw [AddMonoidHom.comp_apply, ha.eq, hb.eq, comp_apply]

lemma Wire.add {a b : E X →+ E Y} {g} (ha : Wire a f) (hb : Wire b g) :
    Wire (a + b) (fun i => f i + g i) where
  hom := ha.hom.add hb.hom
  eq x i := by rw [add_apply (ha.hom.par hb.hom i), ← ha.eq, ← hb.eq]; rfl

def wires (X Y : D W P) : AddSubgroup (E X →+ E Y) where
  toAddSubmonoid := {
    toAddSubsemigroup := ⟨{g | ∃ f, Wire g f}, by rintro _ _ ⟨_, ha⟩ ⟨_, hb⟩; exact ⟨_, ha.add hb⟩⟩
    zero_mem' := ⟨_, X.property.toRFLaws.valid.isHom_zero Y.property.toRFLaws.valid, fun _ _ => rfl⟩ }
  neg_mem' := by
    rintro a ⟨f, h⟩
    exact ⟨_, h.hom.neg, fun x i => congrArg Neg.neg (h.eq x i)⟩

namespace Good

variable {S : AddSubgroup (E X)} {T : AddSubgroup (E Y)} {g : E X →+ E Y}

lemma top (X : D W P) : Good (⊤ : AddSubgroup (E X)) (fun i => (X.val.obj i).full) where
  cut := by
    have h := X.property.toRFLaws.valid.isHom_id
    have d := image X.property X.property h
    simpa only [Conjectures.Bsd.C04RTheoryCompat.id_im] using d
  mem x := ⟨fun _ => emem x, fun _ => trivial⟩

lemma bot (X : D W P) : Good (⊥ : AddSubgroup (E X)) (fun _ => ⊥) where
  cut := by
    have h := X.property.toRFLaws.valid.isHom_id
    have d := ClosureP15RKernelBalanced h X.property.toWeakRF X.property.toWeakRF
    simpa only [Conjectures.Bsd.C04RTheoryCompat.id_ker] using d
  mem x := by
    rw [AddSubgroup.mem_bot]
    constructor
    · rintro rfl i; exact Cut.zero_mem _
    · intro h; exact funext fun i => Subtype.ext (Cut.mem_bot.mp (h i))

lemma map (h : Good S U) (w : Wire g f) :
    Good (S.map g) (fun i => (f i).map (U i)) where
  cut := bmap X.property Y.property w.hom h.cut
  mem x := by
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      exact ⟨_, (h.mem _).mp hy i, (w.eq y i).symm⟩
    · intro hx
      change ∀ i, ∃ z ∈ U i, f i z = (x i).val at hx
      choose y hy ey using hx
      exact ⟨fun i => ⟨y i, h.cut.le i (hy i)⟩, (h.mem _).mpr hy,
        funext fun i => Subtype.ext ((w.eq _ i).trans (ey i))⟩

lemma comap (h : Good T U) (w : Wire g f) :
    Good (T.comap g) (fun i => (f i).comap (U i)) where
  cut := bcomap X.property Y.property w.hom h.cut
  mem x := by
    have hm i : (x i).val ∈ (f i).src.full := (w.hom.on i).src.symm ▸ emem x i
    simp [h.mem, w.eq, Arr.mem_comap, hm]

lemma proj_mem (h : Good S U) (i z) :
    z ∈ U i ↔ ∃ x ∈ S, (x i).val = z := by
  classical
  constructor
  · intro hz
    refine ⟨Function.update 0 i ⟨z, h.cut.le i hz⟩, (h.mem _).mpr fun j => ?_, by simp⟩
    by_cases e : j = i
    · subst j; simpa
    · simp [Function.update_of_ne e,Cut.zero_mem]
  · rintro ⟨x,hx,rfl⟩; exact (h.mem x).mp hx i

lemma unique {V} (h : Good S U) (k : Good S V) : U = V :=
  funext fun i => Cut.ext fun z => (h.proj_mem i z).trans (k.proj_mem i z).symm

lemma inj {S' : AddSubgroup (E X)} (h : Good S U) (k : Good S' U) : S = S' :=
  AddSubgroup.ext fun x => (h.mem x).trans (k.mem x).symm

end Good

def raw (W : Coh) [W.Here] (P : GoodSet) [W.KD P] [Ops W P] : Builder.Raw (D W P) E where
  zero := empty W P
  plus := sumD
  pair := pair
  wire := wires
  good S := ∃ U, Good S U

  zero_subsingleton := by
    have e (i) (x : E (empty W P)) : (x i).val = 0 := by
      exact Cut.mem_bot.mp (by rw [← Ob.full_zero]; exact emem x i)
    exact ⟨fun x y => funext fun i => Subtype.ext ((e i x).trans (e i y).symm)⟩
  wire_id X := ⟨_, Wire.id X⟩
  wire_comp := by
    rintro _ _ _ _ _ ⟨_, ha⟩ ⟨_, hb⟩
    exact ⟨_, ha.comp hb⟩
  wire_inl X Y :=
    ⟨_, X.property.toRFLaws.valid.isHom_inl Y.property.toRFLaws.valid, fun _ i =>
      zip_zero_right _⟩
  wire_inr X Y :=
    ⟨_, X.property.toRFLaws.valid.isHom_inr Y.property.toRFLaws.valid, fun _ i =>
      zip_zero_left _⟩
  wire_fst X Y := ⟨_, X.property.toRFLaws.valid.isHom_fst Y.property.toRFLaws.valid, fun _ _ => rfl⟩
  wire_snd X Y := ⟨_, X.property.toRFLaws.valid.isHom_snd Y.property.toRFLaws.valid, fun _ _ => rfl⟩

  good_top X := ⟨_, Good.top X⟩
  good_bot X := ⟨_, Good.bot X⟩
  good_inf := by
    rintro Z _ _ ⟨_, h⟩ ⟨_, k⟩
    refine ⟨_, binf Z.property h.cut k.cut, fun x => ?_⟩
    simp [h.mem, k.mem, forall_and, memInf]
  good_map := by
    rintro _ _ _ _ ⟨_, w⟩ ⟨_, h⟩
    exact ⟨_, h.map w⟩
  good_comap := by
    rintro _ _ _ _ ⟨_, w⟩ ⟨_, h⟩
    exact ⟨_, h.comap w⟩

end ExactD
end
end

section
/- Apache-2.0. Based on openai/math, OpenAI contributors,
   25d68c071b4859f800ddbe07a3d51f37830104d2, RADCOM/Cat/Diagram/BuildAb.lean.
   We recover vertex maps from the first projection of a balanced graph
   directly on the product groups, before passage to the ambient sheet. -/
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04
open BSub Conjectures.Bsd.C04RTheoryKB
noncomputable section
namespace ExactD
open Arr Ob Table
variable {W : Coh} [W.Here] {P : GoodSet} [Conjectures.Bsd.C04RTheoryCompat.SlotTheory] [Conjectures.Bsd.C04RTheoryCompat.SlotAffine] [W.KD P] [Ops W P]
  {X Y : D W P} {f : SlotV → W.C.Arr} {a : E X →+ E Y}

theorem Wire.surj (h : Wire a f) (hf : ∀ i, (f i).Epi) : Function.Surjective a := by
  intro y
  have ex (i) : ∃ z ∈ (X.val.obj i).full, f i z = (y i).val := by
    rw [← (h.hom.on i).src]
    apply epiSurj (hf i)
    change _ ∈ (f i).tgt.full
    rw [(h.hom.on i).tgt]
    exact emem y i
  choose z hz he using ex
  exact ⟨fun i => ⟨z i,hz i⟩,funext fun i => Subtype.ext ((h.eq _ i).trans (he i))⟩

theorem Wire.inj (h : Wire a f) (hf : ∀ i, (f i).Mono) : Function.Injective a := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  funext i
  apply Subtype.ext
  have e := h.eq x i
  rw [hx] at e
  exact monoInj (hf i) (by
    change (x i).val ∈ (f i).src.full
    rw [(h.hom.on i).src]
    exact emem x i) e.symm

theorem Wire.iso (h : Wire a f) (ha : Function.Bijective a) (i) : (f i).Iso := by
  classical
  constructor
  · apply le_bot_iff.mp
    intro z hz
    obtain ⟨hz,h0⟩ := (memKer _ _).mp hz
    rw [(h.hom.on i).src] at hz
    let x : E X := Function.update 0 i ⟨z,hz⟩
    have e : a x = 0 := by
      funext j
      apply Subtype.ext
      rw [h.eq]
      by_cases he : j = i
      · subst j
        simpa [x] using h0
      · simp [x,Function.update_of_ne he]
    have eq := ha.1 (e.trans (map_zero a).symm)
    exact Cut.mem_bot.mpr (by simpa [x] using congrArg (fun t : E X => (t i).val) eq)
  · apply le_antisymm (f i).im_le_full
    intro z hz
    rw [(h.hom.on i).tgt] at hz
    obtain ⟨y,hy⟩ := ExactD.lift (X:=Y) i hz
    obtain ⟨x,rfl⟩ := ha.2 y
    exact (memMap _ _ _).mpr ⟨(x i).val,by rw [(h.hom.on i).src];exact emem x i,
      (h.eq _ i).symm.trans hy⟩

theorem recover (u : E X →+ E Y) (hu : (raw W P).Admits u) : ∃ f, Wire u f := by
  obtain ⟨U,H⟩ := (show ∃ U, Good (X:=sumD X Y) ((raw W P).graph u) U from hu)
  let Z : D W P := ⟨(sumD X Y).val.sub U, finish (sumD X Y).property H.cut⟩
  let j := (sumD X Y).val.incl U
  have hj : Z.val.IsHom (sumD X Y).val j :=
    homL (sumD X Y).property.toRFLaws.valid H.cut.toIsCut
  let t : E Z →+ E (sumD X Y) := encode (X:=Z) (Y:=sumD X Y) hj
  have wj : Wire t j := wire_encode hj
  have ht : Function.Injective t := wj.inj (fun _ => Ob.mono_incl ..)
  have ran (x : E (sumD X Y)) : x ∈ (raw W P).graph u ↔ ∃ z, t z = x := by
    refine (H.mem x).trans ?_
    constructor
    · intro h
      have ex (i) : ∃ v ∈ (Z.val.obj i).full, j i v = (x i).val := by
        have hv : (x i).val ∈ (j i).im := by
          rw [show (j i).im = U i from Ob.im_incl (H.cut.le i)]
          exact h i
        exact hv
      choose v hv he using ex
      exact ⟨fun i => ⟨v i,hv i⟩,funext fun i => Subtype.ext ((wj.eq _ i).trans (he i))⟩
    · rintro ⟨z,rfl⟩ i
      rw [wj.eq,← show (j i).im = U i from Ob.im_incl (H.cut.le i)]
      exact (memMap _ _ _).mpr ⟨_,emem z i,rfl⟩
  let a : E Z →+ E X := ((raw W P).fst X Y).comp t
  let b : E Z →+ E Y := ((raw W P).snd X Y).comp t
  let f (i) := ((X.val.obj i).fst (Y.val.obj i)).comp (j i)
  let g (i) := ((X.val.obj i).snd (Y.val.obj i)).comp (j i)
  have wa : Wire a f :=
    ⟨(X.property.toRFLaws.valid.isHom_fst Y.property.toRFLaws.valid).comp hj,fun _ _ => rfl⟩
  have wb : Wire b g :=
    ⟨(X.property.toRFLaws.valid.isHom_snd Y.property.toRFLaws.valid).comp hj,fun _ _ => rfl⟩
  have eq (z : E Z) : u (a z) = b z := ((raw W P).mem_graph u (t z)).mp ((ran _).mpr ⟨z,rfl⟩)
  have bij : Function.Bijective a := by
    constructor
    · intro z v h
      apply ht
      have d (x : E Z) : (raw W P).pair X Y (a x,b x) = t x :=
        (raw W P).pair_fst_snd X Y (t x)
      rw [← d z,← d v,← eq,← eq,h]
    · intro x
      obtain ⟨z,hz⟩ := (ran _).mp (((raw W P).pair_mem_graph u x (u x)).mpr rfl)
      exact ⟨z,by change (raw W P).fst X Y (t z) = x;rw [hz,Builder.Raw.fst_pair]⟩
  have iso := wa.iso bij
  refine ⟨_,(wb.hom.comp (wa.hom.inverse Z.property.toRFLaws.valid X.property.toRFLaws.valid iso)),?_⟩
  intro x i
  obtain ⟨z,rfl⟩ := bij.2 x
  have hic (i) : Arr.comp (f i).inv (f i) = (f i).src.id := by
    have hci : Arr.comp (f i) (f i).inv = (f i).tgt.id :=
      Conjectures.Bsd.C04RTheoryCompat.comp_into (iso i).1 rfl (by rw [Ob.im_id, (iso i).2])
    exact (iso i).1.cancel (by rw [tgt_comp, tgt_inv]) (Ob.tgt_id _)
      (by rw [← comp_assoc, hci, id_comp rfl, comp_id rfl])
  rw [eq,wb.eq,wa.eq,comp_apply (g i) (f i).inv,← comp_apply (f i).inv, hic,
    (wa.hom.on i).src,id_apply (emem z i)]
end ExactD
end

section
/- Adapted from openai/math (Apache-2.0), OpenAI contributors,
   revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/BSD/RADCOM/Cat/Diagram/{BuildTrack,BuildAb,Build}.lean
   Changes: port to the verified BSD declarations and their explicit operations. -/

open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04
open BSub Conjectures.Bsd.C04RTheoryKB
noncomputable section
namespace ExactD
open Arr Ob Table
variable {W : Coh} [W.Here] {P : GoodSet} [Conjectures.Bsd.C04RTheoryCompat.SlotTheory] [Conjectures.Bsd.C04RTheoryCompat.SlotAffine] [W.KD P] [Ops W P]

abbrev cat (W : Coh) [W.Here] (P : GoodSet) [W.KD P] [Ops W P] := (raw W P).sheet
def ob (X : D W P) : (cat W P).Ob := X
def lab (X : (cat W P).Ob) : D W P := X
def obj (X : (cat W P).Ob) := (lab X).val.obj

variable {X Y Z : (cat W P).Ob} {a b : (cat W P).Arr} {f g : SlotV → W.C.Arr}

def cuts (X : (cat W P).Ob) (U : (cat W P).Cut) : SlotV → W.C.Cut :=
  (show ∃ V, Good ((raw W P).piece (lab X) U) V from (raw W P).piece_good ..).choose

lemma good_cuts (X : (cat W P).Ob) (U : (cat W P).Cut) :
    Good ((raw W P).piece (lab X) U) (cuts X U) :=
  (show ∃ V, Good ((raw W P).piece (lab X) U) V from (raw W P).piece_good ..).choose_spec

lemma cut_cuts (X : (cat W P).Ob) (U) : Conjectures.Bsd.RadcomC06Faithful.Balanced W (lab X).val (cuts X U) :=
  (good_cuts X U).cut

lemma cuts_ext {U V : (cat W P).Cut} (hu : U ≤ X.full) (hv : V ≤ X.full)
    (e : cuts X U = cuts X V) : U = V := by
  refine ((raw W P).cut_piece_of_le (A := lab X) hu).symm.trans
    (Eq.trans ((raw W P).cut_congr ?_) ((raw W P).cut_piece_of_le (A := lab X) hv))
  exact (good_cuts X U).inj (e.symm ▸ good_cuts X V)

lemma cuts_bot (X : (cat W P).Ob) : cuts X ⊥ = fun _ => ⊥ := by
  apply (good_cuts X ⊥).unique
  rw [(raw W P).piece_bot]
  exact Good.bot _

lemma cuts_full (X : (cat W P).Ob) : cuts X X.full = fun i => (obj X i).full := by
  apply (good_cuts X X.full).unique
  rw [show (raw W P).piece (lab X) X.full = ⊤ from (raw W P).piece_full (lab X)]
  exact Good.top _

structure Track (a : (cat W P).Arr) (X Y : (cat W P).Ob) (f : SlotV → W.C.Arr) : Prop where
  on : Arr.On a X Y
  wire : Wire ((raw W P).hom (lab X) (lab Y) a) f

def arr (X Y : (cat W P).Ob) (h : (lab X).val.IsHom (lab Y).val f) : (cat W P).Arr :=
  (raw W P).wireArr (encode h) ⟨_, wire_encode h⟩

lemma track_arr (h : (lab X).val.IsHom (lab Y).val f) :
    Track (arr X Y h) X Y f where
  on := ⟨rfl,rfl⟩
  wire := by
    unfold arr Builder.Raw.wireArr
    rw [(raw W P).hom_arrow]
    exact wire_encode h

namespace Track

variable (ha : Track a X Y f)

lemma via {u : E (lab X) →+ E (lab Y)} (hu : (raw W P).Admits u)
    (w : Wire u f) : Track ((raw W P).arrow u hu) X Y f where
  on := ⟨rfl,rfl⟩
  wire := by rw [(raw W P).hom_arrow]; exact w

lemma id (X : (cat W P).Ob) :
    Track X.id X X fun i => (obj X i).id :=
  via ((raw W P).admits_id (lab X)) (Wire.id _)

lemma fst (X Y : (cat W P).Ob) :
    Track (X.fst Y) (HasPlus.plus X Y) X fun i => (obj X i).fst (obj Y i) :=
  via ((raw W P).admits_wire ((raw W P).fst_wire (lab X) (lab Y)))
    ⟨(lab X).property.toRFLaws.valid.isHom_fst (lab Y).property.toRFLaws.valid, fun _ _ => rfl⟩

lemma snd (X Y : (cat W P).Ob) :
    Track (X.snd Y) (HasPlus.plus X Y) Y fun i => (obj X i).snd (obj Y i) :=
  via ((raw W P).admits_wire ((raw W P).snd_wire (lab X) (lab Y)))
    ⟨(lab X).property.toRFLaws.valid.isHom_snd (lab Y).property.toRFLaws.valid, fun _ _ => rfl⟩

include ha

lemma hom : (lab X).val.IsHom (lab Y).val f := ha.wire.hom

lemma typed (i) : Arr.On (f i) (obj X i) (obj Y i) := ha.hom.on i

lemma eq : a = (raw W P).arrow _ ((raw W P).admits_hom (lab X) (lab Y) a) :=
  ((raw W P).arrow_hom_of_on ha.on).symm

lemma add (hb : Track b X Y g) : Track (a + b) X Y (fun i => f i + g i) := by
  rw [ha.eq, hb.eq, ← (raw W P).arrow_add]
  exact via _ (ha.wire.add hb.wire)

lemma comp (hb : Track b Z X g) : Track (a.comp b) Z Y (fun i => (f i).comp (g i)) := by
  rw [ha.eq, hb.eq, ← (raw W P).arrow_comp]
  exact via _ (ha.wire.comp hb.wire)

lemma unique (hb : Track a X Y g) : f = g := by
  funext i
  apply Arr.On.ext (ha.typed i) (hb.typed i)
  intro z hz
  obtain ⟨x,rfl⟩ := ExactD.lift (X := lab X) i hz
  rw [← ha.wire.eq, ← hb.wire.eq]

lemma inj (hb : Track b X Y f) : a = b := by
  rw [ha.eq, hb.eq]
  apply (raw W P).arrow_congr
  exact AddMonoidHom.ext fun x => funext fun i => Subtype.ext
    ((ha.wire.eq x i).trans (hb.wire.eq x i).symm)

lemma cuts_map (U) : cuts Y (a.map U) = fun i => (f i).map (cuts X U i) := by
  apply (good_cuts _ _).unique
  rw [(raw W P).piece_map (A := lab X) (B := lab Y) ha.on]
  exact (good_cuts _ _).map ha.wire

lemma cuts_comap (U) : cuts X (a.comap U) = fun i => (f i).comap (cuts Y U i) := by
  apply (good_cuts _ _).unique
  rw [(raw W P).piece_comap (A := lab X) (B := lab Y) ha.on]
  exact (good_cuts _ _).comap ha.wire

lemma cuts_im : cuts Y a.im = fun i => (f i).im := by
  simp only [im, ha.cuts_map, ha.on.src, cuts_full, fun i => (ha.typed i).src]

lemma cuts_ker : cuts X a.ker = fun i => (f i).ker := by
  simp only [Arr.ker, ha.cuts_comap, cuts_bot]

lemma mono_iff : a.Mono ↔ ∀ i, (f i).Mono := by
  have := ha.on
  calc
    _ ↔ cuts X a.ker = cuts X ⊥ := ⟨fun h => congrArg (cuts X) h,
      cuts_ext (a.ker_le_full.trans (congrArg Ob.full ha.on.src).le) bot_le⟩
    _ ↔ _ := by rw [ha.cuts_ker, cuts_bot]; exact funext_iff

lemma epi_iff : a.Epi ↔ ∀ i, (f i).Epi := by
  have := ha.on
  simp only [Epi, ha.on.tgt, fun i => (ha.typed i).tgt]
  calc
    _ ↔ cuts Y a.im = cuts Y Y.full := ⟨fun h => congrArg (cuts Y) h,
      cuts_ext (a.im_le_full.trans (congrArg Ob.full ha.on.tgt).le) le_rfl⟩
    _ ↔ _ := by rw [ha.cuts_im, cuts_full]; exact funext_iff

lemma iso_iff : a.Iso ↔ ∀ i, (f i).Iso := by
  simp only [Iso, ha.mono_iff, ha.epi_iff, forall_and]

end Track

def subOb (X : (cat W P).Ob) (U : (cat W P).Cut) : (cat W P).Ob :=
  ob ⟨_, finish (lab X).property (cut_cuts X U)⟩

def iota (X : (cat W P).Ob) (U : (cat W P).Cut) :=
  arr (subOb X U) X (homL (lab X).property.toRFLaws.valid (cut_cuts X U).toIsCut)

lemma track_iota (X : (cat W P).Ob) (U : (cat W P).Cut) :
    Track (iota X U) (subOb X U) X fun i => (obj X i).incl (cuts X U i) :=
  track_arr _

def quotOb (X : (cat W P).Ob) (U : (cat W P).Cut) : (cat W P).Ob :=
  ob ⟨_, quotient (lab X).property (cut_cuts X U)⟩

def rho (X : (cat W P).Ob) (U : (cat W P).Cut) :=
  arr X (quotOb X U) (homQ (lab X).property.toRFLaws.valid (cut_cuts X U).toIsCut)

lemma track_rho (X : (cat W P).Ob) (U : (cat W P).Cut) :
    Track (rho X U) X (quotOb X U) fun i => (obj X i).proj (cuts X U i) :=
  track_arr _

instance : (cat W P).Ab where
  incl X U _ := iota X U
  incl_tgt X U _ := (track_iota X U).on.tgt
  incl_mono X U _ := (track_iota X U).mono_iff.mpr (fun _ => mono_incl ..)
  incl_im X U h := by
    have := (track_iota X U).on
    apply cuts_ext ((iota X U).im_le_full.trans (congrArg Ob.full this.tgt).le) h
    rw [(track_iota X U).cuts_im]
    exact funext fun i => im_incl ((cut_cuts X U).le i)
  proj X U _ := rho X U
  proj_src X U _ := (track_rho X U).on.src
  proj_epi X U _ := (track_rho X U).epi_iff.mpr (fun _ => epi_proj ..)
  proj_ker X U h := by
    have := (track_rho X U).on
    apply cuts_ext ((rho X U).ker_le_full.trans (congrArg Ob.full this.src).le) h
    rw [(track_rho X U).cuts_ker]
    exact funext fun i => ker_proj ((cut_cuts X U).le i)

lemma track_incl {U} (h : U ≤ X.full) :
    Track (X.incl U) (X.sub U) X fun i => (obj X i).incl (cuts X U i) := by
  change Track (iota X (U ⊓ X.full)) (subOb X (U ⊓ X.full)) X _
  rw [inf_eq_left.mpr h]
  exact track_iota X U

lemma track_proj {U} (h : U ≤ X.full) :
    Track (X.proj U) X (X.quot U) fun i => (obj X i).proj (cuts X U i) := by
  change Track (rho X (U ⊓ X.full)) X (quotOb X (U ⊓ X.full)) _
  rw [inf_eq_left.mpr h]
  exact track_rho X U

lemma exists_track (a : (cat W P).Arr) : ∃ f, Track a a.src a.tgt f := by
  obtain ⟨f,h⟩ := recover _ ((raw W P).admits_hom (lab a.src) (lab a.tgt) a)
  exact ⟨f,⟨rfl,rfl⟩,h⟩
def eval (a : (cat W P).Arr) : SlotV → W.C.Arr := (exists_track a).choose

lemma spec (a : (cat W P).Arr) : Track a a.src a.tgt (eval a) :=
  (exists_track a).choose_spec

lemma spec_on (h : Arr.On a X Y) : Track a X Y (eval a) :=
  h.src ▸ h.tgt ▸ spec a

lemma Track.eval_eq (ha : Track a X Y f) (i) : eval a i = f i :=
  congrFun ((spec_on ha.on).unique ha) i

variable (W P)

def pt (i : SlotV) : (cat W P).Map W.C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob X := obj X i
  arr a := eval a i
  src_arr a := ((spec a).typed i).src
  tgt_arr a := ((spec a).typed i).tgt
  arr_id' X _ := (Track.id X).eval_eq i
  arr_add' _ g p _ _ := ((spec_on p).add (spec g)).eval_eq i
  arr_comp' b _ e _ _ _ := ((spec b).comp (spec_on ⟨rfl,e⟩)).eval_eq i

def edge (e : SlotE) : (pt W P (e.src)).Trans (pt W P (e.tgt)) where
  dom _ := trivial
  app X := (lab X).val.arr e
  on X := (lab X).property.toRFLaws.valid e
  natural' a _ _ := (spec a).hom.comm e

variable (i : SlotV)

instance : (pt W P i).Total := ⟨fun _ => trivial⟩

instance : (pt W P i).StrictAdd where
  zero := rfl
  fst X Y _ _ := (Track.fst X Y).eval_eq i
  snd X Y _ _ := (Track.snd X Y).eval_eq i

end ExactD
end
end

section
/- Adapted from openai/math (Apache-2.0), OpenAI contributors,
   revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Cat/Diagram/Build.lean, with an explicit finite-support action on cuts. -/
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04
open BSub Conjectures.Bsd.C04RTheoryKB
noncomputable section
namespace ExactD
open Arr Ob Table Cut
variable {W : Coh} [W.Here] {P : GoodSet} [Conjectures.Bsd.C04RTheoryCompat.SlotTheory] [Conjectures.Bsd.C04RTheoryCompat.SlotAffine] [W.KD P] [Ops W P]
variable {X Y : (cat W P).Ob} {U V : (cat W P).Cut}

lemma cuts_mono (X : (cat W P).Ob) (h : U ≤ V) (i) : cuts X U i ≤ cuts X V i := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := ((good_cuts X U).proj_mem i z).mp hz
  exact ((good_cuts X V).proj_mem i _).mpr ⟨x,(raw W P).piece_mono _ h hx,rfl⟩

lemma cuts_sup (X : (cat W P).Ob) (U V) (i) :
    cuts X (U ⊔ V) i = cuts X U i ⊔ cuts X V i := by
  refine le_antisymm ?_ (sup_le (cuts_mono X le_sup_left i) (cuts_mono X le_sup_right i))
  intro z hz
  obtain ⟨x,hx,rfl⟩ := ((good_cuts X _).proj_mem i z).mp hz
  rw [(raw W P).piece_sup, AddSubgroup.mem_sup] at hx
  obtain ⟨y,hy,w,hw,rfl⟩ := hx
  exact Cut.add_mem_sup (((good_cuts X U).mem y).mp hy i) (((good_cuts X V).mem w).mp hw i)

lemma cuts_inf (X : (cat W P).Ob) (U V) (i) :
    cuts X (U ⊓ V) i = cuts X U i ⊓ cuts X V i := by
  classical
  refine le_antisymm (le_inf (cuts_mono X inf_le_left i) (cuts_mono X inf_le_right i)) ?_
  intro z hz
  obtain ⟨hu,hv⟩ := Cut.mem_inf.mp hz
  refine ((good_cuts X _).proj_mem i z).mpr
    ⟨Function.update 0 i ⟨z,(cut_cuts X U).le i hu⟩, ?_, by simp⟩
  rw [(raw W P).piece_inf, AddSubgroup.mem_inf, (good_cuts X U).mem, (good_cuts X V).mem]
  constructor <;> intro j <;> by_cases e : j = i
  · subst j; simpa using hu
  · simp [e, Cut.zero_mem]
  · subst j; simpa using hv
  · simp [e, Cut.zero_mem]

lemma cuts_restrict (X : (cat W P).Ob) (U) (i) :
    cuts X (U ⊓ X.full) i = cuts X U i := by
  rw [cuts_inf, cuts_full]
  exact inf_eq_left.mpr ((cut_cuts X U).le i)

def pc (i : SlotV) (U : (cat W P).Cut) : W.C.Cut := U.support.sup (fun X => cuts X U i)

lemma pc_le {i : SlotV} {B : W.C.Cut} : pc i U ≤ B ↔ ∀ X, cuts X U i ≤ B := by
  rw [pc, Finset.sup_le_iff]
  refine ⟨fun h X => ?_, fun h X _ => h X⟩
  by_cases e : X ∈ U.support
  · exact h X e
  · rw [← cuts_restrict, not_mem_support.mp e, cuts_bot]; exact bot_le

lemma pc_single (i : SlotV) (h : U ≤ X.full) : pc i U = cuts X U i := by
  refine le_antisymm (Finset.sup_le fun Y hy => ?_) (pc_le.mp le_rfl X)
  have e := Finset.mem_singleton.mp (support_singleton h hy)
  exact e ▸ le_rfl

variable (W P)
instance (i : SlotV) : (pt W P i).PP where
  cut := pc i
  bot := le_bot_iff.mp (pc_le.mpr fun X => by rw [cuts_bot])
  sup U V := by
    apply le_antisymm
    · apply pc_le.mpr; intro X
      rw [cuts_sup]
      exact sup_le_sup (pc_le.mp le_rfl X) (pc_le.mp le_rfl X)
    · apply sup_le <;> apply pc_le.mpr <;> intro X
      · exact (cuts_mono X le_sup_left i).trans (pc_le.mp le_rfl X)
      · exact (cuts_mono X le_sup_right i).trans (pc_le.mp le_rfl X)
  full X _ := by rw [pc_single i (le_refl X.full),cuts_full]; rfl
  inf U V X _ h k := by rw [pc_single i (inf_le_left.trans h), pc_single i h,pc_single i k,cuts_inf]
  map a U _ _ h := by rw [pc_single i (a.map_le_full U),pc_single i h,(spec a).cuts_map]; rfl
  comap a U _ _ h := by rw [pc_single i (a.comap_le_full U),pc_single i h,(spec a).cuts_comap]; rfl

instance (i : SlotV) : (pt W P i).StrictSub where
  incl _ _ _ _ h := by
    rw [show (pt W P i).cut _ = _ from pc_single i h]
    exact (track_incl h).eval_eq i

instance (i : SlotV) : (pt W P i).StrictQuot where
  proj _ _ _ _ h := by
    rw [show (pt W P i).cut _ = _ from pc_single i h]
    exact (track_proj h).eval_eq i

def rack : Conjectures.Bsd.RadcomC06Faithful.RRack W P where
  cat := cat W P
  ab := instAbCat
  pt := pt W P
  edge := edge W P
  total _ := inferInstance
  pp := instPPPt W P
  add _ := inferInstance
  sub _ := inferInstance
  quot _ := inferInstance
  bij := fun X Y h => show lab X = lab Y from Subtype.ext h
  range T := by
    constructor
    · rintro ⟨X,rfl⟩; exact (lab X).property
    · intro h; exact ⟨ob ⟨T,h⟩, rfl⟩
  faithful {a b} hs ht e := by
    have E : eval a = eval b := funext e
    exact (spec_on ⟨hs, ht⟩).inj (by rw [E]; exact spec b)
  full {X Y _} h := ⟨arr X Y h, (track_arr h).on, (track_arr h).eval_eq⟩
end ExactD
end
end

section
/- Adapted from openai/math (Apache-2.0), OpenAI contributors,
   revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/BSD/RADCOM/Cat/Length/Build.lean
   Changes: port to the verified BSD declarations and their explicit operations. -/

noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Set
variable {C : Sheet} {X : C.Ob} {U V : C.Cut}

namespace Cut
variable (e : C.Ob → C.Cut → ℝ) (hz : ∀ X, e X ⊥ = 0)

def fiberSum (U : C.Cut) : ℝ :=
  ∑ X ∈ U.support, e X (U ⊓ X.full)

@[simp] theorem fiberSum_bot : fiberSum e ⊥ = 0 := by simp [fiberSum, support_bot]

include hz

theorem fiberSum_subset {s : Finset C.Ob} (h : U.support ⊆ s) :
    fiberSum e U = ∑ X ∈ s, e X (U ⊓ X.full) := by
  unfold fiberSum
  exact Finset.sum_subset h (fun X _ hx => by rw [not_mem_support.mp hx, hz])

theorem fiberSum_single (h : U ≤ X.full) :
    fiberSum e U = e X U := by
  rw [fiberSum_subset e hz (support_singleton h), Finset.sum_singleton, inf_of_le_left h]

theorem fiberSum_val (U V : C.Cut)
    (h : ∀ X, let A := U ⊓ X.full; let B := V ⊓ X.full
              e X (A ⊓ B) + e X (A ⊔ B) = e X A + e X B) :
    fiberSum e (U ⊓ V) + fiberSum e (U ⊔ V) = fiberSum e U + fiberSum e V := by
  have expand {A : C.Cut} (ha : A ≤ U ⊔ V) := fiberSum_subset e hz (support_mono ha)
  rw [expand (inf_le_left.trans le_sup_left), expand le_rfl, expand le_sup_left,
    expand le_sup_right, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [sup_inf_full_distrib, inf_inf_distrib_right]
  exact h X

theorem fiberSum_mono (h : U ≤ V)
    (he : ∀ X, e X (U ⊓ X.full) ≤ e X (V ⊓ X.full)) :
    fiberSum e U ≤ fiberSum e V := by
  rw [fiberSum_subset e hz (support_mono h), fiberSum]
  exact Finset.sum_le_sum (fun _ _ => he _)

end Cut

open Topology
variable [C.Length]
theorem Complete.ofFiber [C.Ranked]
    (h : ∀ X : C.Ob, IsComplete (Iic X.full)) : C.Complete := by
  constructor
  intro U
  rw [completeSpace_coe_iff_isComplete]
  intro f hf hfU
  have := hf.1
  have per (X : C.Ob) : ∃ V, Tendsto (· ⊓ X.full) f (𝓝 V) := by
    have unif : UniformContinuous (· ⊓ X.full) :=
      (show LipschitzWith 1 (· ⊓ X.full) from .of_dist_le_mul
        (fun A B => by simpa [Cut.dist_eq] using d1_inf_right_le A B X.full)).uniformContinuous
    obtain ⟨V, -, hV⟩ := h X _ (hf.map unif)
      (le_principal_iff.mpr (mem_map.mpr (mem_of_superset univ_mem fun A _ =>
        show A ⊓ X.full ≤ X.full from inf_le_right)))
    exact ⟨V, hV⟩
  choose V hV using per
  have hlim (s : Finset C.Ob) :
      Tendsto (fun A => s.sup (fun X => A ⊓ X.full)) f (𝓝 (s.sup V)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using tendsto_const_nhds
    | insert X s _ ih =>
      simp only [Finset.sup_insert]
      exact (hV X).sup_nhds ih
  have hu : ∀ᶠ A in f, A ≤ U := le_principal_iff.mp hfU
  have ht : Tendsto id f (𝓝 (U.support.sup V)) :=
    (hlim U.support).congr' (hu.mono fun _ ha =>
      Cut.sup_inf_full_of_subset (Cut.support_mono ha))
  exact ⟨_, le_of_tendsto ht hu, tendsto_id'.mp ht⟩

end Conjectures.Bsd.SeedC03.Sheet

end

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
end

section
/- Adapted from openai/math (Apache-2.0), OpenAI contributors, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2, Cat/Length/Build.lean and
   C04/Exact/Proof/Pack.lean. Direct valuation and saturation arguments. -/
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04
open BSub Conjectures.Bsd.C04RTheoryKB
noncomputable section
namespace ExactD
open Arr Ob Table Cut
variable {W : Coh} [W.Here] {P : GoodSet} [Conjectures.Bsd.C04RTheoryCompat.SlotTheory] [Conjectures.Bsd.C04RTheoryCompat.SlotAffine] [W.KD P] [Ops W P]
variable {X Y : (cat W P).Ob} {U V : (cat W P).Cut}

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Sheet.Map.Total

def vertex (X : (cat W P).Ob) (i : SlotV) (U : (cat W P).Cut) := W.η.cut (cuts X U i)
def value (X : (cat W P).Ob) (U : (cat W P).Cut) := len (vertex X (.tape 1) U)

lemma vertex_inf (X : (cat W P).Ob) (i : SlotV) (U V) :
    vertex X i (U ⊓ V) = vertex X i U ⊓ vertex X i V := by
  unfold vertex
  rw [cuts_inf,Conjectures.Bsd.C04RTheoryCompat.cut_inf W.η (all _) ((cut_cuts X U).le i) ((cut_cuts X V).le i)]

lemma vertex_sup (X : (cat W P).Ob) (i : SlotV) (U V) :
    vertex X i (U ⊔ V) = vertex X i U ⊔ vertex X i V := by
  unfold vertex
  rw [cuts_sup,Conjectures.Bsd.C04RTheoryCompat.cut_sup W.η]

lemma vertex_mono (X : (cat W P).Ob) (i : SlotV) (h : U ≤ V) :
    vertex X i U ≤ vertex X i V := cutMono W.η (cuts_mono X h i)

lemma value_bot (X : (cat W P).Ob) : value X ⊥ = 0 := by
  unfold value vertex
  rw [cuts_bot,Conjectures.Bsd.C04RTheoryCompat.cut_bot W.η,Cut.len_bot]

lemma scaled (X : (cat W P).Ob) (i : SlotV) (U) :
    len (vertex X i U) = value X U * i.scale := by
  obtain ⟨z,e⟩ := (cut_cuts X U).rank
  have en (j) : len (vertex X j U) = z * j.scale :=
    (rankSub W _ ((cut_cuts X U).le j)).symm.trans (e j)
  rw [en,value,en]
  norm_num [SlotV.scale]

lemma val_map (a : (cat W P).Arr) (U) :
    value a.tgt (a.map U) + value a.src (U ⊓ a.ker) = value a.src U := by
  let i := SlotV.tape 1
  have h : cuts a.src U i ≤ (eval a i).src.full := by
    rw [((spec a).typed i).src]; exact (cut_cuts a.src U).le i
  unfold value
  rw [vertex_inf]
  unfold vertex
  rw [(spec a).cuts_map, (spec a).cuts_ker,Conjectures.Bsd.C04RTheoryCompat.cut_map W.η _ _ (all _) (all _) h,cutKer]
  exact (Length.charge W.G).map _ (by rw [W.η.src_arr]; exact Conjectures.Bsd.C04RTheoryCompat.cut_le_full W.η (all _) h)

variable (W P)
def measure : (cat W P).Charge where
  eval := fiberSum value
  zero := fiberSum_bot _
  val U V := by
    refine fiberSum_val value value_bot U V fun X => ?_
    dsimp only [value]
    rw [vertex_inf,vertex_sup]
    exact len_val _ _
  map a U h := by
    rw [fiberSum_single _ value_bot (a.map_le_full U),
        fiberSum_single _ value_bot (inf_le_left.trans h),fiberSum_single _ value_bot h,val_map]

instance catLength : (cat W P).Length where
  toCharge := measure W P
  mono _ _ h := fiberSum_mono value value_bot h fun X =>
    len_mono (vertex_mono X _ (inf_le_inf_right _ h))

variable {W P}
lemma length_eq (h : U ≤ X.full) : len U = value X U := fiberSum_single _ value_bot h

lemma value_strict (h : U < V) (hv : V ≤ X.full) : value X U < value X V := by
  refine lt_of_le_of_ne (len_mono (vertex_mono X _ h.le)) (fun e => h.ne ?_)
  change value X U = value X V at e
  apply cuts_ext (h.le.trans hv) hv
  funext i
  have eq : vertex X i U = vertex X i V :=
    (vertex_mono X i h.le).eq_or_lt.resolve_right fun k =>
      (Ranked.strict k).ne (by rw [scaled,scaled,e])
  exact le_antisymm (cuts_mono X h.le i)
    (leOfSaturated W ((cut_cuts X U).saturated i) ((cut_cuts X V).le i) eq.ge)

instance catRanked : (cat W P).Ranked where
  strict := by
    intro U V h
    change fiberSum value U < fiberSum value V
    rw [fiberSum_subset value value_bot (support_mono h.le),fiberSum]
    have hl (X : (cat W P).Ob) : U ⊓ X.full ≤ V ⊓ X.full := inf_le_inf_right _ h.le
    apply Finset.sum_lt_sum
    · exact fun X _ => len_mono (vertex_mono X _ (hl X))
    · obtain ⟨X,hx⟩ := not_forall.mp (mt eq_of_inf_full_eq h.ne)
      have lt := lt_of_le_of_ne (hl X) hx
      exact ⟨X,mem_support.mpr (bot_le.trans_lt lt).ne',value_strict lt inf_le_right⟩

lemma rho_rack (X : (cat W P).Ob) : (lab X).val.ρ = X.rk := by
  change _ = len X.full
  rw [length_eq le_rfl,value,vertex,cuts_full,Conjectures.Bsd.C04RTheoryCompat.cut_full W.η (all _)]
  rfl

end ExactD
end
end

section
/- Adapted from openai/math (Apache-2.0), OpenAI contributors, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2, C04/Exact/Proof/Pack.lean.
   Here degrees are normalized separately over each ambient object. -/
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04
open BSub Conjectures.Bsd.C04RTheoryKB
noncomputable section
namespace ExactD
open Arr Ob Table Cut
variable {W : Coh} [W.Here] {P : GoodSet} [Conjectures.Bsd.C04RTheoryCompat.SlotTheory] [Conjectures.Bsd.C04RTheoryCompat.SlotAffine] [W.KD P] [Ops W P]
variable {X Y : (cat W P).Ob} {U V : (cat W P).Cut}

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Sheet.Map.Total
open Filter Topology Conjectures.Bsd.C04RTheoryCompat

lemma vdist (i : SlotV) (hu : U ≤ X.full) (hv : V ≤ X.full) :
    dist (vertex X i U) (vertex X i V) = dist U V * i.scale := by
  rw [Cut.dist_eq,Cut.dist_eq,d1_eq_sub,d1_eq_sub,← vertex_sup,← vertex_inf,
    scaled,scaled,length_eq (sup_le hu hv),length_eq (inf_le_left.trans hu),sub_mul]

lemma unif (X : (cat W P).Ob) (i : SlotV) :
    UniformContinuousOn (vertex X i) (Set.Iic X.full) := by
  have hn : 0 ≤ i.scale := by
    cases i with
    | tape w => exact le_max_right _ _
    | slot B _ => exact B.mass_nonneg
  refine LipschitzOnWith.uniformContinuousOn (K := ⟨i.scale, hn⟩) ?_
  refine .of_dist_le_mul fun U hu V hv => ?_
  exact le_of_eq ((vdist i (X:=X) hu hv).trans (mul_comm ..))

def rate (X : (cat W P).Ob) (i : SlotV) := W.d (obj X i) / (lab X).val.ρ

lemma regular (X : (cat W P).Ob) (U) (i) : W.Reg (obj X i) (vertex X i U) :=
  ⟨⟨bunF (lab X).property i, Conjectures.Bsd.C04RTheoryCompat.cut_le_full W.η (all _) ((cut_cuts X U).le i)⟩,
   _, (cut_cuts X U).le i, rfl⟩

lemma degree (i : SlotV) (hu : U ≤ X.full) :
    len U * rate X i = W.deg (obj X i) (vertex X i U) := by
  have f := (lab X).property
  have c := cut_cuts X U
  have s := sat_spec (regular X U i)
  have e : W.sat (obj X i) (vertex X i U) = cuts X U i :=
    le_antisymm (leOfSaturated W (c.saturated i) s.1.le s.2.le)
      (leOfSaturated W s.1 (c.le i) s.2.ge)
  rw [Coh.deg,e,rate]
  by_cases z : (lab X).val.ρ = 0
  · have b := full_zero (bunF f i) (by rw [rankF f,z,zero_mul])
    rw [z,div_zero,mul_zero,le_bot_iff.mp ((c.le i).trans b.le),W.charge.zero]
  have r : ((lab X).val.sub (cuts X U)).ρ = len U :=
    (rankSub W _ (c.le (.tape 1))).trans (length_eq hu).symm
  have d := Conjectures.Bsd.C04RTheoryImpl_SlotDegreeRigidity f (finish f c) i
  rw [r,Table.obj_sub] at d
  change _ = W.charge.obj (((lab X).val.obj i).sub (cuts X U i)) * _ at d
  rw [Charge.obj_sub _ _ _ (c.le i)] at d
  rw [← mul_div_assoc,div_eq_iff z,mul_comm]
  exact d

lemma stable (X : (cat W P).Ob) (U) (e : SlotE) :
    (W.η.arr ((lab X).val.arr e)).map (vertex X e.src U) ≤ vertex X e.tgt U := by
  unfold vertex
  have h : cuts X U e.src ≤ ((lab X).val.arr e).src.full := by
    rw [((lab X).property.toRFLaws.valid e).src]; exact (cut_cuts X U).le _
  rw [← Conjectures.Bsd.C04RTheoryCompat.cut_map W.η _ _ (all _) (all _) h]
  exact cutMono W.η ((cut_cuts X U).stable e)

lemma realize (X : (cat W P).Ob) {B} (h : Conjectures.Bsd.RadcomC06Faithful.Balanced W (lab X).val B) :
    ∃ T, T ≤ X.full ∧ cuts X T = B := by
  let Y := ob ⟨_, finish (lab X).property h⟩
  have b : (lab Y).val.IsHom (lab X).val ((lab X).val.incl B) :=
    homL (lab X).property.toRFLaws.valid h.toIsCut
  let a := arr Y X b
  have t := track_arr (X:=Y) (Y:=X) b
  refine ⟨a.im,a.im_le_full.trans (congrArg Ob.full t.on.tgt).le,?_⟩
  rw [show cuts X a.im = _ from t.cuts_im]
  exact funext fun i => im_incl (h.le i)

lemma neutralSub {A : W.C.Ob} (hA : W.Neutral A) {T : W.C.Cut}
    (ht : T ≤ A.full) (d : W.charge T = 0) : W.Neutral (A.sub T) := by
  refine Coh.neutral_iff.mpr ⟨?_,?_,?_⟩
  · apply (W.bundle_iff _).mpr
    intro V hv he
    have a := leKerOfCut W (A.incl T) (by rw [Ob.tgt_incl]; exact hA.bundle) hv
      (by rw [he]; exact bot_le)
    exact le_bot_iff.mp (a.trans (show (A.incl T).ker = ⊥ from mono_incl ..).le)
  · change W.charge.obj (A.sub T) = 0
    rw [Charge.obj_sub _ _ _ ht,d]
  · intro Z hz
    have e := chargeMapMono W.charge (mono_incl A T) (sat_spec hz).1.le
    have hn := chargeNonpos W (show W.Neutral (A.incl T).tgt by rw [Ob.tgt_incl]; exact hA)
      ((A.incl T).map_le_full (W.sat (A.sub T) Z))
    exact e.ge.trans hn

lemma complete (W : Coh) [W.Here] (P : GoodSet) [W.KD P] [Ops W P] : (cat W P).Complete := by
  refine Complete.ofFiber fun X f cf b => ?_
  have ev : ∀ᶠ U in f, U ≤ X.full := le_principal_iff.mp b
  have := cf.1
  have ex (i : SlotV) : ∃ V, Tendsto (vertex X i) f (𝓝 V) := by
    have c := cf.map_of_le (unif X i) b
    obtain ⟨V,-,h⟩ := Cut.isComplete_Iic (W.η.ob (obj X i)).full _ c
      (le_principal_iff.mpr (mem_map.mpr (ev.mono fun U _ => (regular X U i).le)))
    exact ⟨V,h⟩
  choose V hv using ex
  obtain ⟨z,hz⟩ : ∃ z : ℝ, Tendsto len f (𝓝 z) :=
    cauchy_iff_exists_le_nhds.mp (cf.map Cut.len_lipschitz.uniformContinuous)
  have hf := (lab X).property
  let F := (lab X).val
  have reg (i) : W.Reg (F.obj i) (V i) ∧ z * rate X i ≤ W.deg (F.obj i) (V i) :=
    (Coh.Metric.closed (bunF hf i)).mem_of_tendsto ((hv i).prodMk_nhds (hz.mul_const _))
      (ev.mono fun U h => ⟨regular X U i,(degree i h).le⟩)
  let B i := W.sat (F.obj i) (V i)
  have bs (i) : W.Saturated (F.obj i) (B i) ∧ W.η.cut (B i) = V i := sat_spec (reg i).1
  have hu : Conjectures.Bsd.RadcomC06Faithful.Balanced W F B := by
    refine ⟨⟨fun i => (bs i).1.le, ?_⟩, fun i => (bs i).1, ?_, z, ?_⟩
    · intro e
      have l : B e.src ≤ (F.arr e).src.full := by
        rw [(hf.toRFLaws.valid e).src]; exact (bs _).1.le
      apply leOfSaturated W (bs e.tgt).1
      · rw [← (hf.toRFLaws.valid e).tgt];exact (F.arr e).map_le_full _
      rw [Conjectures.Bsd.C04RTheoryCompat.cut_map W.η _ _ (all _) (all _) l,(bs _).2,(bs _).2]
      exact le_of_tendsto_of_tendsto
        (((W.η.arr (F.arr e)).continuous_map.tendsto _).comp (hv e.src)) (hv e.tgt)
        (ev.mono fun U _ => stable X U e)
    · intro w
      have d := (reg (.tape w)).2
      have a := hf.tape.neutral w
      have h0 : W.d (obj X (.tape w)) = 0 := a.eq
      rw [rate,h0,zero_div,mul_zero] at d
      exact neutralSub a (bs _).1.le (le_antisymm (chargeNonpos W a (bs _).1.le) d)
    · intro i
      rw [rankSub W _ (bs i).1.le,(bs i).2]
      change len (V i) = _
      refine tendsto_nhds_unique_of_eventuallyEq
        ((Cut.len_lipschitz.continuous.tendsto _).comp (hv i))
        (hz.mul_const _) (ev.mono fun U h => ?_)
      exact (scaled X i U).trans (congrArg (· * i.scale) (length_eq h).symm)
  obtain ⟨T,t,e⟩ := realize X hu
  refine ⟨T,t,(show Tendsto (fun U => U) f (𝓝 T) from tendsto_iff_dist_tendsto_zero.mpr ?_)⟩
  have hl : Tendsto (vertex X (.tape 1)) f (𝓝 (vertex X (.tape 1) T)) := by
    rw [show vertex X (.tape 1) T = V (.tape 1) by unfold vertex;rw [e,(bs _).2]]
    exact hv _
  refine (tendsto_iff_dist_tendsto_zero.mp hl).congr' (ev.mono fun U h => ?_)
  change dist (vertex X (.tape 1) U) (vertex X (.tape 1) T) = dist U T
  rw [vdist _ h t]
  norm_num [SlotV.scale]

def pack (W : Coh) [W.Here] (P : GoodSet) [W.KD P] [Ops W P] : Conjectures.Bsd.RadcomC06Faithful.RPack W P where
  rack := rack W P
  length := catLength W P
  ranked := catRanked
  complete := complete W P
  rho := fun X => (rho_rack X).symm
end ExactD
end
end

section
/- Adapted from openai/math (Apache-2.0), OpenAI contributors, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2, C04/Slot/Ops/Plus.lean.
   Direct proofs using projection identities in the exported categories. -/
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04
open Filter Topology BStage BSub RNeutral Conjectures.Bsd.C04RTheoryKB
open Sheet.Map.Total Conjectures.Bsd.C04RTheoryCompat
noncomputable section
namespace ExactD
open Arr Ob Table
variable {C : Sheet} {W : Coh} [W.Here] {P : GoodSet} {F G : W.C.RF}

lemma both_zero {A B : C.Ob} {x : C.El} (h : x ∈ (A.plus B).full)
    (l : (A.fst B).run x = 0) (r : (A.snd B).run x = 0) : x = 0 := by
  have e : x ∈ A.box B ⊥ ⊥ := Ob.mem_box.mpr ⟨h,Cut.mem_bot.mpr l,Cut.mem_bot.mpr r⟩
  rw [Ob.box_bot_bot] at e
  exact Cut.mem_bot.mp e

lemma disjProj (A B : C.Ob) : (A.fst B).ker ⊓ (A.snd B).ker = ⊥ := by
  apply bot_unique
  intro x h
  obtain ⟨l,r⟩ := Cut.mem_inf.mp h
  exact Cut.mem_bot.mpr (both_zero (A:=A) (B:=B) (Arr.mem_ker.mp l).1
    (Arr.mem_ker.mp l).2 (Arr.mem_ker.mp r).2)

lemma bunPlus {A B : W.C.Ob} (a : W.Bundle A) (b : W.Bundle B) : W.Bundle (A.plus B) := by
  apply (W.bundle_iff _).mpr
  intro U h e
  have hl := leKerOfCut W (A.fst B) a h (by rw [e];exact bot_le)
  have hr := leKerOfCut W (A.snd B) b h (by rw [e];exact bot_le)
  exact bot_unique ((le_inf hl hr).trans (disjProj A B).le)

lemma neuPlus {A B : W.C.Ob} (a : W.Neutral A) (b : W.Neutral B) : W.Neutral (A.plus B) := by
  refine Coh.neutral_iff.mpr ⟨bunPlus a.bundle b.bundle,?_,?_⟩
  · exact (W.charge.obj_plus A B).trans (by change W.d A + W.d B = 0; rw [a.eq,b.eq,add_zero])
  intro V hv
  let U := W.sat (A.plus B) V
  have hu : U ≤ (A.plus B).full := (sat_spec hv).1.le
  change W.charge U ≤ 0
  rw [← W.charge.map (A.fst B) hu, ← W.charge.map (A.snd B) (inf_le_left.trans hu),
    inf_assoc,disjProj,inf_bot_eq,W.charge.zero,add_zero]
  exact add_nonpos (chargeNonpos W a ((A.fst B).map_le_full _))
    (chargeNonpos W b ((A.snd B).map_le_full _))

lemma sumOn {a b : C.Arr} {A B D E : C.Ob} (x : a.On A B) (y : b.On D E) :
    (a.plus b).On (A.plus D) (B.plus E) :=
  ⟨by rw [src_plus,x.src,y.src],by rw [tgt_plus,x.tgt,y.tgt]⟩

lemma sumComp {a b c d : C.Arr} (e : a.tgt = c.src) (f : b.tgt = d.src) :
    (c.plus d).comp (a.plus b) = (c.comp a).plus (d.comp b) := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [comp_apply,plus_apply c d,fst_plus_apply e f,snd_plus_apply e f,plus_apply]
  rfl

lemma sumId (A B : C.Ob) : A.id.plus B.id = (A.plus B).id := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [plus_apply]
  change A.zip B (A.id.run ((A.fst B).run x)) (B.id.run ((A.snd B).run x)) = _
  rw [Ob.id_apply (X:=A) ((A.fst B).apply_mem x), Ob.id_apply (X:=B) ((A.snd B).apply_mem x)]
  exact C.pair_fst_snd A B x

lemma sumZero (A B D E : C.Ob) :
    (A.zero B).plus (D.zero E) = (A.plus D).zero (B.plus E) := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [plus_apply,Ob.zero_apply,Ob.zero_apply]
  change C.inl B E 0 + C.inr B E 0 = 0
  rw [map_zero,map_zero,add_zero]

lemma radialSum {L M : C.Radial} (l : L.RadialLaws P) (m : M.RadialLaws P) :
    (HasPlus.plus L M).RadialLaws P where
  valid e := sumOn (l.valid e) (m.valid e)
  rad_zero {p u v} h := by
    change (L.rad p u v).plus (M.rad p u v) = _
    rw [l.rad_zero h,m.rad_zero h]; exact sumZero ..
  rad_self {p} hp u := by
    change (L.rad p u u).plus (M.rad p u u) = _
    rw [l.rad_self hp,m.rad_self hp];exact sumId ..
  rad_comp p {u v w} h k := by
    have e := sumComp ((l.valid.rad p u v).tgt.trans (l.valid.rad p v w).src.symm)
      ((m.valid.rad p u v).tgt.trans (m.valid.rad p v w).src.symm)
    rw [l.rad_comp p h k,m.rad_comp p h k] at e
    exact e
  rad_comm p q {u v t w} h := by
    have e := sumComp ((l.valid.rad p u v).tgt.trans (l.valid.rad q v w).src.symm)
      ((m.valid.rad p u v).tgt.trans (m.valid.rad q v w).src.symm)
    rw [l.rad_comm p q h,m.rad_comm p q h] at e
    exact e.trans (sumComp ((l.valid.rad q u t).tgt.trans (l.valid.rad p t w).src.symm)
      ((m.valid.rad q u t).tgt.trans (m.valid.rad p t w).src.symm)).symm

lemma homSum {N : Net} {X Y Z T : C.Table N} {a b : N.V → C.Arr}
    (x : X.Valid) (y : Y.Valid) (z : Z.Valid) (t : T.Valid)
    (h : X.IsHom Y a) (k : Z.IsHom T b) :
    (HasPlus.plus X Z).IsHom (HasPlus.plus Y T) fun i => (a i).plus (b i) where
  on i := sumOn (h.on i) (k.on i)
  comm e := by
    have l := sumComp ((x e).tgt.trans (h.on _).src.symm) ((z e).tgt.trans (k.on _).src.symm)
    rw [h.comm,k.comm] at l
    exact l.trans (sumComp ((h.on _).tgt.trans (y e).src.symm) ((k.on _).tgt.trans (t e).src.symm)).symm

lemma lawSum (f : F.RFLaws P) (g : G.RFLaws P) : (HasPlus.plus F G).RFLaws P where
  tape_laws := radialSum f.tape_laws g.tape_laws
  slot_laws B := radialSum (f.slot_laws B) (g.slot_laws B)
  eval_hom B := homSum f.valid.tape (f.valid.slot B) g.valid.tape (g.valid.slot B) (f.eval_hom B) (g.eval_hom B)
  res_hom B A := homSum (f.valid.slot B) (f.valid.slot A) (g.valid.slot B) (g.valid.slot A) (f.res_hom B A) (g.res_hom B A)
  res_zero {B A} h w := by
    change (F.res B A w).plus (G.res B A w) = _
    rw [f.res_zero h,g.res_zero h];exact sumZero ..
  res_self B w := by
    change (F.res B B w).plus (G.res B B w) = _
    rw [f.res_self,g.res_self];exact sumId ..
  res_comp {B A D} h k w := by
    have e := sumComp ((f.valid.res B A w).tgt.trans (f.valid.res A D w).src.symm)
      ((g.valid.res B A w).tgt.trans (g.valid.res A D w).src.symm)
    rw [f.res_comp h k,g.res_comp h k] at e
    exact e
  res_eval {B A} h w := by
    have e := sumComp ((f.valid.eval B w).tgt.trans (f.valid.res B A w).src.symm)
      ((g.valid.eval B w).tgt.trans (g.valid.res B A w).src.symm)
    rw [f.res_eval h,g.res_eval h] at e
    exact e

lemma rhoSum (F G : W.C.RF) : (HasPlus.plus F G).ρ = F.ρ + G.ρ :=
  rankPlus W (F.T 1) (G.T 1)

lemma dataSum (f : F.IsRF P) (g : G.IsRF P) : Data (HasPlus.plus F G) P where
  law := lawSum f.toRFLaws g.toRFLaws
  bun i := bunPlus (bunF f i) (bunF g i)
  neu w := neuPlus (f.tape.neutral w) (g.tape.neutral w)
  rank i := by
    change W.r ((F.obj i).plus (G.obj i)) = _
    rw [rankPlus,rankF f,rankF g,rhoSum,add_mul]

end ExactD
end
end

section
/- Adapted from openai/math (Apache-2.0), OpenAI contributors, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2, C04/Slot/Ops/Plus.lean.
   Direct proofs using projection identities in the exported categories. -/
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04
open Filter Topology BStage BSub RNeutral Conjectures.Bsd.C04RTheoryKB
open Sheet.Map.Total Conjectures.Bsd.C04RTheoryCompat
noncomputable section
namespace ExactD
open Arr Ob Table
variable {C : Sheet} {W : Coh} [W.Here] {P : GoodSet} {F G : W.C.RF}

section
variable [C.Tensor] [C.Ab] [C.Rectangle]

lemma projT {A B T : C.Ob} {x : C.El} (h : x ∈ (A.plus B * T).full)
    (l : (A.fst B * T.id).run x = 0) (r : (A.snd B * T.id).run x = 0) : x = 0 := by
  have p : ((A.inl B).comp (A.fst B)).Par ((A.inr B).comp (A.snd B)) := ⟨rfl,rfl⟩
  have e : (A.inl B).comp (A.fst B) + (A.inr B).comp (A.snd B) = (A.plus B).id := by
    refine Arr.ext rfl rfl fun y => ?_
    rw [Arr.add_apply p]
    exact C.pair_fst_snd _ _ y
  have m := Tensor.add_mul p T.id
  rw [e,← Tensor.id_mul,rcomp (show (A.fst B).tgt = (A.inl B).src from rfl),
    rcomp (show (A.snd B).tgt = (A.inr B).src from rfl)] at m
  have t := DFunLike.congr_fun (congrArg Arr.run m) x
  have q : ((A.inl B * T.id).comp (A.fst B * T.id)).Par ((A.inr B * T.id).comp (A.snd B * T.id)) :=
    ⟨by rw [src_comp,src_comp,Tensor.src_mul,Tensor.src_mul];rfl,
      by rw [tgt_comp,tgt_comp,Tensor.tgt_mul,Tensor.tgt_mul];rfl⟩
  rw [Ob.id_apply h,Arr.add_apply q,comp_apply,comp_apply,l,r,map_zero,map_zero,add_zero] at t
  exact t

lemma squareT {a b i j : C.Arr} {X Y D E : C.Ob} (T : C.Ob)
    (ha : a.On X Y) (hb : b.On D E) (hi : i.On X D) (hj : j.On Y E)
    (s : j.comp a = b.comp i) (x : C.El) :
    (j*T.id).run ((a*T.id).run x) = (b*T.id).run ((i*T.id).run x) := by
  have t := congrArg (· * T.id) s
  change _ * T.id = _ * T.id at t
  rw [rcomp (ha.tgt.trans hj.src.symm), rcomp (hi.tgt.trans hb.src.symm)] at t
  exact DFunLike.congr_fun (congrArg Arr.run t) x

lemma monoT {a b c i j : C.Arr} {A B X D E T : C.Ob}
    (ha : a.On (A.plus B) X) (hb : b.On A D) (hc : c.On B E)
    (hi : i.On X D) (hj : j.On X E)
    (s : i.comp a = b.comp (A.fst B)) (t : j.comp a = c.comp (A.snd B))
    (u : (T.id*b).Iso) (v : (T.id*c).Iso) : (a*T.id).Mono := by
  apply bot_unique
  intro x hx
  obtain ⟨h,hz⟩ := Arr.mem_ker.mp hx
  rw [(onR ha T).src] at h
  apply Cut.mem_bot.mpr
  apply projT h
  · have l := squareT T ha hb ⟨rfl,rfl⟩ hi s x
    rw [hz,map_zero] at l
    apply monoInj (swapM u.1) _ l.symm
    rw [Tensor.src_mul,hb.src,Ob.src_id,← (onR (show (A.fst B).On (A.plus B) A from ⟨rfl,rfl⟩) T).tgt]
    exact (A.fst B * T.id).apply_mem x
  · have l := squareT T ha hc ⟨rfl,rfl⟩ hj t x
    rw [hz,map_zero] at l
    apply monoInj (swapM v.1) _ l.symm
    rw [Tensor.src_mul,hc.src,Ob.src_id,← (onR (show (A.snd B).On (A.plus B) B from ⟨rfl,rfl⟩) T).tgt]
    exact (A.snd B * T.id).apply_mem x

lemma crossT {a b c d : C.Arr} {T : C.Ob} (h : a.src = c.src) (k : b.src = d.src)
    (l : (T.id*a).ker ≤ (T.id*c).ker) (r : (T.id*b).ker ≤ (T.id*d).ker) :
    (T.id*a.plus b).ker ≤ (T.id*c.plus d).ker := by
  have lc := flipLe h l
  have rd := flipLe k r
  have e : (a.plus b).src = (c.plus d).src := by rw [src_plus,src_plus,h,k]
  rw [← swapK (a.plus b) T.id,← swapK (c.plus d) T.id,e]
  apply Arr.map_mono
  intro x hx
  obtain ⟨hn,hz⟩ := Arr.mem_ker.mp hx
  rw [Tensor.src_mul,e,← Tensor.src_mul] at hn
  refine Arr.mem_ker.mpr ⟨hn,?_⟩
  have y := (c.plus d * T.id).apply_mem x
  rw [Tensor.tgt_mul,tgt_plus,Ob.tgt_id] at y
  apply projT y
  · have b1 := squareT (b:=a) (i:=a.src.fst b.src) (j:=a.tgt.fst b.tgt) T (sumOn (a:=a) (b:=b) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩)
      ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (fst_plus (f:=a) (g:=b) rfl rfl) x
    rw [hz,map_zero] at b1
    have b2 := squareT (b:=c) (i:=c.src.fst d.src) (j:=c.tgt.fst d.tgt) T (sumOn (a:=c) (b:=d) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩)
      ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (fst_plus (f:=c) (g:=d) rfl rfl) x
    rw [b2,← h,← k]
    apply (Arr.mem_ker.mp (lc (Arr.mem_ker.mpr ⟨?_,b1.symm⟩))).2
    rw [Tensor.src_mul,Ob.src_id,← (onR (show (a.src.fst b.src).On (a.src.plus b.src) a.src from ⟨rfl,rfl⟩) T).tgt]
    exact (a.src.fst b.src * T.id).apply_mem x
  · have b1 := squareT (b:=b) (i:=a.src.snd b.src) (j:=a.tgt.snd b.tgt) T (sumOn (a:=a) (b:=b) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩)
      ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (snd_plus (f:=a) (g:=b) rfl rfl) x
    rw [hz,map_zero] at b1
    have b2 := squareT (b:=d) (i:=c.src.snd d.src) (j:=c.tgt.snd d.tgt) T (sumOn (a:=c) (b:=d) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩)
      ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (snd_plus (f:=c) (g:=d) rfl rfl) x
    rw [b2,← h,← k]
    apply (Arr.mem_ker.mp (rd (Arr.mem_ker.mpr ⟨?_,b1.symm⟩))).2
    rw [Tensor.src_mul,Ob.src_id,← (onR (show (a.src.snd b.src).On (a.src.plus b.src) b.src from ⟨rfl,rfl⟩) T).tgt]
    exact (a.src.snd b.src * T.id).apply_mem x
end
end ExactD
end
end

section
/- Adapted from openai/math (Apache-2.0), OpenAI contributors, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2, C04/Slot/Ops/Plus.lean.
   Direct proofs using projection identities in the exported categories. -/
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04
open Filter Topology BStage BSub RNeutral Conjectures.Bsd.C04RTheoryKB
open Sheet.Map.Total Conjectures.Bsd.C04RTheoryCompat
noncomputable section
namespace ExactD
open Arr Ob Table
variable {C : Sheet} {W : Coh} [W.Here] {P : GoodSet} {F G : W.C.RF}

lemma coSum {a b c d : C.Arr} (e : a.tgt = b.tgt) (t : c.tgt = d.tgt)
    (m : (a.copair b).Mono) (n : (c.copair d).Mono) :
    ((a.plus c).copair (b.plus d)).Mono := by
  apply bot_unique
  intro z hz
  obtain ⟨h,hz⟩ := Arr.mem_ker.mp hz
  let x := ((a.plus c).src.fst (b.plus d).src).run z
  let y := ((a.plus c).src.snd (b.plus d).src).run z
  have hx : x ∈ (a.src.plus c.src).full := ((a.plus c).src.fst (b.plus d).src).apply_mem z
  have hy : y ∈ (b.src.plus d.src).full := ((a.plus c).src.snd (b.plus d).src).apply_mem z
  have u : (a.plus c).tgt = (b.plus d).tgt := by rw [tgt_plus,tgt_plus,e,t]
  rw [copairRun _ _ u] at hz
  change (a.plus c).run x + (b.plus d).run y = 0 at hz
  have l := congrArg (a.tgt.fst c.tgt).run hz
  have r := congrArg (a.tgt.snd c.tgt).run hz
  rw [map_add,fst_plus_apply rfl rfl,fst_plus_apply e.symm t.symm,map_zero] at l
  rw [map_add,snd_plus_apply rfl rfl,snd_plus_apply e.symm t.symm,map_zero] at r
  obtain ⟨x1,y1⟩ := copairInj e m ((a.src.fst c.src).apply_mem x) ((b.src.fst d.src).apply_mem y) l
  obtain ⟨x2,y2⟩ := copairInj t n ((a.src.snd c.src).apply_mem x) ((b.src.snd d.src).apply_mem y) r
  exact Cut.mem_bot.mpr (both_zero (A:=(a.plus c).src) (B:=(b.plus d).src) h
    (both_zero hx x1 x2) (both_zero hy y1 y2))

lemma tapeSum (f : F.IsRF P) (g : G.IsRF P) : (HasPlus.plus F G).tape.IsTape P := by
  apply mkTape (dataSum f g)
  intro p q hp hq hn u v hu hv
  left
  exact coSum ((f.tape.valid.rad p u (u+v)).tgt.trans (f.tape.valid.rad q v (u+v)).tgt.symm)
    ((g.tape.valid.rad p u (u+v)).tgt.trans (g.tape.valid.rad q v (u+v)).tgt.symm)
    (f.tape.two hp hq hn hu hv).1 (g.tape.two hp hq hn hu hv).1

lemma perSum (f : F.IsRF P) (g : G.IsRF P) : (HasPlus.plus F G).PeriodRF P where
  toRFLaws := (dataSum f g).law
  tape := tapeSum f g
  bundle_S B w := (dataSum f g).bun (.slot B w)
  rank_S := rs (dataSum f g)
  period := by
    intro p hp r ι inst A part d hd
    let w := r * SeedC07.logPrime p
    let T := (W.place p).tape d
    let H := HasPlus.plus F G
    have t : W.Tor T := tape_r (W.place p) hd
    have x := dataSum f g
    have a := f.toRFLaws.valid
    have b := g.toRFLaws.valid
    have l := alongSq x.law.valid a (a.isHom_fst b) A w
    have k := alongSq x.law.valid b (a.isHom_snd b) A w
    apply isoRed t (H.joint_on A w) (jointDeg x t part)
    left
    exact monoT (A:=F.T w) (B:=G.T w) (H.joint_on A w) (F.joint_on A w) (G.joint_on A w)
      ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ l k (f.period hp part d hd) (g.period hp part d hd)
  other := by
    intro B p q hp hq hn u v hu d hd
    let T := (W.place p).tape d
    let H := HasPlus.plus F G
    have t : W.Tor T := tape_r (W.place p) hd
    have x := dataSum f g
    have a := f.toRFLaws.valid
    have b := g.toRFLaws.valid
    have e : W.d (H.S B u * T) = W.d (H.S B v * T) := by
      rw [degR t (x.bun (.slot B u)),degR t (x.bun (.slot B v)),radRank x B u v]
    apply isoRed t ((x.law.valid.slot B).rad q u v) e
    left
    exact monoT (A:=F.S B u) (B:=G.S B u) ((x.law.valid.slot B).rad q u v)
      ((a.slot B).rad q u v) ((b.slot B).rad q u v)
      ((a.isHom_fst b).on (.slot B v)) ((a.isHom_snd b).on (.slot B v))
      (((a.isHom_fst b).slot B).rad q u v) (((a.isHom_snd b).slot B).rad q u v)
      (f.other B hp hq hn hu d hd) (g.other B hp hq hn hu d hd)

end ExactD
end
end

section
/- Adapted from openai/math (Apache-2.0), OpenAI contributors, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2, C04/Slot/Ops/Plus.lean.
   Direct proofs using projection identities in the exported categories. -/
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04
open Filter Topology BStage BSub RNeutral Conjectures.Bsd.C04RTheoryKB
open Sheet.Map.Total Conjectures.Bsd.C04RTheoryCompat
noncomputable section
namespace ExactD
open Arr Ob Table
variable {C : Sheet} {W : Coh} [W.Here] {P : GoodSet} {F G : W.C.RF}

lemma zIso {a : C.Arr} (s : a.src.full = ⊥) (t : a.tgt.full = ⊥) : a.Iso :=
  ⟨bot_unique (a.ker_le_full.trans s.le),le_antisymm a.im_le_full (t.le.trans bot_le)⟩

lemma zEq (C : Sheet) : (0 : C.Ob).id = (0 : C.Ob).zero 0 := by
  apply Arr.On.ext (X:=0) (Y:=0) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  intro x h
  rw [Ob.full_zero,Cut.mem_bot] at h
  rw [h,map_zero,map_zero]

lemma zRad (C : Sheet) (P : GoodSet) : (0 : C.Radial).RadialLaws P where
  valid _ := ⟨rfl,rfl⟩
  rad_zero _ := zEq C
  rad_self _ _ := rfl
  rad_comp _ {_ _ _} _ _ := Arr.id_comp (f:=(0:C.Ob).id) rfl
  rad_comm _ _ {_ _ _ _} _ := rfl

lemma zLaw (C : Sheet) (P : GoodSet) : (0 : C.RF).RFLaws P where
  tape_laws := zRad C P
  slot_laws _ := zRad C P
  eval_hom _ := ⟨fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩
  res_hom _ _ := ⟨fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩
  res_zero _ _ := zEq C
  res_self _ _ := rfl
  res_comp _ _ _ := Arr.id_comp (f:=(0:C.Ob).id) rfl
  res_eval _ _ := Arr.id_comp (f:=(0:C.Ob).id) rfl

lemma zRank (W : Coh) : W.r 0 = 0 := by
  unfold Coh.r
  apply Ob.rk_eq_zero.mpr
  rw [← Conjectures.Bsd.C04RTheoryCompat.cut_full W.η (all _),Ob.full_zero,Conjectures.Bsd.C04RTheoryCompat.cut_bot W.η]

lemma zDeg (W : Coh) : W.d 0 = 0 := by
  rw [Coh.d,Ob.full_zero,W.charge.zero]

lemma zNeu (W : Coh) [W.Here] : W.Neutral 0 := by
  refine Coh.neutral_iff.mpr ⟨(W.bundle_iff _).mpr fun _ h _ =>
    bot_unique (h.trans Ob.full_zero.le),zDeg W,?_⟩
  intro X h
  rw [Coh.deg,bot_unique ((sat_spec h).1.le.trans Ob.full_zero.le),W.charge.zero]

lemma zData (W : Coh) [W.Here] (P : GoodSet) : Data (0 : W.C.RF) P where
  law := zLaw _ _
  bun _ := (zNeu W).bundle
  neu _ := zNeu W
  rank _ := by change W.r 0 = W.r 0 * _; rw [zRank,zero_mul]

lemma zLocal (v : W.Place) {a : W.C.Arr} (s : a.src.full = ⊥) (t : a.tgt.full = ⊥) :
    v.LocalIso a := by
  intro d _
  apply zIso
  · rw [Coh.Place.redArr,Tensor.src_mul,Rectangle.full_mul,s,Rectangle.mul_bot]
  · rw [Coh.Place.redArr,Tensor.tgt_mul,Rectangle.full_mul,t,Rectangle.mul_bot]

lemma zPeriod (W : Coh) [W.Here] (P : GoodSet) : (0 : W.C.RF).PeriodRF P where
  toRFLaws := zLaw _ _
  tape := by
    apply mkTape (zData W P)
    intro p q _ _ _ u v _ _
    right
    apply le_antisymm (Arr.im_le_full _)
    exact Ob.full_zero.le.trans bot_le
  bundle_S _ _ := (zNeu W).bundle
  rank_S := rs (zData W P)
  period := by
    intro p _ t ι inst A part
    apply zLocal _ Ob.full_zero
    let s := (0 : W.C.RF).slots A (t * SeedC07.logPrime p)
    change s.total.full = ⊥
    apply bot_unique
    apply spanInc s
    intro i
    rw [Arr.im,(s.inc_on i).src,show (s.part i).full = ⊥ from Ob.full_zero,Arr.map_bot]
  other B {p q} _ _ _ {u v} _ := zLocal (W.place p) (a:=(0:W.C.Ob).id) Ob.full_zero Ob.full_zero

lemma zSharp (W : Coh) [W.Here] (P : GoodSet) : (0 : W.C.RF).SharpRF P where
  toPeriodRF := zPeriod W P
  sharp B p _ u v hu := by
    have b := (zNeu W).bundle
    refine ⟨⟨b,b,⟨rfl,rfl⟩,?_⟩,B.lowDepth_nonneg ..,B.lowDepth_le_highDepth _ (sub_nonneg.mpr hu),
      (Arr.im_le_full _).trans (Ob.full_zero.le.trans bot_le),?_⟩
    · change (W.η.arr (0:W.C.Ob).id).Iso
      rw [W.η.arr_id' _ (all _)]
      exact Ob.iso_id _
    · unfold Coh.Place.power Coh.Place.incoming
      rw [im_right,show ((0 : W.C.RF).S B v).full = ⊥ from Ob.full_zero,Rectangle.mul_bot]
      exact bot_le

lemma zRF (W : Coh) [W.Here] (P : GoodSet) : (0 : W.C.RF).IsRF P where
  toSharpRF := zSharp W P
  bound := by
    refine ⟨0,fun B w => ?_⟩
    change W.d 0 ≤ W.r 0 * _ * _
    rw [zDeg,zRank,zero_mul,zero_mul]
  crossing {_} _ {_} _ {_ _} _ := Filter.Eventually.of_forall fun _ => le_rfl
  full B := by
    have hz (w : ℝ) : (0 : W.C.RF).defect B w = 0 := by
      change W.d 0 + W.deg 0 (W.η.arr (0:W.C.Ob).id).ker = _
      rw [W.η.arr_id' _ (all _),show (W.η.ob 0).id.ker = ⊥ from Ob.mono_id _,
        empty_deg (zNeu W).bundle,zDeg,add_zero]
    rw [funext hz]
    exact tendsto_const_nhds
end ExactD
end
end

section
/- Adapted from openai/math (Apache-2.0), OpenAI contributors, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2, C04/Slot/Ops/Plus.lean.
   Direct proofs using projection identities in the exported categories. -/
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04
open Filter Topology BStage BSub RNeutral Conjectures.Bsd.C04RTheoryKB
open Sheet.Map.Total Conjectures.Bsd.C04RTheoryCompat
noncomputable section
namespace ExactD
open Arr Ob Table
variable {C : Sheet} {W : Coh} [W.Here] {P : GoodSet} {F G : W.C.RF}

lemma powerSum (v : W.Place) {d : ℝ} (hd : 0 ≤ d) (A B : W.C.Ob) :
    v.power d (A.plus B) = A.box B (v.power d A) (v.power d B) := by
  have l : (A.inl B).map (v.power d A) = _ := pm v d (A.inl B) hd
  have r : (A.inr B).map (v.power d B) = _ := pm v d (A.inr B) hd
  rw [Ob.box,l,r,Coh.Place.power,Coh.Place.incoming,im_right,← Rectangle.mul_sup]
  exact congrArg _ (show (A.plus B).full = (A.inl B).im ⊔ (A.inr B).im from
    (Ob.box_full_full (X:=A) (Y:=B)).symm)

lemma sharpSum (f : F.IsRF P) (g : G.IsRF P) : (HasPlus.plus F G).SharpRF P where
  toPeriodRF := perSum f g
  sharp B p hp u v hu := by
    let a := (F.slot B).rad p u v
    let b := (G.slot B).rad p u v
    have x := dataSum f g
    have s := f.sharp B hp hu
    have t := g.sharp B hp hu
    have z {m : W.C.Arr} (h : W.Bundle m.src) (e : (W.η.arr m).Iso) : m.ker = ⊥ :=
      (W.bundle_iff _).mp h m.ker_le_full ((cutKer W.η m).trans e.1)
    have k : a.ker = ⊥ := z (by unfold a;rw [s.on.src];exact s.source) s.generic
    have w : b.ker = ⊥ := z (by unfold b;rw [t.on.src];exact t.source) t.generic
    have on := sumOn s.on t.on
    refine ⟨⟨bunPlus s.source t.source,bunPlus s.target t.target,on,?_⟩,s.nonneg,s.le,?_,?_⟩
    · have mo : (a.plus b).Mono := by rw [Arr.Mono,ker_plus,k,w,box_bot_bot]
      exact (arrMono W.η mo).iso_of_le (irr W on (radRank x B u v)).ge
    · change (a.plus b).im ≤ (W.place p).power _ ((F.S B v).plus (G.S B v))
      unfold a b;rw [im_plus,s.on.tgt,t.on.tgt,powerSum _ s.nonneg]
      exact box_mono s.lower t.lower
    · change (W.place p).power _ ((F.S B v).plus (G.S B v)) ≤ (a.plus b).im
      unfold a b;rw [im_plus,s.on.tgt,t.on.tgt,powerSum _ s.hi_nonneg]
      exact box_mono s.upper t.upper

lemma boundUp {K L : ℝ} (h : F.Bound K) (e : K ≤ L) : F.Bound L := by
  intro B w
  exact (h B w).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right e B.allowance_nonneg))
    (mul_nonneg (nonnegR _) B.vol_nonneg))

lemma dSum (A B : W.C.Ob) : W.d (A.plus B) = W.d A + W.d B := W.charge.obj_plus ..

lemma weakSum (f : F.IsRF P) (g : G.IsRF P) : (HasPlus.plus F G).WeakRF P where
  toSharpRF := sharpSum f g
  bound := by
    obtain ⟨a,ha⟩ := f.bound
    obtain ⟨b,hb⟩ := g.bound
    refine ⟨max a b,fun B w => ?_⟩
    change W.d ((F.S B w).plus (G.S B w)) ≤ _
    rw [dSum,rhoSum,add_mul,add_mul]
    exact add_le_add (boundUp ha (le_max_left a b) B w) (boundUp hb (le_max_right a b) B w)
  crossing {p} hp {d} hd {B A} al := by
    filter_upwards [f.crossing hp hd al,g.crossing hp hd al] with w l r
    exact crossT (T:=(W.place p).tape d) (evalSrc f.toRFLaws.valid B A w)
      (evalSrc g.toRFLaws.valid B A w) l r

lemma defectKer (f : F.BaseRF P) (B : Box) (w : ℝ) :
    F.defect B w = W.d (F.S B w) + W.charge (F.eval B w).ker := by
  have x := f.toRFLaws.valid.eval B w
  have b : W.Bundle (F.eval B w).tgt := by rw [x.tgt];exact f.bundle_S B w
  rw [Table.defect,Table.evalKer,Coh.deg,(sat_kernel (f.tape.bundle w) b x.src).1]

lemma addRF (f : F.IsRF P) (g : G.IsRF P) : (HasPlus.plus F G).IsRF P where
  toWeakRF := weakSum f g
  full B := by
    have e (w : ℝ) : (HasPlus.plus F G).defect B w = F.defect B w + G.defect B w := by
      rw [defectKer (perSum f g).toBaseRF,defectKer f.toBaseRF,defectKer g.toBaseRF]
      change W.d ((F.S B w).plus (G.S B w)) + W.charge ((F.eval B w).plus (G.eval B w)).ker = _
      rw [dSum,ker_plus,Charge.box _ _ _ _ _ (Arr.ker_le_full _) (Arr.ker_le_full _)]
      abel
    rw [funext e]
    simpa only [add_zero] using (f.full B).add (g.full B)
end ExactD
end
end

theorem Conjectures.Bsd.C04RTheoryImpl_RTheory : (∀ [Conjectures.Bsd.C04RTheoryCompat.SlotTheory] [Conjectures.Bsd.C04RTheoryCompat.SlotAffine], Conjectures.Bsd.RadcomC06Faithful.RTheory) := by
  intro slots affine
  refine ⟨?_⟩
  intro W here P kd
  letI : ExactD.Ops W P := ⟨ExactD.zRF W P, fun f g => ExactD.addRF f g⟩
  exact {
    toKD := kd
    sd := Conjectures.Bsd.C04RTheoryImpl_SlotDegreeRigidity
    balanced := Conjectures.Bsd.C04RTheoryImpl_BalancedSub
    right := Conjectures.Bsd.C04RTheoryImpl_RightNeutral
    pack := ⟨ExactD.pack W P⟩ }
