import Mathlib
import Conjectures.BookProblems.BookProblem492
import Conjectures.BookProblems.BookProblem502

/-!
Simultaneous covering and separation properties of a Dowker space.

We build on our two Goldbach proofs of Problems 492 and 502 of Chapter 27
of Open Problems in Topology II. The statements follow the separate
questions transcribed by The Formal Conjectures Authors, Chapter 27,
under Apache-2.0. This joint strengthening and its proof are original.
The initial layering technique is due to
Z. Balogh, A small Dowker space in ZFC, Proc. Amer. Math. Soc. 124 (1996).
See also David R. MacIver and contributors, Topology by Example, the files
BaloghLayers and BaloghSymmetricDiagonal, both under Apache-2.0.

A label can be given to a coarse owner on a relatively clopen patch.
Coding the cost of the exceptional patches along with the separation masks
leaves a positive common support at every height.
-/

noncomputable section

namespace BothLayers

open Function Set Cardinal MeasureTheory TopologicalSpace
open scoped Classical ENNReal
open BernsteinLayers (μ mass finiteμ Fibers fibersExist Basic basicOpen getBasic Band
  Test Trace Token turn forceBand core shade shadeOpen shadeBound vacant joinTrace
  joinReady joinPass singleSign singleMask)
open ParaLayers (Tag Pt pt_bound sizeTag largeTag infTag codeProd codeMap tiny)

abbrev Small (α : Type) := {S : Set α // S.Countable}

abbrev Setting := (Option Bool × Small Pt) × (ℕ → ℕ)
abbrev Codes := ℝ → Tag → Setting

def Universal (u : Codes) : Prop :=
  ∀ (M : Set Tag), M.Countable → ∀ r : Tag → Setting,
    ∃ b : ℝ, ∀ p ∈ M, u b p = r p

lemma coding : ∃ u, Universal u := by
  have sm : Cardinal.mk (Small Pt) ≤ 𝔠 :=
    (mk_le_of_injective (f := fun s : Small Pt =>
      ((none : Option Prop),s)) (fun _ _ h => congrArg Prod.snd h)).trans
      ParaLayers.setting_bound
  have h : Cardinal.mk Setting ≤ Cardinal.mk ℝ :=
    (codeProd (codeProd tiny sm) (codeMap tiny)).trans_eq mk_real.symm
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h
  let D : Setting := ((none,⟨∅,countable_empty⟩),fun _ => 0)
  let _ : Nonempty Setting := ⟨D⟩
  let toS (x : Setting) : ParaLayers.Setting :=
    (none,⟨{(e x,0)},countable_singleton _⟩)
  have hi : Injective toS := by
    intro x y h
    have h' := congrArg (fun s : ParaLayers.Setting => s.2.val) h
    apply e.injective
    simpa [toS] using h'
  obtain ⟨v,hv⟩ := ParaLayers.universal_exists
  refine ⟨fun b t => invFun toS (v b t),fun M hM r => ?_⟩
  obtain ⟨b,_,hb⟩ := hv M hM (fun t => toS (r t)) ∅ countable_empty
  exact ⟨b,fun t ht => (congrArg (invFun toS) (hb t ht)).trans (leftInverse_invFun hi _)⟩

lemma testIndex : Nonempty (Test ↪ Tag) := by
  let S := BernsteinLayers.Sample
  have hs : Cardinal.mk S ≤ 𝔠 := codeProd mk_real.le (codeProd tiny mk_real.le)
  let f (p : Test) : Set S := {s | BernsteinLayers.readAt p s}
  have hi : Injective f := fun _ _ h =>
    BernsteinLayers.readAt_ext fun s => Set.ext_iff.mp h s
  apply (Cardinal.le_def _ _).mp
  refine (mk_le_of_injective hi).trans ?_
  rw [mk_set, sizeTag]
  exact power_le_power_left two_ne_zero hs

def idx : Test ↪ Tag := Classical.choice testIndex

def cuts (u : Codes) : BernsteinLayers.Instructions :=
  fun b p => ((u b (idx p)).1.1,(u b (idx p)).2 0)

abbrev owners (u : Codes) (b : ℝ) (t : Tag) := (u b t).1.2.val


def rationals : Set ℝ := range (fun r : ℚ => (r : ℝ))

structure Cloth extends Fibers where
  clean : ∀ i n t, t ∈ A i n → t ∉ rationals

lemma clothExists : Nonempty Cloth := by
  obtain ⟨a⟩ := fibersExist
  have hr : rationals.Countable := countable_range _
  have hz : μ rationals = 0 := by
    rw [BernsteinLayers.μ,Measure.restrict_apply hr.measurableSet]
    exact measure_mono_null inter_subset_left (hr.measure_zero volume)
  refine ⟨⟨⟨fun i n => a.A i n \ rationals,?_,?_⟩,fun i n t ht => ht.2⟩⟩
  · exact fun h k => a.separate h.1 k.1
  intro i n S hS hμ
  obtain ⟨t,⟨ht,hn⟩,ha⟩ := a.full i n (S \ rationals) (hS.diff hr.measurableSet)
    (by rwa [measure_sdiff_null hz])
  exact ⟨t,ht,ha,hn⟩

/-- A relatively clopen switch on every fiber, paying only a prescribed loss. -/
structure Patch (V : Set ℝ) (m : ℕ) where
  U : Set ℝ
  F : Set ℝ
  opened : IsOpen U
  closed : IsClosed F
  sub : U ⊆ V
  inside : U ⊆ F
  same : ∀ x ∈ F, x ∉ rationals → x ∈ U
  loss : μ (V \ F) ≤ (2⁻¹ : ℝ≥0∞) ^ m

def patch (V : Set ℝ) (hV : IsOpen V) (m : ℕ) : Patch V m := by
  have hex : Nonempty (Patch V m) := by
    obtain ⟨K,hs,hK,hμ⟩ := hV.measurableSet.exists_isCompact_sdiff_lt
      (μ := μ) (ε := (2⁻¹ : ℝ≥0∞) ^ m) (measure_ne_top μ _) (pow_ne_zero m (ENNReal.inv_ne_zero.mpr (by norm_num)))
    have sub (x : K) :
        ∃ p q : ℚ, x.val ∈ Ioo (p : ℝ) (q : ℝ) ∧ Ioo (p : ℝ) (q : ℝ) ⊆ V := by
      obtain ⟨a,b,hx,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
        (hV.mem_nhds (hs x.2))
      obtain ⟨p,hp,hp'⟩ := exists_rat_btwn hx.1
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hx.2
      exact ⟨p,q,⟨hp',hq⟩,(Ioo_subset_Ioo hp.le hq'.le).trans hsub⟩
    choose p q hmem hsub using sub
    let U (x : K) := Ioo (p x : ℝ) (q x : ℝ)
    let F (x : K) := Icc (p x : ℝ) (q x : ℝ)
    obtain ⟨T,hT⟩ := hK.elim_finite_subcover U (fun _ => isOpen_Ioo)
      (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hmem ⟨x,hx⟩⟩)
    have hUF : (⋃ i ∈ T, U i) ⊆ ⋃ i ∈ T, F i := by
      exact iUnion₂_mono fun _ _ => Ioo_subset_Icc_self
    refine ⟨⟨_,_,isOpen_biUnion (fun _ _ => isOpen_Ioo),
      T.finite_toSet.isClosed_biUnion (f := F) (fun _ _ => isClosed_Icc),
      iUnion₂_subset fun x _ => hsub x,hUF,?_,?_⟩⟩
    · intro x h hx
      obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp h
      refine mem_iUnion₂.mpr ⟨i,hi,lt_of_le_of_ne h.1 ?_,lt_of_le_of_ne h.2 ?_⟩
      · exact fun e => hx ⟨p i,e⟩
      · exact fun e => hx ⟨q i,e.symm⟩
    · exact (measure_mono (sdiff_subset_sdiff_right (hT.trans hUF))).trans hμ.le
  exact Classical.choice hex


abbrev Layer := Pt → Set ℝ
abbrev Cover := Pt → Layer
abbrev Owners := Tag → Pt → ℝ → Set Pt
abbrev Stage := WithTop Tag

def slice (a : Cloth) (x : Pt) := a.A x.1 x.2

lemma family_size : Cardinal.mk Cover ≤ Cardinal.mk Tag := by
  have step {β : Type} (hb : Cardinal.mk β ≤ Cardinal.mk Tag) :
      Cardinal.mk (Pt → β) ≤ Cardinal.mk Tag := by
    rw [mk_arrow, lift_id, lift_id]
    refine (power_le_power_right hb).trans ((power_le_power_left
      (aleph0_pos.trans_le infTag).ne' pt_bound).trans_eq ?_)
    rw [sizeTag, ← Cardinal.power_mul, mul_eq_self aleph0_le_continuum]
  exact step (step (by rw [mk_set, mk_real, sizeTag]))

/-- Each family is tried beyond any prescribed continuum of earlier tags. -/
lemma enumerate :
    ∃ (_ : LinearOrder Tag) (_ : WellFoundedLT Tag) (A : Tag → Cover),
      ∀ (H : Cover) (S : Set Tag), Cardinal.mk S ≤ 𝔠 →
        ∃ t, A t = H ∧ ∀ s ∈ S, s < t := by
  obtain ⟨o,w,ho⟩ := exists_ord_eq_type_lt Tag
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp
    (ParaLayers.prodTag family_size (le_refl (Cardinal.mk Tag)))
  let _ : Nonempty (Cover × Tag) := ⟨fun _ _ => univ,⟨∅⟩⟩
  refine ⟨o,w,fun t => (invFun e t).1,?_⟩
  intro H S hs
  obtain ⟨b,hb⟩ := ParaLayers.evade sizeTag ho S hs (fun i => e (H,i))
    (fun _ _ h => congrArg Prod.snd (e.injective h))
  refine ⟨e (H,b),?_,hb⟩
  exact congrArg Prod.fst (leftInverse_invFun e.injective (H,b))

local instance tagOrder : LinearOrder Tag := enumerate.choose
local instance tagWf : WellFoundedLT Tag := enumerate.choose_spec.choose

def menu : Tag → Cover := enumerate.choose_spec.choose_spec.choose

lemma tries (H : Cover) (S : Set Tag) (hS : Cardinal.mk S ≤ 𝔠) :
    ∃ t, menu t = H ∧ ∀ s ∈ S, s < t :=
  enumerate.choose_spec.choose_spec.choose_spec H S hS

structure Cmd where
  tags : Finset Tag
  ask : Finset (Tag × Pt)
  tr : Trace

def Cmd.nil : Cmd := ⟨∅,∅,vacant⟩

def Cmd.keys (g : Cmd) : Finset Tag :=
  g.tags ∪ g.tr.fs.toFinset.image (fun q => idx q.1)

def Cmd.join (g h : Cmd) : Cmd :=
  ⟨g.tags ∪ h.tags, g.ask ∪ h.ask, joinTrace g.tr h.tr⟩

def ob (R : Owners) (g : Cmd) (x : Pt) (z : ℝ) (y : Pt) (s : ℝ) (t : Tag) :=
  R t y s ⊆ R t x z ∧ ∀ p ∈ R t x z, (t,p) ∈ g.ask → p ∈ R t y s

def pass (u : Codes) (R : Owners) (g : Cmd) (x : Pt) (z : ℝ) (y : Pt) (s : ℝ) :=
  Trace.pass (cuts u) g.tr y.1 s ∧ ∀ t ∈ g.tags, ob R g x z y s t

lemma splitPass {u : Codes} {R : Owners} {g h : Cmd} {x y : Pt} {z s : ℝ}
    (hp : pass u R (g.join h) x z y s) :
    pass u R g x z y s ∧ pass u R h x z y s := by
  obtain ⟨hl,hr⟩ := joinPass hp.1
  exact ⟨⟨hl,fun t ht =>
    let h' := hp.2 t (Finset.mem_union_left _ ht)
    ⟨h'.1,fun p h e => h'.2 p h (Finset.mem_union_left _ e)⟩⟩,
    ⟨hr,fun t ht =>
    let h' := hp.2 t (Finset.mem_union_right _ ht)
    ⟨h'.1,fun p h e => h'.2 p h (Finset.mem_union_right _ e)⟩⟩⟩

def triggers (a : Cloth) (u : Codes) (R : Owners) (g : Cmd)
    (x : Pt) (z : ℝ) (B : Set ℝ) (V : Layer) : Prop :=
  ∀ (y : Pt) (s : ℝ), x.2 = y.2 + 1 → s ∈ slice a y → s ∈ B →
    pass u R g x z y s → s ∈ V y

def always : Cover := fun _ _ => univ

def free (H : Cover) := ∀ i x, IsOpen (H i x)

def region (H : Cover) (P : Set Pt) (x : Pt) : Set ℝ := ⋃ i ∈ P, H i x

lemma regionOpen {H : Cover} (h : free H) (P : Set Pt) (x : Pt) :
    IsOpen (region H P x) := isOpen_biUnion fun i _ => h i x

def before (j : Stage) (g : Cmd) : Prop :=
  ∀ t ∈ g.tags, (t : Stage) < j

def sends (a : Cloth) (u : Codes) (R : Owners) (j : Stage) (V : Layer)
    (x : Pt) (z : ℝ) : Prop :=
  ∃ B : Set ℝ, IsOpen B ∧ z ∈ B ∧ ∃ g : Cmd, before j g ∧
    g.tr.ready B x.1 ∧ triggers a u R g x z B V

def legal (a : Cloth) (u : Codes) (R : Owners) (j : Stage) (H : Cover) : Prop :=
  free H ∧ (∀ x, slice a x ⊆ H x x) ∧
    ∀ i x z, z ∈ slice a x → z ∈ H i x → sends a u R j (H i) x z

lemma legalAlways (a : Cloth) (u : Codes) (R : Owners) (j : Stage) :
    legal a u R j always := by
  refine ⟨fun _ _ => isOpen_univ,fun _ => subset_univ _,fun _ _ _ _ _ => ?_⟩
  exact ⟨univ,isOpen_univ,mem_univ _,Cmd.nil,by simp [before,Cmd.nil],
    by simp [Cmd.nil,Trace.ready,vacant],fun _ _ _ _ _ _ => mem_univ _⟩


structure Geometry where
  a : Cloth
  u : Codes
  R : Owners
  countable : ∀ t x z, (R t x z).Countable
  constant : ∀ t x z, z ∈ slice a x →
    ∃ B : Set ℝ, IsOpen B ∧ z ∈ B ∧ ∀ s ∈ slice a x, s ∈ B → R t x s = R t x z
  covering : ∀ H, legal a u R ⊤ H →
    ∃ t, ∀ x z, z ∈ slice a x → ∃ i ∈ R t x z, z ∈ H i x
  tails : ∀ G : ℕ → Layer,
    (∀ N x z, z ∈ slice a x → z ∈ G N x → sends a u R ⊤ (G N) x z) →
    (∀ N x, N ≤ x.2 → slice a x ⊆ G N x) →
    ∃ x z, z ∈ slice a x ∧ ∀ N, z ∈ G N x


/-! Selection by earlier tags -/

lemma law_transfer {a : Cloth} {u : Codes} {t : Tag} {R S : Owners}
    (he : ∀ r, r < t → R r = S r) (H : Cover) :
    legal a u R t H → legal a u S t H := by
  rintro ⟨ho,hx,hs⟩
  refine ⟨ho,hx,fun i x z hz h => ?_⟩
  obtain ⟨B,hB,hzB,g,hearly,hr,hf⟩ := hs i x z hz h
  refine ⟨B,hB,hzB,g,hearly,hr,?_⟩
  intro y s hn hy hys hp
  refine hf y s hn hy hys ⟨hp.1,?_⟩
  intro r hr
  unfold ob
  rw [he r (WithTop.coe_lt_coe.mp (hearly r hr))]
  exact hp.2 r hr

def admitted (a : Cloth) (u : Codes) (R : Owners) (t : Tag) : Cover :=
  if legal a u R t (menu t) then menu t else always

lemma admittedLegal (a : Cloth) (u : Codes) (R : Owners) (t : Tag) :
    legal a u R t (admitted a u R t) := by
  unfold admitted
  split
  · assumption
  · apply legalAlways

def switch (u : Codes) (t : Tag) (H : Cover) (ho : free H) (x : Pt) :=
  patch _ (regionOpen ho (owners u x.1 t) x) ((u x.1 t).2 (x.2 + 1))

def applySwitch (u : Codes) (t : Tag) (H : Cover) (ho : free H) (x : Pt) (z : ℝ) :=
  if z ∈ (switch u t H ho x).U then owners u x.1 t else {x}

def assign (a : Cloth) (u : Codes) (R : Owners) (t : Tag) :=
  applySwitch u t (admitted a u R t) (admittedLegal a u R t).1

lemma ownersExist (a : Cloth) (u : Codes) :
    ∃ R : Owners, ∀ t, R t = assign a u R t := by
  let step (t : Tag) (f : ∀ s, s < t → Pt → ℝ → Set Pt) :=
    assign a u (fun s => if h : s < t then f s h else fun _ _ => ∅) t
  let R : Owners := wellFounded_lt.fix step
  refine ⟨R,fun t => ?_⟩
  have h : R t = step t (fun s _ => R s) := wellFounded_lt.fix_eq step t
  rw [h]
  let S : Owners := fun s => if _ : s < t then R s else fun _ _ => ∅
  change assign a u S t = _
  have hs : ∀ s, s < t → S s = R s := by
    intro s h
    simp [S,h]
  have he : admitted a u S t = admitted a u R t := by
    have iffOK : legal a u S t (menu t) ↔ legal a u R t (menu t) :=
      ⟨law_transfer hs _,law_transfer (fun s h => (hs s h).symm) _⟩
    simp only [admitted,iffOK]
  exact (show ∀ (H K : Cover) (ho : free H) (hk : free K), H = K →
    applySwitch u t H ho = applySwitch u t K hk from
      fun _ _ _ _ e => by subst_vars; rfl) _ _ _ _ he

structure Data where
  a : Cloth
  u : Codes
  R : Owners
  good : Universal u
  eqn : ∀ t, R t = assign a u R t

variable (d : Data)

def Data.H := admitted d.a d.u d.R

lemma Data.valid (t : Tag) : legal d.a d.u d.R t (d.H t) := admittedLegal _ _ _ _

def Data.patchAt (t : Tag) (x : Pt) := switch d.u t (d.H t) (d.valid t).1 x

def Data.leak (t : Tag) (x : Pt) :=
  region (d.H t) (owners d.u x.1 t) x \ (d.patchAt t x).F

lemma Data.switchAt (t : Tag) (x : Pt) (z : ℝ) :
    d.R t x z = if z ∈ (d.patchAt t x).U then owners d.u x.1 t else {x} :=
  congrFun (congrFun (d.eqn t) x) z

lemma Data.countable (t : Tag) (x : Pt) (z : ℝ) : (d.R t x z).Countable := by
  rw [d.switchAt]
  split
  · exact (d.u x.1 t).1.2.property
  · exact countable_singleton _

lemma Data.witness (t : Tag) (x : Pt) (z : ℝ) (hz : z ∈ slice d.a x) :
    ∃ i ∈ d.R t x z, z ∈ d.H t i x := by
  rw [d.switchAt]
  split
  · next h =>
    obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp ((d.patchAt t x).sub h)
    exact ⟨i,hi,he⟩
  · exact ⟨x,mem_singleton _,(d.valid t).2.1 x hz⟩

lemma Data.constant (t : Tag) (x : Pt) (z : ℝ) (hz : z ∈ slice d.a x) :
    ∃ B : Set ℝ, IsOpen B ∧ z ∈ B ∧
      ∀ s ∈ slice d.a x, s ∈ B → d.R t x s = d.R t x z := by
  let p := d.patchAt t x
  by_cases h : z ∈ p.U
  · refine ⟨p.U,p.opened,h,fun s _ hs => ?_⟩
    rw [d.switchAt,d.switchAt,ite_eq_left h,ite_eq_left hs]
  · refine ⟨p.Fᶜ,p.closed.isOpen_compl,
      fun he => h (p.same _ he (d.a.clean _ _ _ hz)),fun s _ hs => ?_⟩
    rw [d.switchAt,d.switchAt,ite_eq_right h,ite_eq_right (fun he => hs (p.inside he))]

lemma Data.take (t : Tag) (x : Pt) (z : ℝ) (hz : z ∈ slice d.a x)
    (h : z ∉ d.leak t x)
    (hw : ∃ i ∈ owners d.u x.1 t, z ∈ d.H t i x) :
    d.R t x z = owners d.u x.1 t := by
  rw [d.switchAt]
  apply ite_eq_left
  apply (d.patchAt t x).same _ _ (d.a.clean _ _ _ hz)
  by_contra hf
  obtain ⟨i,hi,he⟩ := hw
  exact h ⟨mem_iUnion₂.mpr ⟨i,hi,he⟩,hf⟩


lemma Data.covering (H : Cover) (h : legal d.a d.u d.R ⊤ H) :
    ∃ t, ∀ x z, z ∈ slice d.a x → ∃ i ∈ d.R t x z, z ∈ H i x := by
  let I := {p : Pt × Pt × ℝ // p.2.2 ∈ slice d.a p.2.1 ∧ p.2.2 ∈ H p.1 p.2.1}
  have steps (p : I) :
      sends d.a d.u d.R ⊤ (H p.val.1) p.val.2.1 p.val.2.2 :=
    h.2.2 _ _ _ p.2.1 p.2.2
  unfold sends at steps
  choose B ho hz g hg hr ht using steps
  have hI : Cardinal.mk I ≤ 𝔠 :=
    (mk_le_of_injective (f := fun p : I => p.val) Subtype.val_injective).trans
      (codeProd pt_bound (codeProd pt_bound mk_real.le))
  let S := ⋃ p : I, ((g p).tags : Set Tag)
  have small : Cardinal.mk S ≤ 𝔠 := by
    refine (mk_iUnion_le _).trans ((mul_le_mul' hI ?_).trans_eq
      (mul_eq_self aleph0_le_continuum))
    exact ciSup_le' fun _ => tiny
  obtain ⟨t,he,hb⟩ := tries H S small
  have valid : legal d.a d.u d.R t H := by
    refine ⟨h.1,h.2.1,?_⟩
    intro i x z hx hv
    let p : I := ⟨(i,x,z),hx,hv⟩
    exact ⟨B p,ho p,hz p,g p,fun r h =>
      WithTop.coe_lt_coe.mpr (hb r (mem_iUnion.mpr ⟨p,h⟩)),hr p,ht p⟩
  have e : d.H t = H := by
    unfold Data.H admitted
    rw [he,ite_eq_left valid]
  refine ⟨t,?_⟩
  rw [← e]
  exact d.witness t


/-! Finitely many lower requirements can be prepared on one neighborhood.
At an extra tag, arriving with the right proposal is enough as soon as the
strictly earlier requirements have been honored. -/

def prefixPass (d : Data) (g : Cmd) (x : Pt) (z : ℝ) (y : Pt) (s : ℝ) (t : Tag) :=
  Trace.pass (cuts d.u) g.tr y.1 s ∧
    ∀ r ∈ g.tags, r < t → ob d.R g x z y s r

lemma prefixBoth {g h : Cmd} {x y : Pt} {z s : ℝ} {t : Tag}
    (hp : prefixPass d (g.join h) x z y s t) :
    prefixPass d g x z y s t ∧ prefixPass d h x z y s t := by
  obtain ⟨hl,hr⟩ := joinPass hp.1
  exact ⟨⟨hl,fun r ht lt =>
    let h' := hp.2 r (Finset.mem_union_left _ ht) lt
    ⟨h'.1,fun p h e => h'.2 p h (Finset.mem_union_left _ e)⟩⟩,
    ⟨hr,fun r ht lt =>
    let h' := hp.2 r (Finset.mem_union_right _ ht) lt
    ⟨h'.1,fun p h e => h'.2 p h (Finset.mem_union_right _ e)⟩⟩⟩

def guardAt (g : Cmd) (x : Pt) (z : ℝ) (B : Set ℝ) (t : Tag) : Prop :=
  (∀ s ∈ slice d.a x, s ∈ B → d.R t x s = d.R t x z) ∧
    ∀ y : Pt, ∀ s ∈ slice d.a y, s ∈ B → x.2 = y.2 + 1 →
      s ∉ d.leak t y → owners d.u y.1 t = d.R t x z →
      prefixPass d g x z y s t → d.R t y s = d.R t x z

lemma guardLift {g h : Cmd} {x : Pt} {z : ℝ} {B C : Set ℝ} {t : Tag}
    (ha : guardAt d g x z B t) (hs : C ⊆ B)
    (hp : ∀ y s, prefixPass d h x z y s t → prefixPass d g x z y s t) :
    guardAt d h x z C t :=
  ⟨fun _ h e => ha.1 _ h (hs e), fun y s h e l hl he p =>
    ha.2 y s h (hs e) l hl he (hp y s p)⟩

def safe (j : Stage) (x : Pt) (z : ℝ) (L : Finset Tag)
    (B : Set ℝ) (g : Cmd) : Prop :=
  IsOpen B ∧ z ∈ B ∧ before j g ∧ g.tr.ready B x.1 ∧
    ∀ t, t ∈ g.tags ∨ t ∈ L → guardAt d g x z B t

lemma safeBoth {j : Stage} {x : Pt} {z : ℝ} {L M : Finset Tag}
    {B C : Set ℝ} {g h : Cmd} (ha : safe d j x z L B g)
    (hb : safe d j x z M C h) :
    safe d j x z (L ∪ M) (B ∩ C) (g.join h) := by
  obtain ⟨ho,hz,hj,hr,hs⟩ := ha
  obtain ⟨ho',hz',hj',hr',hs'⟩ := hb
  refine ⟨ho.inter ho',⟨hz,hz'⟩,fun t h => (Finset.mem_union.mp h).elim
    (hj t) (hj' t),joinReady hr hr',?_⟩
  intro t ht
  have left (ha : t ∈ g.tags ∨ t ∈ L) :=
    guardLift d (h := g.join h) (hs t ha) (inter_subset_left (t := C))
      (fun _ _ hp => (prefixBoth d hp).1)
  have right (hr : t ∈ h.tags ∨ t ∈ M) :=
    guardLift d (h := g.join h) (hs' t hr) (inter_subset_right (s := B))
      (fun _ _ hp => (prefixBoth d hp).2)
  rcases ht with ht|ht
  · exact (Finset.mem_union.mp ht).elim
      (fun h => left (Or.inl h)) (fun h => right (Or.inl h))
  · exact (Finset.mem_union.mp ht).elim
      (fun h => left (Or.inr h)) (fun h => right (Or.inr h))

lemma prepare (j : Stage) (x : Pt) (z : ℝ) (hz : z ∈ slice d.a x)
    (V : Layer) (hs : sends d.a d.u d.R j V x z) :
    ∃ B g, safe d j x z ∅ B g ∧ triggers d.a d.u d.R g x z B V := by
  induction j using WellFoundedLT.induction generalizing V with
  | ind j ih =>
    obtain ⟨B,hB,hzB,f,hf,hready,htr⟩ := hs
    have one (t : Tag) (ht : t ∈ f.tags) :
        ∃ C g, safe d j x z {t} C g := by
      obtain ⟨i,hi,hv⟩ := d.witness t x z hz
      obtain ⟨C,g,⟨ho,hc,hb,hr,hg⟩,hq⟩ :=
        ih t (hf t ht) _ ((d.valid t).2.2 i x z hz hv)
      obtain ⟨D,hd,hzD,hconst⟩ := d.constant t x z hz
      refine ⟨C ∩ D,g,ho.inter hd,⟨hc,hzD⟩,fun s h => (hb s h).trans (hf t ht),
        fun q h => inter_subset_left.trans (hr q h),?_⟩
      rintro s (h|h)
      · exact guardLift d (hg s (Or.inl h)) inter_subset_left fun _ _ h => h
      · obtain rfl := (Finset.mem_singleton.mp h).symm
        refine ⟨fun s h h' => hconst s h h'.2,?_⟩
        intro y s hy he hn hl hp hh
        refine (d.take t y s hy hl ⟨i,hp.ge hi,?_⟩).trans hp
        exact hq _ _ hn hy he.1 ⟨hh.1,fun r h => hh.2 r h (WithTop.coe_lt_coe.mp (hb r h))⟩
    have all (L : Finset Tag) (hL : L ⊆ f.tags) :
        ∃ C g, safe d j x z L C g := by
      induction L using Finset.induction_on with
      | empty =>
        refine ⟨univ,Cmd.nil,isOpen_univ,mem_univ _,?_,?_,?_⟩ <;>
          simp [before,Cmd.nil,Trace.ready,vacant]
      | @insert t L ht ih' =>
        obtain ⟨C,g,hg⟩ := one t (hL (Finset.mem_insert_self _ _))
        obtain ⟨D,k,hk⟩ := ih' (fun _ h => hL (Finset.mem_insert_of_mem h))
        exact ⟨C ∩ D,g.join k,by simpa only [Finset.singleton_union] using safeBoth d hg hk⟩
    obtain ⟨C,g,ho,hc,hb,hr,hg⟩ := all f.tags (fun _ h => h)
    refine ⟨B ∩ C,f.join g,⟨hB.inter ho,⟨hzB,hc⟩,
      fun t h => (Finset.mem_union.mp h).elim (hf t) (hb t),joinReady hready hr,?_⟩,?_⟩
    · intro t ht
      have h := (Finset.mem_union.mp (ht.resolve_right (Finset.notMem_empty _))).symm
      exact guardLift d (hg t h) inter_subset_right (fun _ _ h => (prefixBoth d h).2)
    · exact fun y s hn hy he hp => htr y s hn hy he.1 (splitPass hp).1


/-! Each upper expression only needs one representative per basic interval.
A slot stores a label witnessing local constancy on that interval. -/

structure Work extends Data where
  G : ℕ → Layer
  send : ∀ N x z, z ∈ slice a x → z ∈ G N x → sends a u R ⊤ (G N) x z

variable (w : Work)

abbrev Pattern := ℕ × ℕ × Basic
abbrev upper (k : Pattern) (b : ℝ) : Pt := (b,k.2.1 + 1)

def Work.goal (j : Stage) (k : Pattern) (b : ℝ) : Layer :=
  WithTop.recTopCoe (w.G k.1) (fun t => w.H t (upper k b)) j

def Work.accept (j : Stage) (k : Pattern) (b z : ℝ) (g : Cmd) :=
  z ∈ slice w.a (upper k b) ∧ safe w.toData j (upper k b) z ∅ k.2.2 g ∧
  triggers w.a w.u w.R g (upper k b) z k.2.2 (w.goal j k b)

def Work.active (j : Stage) (k : Pattern) (b : ℝ) :=
  ∃ p : ℝ × Cmd, w.accept j k b p.1 p.2

def Work.slot (j : Stage) (k : Pattern) (b : ℝ) : ℝ × Cmd :=
  if h : w.active j k b then h.choose else (0,Cmd.nil)

def Work.cmd (j : Stage) (k : Pattern) (b : ℝ) := (w.slot j k b).2

def Work.ov (j : Stage) (k : Pattern) (b : ℝ) (t : Tag) :=
  w.R t (upper k b) (w.slot j k b).1

lemma Work.cmdSpec {j : Stage} {k : Pattern} {b : ℝ} (h : w.active j k b) :
    w.accept j k b (w.slot j k b).1 (w.cmd j k b) := by
  unfold Work.cmd Work.slot
  rw [dite_eq_left h]
  exact h.choose_spec

lemma Work.activate (j : Stage) (N n : ℕ) (b z : ℝ) (hz : z ∈ w.a.A b (n+1))
    (ht : j = ⊤ → z ∈ w.G N (b,n+1)) :
    ∃ B : Basic, z ∈ (B : Set ℝ) ∧ w.active j (N,n,B) b := by
  let x : Pt := (b,n+1)
  let V : Layer := WithTop.recTopCoe (w.G N) (fun t => w.H t x) j
  have hp : sends w.a w.u w.R j V x z := by
    unfold V
    induction j using WithTop.recTopCoe with
    | top => exact w.send N x z hz (ht rfl)
    | coe t => exact (w.valid t).2.2 x x z hz ((w.valid t).2.1 x hz)
  obtain ⟨C,g,⟨ho,hzC,hb,hr,hg⟩,hq⟩ := prepare w.toData j x z hz V hp
  obtain ⟨B,hzB,hBC⟩ := getBasic ho hzC
  refine ⟨B,hzB,⟨z,g⟩,hz,⟨basicOpen _,hzB,hb,fun q h => hBC.trans (hr q h),?_⟩,?_⟩
  · exact fun t h => guardLift w.toData (hg t h) hBC fun _ _ hp => hp
  · exact fun y s h h' e p => hq y s h h' (hBC e) p

def Work.demand (j : Stage) (k : Pattern) (b : ℝ) (t : Tag) : Finset Pt :=
  ((w.cmd j k b).ask.image Prod.snd).filter
    (fun y => y ∈ w.ov j k b t ∧ (t,y) ∈ (w.cmd j k b).ask)

def flag (g : Cmd) (t : Tag) (v : Bool) : Prop :=
  ∃ p : Test, idx p = t ∧ (p,v) ∈ g.tr.sign

def signature (S : Finset Tag) (g : Cmd) (r : (↥S) × Bool) : Prop :=
  flag g r.1.val r.2

lemma colorExists (S : Finset Tag) : ∃ f : Cmd → ℕ, ∀ g h,
    f g = f h → signature S g = signature S h := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat ((↥S) × Bool → Prop)
  exact ⟨fun g => e (signature S g),fun _ _ h => he h⟩

def color (S : Finset Tag) := (colorExists S).choose

/-! The finite reservation game of Problem 502, extended to patterns. -/

structure Query where
  job : Stage
  n : Pattern
  roots : Finset Tag
  allowed : Set ℝ
  fixed : Finset Tag

structure Gift where
  tags : Finset Tag
  points : Finset Pt

def quiet : Gift := ⟨∅,∅⟩

abbrev Threat := Stage → Small Tag
abbrev Limit := Tag → Small Pt
abbrev Strategy := Threat → Limit → Stage → Gift

def Query.active (q : Query) (s : Stage) : Prop :=
  s = q.job ∨ ∃ t ∈ q.roots, (t : Stage) = s

def Query.ordered (q : Query) : Prop :=
  ∀ t ∈ q.roots, (t : Stage) < q.job

def Causal (q : Query) (f : Strategy) : Prop :=
  ∀ s, q.active s → ∀ Z L Z' L',
    (∀ r ≤ s, Z r = Z' r) → (∀ t : Tag, (t : Stage) < s → L t = L' t) →
      f Z L s = f Z' L' s

def success (q : Query) (L : Limit) (g : Stage → Gift) (a : ℝ) : Prop :=
  a ∈ q.allowed ∧ upper q.n a ∈ (g q.job).points ∧
    (∀ p ∈ (w.cmd q.job q.n a).keys, p ∈ q.fixed ∨ ∃ s, q.active s ∧ p ∈ (g s).tags) ∧
    ∀ t ∈ q.roots, (L t).val ⊆ w.ov q.job q.n a t ∧
      w.demand q.job q.n a t ⊆ (g t).points

def Wins (q : Query) : Prop :=
  ∃ f : Strategy, Causal q f ∧ ∀ Z L,
    (∀ s, q.active s → ∀ t ∈ (f Z L s).tags, t ∉ (Z s).val) ∧
    ∃ a, success w q L (f Z L) a

def restrictQuery (q : Query) (t : Tag) (A : Gift) (L : Small Pt) : Query where
  job := q.job
  n := q.n
  roots := q.roots.erase t
  allowed := {a ∈ q.allowed | L.val ⊆ w.ov q.job q.n a t ∧
    w.demand q.job q.n a t ⊆ A.points}
  fixed := q.fixed ∪ A.tags

def terminalMove (q : Query) (Z : Small Tag) : Prop :=
  ∃ a ∈ q.allowed, ∀ p ∈ (w.cmd q.job q.n a).keys, p ∈ Z.val → p ∈ q.fixed

def firstMove (q : Query) (t : Tag) (Z : Small Tag) : Prop :=
  ∃ A : Gift, (∀ e ∈ A.tags, e ∉ Z.val) ∧
    ∀ B : Small Pt, Wins w (restrictQuery w q t A B)

lemma terminalWins (q : Query) (he : q.roots = ∅)
    (h : ∀ Z, terminalMove w q Z) : Wins w q := by
  unfold terminalMove at h
  choose a ha hz using h
  let g (Z : Small Tag) : Gift :=
    ⟨(w.cmd q.job q.n (a Z)).keys \ q.fixed,{upper q.n (a Z)}⟩
  let f : Strategy := fun Z _ s => g (Z s)
  refine ⟨f,?_,?_⟩
  · intro s _ Z L Y K hZ _
    exact congrArg g (hZ s le_rfl)
  intro Z L
  refine ⟨?_,a (Z q.job),ha _,Finset.mem_singleton_self _,?_,?_⟩
  · intro s _ e he' hZ
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp he'
    exact hn (hz _ e hm hZ)
  · intro p hp
    by_cases hq : p ∈ q.fixed
    · exact Or.inl hq
    · exact Or.inr ⟨q.job,Or.inl rfl,Finset.mem_sdiff.mpr ⟨hp,hq⟩⟩
  · simp [he]

lemma firstWins (q : Query) (ho : q.ordered) (t : Tag) (ht : t ∈ q.roots)
    (hmin : ∀ s ∈ q.roots, t ≤ s)
    (h : ∀ Z, firstMove w q t Z) : Wins w q := by
  unfold firstMove at h
  choose A ha hA using h
  let q' (Z : Small Tag) (L : Small Pt) := restrictQuery w q t (A Z) L
  have hwin (Z : Small Tag) (L : Small Pt) : Wins w (q' Z L) := hA Z L
  unfold Wins at hwin
  choose f hf hpass using hwin
  let g : Strategy := fun Z L s =>
    if s = (t : Stage) then A (Z t) else f (Z t) (L t) Z L s
  have ht' : q.active t := Or.inr ⟨t,ht,rfl⟩
  have older {s : Stage} (hs : q.active s) (hn : s ≠ t) : (t : Stage) < s := by
    rcases hs with rfl|⟨r,hr,rfl⟩
    · exact ho _ ht
    · exact lt_of_le_of_ne (WithTop.coe_le_coe.mpr (hmin _ hr)) (Ne.symm hn)
  have active {s : Stage} (hs : q.active s) (hn : s ≠ t)
      (Z : Small Tag) (L : Small Pt) : (q' Z L).active s := by
    rcases hs with e|⟨r,hr,rfl⟩
    · exact Or.inl e
    · exact Or.inr ⟨r,Finset.mem_erase.mpr
        ⟨fun e => hn (congrArg (fun p : Tag => (p : Stage)) e),hr⟩,rfl⟩
  have old {s : Stage} {Z : Small Tag} {L : Small Pt} (hs : (q' Z L).active s) :
      q.active s ∧ s ≠ t := by
    rcases hs with e|⟨r,hr,rfl⟩
    · exact ⟨Or.inl e,e ▸ (ho _ ht).ne'⟩
    · obtain ⟨hn,hr⟩ := Finset.mem_erase.mp hr
      exact ⟨Or.inr ⟨r,hr,rfl⟩,fun e => hn (WithTop.coe_eq_coe.mp e)⟩
  refine ⟨g,?_,?_⟩
  · intro s hs Z L Y K hz hl
    by_cases e : s = (t : Stage)
    · subst s
      simp only [g,ite_true,hz t le_rfl]
    · have lt := older hs e
      simp only [g,ite_eq_right e,hz t lt.le,hl t lt]
      exact hf _ _ s (active hs e _ _) Z L Y K hz hl
  intro Z L
  obtain ⟨hz,a,⟨ham,hsub,hneed⟩,howner,hcover,hdem⟩ := hpass (Z t) (L t) Z L
  refine ⟨?_,a,ham,?_,?_,?_⟩
  · intro s hs
    by_cases e : s = (t : Stage)
    · subst s
      simpa only [g,ite_true] using ha (Z t)
    · simpa only [g,ite_eq_right e] using hz s (active hs e _ _)
  · simpa only [g,ite_eq_right (ho _ ht).ne',q',restrictQuery] using howner
  · intro p hp
    rcases hcover p hp with hp'|⟨s,hs,he⟩
    · rcases Finset.mem_union.mp hp' with hq|hq
      · exact Or.inl hq
      · exact Or.inr ⟨t,ht',by simpa only [g,ite_true] using hq⟩
    · exact Or.inr ⟨s,(old hs).1,by simpa only [g,ite_eq_right (old hs).2] using he⟩
  · intro r hr
    by_cases e : r = t
    · subst r
      exact ⟨hsub,by simpa only [g,ite_true] using hneed⟩
    have ne : (r : Stage) ≠ t := fun he => e (WithTop.coe_eq_coe.mp he)
    simpa only [g,ite_eq_right ne,q',restrictQuery] using
      hdem r (Finset.mem_erase.mpr ⟨e,hr⟩)

/-! Countable closure of the parameters

A query about a given finite list can be tested using one countable
obstruction. We close the ground set under such obstructions. Later
sets also include the points promised at earlier stages.
-/

abbrev Atom := Tag ⊕ Pt
abbrev Pool := Set Atom

def tags (M : Pool) : Set Tag := Sum.inl ⁻¹' M
def points (M : Pool) : Set Pt := Sum.inr ⁻¹' M

def stages (M : Pool) : Set Stage :=
  insert ⊤ ((fun t : Tag => (t : Stage)) '' tags M)

lemma tagCount {M : Pool} (h : M.Countable) : (tags M).Countable :=
  h.preimage Sum.inl_injective

lemma pointCount {M : Pool} (h : M.Countable) : (points M).Countable :=
  h.preimage Sum.inr_injective

lemma stageCount {M : Pool} (h : M.Countable) : (stages M).Countable :=
  ((tagCount h).image _).insert _

lemma stageKey {M : Pool} {t : Tag} : (t : Stage) ∈ stages M ↔ t ∈ tags M := by
  simp [stages]

lemma stageMono {M N : Pool} (h : M ⊆ N) : stages M ⊆ stages N := by
  exact insert_subset_insert (image_mono (preimage_mono h))

def inside (M : Pool) (q : Query) : Prop :=
  q.job ∈ stages M ∧ (∀ t ∈ q.roots, t ∈ tags M) ∧
    (∀ t ∈ q.fixed, t ∈ tags M) ∧ Tag.mk q.allowed ∈ tags M

def supplied (M : Pool) (g : Gift) : Prop :=
  (∀ t ∈ g.tags, t ∈ tags M) ∧ (∀ p ∈ g.points, p ∈ points M)

lemma finiteOptions {α : Type} {M : Set α} (h : M.Countable) :
    {F : Finset α | ∀ a ∈ F, a ∈ M}.Countable := by
  refine ((countable_ofPred_finite_subset h).preimage
    (f := fun F : Finset α => (F : Set α)) Finset.coe_injective).mono ?_
  exact fun F hF => ⟨F.finite_toSet,fun _ h => hF _ h⟩

lemma insideCount {M : Pool} (h : M.Countable) : {q | inside M q}.Countable := by
  let f (q : Query) := (q.job,q.n,q.roots,q.fixed,Tag.mk q.allowed)
  have hi : Injective f := by
    rintro ⟨j,n,r,a,p⟩ ⟨j',n',r',a',p'⟩ he
    simp only [f,Prod.mk.injEq,Tag.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
    rfl
  have hT := tagCount h
  refine (((stageCount h).prod ((countable_univ : (univ : Set Pattern).Countable).prod
    ((finiteOptions hT).prod ((finiteOptions hT).prod hT)))).preimage hi).mono ?_
  exact fun _ hq => ⟨hq.1,mem_univ _,hq.2⟩

lemma suppliedCount {M : Pool} (h : M.Countable) : {g | supplied M g}.Countable := by
  let f (g : Gift) := (g.tags,g.points)
  have hi : Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    simpa [f] using e
  exact (((finiteOptions (tagCount h)).prod
    (finiteOptions (pointCount h))).preimage hi)

def initialSet (j : Stage) (n : Pattern) (c : ℕ) (H S : Finset Tag) : Set ℝ :=
  {a | w.active j n a ∧ color S (w.cmd j n a) = c ∧
    ∀ t ∈ S, t ∈ (w.cmd j n a).tags → t ∈ H}

instance smallInhabited {α : Type} : Inhabited (Small α) := ⟨⟨∅,countable_empty⟩⟩

def challenge {α : Type} (p : Small α → Prop) : Small α :=
  if h : ∃ z, ¬ p z then h.choose else default

lemma challenge_suffices {α : Type} (p : Small α → Prop) (h : p (challenge p)) :
    ∀ z, p z := by
  by_contra! hn
  unfold challenge at h
  rw [dite_eq_left hn] at h
  exact hn.choose_spec h

def advance (q : Query) (t : Tag) (A : Gift) (L : Small Pt) :=
  Wins w (restrictQuery w q t A L)

abbrev Ticket := Query × Tag × Gift × ℕ

def permitted (M : Pool) (r : Ticket) : Prop :=
  inside M r.1 ∧ r.2.1 ∈ tags M ∧ supplied M r.2.2.1

def output (r : Ticket) : Pool :=
  let q := r.1
  let t := r.2.1
  let G := r.2.2.1
  let c := r.2.2.2
  let L := challenge (advance w q t G)
  {Sum.inl ⟨initialSet w q.job q.n c q.roots q.fixed⟩,
   Sum.inl ⟨(restrictQuery w q t G L).allowed⟩} ∪
    Sum.inl '' (challenge (terminalMove w q)).val ∪
    Sum.inl '' (challenge (firstMove w q t)).val ∪ Sum.inr '' L.val

def ClosedPool (M : Pool) : Prop :=
  ∀ r : Ticket, permitted M r → output w r ⊆ M

def enrich (M : Pool) : Pool :=
  M ∪ ⋃ r ∈ {r | permitted M r}, output w r

lemma enrichCount {M : Pool} (h : M.Countable) : (enrich w M).Countable := by
  have ht : {r | permitted M r}.Countable :=
    by
      have hd := (insideCount h).prod ((tagCount h).prod ((suppliedCount h).prod
        (countable_univ : (univ : Set ℕ).Countable)))
      apply Set.Countable.mono _ hd
      exact fun r hr => ⟨hr.1,hr.2.1,hr.2.2,mem_univ _⟩
  refine h.union (ht.biUnion fun r _ => ?_)
  exact ((((countable_singleton _).insert _).union
    ((challenge (terminalMove w r.1)).property.image _)).union
      ((challenge (firstMove w r.1 r.2.1)).property.image _)).union
        ((challenge (advance w r.1 r.2.1 r.2.2.1)).property.image _)

lemma permitMono {M N : Pool} {r : Ticket} (h : M ⊆ N) (hr : permitted M r) :
    permitted N r :=
  ⟨⟨stageMono h hr.1.1,fun _ he => h (hr.1.2.1 _ he),
      fun _ he => h (hr.1.2.2.1 _ he),h hr.1.2.2.2⟩,
    h hr.2.1,fun _ he => h (hr.2.2.1 _ he),fun _ he => h (hr.2.2.2 _ he)⟩

lemma enrichMono : Monotone (enrich w) := by
  intro M N h
  rintro x (hx|hx)
  · exact Or.inl (h hx)
  obtain ⟨r,hr,hx⟩ := mem_iUnion₂.mp hx
  exact Or.inr (mem_iUnion₂.mpr ⟨r,permitMono h hr,hx⟩)

def hull (M : Pool) := ⋃ n : ℕ, (enrich w)^[n] M

lemma subHull (M : Pool) : M ⊆ hull w M :=
  fun _ h => mem_iUnion.mpr ⟨0,h⟩

lemma monoHull : Monotone (hull w) :=
  fun _ _ h => iUnion_mono fun n => ((enrichMono w).iterate n) h

lemma countHull {M : Pool} (h : M.Countable) : (hull w M).Countable := by
  apply countable_iUnion
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [iterate_succ_apply']
    exact enrichCount w ih

lemma closedHull (M : Pool) : ClosedPool w (hull w M) := by
  let L (n : ℕ) := (enrich w)^[n] M
  have hL : Monotone L := monotone_nat_of_le_succ fun n => by
    unfold L
    rw [iterate_succ_apply']
    exact subset_union_left
  intro r hr
  have hf : ∃ S : Pool, S.Finite ∧ S ⊆ hull w M ∧ permitted S r := by
    let q := r.1
    let A := r.2.2.1
    obtain ⟨U,hu,hs,hj⟩ : ∃ U : Pool, U.Finite ∧ U ⊆ hull w M ∧ q.job ∈ stages U := by
      rcases hr.1.1 with hj|⟨t,ht,hj⟩
      · exact ⟨∅,finite_empty,empty_subset _,Or.inl hj⟩
      · exact ⟨{Sum.inl t},finite_singleton _,singleton_subset_iff.mpr ht,
          Or.inr ⟨t,mem_singleton _,hj⟩⟩
    let V := ({Tag.mk q.allowed,r.2.1} : Set Tag) ∪ ↑q.roots ∪ ↑q.fixed ∪ ↑A.tags
    let S := U ∪ Sum.inl '' V ∪ Sum.inr '' (A.points : Set Pt)
    have hv : V.Finite := (((finite_singleton _).insert _).union q.roots.finite_toSet
      |>.union q.fixed.finite_toSet).union A.tags.finite_toSet
    refine ⟨S,(hu.union (hv.image _)).union (A.points.finite_toSet.image _),?_,?_⟩
    · rintro _ ((h|⟨t,ht,rfl⟩)|⟨p,hp,rfl⟩)
      · exact hs h
      · rcases ht with ((((e|e)|h)|h)|h)
        · exact e ▸ hr.1.2.2.2
        · have he : t = r.2.1 := e
          exact he.symm ▸ hr.2.1
        · exact hr.1.2.1 t h
        · exact hr.1.2.2.1 t h
        · exact hr.2.2.1 t h
      · exact hr.2.2.2 p hp
    · have ui : U ⊆ S := fun _ h => Or.inl (Or.inl h)
      have vi : V ⊆ tags S :=
        fun t h => Or.inl (Or.inr (mem_image_of_mem Sum.inl h))
      exact ⟨⟨stageMono ui hj,fun _ h => vi (Or.inl (Or.inl (Or.inr h))),
        fun _ h => vi (Or.inl (Or.inr h)),vi (by simp [V,q])⟩,vi (by simp [V]),
        fun _ h => vi (Or.inr h),fun _ h => Or.inr (mem_image_of_mem Sum.inr h)⟩
  obtain ⟨S,hS,hs,hp⟩ := hf
  obtain ⟨I,hI,hi⟩ := finite_subset_iUnion hS (show S ⊆ ⋃ n, L n from hs)
  obtain ⟨N,hN⟩ := hI.bddAbove
  have hsub : S ⊆ L N := by
    intro x hx
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp (hi hx)
    exact hL (hN hj) hx
  intro x hx
  apply mem_iUnion.mpr
  refine ⟨N+1,?_⟩
  rw [iterate_succ_apply']
  exact Or.inr (mem_iUnion₂.mpr ⟨r,permitMono hsub hp,hx⟩)

lemma ClosedPool.terminal {M : Pool} (h : ClosedPool w M)
    {q : Query} (hq : inside M q) :
    (challenge (terminalMove w q)).val ⊆ tags M := by
  let r : Ticket := (q,⟨q.allowed⟩,quiet,0)
  have hr : permitted M r := ⟨hq,hq.2.2.2,by simp [r,quiet,supplied]⟩
  exact fun _ hx => h r hr (Or.inl (Or.inl (Or.inr (mem_image_of_mem _ hx))))

lemma ClosedPool.first {M : Pool} (h : ClosedPool w M)
    {q : Query} (hq : inside M q) {t : Tag} (ht : t ∈ tags M) :
    (challenge (firstMove w q t)).val ⊆ tags M := by
  let r : Ticket := (q,t,quiet,0)
  have hr : permitted M r := ⟨hq,ht,by simp [r,quiet,supplied]⟩
  exact fun _ hx => h r hr (Or.inl (Or.inr (mem_image_of_mem _ hx)))

lemma ClosedPool.move {M : Pool} (hc : ClosedPool w M)
    {q : Query} (hq : inside M q) {t : Tag} (ht : t ∈ tags M)
    {A : Gift} (ha : supplied M A) :
    (challenge (advance w q t A)).val ⊆ points M ∧
    inside M (restrictQuery w q t A (challenge (advance w q t A))) := by
  let r : Ticket := (q,t,A,0)
  have hr : permitted M r := ⟨hq,ht,ha⟩
  refine ⟨fun _ hx => hc r hr (Or.inr (mem_image_of_mem _ hx)),hq.1,?_,?_,?_⟩
  · exact fun s hs => hq.2.1 _ (Finset.mem_erase.mp hs).2
  · exact fun s hs => (Finset.mem_union.mp hs).elim (hq.2.2.1 s) (ha.1 s)
  · exact hc r hr (Or.inl (Or.inl (Or.inl (Or.inr (mem_singleton _)))))

/-- Increasing countable pools.  The pool at a tag may be much larger
than the ground pool, allowing all earlier promises to be kept. -/
structure Tower (w : Work) (M : Pool) where
  atTag : Tag → Pool
  mono : Monotone atTag
  base : ∀ t, M ⊆ atTag t
  small : ∀ t, (atTag t).Countable
  closed : ∀ t, ClosedPool w (atTag t)

variable {M : Pool}

lemma inside_mono {N : Pool} (h : M ⊆ N) {q : Query} (hq : inside M q) :
    inside N q :=
  ⟨stageMono h hq.1,fun _ hs => h (hq.2.1 _ hs),
    fun _ hs => h (hq.2.2.1 _ hs),h hq.2.2.2⟩

/-- If a column realizes the successive pools, the query determined by
its own signs admits a strategy. At each step only finitely many new
tests and requests of that column have to be protected. -/
lemma reflectWins (T : Tower w M) (b : ℝ) (N : Pool) (q : Query)
    (hc : ClosedPool w N) (hq : inside N q) (ho : q.ordered)
    (hb : b ∈ q.allowed)
    (hp : ∀ p ∈ (w.cmd q.job q.n b).keys, p ∈ tags N → p ∈ q.fixed)
    (he : ∀ t ∈ q.roots, N ⊆ T.atTag t ∧ w.ov q.job q.n b t = points (T.atTag t)) :
    Wins w q := by
  induction q using WellFounded.induction
      (measure (fun q : Query => q.roots.card)).wf generalizing N with
  | h q ih =>
    by_cases h : q.roots.Nonempty
    · let t := q.roots.min' h
      have ht : t ∈ q.roots := q.roots.min'_mem h
      have hm : ∀ r ∈ q.roots, t ≤ r := fun _ h => Finset.min'_le _ _ h
      have htN := hq.2.1 t ht
      obtain ⟨sub,eq⟩ := he t ht
      refine firstWins w q ho t ht hm (challenge_suffices _ ?_)
      let E := (w.cmd q.job q.n b).keys.filter
        (fun p => p ∈ tags (T.atTag t) ∧ p ∉ q.fixed)
      let G : Gift := ⟨E,w.demand q.job q.n b t⟩
      have hs : supplied (T.atTag t) G := by
        refine ⟨fun _ hz => (Finset.mem_filter.mp hz).2.1,?_⟩
        intro j hj
        rw [← eq]
        exact (Finset.mem_filter.mp hj).2.1
      refine ⟨G,?_,?_⟩
      · intro p hE hz
        obtain ⟨hkey,_,hne⟩ := Finset.mem_filter.mp hE
        exact hne (hp p hkey (ClosedPool.first w hc hq htN hz))
      apply challenge_suffices (advance w q t G)
      let L := challenge (advance w q t G)
      obtain ⟨hsL,hsq⟩ := ClosedPool.move w (T.closed t) (inside_mono sub hq)
        (show t ∈ tags (T.atTag t) from sub htN) hs
      let q' := restrictQuery w q t G L
      have lt : q'.roots.card < q.roots.card := Finset.card_erase_lt_of_mem ht
      refine ih q' lt (T.atTag t) (T.closed t) hsq ?_ ?_ ?_ ?_
      · exact fun s hz => ho _ (Finset.mem_erase.mp hz).2
      · exact ⟨hb,hsL.trans eq.ge,fun _ h => h⟩
      · intro p hk hp'
        by_cases hm : p ∈ q.fixed
        · exact Finset.mem_union.mpr (Or.inl hm)
        · exact Finset.mem_union.mpr
            (Or.inr (Finset.mem_filter.mpr ⟨hk,hp',hm⟩))
      · intro s hz
        have hsr := (Finset.mem_erase.mp hz).2
        exact ⟨T.mono (hm s hsr),(he s hsr).2⟩
    · refine terminalWins w q (Finset.not_nonempty_iff_eq_empty.mp h)
        (challenge_suffices _ ?_)
      exact ⟨b,hb,fun p hkey hz => hp p hkey (ClosedPool.terminal w hc hq hz)⟩

def rootQuery (j : Stage) (n : Pattern) (c : ℕ) (H S : Finset Tag) : Query :=
  ⟨j,n,H,initialSet w j n c H S,S⟩

lemma rootInside (hc : ClosedPool w M) (he : Tag.mk ∅ ∈ tags M)
    {j : Stage} (hj : j ∈ stages M) (n : Pattern) (c : ℕ)
    {H S : Finset Tag} (hH : ∀ t ∈ H, t ∈ tags M) (hS : ∀ t ∈ S, t ∈ tags M) :
    inside M (rootQuery w j n c H S) := by
  let r : Ticket := (⟨j,n,H,∅,S⟩,⟨∅⟩,quiet,c)
  have hr : permitted M r :=
    ⟨⟨hj,hH,hS,he⟩,he,by simp [r,quiet,supplied]⟩
  exact ⟨hj,hH,hS,hc r hr (Or.inl (Or.inl (Or.inl (Or.inl rfl))))⟩

/-! Simultaneous choice of representatives

Run the countable set of winning strategies in lexicographic order
of stage and query number. Tests are reserved one query at a time.
The set of points revealed at a stage is shared by every later move.
-/

abbrev Clock := Lex (Stage × ℕ)

lemma feedback {β : Type} (stamp : β → Clock)
    (F : (β → Gift) → β → Gift)
    (hf : ∀ p a b, (∀ r, stamp r < stamp p → a r = b r) → F a p = F b p) :
    ∃ a, ∀ p, a p = F a p := by
  let r (x y : β) := stamp x < stamp y
  have hw : WellFounded r := InvImage.wf stamp wellFounded_lt
  let step (p : β) (rec : ∀ x, r x p → Gift) :=
    F (fun x => if h : r x p then rec x h else quiet) p
  let a := hw.fix (C := fun _ => Gift) step
  refine ⟨a,fun p => ?_⟩
  have he : a p = step p (fun x _ => a x) := hw.fix_eq step p
  rw [he]
  exact hf p _ _ (fun x h => dite_eq_left (show r x p from h))

section Schedule

variable {ι : Type} [Countable ι]

abbrev Entry (ι : Type) := Stage × ι
abbrev Record (ι : Type) := Entry ι → Gift

def stamp (code : ι ↪ ℕ) (e : Entry ι) : Clock := toLex (e.1,code e.2)

omit [Countable ι] in
lemma stamp_inj (code : ι ↪ ℕ) : Injective (stamp code) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ h
  have e : (s,code i) = (t,code j) := congrArg ofLex h
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  exact Prod.ext e₁ (code.injective e₂)

def bank (M : Pool) (a : Record ι) (t : Tag) : Pool :=
  M ∪ ⋃ e ∈ {e : Entry ι | e.1 ∈ stages M ∧ e.1 ≤ (t : Stage)},
    (Sum.inl '' (↑(a e).tags : Set Tag) ∪ Sum.inr '' (↑(a e).points : Set Pt))

def avoidAt (M : Pool) (a : Record ι) (code : ι ↪ ℕ) (n : Clock) : Set Tag :=
  tags M ∪ ⋃ e ∈ {e : Entry ι | e.1 ∈ stages M ∧ stamp code e < n},
    (↑(a e).tags : Set Tag)

lemma entryCount (hM : M.Countable) (p : Entry ι → Prop) :
    {e : Entry ι | e.1 ∈ stages M ∧ p e}.Countable := by
  apply Set.Countable.mono _ ((stageCount hM).prod (countable_univ : (univ : Set ι).Countable))
  exact fun e he => ⟨he.1,mem_univ _⟩

lemma bankCount (hM : M.Countable) (a : Record ι) (t : Tag) :
    (bank M a t).Countable :=
  hM.union ((entryCount hM _).biUnion fun e _ =>
    ((a e).tags.countable_toSet.image _).union ((a e).points.countable_toSet.image _))

lemma avoidCount (hM : M.Countable) (a : Record ι) (code : ι ↪ ℕ) (n : Clock) :
    (avoidAt M a code n).Countable :=
  (tagCount hM).union ((entryCount hM _).biUnion fun e _ => (a e).tags.countable_toSet)

def scheduleTower (hM : M.Countable) (a : Record ι) : Tower w M where
  atTag t := hull w (bank M a t)
  mono := by
    intro s t h
    apply monoHull
    rintro p (hp|hp)
    · exact Or.inl hp
    obtain ⟨e,he,hp⟩ := mem_iUnion₂.mp hp
    exact Or.inr (mem_iUnion₂.mpr ⟨e,⟨he.1,he.2.trans (WithTop.coe_le_coe.mpr h)⟩,hp⟩)
  base t := fun _ h => subHull _ _ (Or.inl h)
  small t := countHull _ (bankCount hM _ _)
  closed _ := closedHull _ _

def threats (hM : M.Countable) (a : Record ι) (code : ι ↪ ℕ) (i : ι) : Threat :=
  fun s => ⟨_,avoidCount hM a code (stamp code (s,i))⟩

def limits (hM : M.Countable) (a : Record ι) : Limit :=
  fun t => ⟨_,pointCount ((scheduleTower w hM a).small t)⟩

lemma sync (hM : M.Countable) (code : ι ↪ ℕ) (q : ι → Query) (f : ι → Strategy)
    (hc : ∀ i, Causal (q i) (f i)) :
    ∃ a : Record ι, ∀ i s, (q i).active s →
      a (s,i) = f i (threats hM a code i) (limits w hM a) s := by
  let F (a : Record ι) (e : Entry ι) :=
    if (q e.2).active e.1 then
      f e.2 (threats hM a code e.2) (limits w hM a) e.1 else quiet
  have causal (p : Entry ι) (a b : Record ι)
      (he : ∀ r, stamp code r < stamp code p → a r = b r) : F a p = F b p := by
    unfold F
    split
    · next hs =>
      apply hc p.2 p.1 hs
      · intro s h
        apply Subtype.ext
        unfold threats
        dsimp only
        unfold avoidAt
        congr 1
        apply iUnion_congr
        intro e
        apply iUnion_congr
        intro hm
        have le : stamp code (s,p.2) ≤ stamp code p :=
          Prod.Lex.toLex_le_toLex.mpr (h.lt_or_eq.imp_right fun h' => ⟨h',le_rfl⟩)
        rw [he _ (hm.2.trans_le le)]
      · intro t h
        have hb : bank M a t = bank M b t := by
          unfold bank
          congr 1
          apply iUnion_congr
          intro e
          apply iUnion_congr
          intro hm
          have lt : stamp code e < stamp code p :=
            Prod.Lex.lt_iff.mpr (Or.inl (hm.2.trans_lt h))
          rw [he _ lt]
        apply Subtype.ext
        change points (hull w (bank M a t)) = points (hull w (bank M b t))
        rw [hb]
    · rfl
  obtain ⟨a,ha⟩ := feedback (stamp code) F causal
  refine ⟨a,fun i s hs => ?_⟩
  exact (ha (s,i)).trans (ite_eq_left hs)

def extras (q : Query) (a : ℝ) : Set Tag :=
  {p | p ∈ (w.cmd q.job q.n a).keys ∧ p ∉ q.fixed}

def represented (T : Tower w M) (q : Query) (a : ℝ) : Prop :=
  a ∈ q.allowed ∧
    (∀ t : Tag, q.job = t → upper q.n a ∈ points (T.atTag t)) ∧
    (∀ t ∈ q.roots, points (T.atTag t) ⊆ w.ov q.job q.n a t ∧
      ∀ p ∈ w.demand q.job q.n a t, p ∈ points (T.atTag t)) ∧
    ∀ s ∈ extras w q a, s ∉ tags M

lemma actMem {q : Query} (hq : inside M q) {s : Stage} (hs : q.active s) :
    s ∈ stages M := by
  rcases hs with rfl|⟨t,ht,rfl⟩
  · exact hq.1
  · exact stageKey.mpr (hq.2.1 t ht)

lemma paid (hM : M.Countable) (a : Record ι) (i : ι) (t : Tag) (ht : t ∈ tags M) :
    ∀ p ∈ (a (↑t,i)).points, p ∈ points ((scheduleTower w hM a).atTag t) := by
  intro p hp
  exact subHull w _ (Or.inr (mem_iUnion₂.mpr
    ⟨(↑t,i),⟨stageKey.mpr ht,le_rfl⟩,Or.inr (mem_image_of_mem _ hp)⟩))

lemma chooseReps (hM : M.Countable) (q : ι → Query)
    (hi : ∀ i, inside M (q i)) (hw : ∀ i, Wins w (q i)) :
    ∃ T : Tower w M, ∃ p : ι → ℝ, (∀ i, represented w T (q i) (p i)) ∧
      ∀ i j s, s ∈ extras w (q i) (p i) → s ∈ extras w (q j) (p j) → i = j := by
  obtain ⟨num,hinj⟩ := Countable.exists_injective_nat ι
  let code : ι ↪ ℕ := ⟨num,hinj⟩
  unfold Wins at hw
  choose f hf ht using hw
  obtain ⟨a,ha⟩ := sync w hM code q f hf
  let T := scheduleTower w hM a
  let A (i : ι) := f i (threats hM a code i) (limits w hM a)
  have win (i : ι) : ∃ p, success w (q i) (limits w hM a) (A i) p :=
    (ht i _ _).2
  choose p hp using win
  have reserved (i : ι) (s : Tag) (hs : s ∈ extras w (q i) (p i)) :
      ∃ r, r ∈ stages M ∧ s ∈ (a (r,i)).tags ∧ s ∉ avoidAt M a code (stamp code (r,i)) := by
    obtain ⟨r,hr,hk⟩ := ((hp i).2.2.1 s hs.1).resolve_left hs.2
    refine ⟨r,actMem (hi i) hr,?_,(ht i _ _).1 r hr s hk⟩
    rw [ha _ _ hr]
    exact hk
  have cmp (i j : ι) (s : Tag) (hs : s ∈ extras w (q i) (p i))
      (hs' : s ∈ extras w (q j) (p j)) : i = j := by
    obtain ⟨r,hr,hk,hz⟩ := reserved i s hs
    obtain ⟨t,ht,hl,hy⟩ := reserved j s hs'
    rcases lt_trichotomy (stamp code (r,i)) (stamp code (t,j)) with h|h|h
    · exact (hy (Or.inr (mem_iUnion₂.mpr ⟨(r,i),⟨hr,h⟩,hk⟩))).elim
    · exact congrArg Prod.snd (stamp_inj code h)
    · exact (hz (Or.inr (mem_iUnion₂.mpr ⟨(t,j),⟨ht,h⟩,hl⟩))).elim
  refine ⟨T,p,?_,cmp⟩
  intro i
  refine ⟨(hp i).1,?_,?_,?_⟩
  · intro t he
    have hs : (t : Stage) ∈ stages M := he ▸ (hi i).1
    have h0 : (q i).active t := Or.inl he.symm
    apply paid w hM a i t (stageKey.mp hs)
    rw [ha _ _ h0]
    have hb := (hp i).2.1
    rw [he] at hb
    exact hb
  · intro t ht
    have h0 : (q i).active t := Or.inr ⟨t,ht,rfl⟩
    obtain ⟨hs,hb⟩ := (hp i).2.2.2 t ht
    refine ⟨hs,fun r hr => ?_⟩
    apply paid w hM a i t ((hi i).2.1 t ht)
    rw [ha _ _ h0]
    exact hb hr
  · intro s hs hm
    obtain ⟨r,_,_,hn⟩ := reserved i s hs
    exact hn (Or.inl hm)

end Schedule

abbrev Actor (w : Work) (M : Pool) :=
  {q : Query // inside M q ∧ Wins w q}

lemma actorCount (hM : M.Countable) : Countable (Actor w M) := by
  exact ((insideCount hM).mono (fun _ h => h.1) :
    {q | inside M q ∧ Wins w q}.Countable).to_subtype


/-! A common positive support for all countably many masks and all levels. -/

def erosion (b : ℝ) (t : Tag) (n : ℕ) : Set ℝ :=
  match n with
  | 0 => if h : t ∈ range idx then shade (cuts d.u) h.choose b else ∅
  | n+1 => d.leak t (b,n)

lemma erosionMask (b : ℝ) (p : Test) :
    erosion d b (idx p) 0 = shade (cuts d.u) p b := by
  have h : idx p ∈ range idx := mem_range_self _
  change (if he : idx p ∈ range idx then shade (cuts d.u) he.choose b else ∅) = _
  rw [dite_eq_left h,idx.injective h.choose_spec]

lemma erosionFacts (b : ℝ) (t : Tag) (n : ℕ) :
    IsOpen (erosion d b t n) ∧ μ (erosion d b t n) ≤ (2⁻¹ : ℝ≥0∞) ^ (d.u b t).2 n := by
  cases n with
  | zero =>
    by_cases h : t ∈ range idx
    · obtain ⟨p,rfl⟩ := h
      rw [erosionMask]
      exact ⟨shadeOpen _ _ _,shadeBound _ _ _⟩
    · simp [erosion,h]
  | succ n =>
    exact ⟨(regionOpen (d.valid t).1 _ _).sdiff (d.patchAt t (b,n)).closed,
      (d.patchAt t (b,n)).loss⟩

structure Reservoir where
  C : Set ℝ
  closed : IsClosed C
  massPos : μ C ≠ 0
  thick : ∀ z ∈ C, ∀ U : Set ℝ, IsOpen U → z ∈ U → μ (U ∩ C) ≠ 0

lemma findReservoir {D : Set ℝ} (ho : IsOpen D) (hm : μ D ≤ 2) :
    ∃ C : Reservoir, C.C ⊆ Dᶜ := by
  let ν := μ.restrict Dᶜ
  have sub : ν.support ⊆ Dᶜ := Measure.support_subset_of_isClosed ho.isClosed_compl
    (ae_restrict_mem ho.measurableSet.compl)
  have eq (U : Set ℝ) (h : μ (U ∩ ν.support) = 0) : ν U = 0 := by
    have hi : ν (U ∩ ν.support) = 0 :=
      le_antisymm ((Measure.restrict_le_self _).trans h.le) bot_le
    have hu : U ⊆ (U ∩ ν.support) ∪ ν.supportᶜ := by
      intro x hx
      by_cases hh : x ∈ ν.support
      · exact Or.inl ⟨hx,hh⟩
      · exact Or.inr hh
    exact measure_mono_null hu (measure_union_null hi Measure.measure_compl_support)
  refine ⟨⟨ν.support,Measure.isClosed_support,?_,?_⟩,sub⟩
  · intro h
    have h0 : μ Dᶜ = 0 := by
      have e := eq univ (by simpa using h)
      simpa only [ν,Measure.restrict_apply_univ] using e
    have h1 := measure_union_le (μ := μ) D Dᶜ
    rw [union_compl_self,mass,h0,add_zero] at h1
    exact (by norm_num : ¬ (3 : ℝ≥0∞) ≤ 2) (h1.trans hm)
  · intro z hz U hU hu he
    exact (Measure.mem_support_iff_forall z |>.mp hz U (hU.mem_nhds hu)).ne' (eq U he)


lemma realize (S : Set Tag) (hS : S.Countable) (r : Tag → Option Bool × Small Pt) :
    ∃ b : ℝ, ∃ C : Reservoir, ∀ t ∈ S,
      (d.u b t).1 = r t ∧ ∀ n, ∀ z ∈ C.C, z ∉ erosion d b t n := by
  let _ := hS.toEncodable
  let k (t : Tag) (n : ℕ) :=
    if h : t ∈ S then Encodable.encode ((⟨t,h⟩ : S),n) else 0
  obtain ⟨b,hb⟩ := d.good S hS (fun t => (r t,k t))
  let E (i : S × ℕ) := erosion d b i.1 i.2
  have ho : IsOpen (⋃ i, E i) := isOpen_iUnion fun i => (erosionFacts d b i.1 i.2).1
  have hm : μ (⋃ i, E i) ≤ 2 := by
    refine (measure_iUnion_le _).trans ((tsum_le_tsum ?_).trans
      (ENNReal.tsum_geometric_two_encode_le_two (ι := S × ℕ)))
    intro i
    have h := (erosionFacts d b i.1 i.2).2
    rw [hb i.1 i.1.2] at h
    simpa only [k,dite_eq_left i.1.2,E] using h
  obtain ⟨C,hC⟩ := findReservoir ho hm
  exact ⟨b,C,fun t ht => ⟨congrArg Prod.fst (hb t ht),
    fun n z hz he => hC hz (mem_iUnion.mpr ⟨(⟨t,ht⟩,n),he⟩)⟩⟩


/-! Applying the schedule. Ground tags copy the indicated sides.
All other signed tests receive instructions from at most one representative. -/

def special (q : Query) (a : ℝ) (t : Tag) : Option Bool × Small Pt :=
  (some (decide (flag (w.cmd q.job q.n a) t true)),
    ⟨w.ov q.job q.n a t,w.countable t (upper q.n a) _⟩)

structure Scenario (w : Work) (M : Pool) where
  T : Tower w M
  closed : ClosedPool w M
  seed : Tag.mk ∅ ∈ tags M
  r : Actor w M → ℝ
  paidRep : ∀ i, represented w T i.val (r i)
  b : ℝ
  C : Reservoir
  copies : ∀ t ∈ tags M, (w.u b t).1.1 = none ∧ owners w.u b t = points (T.atTag t)
  forces : ∀ i t, t ∈ extras w i.val (r i) → (w.u b t).1 = special w i.val (r i) t
  ground : ∀ t ∈ tags M, ∀ n, ∀ s ∈ C.C, s ∉ w.leak t (b,n)
  keeps : ∀ i, ∀ t ∈ (w.cmd i.val.job i.val.n (r i)).tags,
    ∀ n, ∀ s ∈ C.C, s ∉ w.leak t (b,n)
  masks : ∀ i, ∀ p ∈ (w.cmd i.val.job i.val.n (r i)).tr.mask,
    ∀ s ∈ C.C, s ∉ shade (cuts w.u) p b

lemma scenarioExists : ∃ M, Nonempty (Scenario w M) := by
  let M := hull w {Sum.inl ⟨∅⟩}
  have hM : M.Countable := countHull w (countable_singleton _)
  have hc : ClosedPool w M := closedHull _ _
  have seed : Tag.mk ∅ ∈ tags M := subHull w _ (mem_singleton _)
  have := actorCount w hM
  obtain ⟨T,r,hr,hu⟩ := chooseReps w hM (fun i : Actor w M => i.val)
    (fun i => i.2.1) (fun i => i.2.2)
  let B (t : Tag) : Option Bool × Small Pt := (none,⟨_,pointCount (T.small t)⟩)
  let ex (t : Tag) := ∃ i, t ∈ extras w i.val (r i)
  let config (t : Tag) := if h : ex t then special w h.choose.val (r h.choose) t else B t
  let g (i : Actor w M) := w.cmd i.val.job i.val.n (r i)
  let S := tags M ∪ ⋃ i, (↑(g i).keys : Set Tag) ∪ idx '' (g i).tr.mask
  have hs : S.Countable := (tagCount hM).union (countable_iUnion fun i =>
    (g i).keys.countable_toSet.union ((g i).tr.fm.countable.image _))
  obtain ⟨b,C,hb⟩ := realize w.toData S hs config
  have hk (i : Actor w M) (t : Tag) (ht : t ∈ (g i).keys) : t ∈ S :=
    Or.inr (mem_iUnion.mpr ⟨i,Or.inl ht⟩)
  refine ⟨M,⟨⟨T,hc,seed,r,hr,b,C,?_,?_,?_,?_,?_⟩⟩⟩
  · intro t ht
    have hn : ¬ ex t := fun ⟨i,h⟩ => (hr i).2.2.2 t h ht
    unfold owners
    rw [(hb t (Or.inl ht)).1,show config t = B t from dite_eq_right hn]
    exact ⟨rfl,rfl⟩
  · intro i t ht
    have h : ex t := ⟨i,ht⟩
    rw [(hb t (hk i t ht.1)).1]
    unfold config
    rw [dite_eq_left h,hu _ _ _ h.choose_spec ht]
  · exact fun t ht n => (hb t (Or.inl ht)).2 (n+1)
  · exact fun i t ht n => (hb t (hk i t (Finset.mem_union_left _ ht))).2 (n+1)
  · intro i p hp s hs
    rw [← erosionMask w.toData]
    exact (hb (idx p) (Or.inr (mem_iUnion.mpr ⟨i,Or.inr (mem_image_of_mem _ hp)⟩))).2 0 s hs


lemma honor {j : Stage} {k : Pattern} {a b z : ℝ} (ha : w.active j k a)
    (hz : z ∈ w.a.A b k.2.1) (he : z ∈ (k.2.2 : Set ℝ))
    (hp : Trace.pass (cuts w.u) (w.cmd j k a).tr b z)
    (hl : ∀ t ∈ (w.cmd j k a).tags, z ∉ w.leak t (b,k.2.1))
    (h : ∀ t ∈ (w.cmd j k a).tags,
      owners w.u b t = w.ov j k a t ∨
      (w.R t (b,k.2.1) z ⊆ w.ov j k a t ∧
        ∀ p ∈ w.demand j k a t, p ∈ w.R t (b,k.2.1) z)) :
    z ∈ w.goal j k a (b,k.2.1) := by
  let y : Pt := (b,k.2.1)
  have spec := w.cmdSpec ha
  apply spec.2.2 y z rfl hz he
  refine ⟨hp,?_⟩
  intro t ht
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    rcases h t ht with eq|⟨hs,hd⟩
    · have eg := (spec.2.1.2.2.2.2 t (Or.inl ht)).2 y z hz he rfl
        (hl t ht) eq ⟨hp,fun r hr lt => ih r lt hr⟩
      exact ⟨eg.le,fun _ p _ => eg.ge p⟩
    · refine ⟨hs,fun p hx hp => hd p ?_⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(t,p),hp,rfl⟩,hx,hp⟩

lemma assigned {g : Cmd} {B : Set ℝ} {a : ℝ} (hr : g.tr.ready B a)
    (hB : B.Nonempty) {p : Test} {v : Bool} (hp : (p,v) ∈ g.tr.sign) :
    decide (flag g (idx p) true) = v := by
  cases v with
  | false =>
    apply decide_eq_false
    rintro ⟨q,hq,h⟩
    obtain rfl := idx.injective hq
    exact Bool.false_ne_true (Trace.unique hr hB hp h)
  | true =>
    exact decide_eq_true ⟨p,rfl,hp⟩

lemma copied {S : Finset Tag} {g h : Cmd} (hc : color S g = color S h)
    {p : Test} {v : Bool} (hp : (p,v) ∈ g.tr.sign) (ht : idx p ∈ S) :
    (p,v) ∈ h.tr.sign := by
  have he := (colorExists S).choose_spec g h hc
  have hy : signature S h (⟨idx p,ht⟩,v) := he ▸
    (show signature S g (⟨idx p,ht⟩,v) from ⟨p,rfl,hp⟩)
  obtain ⟨q,hq,h'⟩ := hy
  obtain rfl := idx.injective hq
  exact h'


def Holds (D : Scenario w M) (t : Tag) (n : ℕ) :=
  ∀ s ∈ w.a.A D.b n, s ∈ D.C.C → w.R t (D.b,n) s = points (D.T.atTag t)

lemma runJob (D : Scenario w M) (j : Stage) (hj : j ∈ stages M)
    (k : Pattern) (z : ℝ) (hz : z ∈ w.a.A D.b (k.2.1+1)) (hzC : z ∈ D.C.C)
    (hzB : z ∈ (k.2.2 : Set ℝ)) (hb : w.active j k D.b)
    (prev : ∀ t ∈ tags M, (t : Stage) < j → ∀ n, Holds w D t n) :
    ∃ a, (∀ t : Tag, j = t → upper k a ∈ points (D.T.atTag t)) ∧
      ∀ s ∈ w.a.A D.b k.2.1, s ∈ D.C.C → s ∈ (k.2.2 : Set ℝ) →
        s ∈ w.goal j k a (D.b,k.2.1) := by
  let g := w.cmd j k D.b
  let H := g.tags.filter fun t => t ∈ tags M
  let S := g.keys.filter fun t => t ∈ tags M
  have hH (t : Tag) (ht : t ∈ H) : t ∈ tags M := (Finset.mem_filter.mp ht).2
  have hS (t : Tag) (ht : t ∈ S) : t ∈ tags M := (Finset.mem_filter.mp ht).2
  have beforeH (t : Tag) (ht : t ∈ H) : (t : Stage) < j :=
    (w.cmdSpec hb).2.1.2.2.1 t (Finset.mem_filter.mp ht).1
  let q := rootQuery w j k (color S g) H S
  have hq : inside M q := rootInside w D.closed D.seed hj _ _ hH hS
  have ready : D.b ∈ q.allowed :=
    ⟨hb,rfl,fun t ht hg => Finset.mem_filter.mpr ⟨hg,hS t ht⟩⟩
  have win : Wins w q := by
    refine reflectWins w D.T D.b M q D.closed hq beforeH ready
      (fun _ hk hm => Finset.mem_filter.mpr ⟨hk,hm⟩) (fun t ht => ⟨D.T.base _,?_⟩)
    have he := ((w.cmdSpec hb).2.1.2.2.2.2 t
      (Or.inl (Finset.mem_filter.mp ht).1)).1 z hz hzB
    exact he.symm.trans (prev t (hH t ht) (beforeH t ht) _ z hz hzC)
  let i : Actor w M := ⟨q,hq,win⟩
  let a := D.r i
  obtain ⟨ha,hr,hw,_⟩ := D.paidRep i
  have active : w.active j k a := ha.1
  refine ⟨a,hr,?_⟩
  intro s hs hsC hsB
  refine honor w active hs hsB ⟨?_,?_⟩ (fun t ht => D.keeps i t ht _ s hsC) ?_
  · rintro ⟨p,v⟩ hp
    change s ∈ (turn (cuts w.u) p D.b).side v
    unfold turn cuts
    dsimp only
    by_cases h : idx p ∈ S
    · have hp' : (p,v) ∈ g.tr.sign := copied ha.2.1 hp h
      rw [(D.copies _ (hS _ h)).1]
      exact (w.cmdSpec hb).2.1.2.2.2.1 (p,v) hp' hsB
    · have hi : idx p ∈ extras w i.val a :=
        ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(p,v),(Set.Finite.mem_toFinset _).mpr hp,rfl⟩),h⟩
      have he : (w.u D.b (idx p)).1.1 = some v := by
        rw [D.forces i _ hi]
        exact congrArg some
          (assigned (w.cmdSpec active).2.1.2.2.2.1 ⟨z,hzB⟩ hp)
      rw [he]
      exact (rfl : v = v)
  · exact fun p hp => D.masks i p hp s hsC
  · intro t ht
    by_cases h : t ∈ S
    · have h' : t ∈ H := ha.2.2 t h ht
      have eq := prev t (hH t h') (beforeH t h') _ s hs hsC
      obtain ⟨hsub,hd⟩ := hw t h'
      exact Or.inr ⟨eq.le.trans hsub,fun p hp => eq.ge (hd p hp)⟩
    · have hi : t ∈ extras w i.val a := ⟨Finset.mem_union_left _ ht,h⟩
      exact Or.inl (congrArg (fun v => v.2.val) (D.forces i t hi))


/-- An entire ground tag takes the proposed value at every label on the
reservoir. Local constancy promotes the transfer from a dense set of labels. -/
lemma realized (D : Scenario w M) (t : Tag) (ht : t ∈ tags M) (n : ℕ) :
    Holds w D t n := by
  induction t using WellFoundedLT.induction generalizing n with
  | ind t ih =>
    intro s hs hsC
    obtain ⟨U,hU,hsU,he⟩ := w.constant t (D.b,n) s hs
    obtain ⟨z,⟨hzU,hzC⟩,hz⟩ := w.a.full D.b (n+1) _
      (hU.measurableSet.inter D.C.closed.measurableSet) (D.C.thick s hsC U hU hsU)
    obtain ⟨B,hzB,hb⟩ := w.activate t 0 n D.b z hz (fun h => (WithTop.coe_ne_top h).elim)
    obtain ⟨a,ha,hg⟩ := runJob w D t (stageKey.mpr ht) (0,n,B) z hz hzC hzB hb
      (fun r hr lt => ih r (WithTop.coe_lt_coe.mp lt) hr)
    have hop := hU.inter (basicOpen B)
    obtain ⟨r,⟨⟨hrU,hrB⟩,hrC⟩,hr⟩ := w.a.full D.b n _
      (hop.measurableSet.inter D.C.closed.measurableSet)
      (D.C.thick z hzC _ hop ⟨hzU,hzB⟩)
    have eq := (D.copies t ht).2
    exact (he r hr hrU).symm.trans ((w.take t (D.b,n) r hr
      (D.ground t ht n r hrC) ⟨upper (0,n,B) a,eq.ge (ha t rfl),hg r hr hrC hrB⟩).trans eq)

/-- Open supersets of the upper tails have a point in common. -/
lemma meetTails (D : Scenario w M)
    (ht : ∀ N x, N ≤ x.2 → slice w.a x ⊆ w.G N x) :
    ∃ x z, z ∈ slice w.a x ∧ ∀ N, z ∈ w.G N x := by
  let missed (N n : ℕ) : Set ℝ :=
    {z | z ∈ w.a.A D.b n ∧ z ∈ D.C.C ∧ z ∉ w.G N (D.b,n)}
  let C (N n : ℕ) := closure (missed N n)
  have mc (N n : ℕ) : MeasurableSet (C N n) := isClosed_closure.measurableSet
  have step (N n : ℕ) (h : μ (C N (n+1)) = 0) : μ (C N n) = 0 := by
    by_contra hp
    have hp' : μ (C N n \ C N (n+1)) ≠ 0 := by rwa [measure_sdiff_null h]
    obtain ⟨z,⟨hz,hn⟩,ha⟩ := w.a.full D.b (n+1) _ ((mc N n).diff (mc N (n+1))) hp'
    have hc : z ∈ D.C.C :=
      closure_minimal (s := missed N n) (fun _ h => h.2.1) D.C.closed hz
    have hg : z ∈ w.G N (D.b,n+1) := by
      by_contra hx
      exact hn (subset_closure ⟨ha,hc,hx⟩)
    obtain ⟨B,hzB,hb⟩ := w.activate ⊤ N n D.b z ha (fun _ => hg)
    obtain ⟨a,_,hh⟩ := runJob w D ⊤ (Or.inl rfl) (N,n,B) z ha hc hzB hb
      (fun t ht _ => realized w D t ht)
    obtain ⟨s,hs,hsa,hsc,hsm⟩ := mem_closure_iff.mp hz _ (basicOpen B) hzB
    exact hsm (hh s hsa hsc hs)
  have vanish (N : ℕ) : μ (C N 0) = 0 := by
    have aux (j k : ℕ) (e : k + j = N) : μ (C N k) = 0 := by
      induction j generalizing k with
      | zero =>
        have he : missed N k = ∅ := by
          refine eq_empty_of_forall_notMem fun t ht' => ?_
          exact ht'.2.2 (ht N (D.b,k) (by dsimp; omega) ht'.1)
        simp [C,he]
      | succ j ih => exact step N k (ih (k+1) (by omega))
    exact aux N 0 (by omega)
  have hgood : μ (D.C.C \ ⋃ N, C N 0) ≠ 0 := by
    rw [measure_sdiff_null (measure_iUnion_null vanish)]
    exact D.C.massPos
  obtain ⟨t,⟨htC,hc⟩,ha⟩ := w.a.full D.b 0 _
    (D.C.closed.measurableSet.diff (MeasurableSet.iUnion fun N => mc N 0)) hgood
  refine ⟨(D.b,0),t,ha,fun N => ?_⟩
  by_contra hn
  exact hc (mem_iUnion.mpr ⟨N,subset_closure ⟨ha,htC,hn⟩⟩)

lemma geometryExists : Nonempty Geometry := by
  obtain ⟨a⟩ := clothExists
  obtain ⟨u,hu⟩ := coding
  obtain ⟨R,hR⟩ := ownersExist a u
  let d : Data := ⟨a,u,R,hu,hR⟩
  refine ⟨⟨a,u,R,d.countable,d.constant,d.covering,?_⟩⟩
  intro G hs ht
  let w : Work := ⟨d,G,hs⟩
  obtain ⟨M,⟨D⟩⟩ := scenarioExists w
  exact meetTails w D ht

namespace Geometry

structure Point (d : Geometry) where
  col : ℝ
  level : ℕ
  t : ℝ
  belongs : t ∈ d.a.A col level

variable {d : Geometry}

abbrev Point.loc (p : Point d) : Pt := (p.col,p.level)

lemma label_inj : Injective (Point.t (d := d)) := by
  rintro ⟨i,n,t,ht⟩ ⟨j,k,s,hs⟩ e
  change t = s at e
  subst s
  obtain ⟨rfl,rfl⟩ := d.a.separate ht hs
  rfl

def fills (U : Set (Point d)) (i : ℝ) (n : ℕ) (B : Set ℝ) : Prop :=
  ∀ y : Point d, y.col = i → y.level = n → y.t ∈ B → y ∈ U

def receives (U : Set (Point d)) (x : Point d) (n : ℕ) (B : Set ℝ) (g : Cmd) : Prop :=
  ∀ y : Point d, y.level = n → y.t ∈ B → pass d.u d.R g x.loc x.t y.loc y.t → y ∈ U

def around (U : Set (Point d)) (x : Point d) : Prop :=
  (∃ B : Set ℝ, IsOpen B ∧ x.t ∈ B ∧ fills U x.col x.level B) ∧
    ∀ n, x.level = n+1 → ∃ B : Set ℝ, IsOpen B ∧ x.t ∈ B ∧
      ∃ g : Cmd, g.tr.ready B x.col ∧ receives U x n B g

lemma around_mono {U V : Set (Point d)} {x : Point d} (h : U ⊆ V)
    (hx : around U x) : around V x := by
  obtain ⟨⟨B,ho,hb,hf⟩,hl⟩ := hx
  refine ⟨⟨B,ho,hb,fun y hi hn hy => h (hf y hi hn hy)⟩,?_⟩
  intro n hn
  obtain ⟨C,hc,hxC,g,hg,hr⟩ := hl n hn
  exact ⟨C,hc,hxC,g,hg,fun y hm hy hp => h (hr y hm hy hp)⟩

instance layerTopology : TopologicalSpace (Point d) where
  IsOpen U := ∀ x ∈ U, around U x
  isOpen_univ := by
    intro x _
    refine ⟨⟨Set.univ,isOpen_univ,mem_univ _,fun _ _ _ _ => mem_univ _⟩,?_⟩
    exact fun n _ => ⟨Set.univ,isOpen_univ,mem_univ _,Cmd.nil,by
      simp [Cmd.nil,Trace.ready,vacant],fun _ _ _ _ => mem_univ _⟩
  isOpen_inter U V hU hV := by
    rintro x ⟨hx,hy⟩
    obtain ⟨⟨B,hB,hb,hf⟩,hl⟩ := hU x hx
    obtain ⟨⟨C,hC,hc,hq⟩,hr⟩ := hV x hy
    refine ⟨⟨B ∩ C,hB.inter hC,⟨hb,hc⟩,fun y hi hn hy =>
      ⟨hf y hi hn hy.1,hq y hi hn hy.2⟩⟩,?_⟩
    intro n hn
    obtain ⟨D,hD,hd,g,hg,hg'⟩ := hl n hn
    obtain ⟨E,hE,he,k,hk,hk'⟩ := hr n hn
    exact ⟨D ∩ E,hD.inter hE,⟨hd,he⟩,g.join k,joinReady hg hk,
      fun y hm hy hp => ⟨hg' y hm hy.1 (splitPass hp).1,hk' y hm hy.2 (splitPass hp).2⟩⟩
  isOpen_sUnion S hS := by
    intro x hx
    obtain ⟨U,hU,hx⟩ := mem_sUnion.mp hx
    exact around_mono (subset_sUnion_of_mem hU) (hS U hU x hx)

lemma opened_iff {U : Set (Point d)} : IsOpen U ↔ ∀ x ∈ U, around U x := Iff.rfl

lemma byLabels (U : Set (Point d))
    (h : ∀ x ∈ U, ∃ B : Set ℝ, IsOpen B ∧ x.t ∈ B ∧
      ∀ y : Point d, y.level ≤ x.level → y.t ∈ B → y ∈ U) : IsOpen U := by
  rw [opened_iff]
  intro x hx
  obtain ⟨B,ho,hxB,hb⟩ := h x hx
  refine ⟨⟨B,ho,hxB,fun y _ hn hy => hb y hn.le hy⟩,?_⟩
  exact fun n hn => ⟨B,ho,hxB,Cmd.nil,by simp [Cmd.nil,Trace.ready,vacant],
    fun y hm hy _ => hb y (by omega) hy⟩

lemma label_cont : Continuous (Point.t (d := d)) := by
  rw [continuous_def]
  exact fun B hB => byLabels _ (fun _ hx => ⟨B,hB,hx,fun _ _ h => h⟩)

lemma initialOpen (n : ℕ) : IsOpen {x : Point d | x.level < n} :=
  byLabels _ fun _ hx => ⟨Set.univ,isOpen_univ,mem_univ _,fun _ h _ => lt_of_le_of_lt h hx⟩

/-! Separation -/

def shadow (H : Set (Point d)) (i : ℝ) (n : ℕ) : Set ℝ :=
  {t | ∃ x ∈ H, x.col = i ∧ x.level = n ∧ x.t = t}

lemma outside {H : Set (Point d)} (hc : IsClosed H)
    {x : Point d} (hx : x ∉ H) :
    x.t ∉ closure (shadow H x.col x.level) := by
  obtain ⟨B,ho,hb,hf⟩ := ((opened_iff.mp hc.isOpen_compl) x hx).1
  intro h
  obtain ⟨t,ht,y,hy,hi,hn,he⟩ := mem_closure_iff.mp h B ho hb
  exact hf y hi hn (he.symm ▸ ht) hy

def blocker (H : Set (Point d)) (n : ℕ) : Test := fun i =>
  { side := fun v => if v then (closure (shadow H i n))ᶜ else ∅
    opened := fun v => by cases v <;> simp [isClosed_closure.isOpen_compl]
    apart := by simp }

lemma findBands {H K : Set (Point d)}
    (hH : IsClosed H) (hK : IsClosed K) (hd : Disjoint H K) (n : ℕ) :
    ∃ p : Test,
      (∀ x ∈ H, x.level = n → x.t ∈ (p x.col).side true) ∧
      (∀ x ∈ K, x.level = n → x.t ∈ (p x.col).side false) ∧
      ∀ i, core (cuts d.u) (blocker H n) i ⊆ (p i).side false := by
  have separate (i : ℝ) :
      ∃ b : Band, shadow H i n ⊆ b.side true ∧
        shadow K i n ∪ core (cuts d.u) (blocker H n) i ⊆ b.side false := by
    let p := blocker H n
    have c := (BernsteinLayers.coreExists p i ((cuts d.u) i p).2).choose_spec
    have hc : IsClosed (core (cuts d.u) p i) := c.2.1
    have dis : Disjoint (closure (shadow H i n)) (core (cuts d.u) p i) :=
      Set.disjoint_left.mpr fun _ ht h => c.1 h ht
    have d1 : Disjoint (closure (shadow H i n)) (shadow K i n ∪ core (cuts d.u) p i) := by
      apply Set.disjoint_left.mpr
      rintro t ht (⟨y,hy,rfl,rfl,rfl⟩ | ht')
      · exact outside hH (Set.disjoint_right.mp hd hy) ht
      · exact Set.disjoint_left.mp dis ht ht'
    have d2 : Disjoint (shadow H i n) (closure (shadow K i n ∪ core (cuts d.u) p i)) := by
      rw [closure_union,hc.closure_eq]
      apply Set.disjoint_left.mpr
      rintro t ht (ht' | ht')
      · obtain ⟨x,hx,rfl,rfl,rfl⟩ := ht
        exact outside hK (Set.disjoint_left.mp hd hx) ht'
      · exact Set.disjoint_left.mp dis (subset_closure ht) ht'
    obtain ⟨U,V,hu,hv,hs,ht,h⟩ := separatedNhds_iff_disjoint.mpr (completely_normal d1 d2)
    exact ⟨⟨fun v => if v then U else V,fun v => by cases v <;> assumption,h⟩,hs,ht⟩
  choose p hp hq using separate
  exact ⟨p,fun x hx hn => hp _ ⟨x,hx,rfl,hn,rfl⟩,
    fun y hy hn => hq _ (Or.inl ⟨y,hy,rfl,hn,rfl⟩),
    fun i _ h => hq i (Or.inr h)⟩

/-- Both sides propagate downwards. Above n the negative side avoids H. -/
def gate (H : Set (Point d)) (n : ℕ) (p : Test) (v : Bool) : Set (Point d) :=
  {x | if x.level ≤ n then
    x.t ∈ ((turn (cuts d.u))^[n - x.level] p x.col).side v else v = false ∧ x ∉ H}

lemma gate_disjoint (H : Set (Point d)) (n : ℕ) (p : Test) :
    Disjoint (gate H n p true) (gate H n p false) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  by_cases h : x.level ≤ n
  · simp only [gate,mem_ofPred_eq,h,ite_true] at hx hy
    exact Set.disjoint_left.mp (((turn (cuts d.u))^[n-x.level] p) x.col).apart hx hy
  · simp [gate,h] at hx

lemma gate_open {H : Set (Point d)} {n : ℕ} {p : Test}
    (hH : IsClosed H) (hc : ∀ i, core (cuts d.u) (blocker H n) i ⊆ (p i).side false)
    (v : Bool) : IsOpen (gate H n p v) := by
  rw [opened_iff]
  intro x hx
  by_cases h : x.level ≤ n
  · let q := (turn (cuts d.u))^[n-x.level] p
    let B := (q x.col).side v
    have ho : IsOpen B := (q x.col).opened v
    have hb : x.t ∈ B := by simpa [gate,h,B,q] using hx
    refine ⟨⟨B,ho,hb,?_⟩,?_⟩
    · intro y hi hn hy
      simpa [gate,hi,hn,h,B,q] using hy
    intro k hk
    refine ⟨B,ho,hb,⟨∅,∅,singleSign q v⟩,?_,?_⟩
    · intro z hz
      have e : z = (q,v) := hz
      rw [e]
    · intro y hm _ hp
      have ht : y.t ∈ (turn (cuts d.u) q y.col).side v := hp.1.1 (q,v) (mem_singleton _)
      have hle : y.level ≤ n := by omega
      have sub : n - y.level = n - x.level + 1 := by omega
      simpa [gate,hle,sub,iterate_succ_apply',q] using ht
  · have hf : v = false ∧ x ∉ H := by simpa [gate,h] using hx
    obtain ⟨hf,hxH⟩ := hf
    subst v
    obtain ⟨⟨B,ho,hb,hf⟩,ha⟩ := opened_iff.mp hH.isOpen_compl x hxH
    refine ⟨⟨B,ho,hb,?_⟩,?_⟩
    · intro y hi hn hy
      have hle : ¬ y.level ≤ n := hn ▸ h
      simpa [gate,hle] using hf y hi hn hy
    intro k hk
    obtain ⟨C,hC,hc',g,hg,hr⟩ := ha k hk
    let m := blocker H n
    have hm : (singleMask m).ready C x.col := by simp [singleMask,Trace.ready]
    refine ⟨C,hC,hc',g.join ⟨∅,∅,singleMask m⟩,?_,?_⟩
    · simpa [Cmd.join] using joinReady hg hm
    intro y hy ht hs
    have hyH : y ∉ H := hr y hy ht (splitPass hs).1
    by_cases ek : k = n
    · have ht' : y.t ∈ (m y.col).side true := by
        change y.t ∉ closure (shadow H y.col n)
        rw [← ek,← hy]
        exact outside hH hyH
      have hcore : y.t ∈ core (cuts d.u) m y.col := by
        by_contra hh
        exact (splitPass hs).2.1.2 m (mem_singleton _) ⟨ht',hh⟩
      simpa [gate,hy,ek] using hc y.col hcore
    · have hle : ¬ y.level ≤ n := by omega
      simpa [gate,hle] using hyH

lemma upper_separation {H K : Set (Point d)}
    (hH : IsClosed H) (hK : IsClosed K) (hd : Disjoint H K) (n : ℕ) :
    ∃ U V : Set (Point d), IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      (∀ x ∈ H, x.level = n → x ∈ U) ∧ (∀ x ∈ K, n ≤ x.level → x ∈ V) := by
  obtain ⟨p,hp,hq,hr⟩ := findBands hH hK hd n
  refine ⟨_,_,gate_open hH hr true,gate_open hH hr false,gate_disjoint H n p,?_,?_⟩
  · intro x hx hn
    simpa [gate,hn] using hp x hx hn
  intro x hx hn
  rcases hn.eq_or_lt with he|hl
  · simpa [gate,he] using hq x hx he.symm
  · simpa [gate,hl.not_ge] using (Set.disjoint_right.mp hd hx)

instance normalLayers : NormalSpace (Point d) where
  normal H K hH hK hd := by
    choose P Q hP hQ hPQ hs ht using upper_separation hH hK hd
    choose R S hR hS hRS hf hg using upper_separation hK hH hd.symm
    let U (n : ℕ) := P n ∩ ⋂ j ∈ Finset.range (n+1), S j
    let V (n : ℕ) := R n ∩ ⋂ j ∈ Finset.range (n+1), Q j
    have hu (n : ℕ) : IsOpen (U n) :=
      (hP n).inter (isOpen_biInter_finset fun j _ => hS j)
    have hv (n : ℕ) : IsOpen (V n) :=
      (hR n).inter (isOpen_biInter_finset fun j _ => hQ j)
    refine ⟨⋃ n, U n, ⋃ n, V n, isOpen_iUnion hu, isOpen_iUnion hv, ?_,?_,?_⟩
    · intro x hx
      exact mem_iUnion.mpr ⟨x.level,hs _ _ hx rfl,
        mem_iInter₂.mpr fun j hj => hg _ _ hx (Nat.le_of_lt_succ (Finset.mem_range.mp hj))⟩
    · intro x hx
      exact mem_iUnion.mpr ⟨x.level,hf _ _ hx rfl,
        mem_iInter₂.mpr fun j hj => ht _ _ hx (Nat.le_of_lt_succ (Finset.mem_range.mp hj))⟩
    · apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨n,hx⟩ := mem_iUnion.mp hx
      obtain ⟨m,hy⟩ := mem_iUnion.mp hy
      rcases le_total m n with h|h
      · exact Set.disjoint_left.mp (hRS m) hy.1
          (mem_iInter₂.mp hx.2 m (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
      · exact Set.disjoint_left.mp (hPQ n) hx.1
          (mem_iInter₂.mp hy.2 n (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))

instance tOneLayers : T1Space (Point d) where
  t1 x := by
    have e : ({x} : Set (Point d)) = Point.t ⁻¹' {x.t} := by
      ext y
      exact (label_inj.eq_iff).symm
    rw [e]
    exact isClosed_singleton.preimage label_cont

instance tFourLayers : T4Space (Point d) := {}


/-! Real-open representatives for the traces of open sets. -/

/-- Off each fiber we may enlarge a trace without changing any point of the space. -/
def window (U : Set (Point d)) : Layer :=
  fun x => (closure (shadow Uᶜ x.1 x.2))ᶜ

lemma window_open (U : Set (Point d)) (x : Pt) : IsOpen (window U x) :=
  isClosed_closure.isOpen_compl

lemma mem_window {U : Set (Point d)} (hu : IsOpen U) (p : Point d) :
    p.t ∈ window U p.loc ↔ p ∈ U := by
  constructor
  · intro h
    by_contra hn
    exact h (subset_closure ⟨p,hn,rfl,rfl,rfl⟩)
  · intro hp
    exact outside hu.isClosed_compl (not_not.mpr hp)

/-- A local topological witness gives a command at the last stage. -/
lemma window_sends {U : Set (Point d)} (hu : IsOpen U)
    (x : Pt) (z : ℝ) (hz : z ∈ slice d.a x) (he : z ∈ window U x) :
    sends d.a d.u d.R ⊤ (window U) x z := by
  let p : Point d := ⟨x.1,x.2,z,hz⟩
  have hp : p ∈ U := (mem_window hu p).mp he
  cases h : x.2 with
  | zero =>
    refine ⟨univ,isOpen_univ,mem_univ _,Cmd.nil,by simp [before,Cmd.nil],
      by simp [Cmd.nil,Trace.ready,vacant],?_⟩
    intro y s hs
    omega
  | succ n =>
    obtain ⟨B,ho,hb,g,hg,hr⟩ := (opened_iff.mp hu p hp).2 n h
    refine ⟨B,ho,hb,g,fun _ _ => WithTop.coe_lt_top _,hg,?_⟩
    intro y s hlev hs hB hpass
    let q : Point d := ⟨y.1,y.2,s,hs⟩
    have hq : q.level = n := show y.2 = n by omega
    exact (mem_window hu q).mpr (hr q hq hB hpass)

lemma product : ¬ NormalSpace (Point d × unitInterval) := by
  apply DowkerTail.badProduct Point.level initialOpen
  intro G hG ht
  obtain ⟨x,z,hz,h⟩ := d.tails (fun n => window (G n))
    (fun n => window_sends (hG n))
    (fun n x hn z hz => (mem_window (hG n) ⟨x.1,x.2,z,hz⟩).mpr (ht n _ hn))
  let p : Point d := ⟨x.1,x.2,z,hz⟩
  exact ⟨p,fun n => (mem_window (hG n) p).mp (h n)⟩

lemma continuum (d : Geometry) : Cardinal.mk (Point d) = 𝔠 := by
  have h (r : ℝ) : ∃ p : Point d, p.col = r := by
    obtain ⟨z,_,hz⟩ := d.a.full r 0 univ MeasurableSet.univ (by rw [mass]; norm_num)
    exact ⟨⟨r,0,z,hz⟩,rfl⟩
  choose f hf using h
  exact le_antisymm ((mk_le_of_injective (label_inj (d := d))).trans_eq mk_real)
    (mk_real.symm.le.trans (mk_le_of_injective (show LeftInverse Point.col f from hf).injective))

/-! Locally countable open refinements. -/

/-- The same command controls inclusion of an owner set and retention
of a prescribed finite set of owners. On a single fiber use constancy. -/
lemma owner_open (t : Tag) (ask : Finset (Tag × Pt)) (P : Set Pt → Prop)
    (hP : ∀ A B, P A → B ⊆ A → (∀ j ∈ A, (t,j) ∈ ask → j ∈ B) → P B) :
    IsOpen {p : Point d | P (d.R t p.loc p.t)} := by
  rw [opened_iff]
  intro p hp
  obtain ⟨B,ho,hb,hc⟩ := d.constant t p.loc p.t p.belongs
  refine ⟨⟨B,ho,hb,?_⟩,?_⟩
  · intro q hi hn hq
    have he : q.loc = p.loc := Prod.ext hi hn
    have hq' : q.t ∈ slice d.a p.loc := he ▸ (show q.t ∈ slice d.a q.loc from q.belongs)
    change P (d.R t q.loc q.t)
    rw [he,hc _ hq' hq]
    exact hp
  intro n _
  refine ⟨univ,isOpen_univ,mem_univ _,⟨{t},ask,vacant⟩,by simp [Trace.ready,vacant],?_⟩
  intro q _ _ hpass
  have ho := hpass.2 t (Finset.mem_singleton_self _)
  exact hP _ _ hp ho.1 ho.2

/-- One countable family suffices on each fiber, using the real basis.
The choices remain members of the original cover even on empty patches. -/
lemma select (U : Set (Set (Point d))) (hu : ∀ u ∈ U, IsOpen u)
    (hcov : ⋃₀ U = Set.univ) :
    ∃ O : Pt → Basic → Set (Point d), (∀ i B, O i B ∈ U) ∧
      ∀ p : Point d, p ∈ ⋃ B, O p.loc B := by
  obtain ⟨s,_,hs⟩ := d.a.full 0 0 univ MeasurableSet.univ (by rw [mass]; norm_num)
  let p₀ : Point d := ⟨0,0,s,hs⟩
  obtain ⟨V,hV,_⟩ := mem_sUnion.mp (show p₀ ∈ ⋃₀ U from hcov.symm ▸ mem_univ _)
  have pick (i : Pt) (B : Basic) : ∃ O ∈ U,
      (∃ W ∈ U, fills W i.1 i.2 B) → fills O i.1 i.2 B := by
    by_cases h : ∃ W ∈ U, fills W i.1 i.2 B
    · obtain ⟨W,hw,he⟩ := h
      exact ⟨W,hw,fun _ => he⟩
    · exact ⟨V,hV,fun he => (h he).elim⟩
  choose O ho hfit using pick
  refine ⟨O,ho,?_⟩
  intro p
  obtain ⟨W,hw,hp⟩ := mem_sUnion.mp (show p ∈ ⋃₀ U from hcov.symm ▸ mem_univ _)
  obtain ⟨C,hC,hpC,hfill⟩ := (opened_iff.mp (hu W hw) p hp).1
  obtain ⟨B,hb,hsub⟩ := getBasic hC hpC
  exact mem_iUnion.mpr ⟨B,hfit p.loc B ⟨W,hw,fun q hi hn hq =>
    hfill q hi hn (hsub hq)⟩ p rfl rfl hb⟩

lemma refinement (U : Set (Set (Point d))) (hu : ∀ u ∈ U, IsOpen u)
    (hcov : ⋃₀ U = Set.univ) :
    ∃ V : Set (Set (Point d)), (∀ v ∈ V, IsOpen v ∧ ∃ u ∈ U, v ⊆ u) ∧ ⋃₀ V = Set.univ ∧
      ∀ x : Point d, ∃ W : Set (Point d), IsOpen W ∧ x ∈ W ∧
        {v ∈ V | (v ∩ W).Nonempty}.Countable := by
  obtain ⟨O,hO,ho⟩ := select U hu hcov
  let Q (i : Pt) := ⋃ B, O i B
  have hQ (i : Pt) : IsOpen (Q i) := isOpen_iUnion (fun B => hu _ (hO i B))
  have hl : legal d.a d.u d.R ⊤ (fun i => window (Q i)) := by
    refine ⟨fun i => window_open (Q i),?_,fun i => window_sends (hQ i)⟩
    intro x z hz
    let p : Point d := ⟨x.1,x.2,z,hz⟩
    exact (mem_window (hQ x) p).mpr (ho p)
  obtain ⟨t,ht⟩ := d.covering _ hl
  let V (j : Pt × Basic) := O j.1 j.2 ∩ {p : Point d | j.1 ∈ d.R t p.loc p.t}
  refine ⟨range V,?_,eq_univ_of_forall ?_,?_⟩
  · rintro _ ⟨j,rfl⟩
    have op := owner_open (d := d) t {(t,j.1)} (fun A => j.1 ∈ A)
      (fun _ _ h _ keep => keep _ h (Finset.mem_singleton_self _))
    exact ⟨(hu _ (hO j.1 j.2)).inter op,_,hO j.1 j.2,inter_subset_left⟩
  · intro p
    obtain ⟨j,hj,hq⟩ := ht p.loc p.t p.belongs
    obtain ⟨B,hB⟩ := mem_iUnion.mp ((mem_window (hQ j) p).mp hq)
    exact mem_sUnion.mpr ⟨V (j,B),mem_range_self _,hB,hj⟩
  · intro p
    let T := d.R t p.loc p.t
    let W := {q : Point d | d.R t q.loc q.t ⊆ T}
    have op : IsOpen W :=
      owner_open t ∅ (fun A => A ⊆ T) (fun _ _ h hsub _ => hsub.trans h)
    have htc : (T ×ˢ (univ : Set Basic)).Countable :=
      (d.countable t p.loc p.t).prod countable_univ
    refine ⟨W,op,Subset.rfl,(htc.image V).mono ?_⟩
    rintro _ ⟨⟨j,rfl⟩,q,hq,hw⟩
    exact ⟨j,⟨hw hq.2,mem_univ _⟩,rfl⟩

end Geometry

lemma finishBoth (d : Geometry) :
    ∃ (X : Type) (_ : TopologicalSpace X),
      (T4Space X ∧ ¬ NormalSpace (X × unitInterval)) ∧
      (∀ U : Set (Set X), (∀ u ∈ U, IsOpen u) → ⋃₀ U = Set.univ →
        ∃ V : Set (Set X), (∀ v ∈ V, IsOpen v ∧ ∃ u ∈ U, v ⊆ u) ∧ ⋃₀ V = Set.univ ∧
          ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
            {v ∈ V | (v ∩ W).Nonempty}.Countable) ∧
      (∃ f : X → ℝ, Continuous f ∧ Function.Injective f) ∧ Cardinal.mk X = 𝔠 := by
  exact ⟨Geometry.Point d,inferInstance,⟨inferInstance,Geometry.product⟩,
    Geometry.refinement,⟨Geometry.Point.t, Geometry.label_cont,Geometry.label_inj⟩,
    Geometry.continuum d⟩

end BothLayers

end

/-- A single Dowker space solving both covering and submetrizability problems. -/
theorem Conjectures.BookProblems.RealParaDowker : (by
  classical
  exact
    ∃ (X : Type) (_ : TopologicalSpace X),
      (T4Space X ∧ ¬ NormalSpace (X × unitInterval)) ∧
      (∀ U : Set (Set X), (∀ u ∈ U, IsOpen u) → ⋃₀ U = Set.univ →
        ∃ V : Set (Set X), (∀ v ∈ V, IsOpen v ∧ ∃ u ∈ U, v ⊆ u) ∧ ⋃₀ V = Set.univ ∧
          ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
            {v ∈ V | (v ∩ W).Nonempty}.Countable) ∧
      (∃ f : X → ℝ, Continuous f ∧ Function.Injective f) ∧ Cardinal.mk X = Cardinal.continuum) := by
  obtain ⟨d⟩ := BothLayers.geometryExists
  exact BothLayers.finishBoth d
