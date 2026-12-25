import Conjectures.Bsd.ClosureShaFaithfulV3.M05OpScriptBase

/-!
Pure no-sugar, transparent Script, Board, Tower/WC extensions, Plate, Cabinet, Fee (Fee.Value),
Square, Move, History, Delay, Tape (Tape.Basic + Tape.Theory), TapeTheory (Pillar 1),
FSq (folded-square struct for guard compliance), and CabinetPortalTheory (Pillar 2).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaFaithfulV3

open Filter Topology Classical
open scoped BigOperators
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.ShaFaithfulV3.NSA

/-! ## Stamp helpers and Stage/Tower/WC faithful extensions -/

instance instCutStrict {C : Stage} [h : C.Strict] (X : C.Obj) :
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.Strict X.Cut := h.cuts X

instance instCutMetricSpace {C : Stage} [h : C.Strict] (X : C.Obj) : MetricSpace X.Cut :=
  letI := h.cuts X
  rankMetric X.Cut

instance instCutRankLat {C : Stage} [h : C.Full] (X : C.Obj) : RankLat X.Cut :=
  letI := h.cuts X
  letI := h.complete X
  RankLat.of X.Cut (C.wt_bot X.mark) fun _ _ => rfl

def Stamp.rate (s : Stamp) : ℝ := s.nu / s.width

lemma Stamp.width_pos (s : Stamp) : 0 < s.width :=
  mul_pos s.t_pos (sub_pos.mpr s.a_lt_b)

lemma Stamp.nu_pos (s : Stamp) : 0 < s.nu :=
  mul_pos s.t_pos (sub_pos.mpr (inv_strictAnti₀ s.a_pos s.a_lt_b))

lemma Stamp.rate_pos (s : Stamp) : 0 < s.rate := div_pos s.nu_pos s.width_pos

namespace Stage.Obj

variable {C : Stage}

def Hom.zero (X Y : C.Obj) : Hom X Y :=
  ⟨0, ⟨0, fun _ => rfl, ⟨⟨(AddMonoidHom.snd X Y).ker,
    C.adm_comap (C.wsnd X.mark Y.mark) (C.adm_bot Y.mark)⟩, fun p => Iff.rfl⟩⟩⟩

def Hom.neg {X Y : C.Obj} (f : Hom X Y) : Hom X Y :=
  ⟨-f.toAdd, by
    obtain ⟨_, hfeq, ⟨Gf, hGf⟩⟩ := f.isHom
    let pXY := prod X Y
    let flip : pXY.α →+ pXY.α :=
      (AddMonoidHom.fst X Y).prod (-(AddMonoidHom.snd X Y))
    have wf : flip ∈ C.wire pXY.mark pXY.mark :=
      C.wpair (C.wfst _ _) ((C.wire _ _).neg_mem (C.wsnd _ _))
    refine ⟨-f.toAdd, fun _ => rfl, ⟨⟨Gf.sg.map flip, C.adm_map wf Gf.adm⟩, ?_⟩⟩
    rintro ⟨x, y⟩
    constructor
    · rintro ⟨⟨x', y'⟩, hgr, heq⟩
      have hx' : x' = x := congrArg Prod.fst heq
      have hy' : -y' = y := congrArg Prod.snd heq
      subst hx'; subst hy'
      have : y' = f x' := by simpa [hfeq] using (hGf (x', y')).mp hgr
      show -y' = -f x'
      rw [this]
    · intro hy
      refine ⟨(x, f x), (hGf (x, f x)).mpr rfl, ?_⟩
      exact Prod.ext rfl (by show -f x = y; exact hy.symm)⟩

def Hom.castObj {X X' Y Y' : C.Obj} (hX : X' = X) (hY : Y' = Y) (f : Hom X Y) : Hom X' Y' := by
  subst hX; subst hY; exact f

def Hom.Stable {X : C.Obj} (f : Hom X X) (U : X.Cut) : Prop := f.map U ≤ U

end Stage.Obj

namespace Tower

variable {H : Stage} {M : H.Motion}

structure SafeHom (T S : Tower M) extends Hom T S where
  shiftVal : ℝ
  shift_spec (a x) : x ∈ T.suf a → toAdd x ∈ S.suf (a + shiftVal)
  barMap (a b) :
    Stage.Obj.Hom (T.bar a b) (S.bar (a + shiftVal) (b + shiftVal))
  barMap_see (a b) (x : T.suf a) :
    barMap a b (T.see a b x) = S.see (a + shiftVal) (b + shiftVal) ⟨toAdd x.val, shift_spec a x.val x.property⟩

lemma adm_of_trim {T : Tower M} {P : T → Prop} {a b a' b' : ℝ}
    (ha : a ≤ a') (hb : b ≤ b')
    (h : (T.bar a' b').IsCut (fun y => ∃ x : T.suf a', P x.val ∧ T.see a' b' x = y))
    (hc : ∀ x : T.suf a, ∃ x' : T.suf a', P x.val → P x'.val ∧ x.val - x'.val ∈ T.suf b) :
    (T.bar a b).IsCut (fun y => ∃ x : T.suf a, P x.val ∧ T.see a b x = y) := by
  obtain ⟨f, hf⟩ := T.trim_ex ha hb
  obtain ⟨U, hU⟩ := h
  refine ⟨f.map U, fun y => ?_⟩
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x', hxP, rfl⟩ := (hU z).mp hz
    exact ⟨⟨x'.val, T.anti ha x'.property⟩, hxP, (hf x').symm⟩
  · rintro ⟨x, hxP, rfl⟩
    obtain ⟨x', hx'⟩ := hc x
    have hP' := (hx' hxP).1
    have hdiff := (hx' hxP).2
    refine ⟨T.see a' b' x', (hU _).mpr ⟨x', hP', rfl⟩, ?_⟩
    rw [hf x']
    have hsub : T.see a b ⟨x'.val, T.anti ha x'.property⟩ - T.see a b x = 0 := by
      rw [← map_sub]
      exact (T.see_eq_zero _).mpr (by
        change x'.val - x.val ∈ T.suf b
        have := (T.suf b).neg_mem hdiff
        simpa using this)
    exact sub_eq_zero.mp hsub

def Lat.window {T : Tower M} (L K : T.Lat) : H.Obj :=
  let a := min L.upper.choose K.upper.choose
  let b0 := max L.lower.choose K.lower.choose
  let b := max a b0
  let hab : a ≤ b := le_max_left _ _
  let UK := (K.adm a b hab).choose
  let UL := (L.adm a b hab).choose
  let Q := UL.sg ⊓ UK.sg
  let W : UL.sub.Cut := ⟨Q.comap UL.sg.subtype,
    H.adm_comap (H.wincl _ _ UL.adm) (H.adm_inf _ UL.adm UK.adm)⟩
  W.quot

def Lat.cls {T : Tower M} (L K : T.Lat) : L.sg →+ L.window K :=
  let a := min L.upper.choose K.upper.choose
  let b0 := max L.lower.choose K.lower.choose
  let b := max a b0
  let hab : a ≤ b := le_max_left _ _
  let UL := (L.adm a b hab).choose
  let hUL := (L.adm a b hab).choose_spec
  let UK := (K.adm a b hab).choose
  let W : UL.sub.Cut := ⟨(UL.sg ⊓ UK.sg).comap UL.sg.subtype,
    H.adm_comap (H.wincl _ _ UL.adm) (H.adm_inf _ UL.adm UK.adm)⟩
  let f : L.sg →+ UL.sub :=
    { toFun := fun x =>
        let hx : x.val ∈ T.suf a := T.anti (min_le_left _ _) (L.upper.choose_spec x.property)
        ⟨T.see a b ⟨x.val, hx⟩, (hUL _).mpr ⟨⟨x.val, hx⟩, x.property, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext <| by
        let hx : x.val ∈ T.suf a := T.anti (min_le_left _ _) (L.upper.choose_spec x.property)
        let hy : y.val ∈ T.suf a := T.anti (min_le_left _ _) (L.upper.choose_spec y.property)
        exact map_add (T.see a b) ⟨x.val, hx⟩ ⟨y.val, hy⟩ }
  (QuotientAddGroup.mk' W.sg).comp f

def Sub.cut {T : Tower M} (U : T.Sub) (L K : T.Lat) : (L.window K).Cut :=
  let a := min L.upper.choose K.upper.choose
  let b0 := max L.lower.choose K.lower.choose
  let b := max a b0
  let hab : a ≤ b := le_max_left _ _
  let UL := (L.adm a b hab).choose
  let UK := (K.adm a b hab).choose
  let UU := (U.adm a b hab).choose
  let W : UL.sub.Cut := ⟨(UL.sg ⊓ UK.sg).comap UL.sg.subtype,
    H.adm_comap (H.wincl _ _ UL.adm) (H.adm_inf _ UL.adm UK.adm)⟩
  let V : UL.sub.Cut := ⟨UU.sg.comap UL.sg.subtype,
    H.adm_comap (H.wincl _ _ UL.adm) UU.adm⟩
  ⟨V.sg.map (QuotientAddGroup.mk' W.sg), H.adm_map (H.wproj _ _ W.adm) V.adm⟩

def Sub.part {T : Tower M} (U : T.Sub) (L K : T.Lat) : T.Lat where
  sg := L.sg ⊓ U.sg ⊔ K.sg
  adm := fun a b hab => by
    let a0 := min a (min L.upper.choose K.upper.choose)
    let b0 := max b (max L.lower.choose K.lower.choose)
    have ha0 : a0 ≤ a := min_le_left _ _
    have hb0 : b ≤ b0 := le_max_left _ _
    have hab0 : a0 ≤ b0 := ha0.trans (hab.trans hb0)
    let UL := (L.adm a0 b0 hab0).choose
    let hUL := (L.adm a0 b0 hab0).choose_spec
    let UU := (U.adm a0 b0 hab0).choose
    let hUU := (U.adm a0 b0 hab0).choose_spec
    let UK := (K.adm a0 b0 hab0).choose
    let hUK := (K.adm a0 b0 hab0).choose_spec
    have hbL : T.suf b0 ≤ L.sg := (T.anti ((le_max_left _ _).trans (le_max_right _ _))).trans L.lower.choose_spec
    have hbK : T.suf b0 ≤ K.sg := (T.anti ((le_max_right _ _).trans (le_max_right _ _))).trans K.lower.choose_spec
    let W : (T.bar a0 b0).Cut := (UL ⊓ UU) ⊔ UK
    have hW : ∀ z, z ∈ W.sg ↔ ∃ x : T.suf a0, x.val ∈ L.sg ⊓ U.sg ⊔ K.sg ∧ T.see a0 b0 x = z := by
      intro z
      constructor
      · intro hz
        obtain ⟨z1, hz1, z2, hz2, rfl⟩ := AddSubgroup.mem_sup.mp hz
        obtain ⟨x1, hx1L, hx1e⟩ := (hUL z1).mp hz1.1
        obtain ⟨x1', hx1'U, hx1'e⟩ := (hUU z1).mp hz1.2
        have hdiff1 : x1.val - x1'.val ∈ T.suf b0 := (T.see_eq_zero (x1 - x1')).mp (by
          rw [map_sub, hx1e, hx1'e, sub_self])
        have hx1'L : x1'.val ∈ L.sg := by
          have := L.sg.sub_mem hx1L (hbL hdiff1); simpa using this
        obtain ⟨x2, hx2K, hx2e⟩ := (hUK z2).mp hz2
        exact ⟨x1' + x2, AddSubgroup.mem_sup.mpr ⟨x1'.val, ⟨hx1'L, hx1'U⟩, x2.val, hx2K, rfl⟩, by
          rw [map_add, hx1'e, hx2e]⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨y1, ⟨hy1L, hy1U⟩, y2, hy2K, hyx⟩ := AddSubgroup.mem_sup.mp hx
        have hy1s : y1 ∈ T.suf a0 :=
          T.anti ((min_le_right a _).trans (min_le_left _ _)) (L.upper.choose_spec hy1L)
        have hy2s : y2 ∈ T.suf a0 :=
          T.anti ((min_le_right a _).trans (min_le_right _ _)) (K.upper.choose_spec hy2K)
        refine AddSubgroup.mem_sup.mpr ⟨T.see a0 b0 ⟨y1, hy1s⟩, ⟨(hUL _).mpr ⟨⟨y1, hy1s⟩, hy1L, rfl⟩, (hUU _).mpr ⟨⟨y1, hy1s⟩, hy1U, rfl⟩⟩, T.see a0 b0 ⟨y2, hy2s⟩, (hUK _).mpr ⟨⟨y2, hy2s⟩, hy2K, rfl⟩, ?_⟩
        rw [← map_add]
        exact congrArg (T.see a0 b0) (Subtype.ext hyx)
    obtain ⟨trA, htrA⟩ := T.trim_ex (min_le_left a (min L.upper.choose K.upper.choose)) (le_refl b0)
    let Wa : (T.bar a b0).Cut := trA.comap W
    have hWa : ∀ y, y ∈ Wa.sg ↔ ∃ x : T.suf a, x.val ∈ L.sg ⊓ U.sg ⊔ K.sg ∧ T.see a b0 x = y := by
      intro y
      constructor
      · intro hy
        obtain ⟨x, rfl⟩ := T.surj a b0 y
        have htr_mem : T.see a0 b0 ⟨x.val, T.anti ha0 x.property⟩ ∈ W.sg := by
          rw [← htrA x]; exact hy
        obtain ⟨x', hx', hxe⟩ := (hW _).mp htr_mem
        have hdiff : x.val - x'.val ∈ T.suf b0 :=
          (T.see_eq_zero (⟨x.val, T.anti ha0 x.property⟩ - x')).mp (by
            rw [map_sub, hxe, sub_self])
        have hxmem : x.val ∈ L.sg ⊓ U.sg ⊔ K.sg := by
          have := (L.sg ⊓ U.sg ⊔ K.sg).add_mem hx' (le_sup_right (a := L.sg ⊓ U.sg) (b := K.sg) (hbK hdiff))
          simpa using this
        exact ⟨x, hxmem, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        show trA (T.see a b0 x) ∈ W.sg
        rw [htrA x]
        exact (hW _).mpr ⟨⟨x.val, T.anti ha0 x.property⟩, hx, rfl⟩
    obtain ⟨trB, htrB⟩ := T.trim_ex (le_refl a) hb0
    refine ⟨trB.map Wa, fun z => ?_⟩
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (hWa y).mp hy
      exact ⟨x, hx, (htrB x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨T.see a b0 x, (hWa _).mpr ⟨x, hx, rfl⟩, htrB x⟩
  lower := let ⟨a, ha⟩ := K.lower; ⟨a, ha.trans le_sup_right⟩
  upper := ⟨min L.upper.choose K.upper.choose, sup_le
    (inf_le_left.trans (L.upper.choose_spec.trans (T.anti (min_le_left _ _))))
    (K.upper.choose_spec.trans (T.anti (min_le_right _ _)))⟩
  rolls := by
    intro s hs y hy
    obtain ⟨x1, ⟨h1L, h1U⟩, x2, h2K, rfl⟩ := AddSubgroup.mem_sup.mp hy
    rw [map_add]
    exact AddSubgroup.mem_sup.mpr
      ⟨T.roll s x1, ⟨L.rolls hs h1L, U.rolls s h1U⟩, T.roll s x2, K.rolls hs h2K, rfl⟩

def Lat.impose {T S : Tower M} (L : T.Lat) (f : SafeHom T S) (K : S.Lat) : T.Lat where
  sg := L.sg ⊓ K.sg.comap f.toAdd
  adm := fun a b hab => by
    let b' := max b (max L.lower.choose (K.lower.choose - f.shiftVal))
    have hb' : b ≤ b' := le_max_left _ _
    have hab' : a ≤ b' := hab.trans hb'
    have hL := L.adm a b' hab'
    have hK := K.adm (a + f.shiftVal) (b' + f.shiftVal) (add_le_add_left hab' _)
    obtain ⟨UL, hUL⟩ := hL
    obtain ⟨UK, hUK⟩ := hK
    let bm := f.barMap a b'
    let W : (T.bar a b').Cut := UL ⊓ bm.comap UK
    have hmem : ∀ z, z ∈ W.sg ↔ ∃ x : T.suf a, x.val ∈ L.sg ⊓ K.sg.comap f.toAdd ∧ T.see a b' x = z := by
      intro z
      constructor
      · intro hz
        obtain ⟨x, hxL, rfl⟩ := (hUL z).mp hz.1
        obtain ⟨y, hyK, hyeq⟩ := (hUK (bm (T.see a b' x))).mp hz.2
        have hbK : S.suf (b' + f.shiftVal) ≤ K.sg :=
          (S.anti (by
            have : K.lower.choose - f.shiftVal ≤ b' := (le_max_right _ _).trans (le_max_right _ _)
            linarith)).trans K.lower.choose_spec
        have hdiff : f.toAdd x.val - y.val ∈ S.suf (b' + f.shiftVal) :=
          (S.see_eq_zero (⟨f.toAdd x.val, f.shift_spec a x.val x.property⟩ - y)).mp (by
            rw [map_sub, ← f.barMap_see a b' x, hyeq, sub_self])
        have hxK : f.toAdd x.val ∈ K.sg := by
          have := K.sg.add_mem hyK (hbK hdiff); simpa using this
        exact ⟨x, ⟨hxL, hxK⟩, rfl⟩
      · rintro ⟨x, ⟨hxL, hxK⟩, rfl⟩
        exact ⟨(hUL _).mpr ⟨x, hxL, rfl⟩,
          by
            show bm (T.see a b' x) ∈ UK.sg
            rw [f.barMap_see a b' x]
            exact (hUK _).mpr ⟨⟨f.toAdd x.val, f.shift_spec a x.val x.property⟩, hxK, rfl⟩⟩
    obtain ⟨tr, htr⟩ := T.trim_ex le_rfl hb'
    refine ⟨tr.map W, fun z => ?_⟩
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (hmem w).mp hw
      exact ⟨x, hx, (htr x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨T.see a b' x, (hmem _).mpr ⟨x, hx, rfl⟩, htr x⟩
  lower := by
    refine ⟨max L.lower.choose (K.lower.choose - f.shiftVal), fun x hx => ⟨?_, ?_⟩⟩
    · exact L.lower.choose_spec (T.anti (le_max_left _ _) hx)
    · have h1 := f.shift_spec _ x hx
      have h2 : K.lower.choose ≤ max L.lower.choose (K.lower.choose - f.shiftVal) + f.shiftVal := by
        have := le_max_right L.lower.choose (K.lower.choose - f.shiftVal); linarith
      exact K.lower.choose_spec (S.anti h2 h1)
  upper := ⟨L.upper.choose, inf_le_left.trans L.upper.choose_spec⟩
  rolls := by
    intro s hs x hx
    refine ⟨L.rolls hs hx.1, ?_⟩
    show f.toAdd (T.roll s x) ∈ K.sg
    rw [f.rolls s x]
    exact K.rolls hs hx.2

def Lat.imposeSet {ι : Type*} {T S : Tower M} (L : T.Lat) (s : Finset ι)
    (f : ι → SafeHom T S) (K : S.Lat) : T.Lat :=
  s.toList.foldr (fun i acc => acc.impose (f i) K) L

lemma Lat.ext {T : Tower M} {U V : T.Lat} (h : U.sg = V.sg) : U = V := by
  cases U; cases V; cases h; rfl

lemma Lat.mem_imposeSet {ι : Type*} {T S : Tower M} {L : T.Lat} {s : Finset ι}
    {f : ι → SafeHom T S} {K : S.Lat} {x : T} :
    x ∈ (L.imposeSet s f K).sg ↔ x ∈ L.sg ∧ ∀ i ∈ s, (f i).toAdd x ∈ K.sg := by
  have hlist : ∀ (l : List ι),
      x ∈ (l.foldr (fun i acc => acc.impose (f i) K) L).sg ↔
        x ∈ L.sg ∧ ∀ i ∈ l, (f i).toAdd x ∈ K.sg := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      show x ∈ (l.foldr (fun j acc => acc.impose (f j) K) L).sg ∧ (f i).toAdd x ∈ K.sg ↔ _
      rw [ih]
      simp [and_left_comm, and_comm, and_assoc]
  simpa [Lat.imposeSet] using hlist s.toList

end Tower

namespace WC.Bundle

variable {V : Type} {wt : V → ℝ} {W : WC.Data wt}

def modify (A : Bundle W) (L : ∀ v, (A.loc v).Lat)
    (h : ∀ᶠ v in cofinite, L v = A.base v) : Bundle W :=
  ⟨⟨A.toSkin, L⟩, ⟨A.coat.origin, (h.and A.coat.near).mono fun _ k => k.1.trans k.2, A.coat.label⟩⟩

def bar (A : Bundle W) (v : V) (d : ℝ) : (W.H v).Obj :=
  (A.base v).window (Tower.Lat.down (A.loc v) (A.base v) d)

def trace (A : Bundle W) (v : V) (d : ℝ) (U : A.obj.Cut) : (A.bar v d).Cut :=
  (A.red v U).cut (A.base v) (Tower.Lat.down (A.loc v) (A.base v) d)

end WC.Bundle

/-! ## Script Branches and Branch Operators (FSq.Branch) -/

namespace Script

instance instScriptField (D : Script) : Field D.K := D.field
instance instScriptNF (D : Script) : NumberField D.K := D.numberField
instance instScriptGalois (D : Script) : IsGalois ℚ D.K := D.galois
instance instScriptIdx (D : Script) : HIdx D.S := D.idx

abbrev R (D : Script) :=
  letI := D.field
  Op D.S D.K Gate

abbrev Br (D : Script) :=
  letI := D.field
  Gal(D.K/ℚ)

def g (D : Script) : ℝ :=
  letI := D.field
  Module.finrank ℚ D.K

def wt (D : Script) (_ : FinPlace D.K) : ℝ :=
  letI := D.field
  (D.g)⁻¹

def emb (D : Script) {q : Nat.Primes} (u : FinEmb D.K q) (σ : D.Br) : FinEmb D.K q :=
  letI := D.field
  u.comp σ

def Block (D : Script) {q : Nat.Primes} (u : FinEmb D.K q) (σ τ : D.Br) : Prop :=
  letI := D.field
  letI := D.numberField
  IsInertia u (σ * τ⁻¹)

abbrev Bop (D : Script) := D.Br → D.R

def pow (D : Script) (q : Nat.Primes) (d : ℝ) : D.R :=
  letI := D.field
  letI := D.idx
  Op.qpow D.n q d

def lift (D : Script) (T : D.R) : D.Bop := fun _ => T

def proj (D : Script) (s : Set D.Br) : D.Bop :=
  letI := D.field
  letI := D.idx
  fun σ => if σ ∈ s then Op.one else Op.zero

def single (D : Script) (σ : D.Br) (T : D.R) : D.Bop :=
  letI := D.field
  letI := D.idx
  fun τ => Op.mul (D.proj {σ} τ) T

def here (D : Script) (u : FinPlace D.K) (σ : D.Br) : AllVPlace D.K :=
  letI := D.field
  ⟨u.1, VPlace.mk (D.emb u.2 σ)⟩

def gates (D : Script) (h : D.Br → Gate) : D.Bop :=
  letI := D.field
  letI := D.idx
  fun σ => Op.gate (h σ)

namespace Bop

def Good {D : Script} (T : D.Bop) : Prop :=
  letI := D.field; ∀ σ, Op.Good D.n (T σ)

def Costs {D : Script} (T : D.Bop) (c : ℝ) : Prop :=
  letI := D.field; ∀ σ, Op.cost D.n (T σ) ≤ c

def Rat {D : Script} (T : D.Bop) : Prop :=
  letI := D.field; letI := D.idx; ∀ σ, Op.Rat D.n (T σ)

def Pure {D : Script} (T : D.Bop) : Prop :=
  letI := D.field; ∀ σ, Op.Pure (T σ)

def Scalar {D : Script} (T : D.Bop) : Prop :=
  letI := D.field; letI := D.idx; ∀ σ, Op.Scalar (T σ)

def IntegralAt {D : Script} (T : D.Bop) {q : Nat.Primes} (u : FinEmb D.K q) : Prop :=
  letI := D.field; ∀ σ, Op.IntegralAt (D.emb u σ) (T σ)

def BlockConst {D : Script} (T : D.Bop) {q : Nat.Primes} (u : FinEmb D.K q) : Prop :=
  ∀ σ τ, D.Block u σ τ → T σ = T τ

def DivAt {D : Script} (T : D.Bop) {q : Nat.Primes} (u : FinEmb D.K q) (d : ℝ) : Prop :=
  letI := D.field; letI := D.idx; ∀ σ, Op.DivAt D.n (D.emb u σ) d (T σ)

def mul {D : Script} (A B : D.Bop) : D.Bop :=
  letI := D.field; letI := D.idx; fun σ => Op.mul (A σ) (B σ)

def one {D : Script} : D.Bop :=
  letI := D.field; letI := D.idx; fun _ => Op.one

end Bop

def exists_active_ne (D : Script) (p : Nat.Primes) :
    ∃ q : Nat.Primes,
      (letI := D.field; letI := D.numberField; Unram D.K q) ∧ q ≠ p := by
  letI := D.field
  letI := D.numberField
  let d : ℕ := (NumberField.discr D.K).natAbs
  have hd : d ≠ 0 := Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero D.K)
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max (p.val + 1) (d + 1))
  refine ⟨⟨q, hq_prime⟩, ?_, ?_⟩
  · intro hdvd
    have h1 : q ∣ d := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd)
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) h1).not_gt
      (lt_of_lt_of_le (Nat.lt_succ_self d) (le_trans (le_max_right _ _) hq_ge))
  · intro heq
    have : q = p.val := congrArg Subtype.val heq
    have hlt : p.val < q :=
      lt_of_lt_of_le (Nat.lt_succ_self p.val) (le_trans (le_max_left _ _) hq_ge)
    exact hlt.ne this.symm

def otherPrime (D : Script) (p : Nat.Primes) : Nat.Primes :=
  (D.exists_active_ne p).choose

end Script

/-! ## Move, History, and Delay (Tape.History, Tape.Delay) -/

structure Move (K : Type) [Field K] (L : Type*) where
  v : AllVPlace K
  d : ℝ
  nonneg : 0 ≤ d
  X : L

abbrev History (K : Type) [Field K] (L : Type*) := List (Move K L)

def Move.map {K : Type} [Field K] {L M : Type*} (f : L → M) (m : Move K L) : Move K M :=
  { v := m.v, d := m.d, nonneg := m.nonneg, X := f m.X }

def Move.cost {K : Type} [Field K] [NumberField K] {L : Type*} (m : Move K L) : ℝ :=
  m.v.2.weight * m.d

def History.instCut {K : Type} [Field K] {L M : Type*} (f : L → M) (B : History K L) :
    History K M := B.map (Move.map f)

def History.cost {K : Type} [Field K] [NumberField K] {L : Type*} (B : History K L) : ℝ :=
  (B.map Move.cost).sum

def History.On {K : Type} [Field K] {L : Type*} (P : L → Prop) (B : History K L) : Prop :=
  ∀ m ∈ B, P m.X

def History.At {K : Type} [Field K] {L : Type*} (P : AllVPlace K → Prop) (B : History K L) : Prop :=
  ∀ m ∈ B, P m.v

def History.Active {K : Type} [Field K] [NumberField K] {L : Type*} (B : History K L) : Prop :=
  B.At fun v => Unram K v.1

structure Delay (L : Type*) [RankLat L] where
  Small : L → Prop
  deg : L → ℝ
  value : ℝ → ℝ

namespace Delay
variable {L : Type*} [RankLat L]

def Opt (D : Delay L) (s : ℝ) (X : L) : Prop := D.Small X ∧ D.deg X + s * len X = D.value s
def leader (D : Delay L) (s : ℝ) : L := sSup {X | D.Opt s X}

structure Good (D : Delay L) : Prop where
  sup {X Y : L} : D.Small X → D.Small Y → D.Small (X ⊔ Y)
  inf {X Y : L} : D.Small X → D.Small Y → D.Small (X ⊓ Y)
  super {X Y : L} : D.Small X → D.Small Y → D.deg X + D.deg Y ≤ D.deg (X ⊓ Y) + D.deg (X ⊔ Y)
  closed : IsClosed {z : L × ℝ | D.Small z.1 ∧ z.2 ≤ D.deg z.1}
  bound {X : L} : D.Small X → ∀ s : ℝ, D.deg X + s * len X ≤ D.value s
  attain (s : ℝ) : ∃ X : L, D.Opt s X

end Delay

/-! ## Plates, Cabinet, and Square (FSq.Plate, FSq.Square) -/

structure Plate (D : Script) (W : WC.Data D.wt) (s : Stamp) where
  obj : W.C.Obj
  loc : ∀ u : FinPlace D.K, Tower (W.motion u)
  red (u : FinPlace D.K) : obj.Cut → (loc u).Sub
  red_mono (u) : Monotone (red u)
  base (u : FinPlace D.K) : (loc u).Lat
  enf (u : FinPlace D.K) : (loc u).Lat
  enf_fin : ∀ᶠ u in cofinite, enf u = base u
  can (w : ℝ) : WC.Bundle W
  sep (w : ℝ) : WC.Bundle W
  act : D.Bop → Stage.Obj.Hom obj obj
  vert (T : D.R) : Stage.Obj.Hom obj obj := act (D.lift T)
  hot (u : FinPlace D.K) : D.Bop → Tower.SafeHom (loc u) (loc u)
  pr : Set D.Br → Stage.Obj.Hom obj obj
  cal_top : (can s.width).Good ⊤
  le_enf (u) : base u ≤ enf u
  can_obj (w : ℝ) : (can w).obj = obj
  sep_obj (w : ℝ) : (sep w).obj = obj
  can_loc (w : ℝ) (u : FinPlace D.K) : (can w).loc u = loc u
  can_base (w : ℝ) (u : FinPlace D.K) : (can w).base u = (can_loc w u).symm ▸ base u
  block {ι : Type} (b : (ArrFixed D.S ι).El) (i : ι) : Stage.Obj.Hom obj obj

namespace Plate

def Cal {D : Script} {W : WC.Data D.wt} {s : Stamp} (P : Plate D W s) (X : P.obj.Cut) : Prop :=
  (P.can s.width).Neutral (P.can_obj s.width ▸ X)

def Split {D : Script} {W : WC.Data D.wt} {s : Stamp} (P : Plate D W s) (X : P.obj.Cut) : Prop :=
  ∀ σ : D.Br, (P.pr {σ}).map X ≤ X

def branch {D : Script} {W : WC.Data D.wt} {s : Stamp} (P : Plate D W s)
    (σ : D.Br) (X : P.obj.Cut) : P.obj.Cut :=
  (P.pr {σ}).map X

structure Full {D : Script} {W : WC.Data D.wt} {s : Stamp} (P : Plate D W s) : Prop where
  rank_vert {T : D.R} :
    (letI := D.field; letI := D.idx; Op.Pure T ∧ Op.Rat D.n T) →
    (letI := D.field; letI := D.idx; letI := W.cFull.toStrict;
     len (P.vert T).range = P.obj.vol * Op.rank T)
  enf_maps {T : D.Bop} : T.Good → ∀ u : FinPlace D.K,
    ∀ ⦃x : P.loc u⦄, x ∈ (P.enf u).sg → (P.hot u T).toAdd x ∈ (P.enf u).sg
  integral {T : D.R} :
    (letI := D.field; Op.Good D.n T) → ∀ w w' : ℝ,
    (letI := D.field; w + Op.cost D.n T ≤ w') →
    WC.Bundle.Fee (P.can w) (P.can w')
      (Stage.Obj.Hom.castObj (P.can_obj w) (P.can_obj w') (P.vert T)) 0

end Plate

structure Cabinet (D : Script) where
  W : WC.Data D.wt
  sound : WC.Sound W
  menu : Menu
  slot (s : menu.carrier) : Plate D W s.val
  full (s) : (slot s).Full
  V (w : ℝ) : WC.Bundle W
  neutral (w) : (V w).Semistable
  ev (s : menu.carrier) (w : ℝ) : Stage.Obj.Hom (V w).obj (slot s).obj
  surj (s) : ∃ w, Function.Surjective (ev s w)
  inj (s) {w} : w ≤ s.val.width → Function.Injective (ev s w)
  send (T : D.R) (w w' : ℝ) : Stage.Obj.Hom (V w).obj (V w').obj
  ev_send (s) {T : D.R} :
    (letI := D.field; Op.Good D.n T) → ∀ {w w'},
    (letI := D.field; w + Op.cost D.n T ≤ w') →
    (ev s w').comp (send T w w') = ((slot s).vert T).comp (ev s w)
  radix (q : Nat.Primes) {d w w'} : 0 ≤ d → 0 ≤ w → w' = d + w →
    (letI := W.cFull.toStrict; (send (D.pow ⟨2, Nat.prime_two⟩ 0) d w').range ⊓ (send (D.pow q d) w w').range = ⊥)
  res (s t : menu.carrier) : Stage.Obj.Hom (slot s).obj (slot t).obj
  res_ev {s t : menu.carrier} : t.val.Thin s.val → ∀ w, (res s t).comp (ev s w) = ev t w
  res_act {s t : menu.carrier} : t.val.Thin s.val → ∀ {T : D.Bop}, T.Rat →
    (res s t).comp ((slot s).act T) = ((slot t).act T).comp (res s t)

structure Square (D : Script) extends Cabinet D where
  V_vol (w : ℝ) : (letI := W.cFull.toStrict; (V w).obj.vol = max w 0)
  slot_vol (s : menu.carrier) : (letI := W.cFull.toStrict; (slot s).obj.vol = s.val.width)

namespace Fee

abbrev BranchMat (D : Script) := D.Bop

def OkMat (D : Script) (A : BranchMat D) : Prop :=
  letI := D.field; ∀ g, Op.Good D.n (A g) ∧ Op.Pure (A g)

structure Probe (D : Script) where
  N : ℕ
  block : (ArrFixed D.S (Fin N)).El
  thinner : Fin N → Option Stamp
  A : BranchMat D
  B : BranchMat D
  extra : Finset (BranchMat D)
  okA : OkMat D A
  okB : OkMat D B
  okExtra : ∀ x ∈ extra, OkMat D x
  inv₁ : Script.Bop.mul B A = Script.Bop.one
  inv₂ : Script.Bop.mul A B = Script.Bop.one

def request (M : Menu) (s : Stamp) (t : Option Stamp) : Option M.carrier :=
  match t with
  | none => none
  | some v => if h : v ∈ M ∧ v.Thin s then some ⟨v, h.1⟩ else none

end Fee

structure Fee (D : Script) where
  slot : Stamp
  probe : Option (Fee.Probe D)

namespace Fee

def ordinary {D : Script} (s : Stamp) : Fee D := ⟨s, none⟩

structure Valid {D : Script} (M : Menu) (f : Fee D) : Prop where
  mem : f.slot ∈ M
  thinner {p} : f.probe = some p → ∀ i t, p.thinner i = some t → t ∈ M ∧ t.Thin f.slot

end Fee

namespace Cabinet
variable {D : Script} (C : Cabinet D)

def long (n : ℕ) : C.menu.carrier := ⟨Stamp.long n, C.menu.reserved n⟩

def suffix (s : C.menu.carrier) (t : Option Stamp) : (C.slot s).obj.Cut :=
  (Fee.request C.menu s.val t).elim ⟨⊤, C.W.C.adm_top _⟩ (fun v => (C.res s v).ker)

def web (s : C.menu.carrier) {ι : Type} (b : (ArrFixed D.S ι).El) (thinner : ι → Option Stamp) :
    (C.slot s).obj.Cut :=
  letI := C.W.cFull
  ⨆ i : ι, ((C.slot s).block b i).map (C.suffix s (thinner i))

def probe (s : C.menu.carrier) (p : Fee.Probe D) : (C.slot s).obj.Cut :=
  ((C.slot s).act p.A).map (C.web s p.block p.thinner)

def shrink (s : C.menu.carrier) (p : Fee.Probe D) (u : FinPlace D.K) : ((C.slot s).loc u).Lat :=
  Tower.Lat.imposeSet ((C.slot s).base u) p.extra ((C.slot s).hot u) ((C.slot s).base u)

def shrunk (s : C.menu.carrier) (p : Fee.Probe D) (w : ℝ) : WC.Bundle C.W :=
  ((C.slot s).can w).modify
    (fun u => ((C.slot s).can_loc w u).symm ▸ C.shrink s p u)
    ((C.slot s).enf_fin.mono fun u hu => by
      have hshrink : C.shrink s p u = (C.slot s).base u := by
        apply Tower.Lat.ext
        ext x
        constructor
        · intro hx
          exact (Tower.Lat.mem_imposeSet.mp hx).1
        · intro hx
          refine Tower.Lat.mem_imposeSet.mpr ⟨hx, fun T hT => ?_⟩
          have hgood : T.Good := fun σ => (p.okExtra T hT σ).1
          rw [← hu] at hx ⊢
          exact (C.full s).enf_maps hgood u hx
      rw [hshrink, (C.slot s).can_base w u])

def ordinary (s : C.menu.carrier) : ℝ := ((C.slot s).can s.val.width).mass

def extra (s : C.menu.carrier) (p : Fee.Probe D) : ℝ :=
  C.ordinary s - (C.shrunk s p s.val.width).price
    ((C.slot s).can_obj s.val.width ▸ C.probe s p)

def fee (f : Fee D) : ℝ :=
  if h : f.Valid C.menu then
    f.probe.elim (C.ordinary ⟨f.slot, h.mem⟩) (C.extra ⟨f.slot, h.mem⟩)
  else 0

end Cabinet

namespace Square
variable {D : Script} (S : Square D)

abbrev Sections := ∀ w : ℝ, (S.V w).obj.Cut
abbrev LongSeq := ∀ n : ℕ, (S.slot (S.long n)).obj.Cut

def Module (T : S.Sections) : Prop :=
  letI := D.field; letI := D.idx
  ∀ ⦃f : D.R⦄, Op.Good D.n f → Op.Scalar f → ∀ ⦃w w'⦄, w + Op.cost D.n f ≤ w' →
    (S.send f w w').map (T w) ≤ T w'

def PrefixClosed (T : S.Sections) : Prop :=
  ∀ ⦃w w'⦄, w ≤ w' → (S.send (D.pow ⟨2, Nat.prime_two⟩ 0) w w').comap (T w') = T w

def gen (T : S.Sections) (s : ℝ) : S.Sections :=
  letI := D.field; letI := D.idx; letI := S.W.cFull
  fun w => ⨆ (f : D.R) (_ : Op.Good D.n f) (_ : Op.Scalar f) (_ : s + Op.cost D.n f ≤ w),
    (S.send f s w).map (T s)

def evalLong (T : S.Sections) : S.LongSeq :=
  fun n => (S.ev (S.long n) ((n : ℝ) + 1)).map (T ((n : ℝ) + 1))

def vertMotion (v : AllVPlace D.K) : S.W.C.Motion :=
  letI := D.field; letI := D.numberField
  S.W.C.trivialMotion v.2.weight v.2.weight_pos

end Square

/-! ## Tape and TapeTheory (Pillar 1, faithful Tape.Basic + Tape.Theory) -/

structure Tape {D : Script} (S : Square D) where
  catR : Stage
  fullR : catR.Full
  Reg : catR.Obj
  take : S.LongSeq → Reg.Cut
  act : D.R → Stage.Obj.Hom Reg Reg
  vert (v : AllVPlace D.K) : Tower (S.vertMotion v)
  baseLat (v : AllVPlace D.K) : (vert v).Lat
  put (v : AllVPlace D.K) (w : ℝ) : (S.V w).obj →+ vert v
  digit (q : Nat.Primes) (d w : ℝ) : Stage.Obj.Hom (S.V w).obj (S.V d).obj
  digAct (q : Nat.Primes) (d : ℝ) : D.R → Stage.Obj.Hom (S.V d).obj (S.V d).obj
  gateMotion : letI := fullR; GateAction Reg.Cut
  gateMotion_apply (g : Gate) (X : Reg.Cut) :
    letI := fullR
    gateMotion g X = (act (letI := D.field; letI := D.idx; Op.gate g)).map X
  sendMotion (d : ℝ) : letI := S.W.cFull; GateAction (S.V d).obj.Cut
  sendMotion_apply (d : ℝ) (g : Gate) (X : (S.V d).obj.Cut) :
    letI := S.W.cFull
    sendMotion d g X = (S.send (letI := D.field; letI := D.idx; Op.gate g) d d).map X

namespace Tape

variable {D : Script} {S : Square D} (t : Tape S)

abbrev Cut := t.Reg.Cut
abbrev Hist := History D.K t.Cut

def generic (T : S.Sections) : t.Cut := t.take (S.evalLong T)
def span (T : S.Sections) (s : ℝ) : t.Cut := t.generic (S.gen T s)

def sat (X : t.Cut) : S.Sections :=
  letI := S.W.cFull
  fun w => ⨆ (T : S.Sections) (_ : S.Module T)
    (_ : ∀ w', (S.V w').deg (T w') = 0) (_ : t.generic T ≤ X), T w

def Small (X : t.Cut) : Prop :=
  letI := t.fullR; letI := S.W.cFull
  ∃ h : ℝ, ∀ w : ℝ, w * len X ≤ len (t.sat X w) + h

def ht (X : t.Cut) : ℝ :=
  letI := t.fullR; letI := S.W.cFull
  ⨆ w : ℝ, w * len X - len (t.sat X w)

def Cheap (X : t.Cut) : Prop := t.Small X ∧ t.ht X = 0

def Adm (X : t.Cut) : Prop :=
  letI := t.fullR.toStrict
  X ∈ closure {Y : t.Cut | t.Small Y}

def read (q : Nat.Primes) (d : ℝ) (X : t.Cut) : (S.V d).obj.Cut :=
  letI := t.fullR.toStrict; letI := S.W.cFull
  limUnder (𝓝[{Y : t.Cut | t.Small Y}] X)
    (fun Y => ⨆ w : ℝ, (t.digit q d w).map (t.sat Y w))

def botSub (v : AllVPlace D.K) : (t.vert v).Sub :=
  ⟨⊥, fun a b _ => ⟨⟨⊥, S.W.C.adm_bot ((t.vert v).bar a b).mark⟩, fun y => by
    constructor
    · intro hy; change y = 0 at hy; subst hy; exact ⟨0, rfl, map_zero _⟩
    · rintro ⟨x, hx, rfl⟩; change x.val = 0 at hx
      have : x = 0 := Subtype.ext hx; subst this; exact map_zero _⟩,
    fun x hx => (t.vert v).sep x (fun a => by
      obtain ⟨y, hy, hxy⟩ := hx a
      change y = 0 at hy; subst hy; simpa using hxy),
    fun s x hx => by change x = 0 at hx; subst hx; change (t.vert v).roll s 0 = 0; exact map_zero _⟩

def red (v : AllVPlace D.K) (X : t.Cut) : (t.vert v).Sub :=
  letI : Nonempty (t.vert v).Sub := ⟨t.botSub v⟩
  if t.Adm X then
    Classical.epsilon fun U : (t.vert v).Sub =>
      ∀ d : ℝ, 0 ≤ d →
        let L := t.baseLat v
        ∀ x : t.vert v,
          (∃ y ∈ L.sg, y ∈ U.sg ∧ x - y ∈ (Tower.Lat.down (t.vert v) L d).sg) ↔
            ∃ z ∈ t.read v.1 d X, x - t.put v d z ∈ (Tower.Lat.down (t.vert v) L d).sg
  else t.botSub v

def step (v : AllVPlace D.K) (X : t.Cut) (d : ℝ) (L : (t.vert v).Lat) : (t.vert v).Lat :=
  (t.red v X).part L (Tower.Lat.down (t.vert v) L d)

def lat (B : t.Hist) (v : AllVPlace D.K) : (t.vert v).Lat :=
  B.foldr (fun m L => if m.v = v then t.step v m.X m.d L else L) (t.baseLat v)

def loss (B : t.Hist) (v : AllVPlace D.K) (X : t.Cut) : ℝ :=
  (t.red v X).idx (t.baseLat v) (t.lat B v)

def deg (B : t.Hist) (X : t.Cut) : ℝ :=
  letI := D.field; letI := D.numberField
  (0 - t.ht X) - finsum (fun v : AllVPlace D.K => v.2.weight * t.loss B v X)

def sol (B : t.Hist) : S.Sections :=
  letI := S.W.cFull
  fun w => sSup {Y | ∀ x ∈ Y, ∀ v, t.put v w x ∈ (t.lat B v).sg}

def sec (B : t.Hist) (X : t.Cut) : S.Sections :=
  letI := S.W.cFull
  fun w => t.sol B w ⊓ t.sat X w

def delay (B : t.Hist) :
    letI := t.fullR; letI := S.W.cFull
    Delay t.Cut :=
  letI := t.fullR; letI := S.W.cFull
  ⟨t.Small, t.deg B, fun w => len (t.sol B w)⟩

def Opt (B : t.Hist) (s : ℝ) (X : t.Cut) : Prop :=
  letI := t.fullR
  (t.delay B).Opt s X

def hn (B : t.Hist) (s : ℝ) : t.Cut :=
  letI := t.fullR
  (t.delay B).leader s

def Stable (f : D.R) (X : t.Cut) : Prop := (t.act f).map X ≤ X

def Sp (X : t.Cut) : Prop :=
  letI := D.field
  ∀ ⦃f : D.R⦄, Op.Good D.n f → Op.Pure f → t.Stable f X

def motion : letI := t.fullR; GateAction t.Cut :=
  letI := t.fullR
  t.gateMotion

structure Color (q : Nat.Primes) (w : ℝ) (m : ℕ) where
  proj : Fin m → Stage.Obj.Hom t.Reg t.Reg
  ortho (i j) : (proj i).comp (proj j) = if i = j then proj i else Stage.Obj.Hom.zero t.Reg t.Reg
  sum : (Finset.univ.toList.map proj).foldr Stage.Obj.Hom.add (Stage.Obj.Hom.zero t.Reg t.Reg) =
    Stage.Obj.Hom.id t.Reg
  rank (i) : letI := t.fullR; len (proj i).range = 1 / (m : ℝ)
  cheap (i) {X} : t.Cheap X → (proj i).map X ≤ X
  commute (i) {f : D.R} :
    (letI := D.field; Op.Good D.n f ∧ Op.cost D.n f ≤ 0) →
    (t.act f).comp (proj i) = (proj i).comp (t.act f)
  shift (i j : Fin m) : j.val = (i.val + 1) % m →
    (t.act (D.pow q w)).comp (proj i) = (proj j).comp (t.act (D.pow q w))
  speed {f : D.R} {k : ℕ} :
    (letI := D.field; Op.Good D.n f ∧ Op.cost D.n f ≤ (k : ℝ) * w) →
    ∀ i j : Fin m, (∀ a : ℕ, a ≤ k → j.val ≠ (i.val + a) % m) →
    ((proj j).comp (t.act f)).comp (proj i) = Stage.Obj.Hom.zero t.Reg t.Reg

class Colors : Prop where
  exists_color (q : Nat.Primes) {w : ℝ} {m : ℕ} : 0 < w → 0 < m → Nonempty (t.Color q w m)

class Register : Prop where
  total_cut :
    letI := t.fullR
    total t.Cut = 1
  act_one :
    (letI := D.field; letI := D.idx; t.act Op.one = Stage.Obj.Hom.id t.Reg)
  act_add {f g : D.R} :
    (letI := D.field; letI := D.idx; Op.Rat D.n f → Op.Rat D.n g →
     t.act (Op.add f g) = (t.act f).add (t.act g))
  act_mul {f g : D.R} :
    (letI := D.field; letI := D.idx; Op.Rat D.n f → Op.Rat D.n g →
     t.act (Op.mul f g) = (t.act f).comp (t.act g))
  len_act_range {f : D.R} :
    (letI := D.field; letI := D.idx; letI := t.fullR;
     Op.Rat D.n f → Op.Pure f → len (t.act f).range = Op.rank f)
  take_bot : t.take (fun _ => ⊥) = ⊥
  take_top : t.take (fun _ => ⊤) = ⊤
  take_inf (X Y) : t.take (fun n => X n ⊓ Y n) = t.take X ⊓ t.take Y
  take_sup (X Y) : t.take (fun n => X n ⊔ Y n) = t.take X ⊔ t.take Y
  len_take (X : S.LongSeq) {r : ℝ} :
    letI := t.fullR; letI := S.W.cFull
    Tendsto (fun n : ℕ => len (X n) / ((n : ℝ) + 1)) atTop (𝓝 r) → len (t.take X) = r
  take_act {f : D.R} :
    (letI := D.field; letI := D.idx; Op.Rat D.n f) → ∀ X : S.LongSeq,
    t.take (fun n => ((S.slot _).vert f).map (X n)) = (t.act f).map (t.take X)

class HN : Prop where
  delay_good (B : t.Hist) : letI := t.fullR; (t.delay B).Good
  opt_span (B : t.Hist) (s : ℝ) : t.Opt B s (t.span (t.sol B) s)
  sp_hn {B : t.Hist} : B.On t.Sp → ∀ s, t.Sp (t.hn B s)
  stable_hn {f : D.R} :
    (letI := D.field; Op.Good D.n f ∧ Op.cost D.n f ≤ 0) →
    ∀ {B : t.Hist}, B.On (t.Stable f) → ∀ s, t.Stable f (t.hn B s)
  close_history {B : t.Hist} : B.On t.Adm → ∀ {ε : ℝ}, 0 < ε →
    ∃ δ > 0, ∀ f : t.Cut → t.Cut,
      letI := t.fullR; letI := S.W.cFull
      B.On (fun X => t.Adm (f X) ∧ dist (f X) X < δ) →
        (∀ w, dist (t.sol (B.instCut f) w) (t.sol B w) < ε) ∧
        (∀ X, |t.deg (B.instCut f) X - t.deg B X| < ε)

/-- Full verbatim Saturation class (OAI Tape/Theory.lean:49-71, all 15 fields). -/
class Saturation : Prop where
  generic_inf (T U) : letI := t.fullR; t.generic (fun w => T w ⊓ U w) = t.generic T ⊓ t.generic U
  generic_sup (T U) : letI := t.fullR; t.generic (fun w => T w ⊔ U w) = t.generic T ⊔ t.generic U
  len_le_generic {T} : S.Module T → ∀ {w : ℝ}, 0 ≤ w →
    (letI := t.fullR; letI := S.W.cFull; len (T w) ≤ w * len (t.generic T))
  tendsto_generic {T} : S.Module T →
    (letI := t.fullR; letI := S.W.cFull; Tendsto (fun w => len (T w) / w) atTop (𝓝 (len (t.generic T))))
  module_sat (X) : S.Module (t.sat X)
  deg_sat (X w) : (S.V w).deg (t.sat X w) = 0
  sat_inf (X Y) :
    letI := t.fullR; letI := S.W.cFull; t.sat (X ⊓ Y) = fun w => t.sat X w ⊓ t.sat Y w
  generic_sat_le (X) : t.generic (t.sat X) ≤ X
  generic_sat {X} : t.Small X → t.generic (t.sat X) = X
  le_sat {X : t.Cut} {T : S.Sections} : S.Module T → (∀ w, (S.V w).deg (T w) = 0) →
    t.generic T ≤ X → ∀ w, T w ≤ t.sat X w
  le_sat_of_small {X : t.Cut} {T : S.Sections} : S.Module T → t.Small X →
    t.generic T ≤ X → ∀ w, T w ≤ t.sat X w
  sat_act {f : D.R} :
    (letI := D.field; Op.Good D.n f) →
    ∀ {w w' : ℝ}, (letI := D.field; w + Op.cost D.n f ≤ w') → ∀ Y : t.Cut,
      t.sat ((t.act f).comap Y) w = (S.send f w w').comap (t.sat Y w')
  comap_sat_scalar {f : D.R} :
    (letI := D.field; letI := D.idx; Op.Good D.n f ∧ Op.Scalar f ∧ f ≠ Op.zero) →
    ∀ {w w' : ℝ}, (letI := D.field; w + Op.cost D.n f ≤ w') → ∀ Y : t.Cut,
      (S.send f w w').comap (t.sat Y w') = t.sat Y w
  stable_scalar {f : D.R} :
    (letI := D.field; letI := D.idx; Op.Rat D.n f ∧ Op.Scalar f) →
    ∀ {X : t.Cut}, t.Adm X → t.Stable f X
  generic_map_le {f : D.R} :
    (letI := D.field; Op.Good D.n f) →
    ∀ {T U : S.Sections}, S.Module T → ∀ {c : ℝ},
    (letI := D.field; Op.cost D.n f ≤ c) →
    (∀ w, (S.send f w (w + c)).map (T w) ≤ U (w + c)) →
    (t.act f).map (t.generic T) ≤ t.generic U

/-- Full verbatim Generation class (OAI Tape/Theory.lean:73-86, all 7 fields). -/
class Generation : Prop where
  module_gen (T : S.Sections) (s : ℝ) : S.Module (S.gen T s)
  gen_le {T : S.Sections} : S.Module T → ∀ s w, S.gen T s w ≤ T w
  gen_self {T : S.Sections} : S.Module T → ∀ s, S.gen T s s = T s
  len_gen {T : S.Sections} : S.Module T → S.PrefixClosed T → ∀ {s w : ℝ}, s ≤ w →
    (letI := t.fullR; letI := S.W.cFull; len (S.gen T s w) = len (T s) + (w - s) * len (t.span T s))
  len_support {T : S.Sections} : S.Module T → S.PrefixClosed T → ∀ s w : ℝ,
    (letI := t.fullR; letI := S.W.cFull; len (T s) + (w - s) * len (t.span T s) ≤ len (T w))
  span_mono {T : S.Sections} : S.Module T → Monotone (t.span T)
  gen_cover {T : S.Sections} : S.Module T → ∀ {q r : Nat.Primes}, q ≠ r →
    ∀ {s w δ : ℝ}, 0 ≤ δ → ∀ n : ℕ, w = s + ((n : ℝ) + 1) * δ →
    letI := D.field; letI := D.idx; letI := S.W.cFull
    S.gen T s w ≤ ⨆ i : Fin (n + 1),
      (S.send (Op.mul (D.pow q (i.val * δ)) (D.pow r ((n - (i.val : ℝ)) * δ))) (s + δ) w).map (T (s + δ))

/-- Full verbatim Digits class (OAI Tape/Theory.lean:89-123, all 13 fields). -/
class Digits : Prop where
  digit_self (q : Nat.Primes) (d : ℝ) : t.digit q d d = Stage.Obj.Hom.id (S.V d).obj
  digit_ker (q : Nat.Primes) {d : ℝ} : 0 ≤ d → ∀ w : ℝ,
    (t.digit q d w).ker = (S.send (D.pow q d) (w - d) w).range
  digit_prefix (q : Nat.Primes) (d : ℝ) {w w' : ℝ} : w ≤ w' →
    (t.digit q d w').comp (S.send (letI := D.field; letI := D.idx; Op.one) w w') = t.digit q d w
  digit_integral (q : Nat.Primes) (d w : ℝ) : (S.V w).Fee (S.V d) (t.digit q d w) 0
  digAct_integral (q : Nat.Primes) (d : ℝ) {f : D.R} :
    (letI := D.field; Op.Good D.n f) → (S.V d).Fee (S.V d) (t.digAct q d f) 0
  digit_act (q : Nat.Primes) (d : ℝ) {f : D.R} :
    (letI := D.field; Op.Good D.n f) →
    ∀ {w w' : ℝ}, (letI := D.field; w + Op.cost D.n f ≤ w') →
    (t.digit q d w').comp (S.send f w w') = (t.digAct q d f).comp (t.digit q d w)
  read_sat (q : Nat.Primes) (d : ℝ) {X : t.Cut} : t.Small X →
    letI := S.W.cFull
    t.read q d X = ⨆ w : ℝ, (t.digit q d w).map (t.sat X w)
  len_read (q : Nat.Primes) {d : ℝ} : 0 ≤ d → ∀ {X : t.Cut}, t.Adm X →
    (letI := t.fullR; letI := S.W.cFull; len (t.read q d X) = d * len X)
  deg_read (q : Nat.Primes) (d : ℝ) {X : t.Cut} : t.Adm X → (S.V d).deg (t.read q d X) = 0
  read_mono (q : Nat.Primes) (d : ℝ) {X Y : t.Cut} :
    t.Adm X → t.Adm Y → X ≤ Y → t.read q d X ≤ t.read q d Y
  read_map (q : Nat.Primes) (d : ℝ) {f : D.R} :
    (letI := D.field; Op.Good D.n f) →
    ∀ {X Y : t.Cut}, t.Adm X → t.Adm Y → (t.act f).map X ≤ Y →
    (t.digAct q d f).map (t.read q d X) ≤ t.read q d Y
  len_digAct_map_read_crt {X : t.Cut} : t.Small X →
    ∀ {p : Nat.Primes} {v : letI := D.field; FinEmb D.K p} {d : ℝ}, 0 ≤ d →
    ∀ {f : D.R}, (letI := D.field; letI := D.idx; Op.Good D.n f ∧ Op.Scalar f) →
    (letI := D.field; letI := D.idx; Op.DivAt D.n v d (Op.sub Op.one f)) →
    (letI := D.field; letI := D.idx; letI := D.numberField;
      ∀ w : FinEmb D.K p, VPlace.mk w ≠ VPlace.mk v → Op.DivAt D.n w d f) →
    (letI := D.field; letI := D.numberField; letI := t.fullR; letI := S.W.cFull;
      len ((t.digAct p d f).map (t.read p d X)) = (VPlace.mk v).weight * d * len X)
  read_cheap (q : Nat.Primes) (d : ℝ) {X : t.Cut} : t.Cheap X → t.read q d X = t.sat X d
  read_rebate (s : Finset Nat.Primes) {f : D.R} :
    (letI := D.field; Op.Good D.n f) →
    ∀ {X Y : t.Cut}, t.Small X → t.Small Y → ∀ d : Nat.Primes → ℝ,
    letI := t.fullR; letI := S.W.cFull
    let I := (t.act f).map X ⊔ Y
    (∑ q ∈ s, (len (t.read q (d q) I) -
        len (t.read q (d q) I ⊓ ((t.digAct q (d q) f).map (t.read q (d q) X) ⊔ t.read q (d q) Y)))) ≤
      t.ht X + t.ht Y + (letI := D.field; Op.cost D.n f)

/-- Rank of a closed sub-tower (verbatim OAI Bundle/Tower/Sub.lean:91, `(bar 0 1 ∩ U).vol / M.unit`). -/
def subRank (v : AllVPlace D.K) (U : (t.vert v).Sub) : ℝ :=
  letI := S.W.cFull
  len (U.adm 0 1 zero_le_one).choose / (S.vertMotion v).unit

/-- Full verbatim Vertical class (OAI Tape/Theory.lean:126-135, all 4 fields). -/
class Vertical : Prop where
  vert_rank (v : AllVPlace D.K) : (t.vert v).rank = 1
  rank_red (v : AllVPlace D.K) {X : t.Cut} : t.Adm X →
    (letI := t.fullR; t.subRank v (t.red v X) = len X)
  red_mono (v : AllVPlace D.K) {X Y : t.Cut} :
    t.Adm X → t.Adm Y → X ≤ Y → t.red v X ≤ t.red v Y
  red_cheap (v : AllVPlace D.K) {X Y : t.Cut} : t.Cheap X → t.Cheap Y →
    letI := t.fullR
    let L : (t.vert v).Lat := t.baseLat v
    L.sg ⊓ (t.red v (X ⊔ Y)).sg =
      L.sg ⊓ (t.red v X).sg ⊔ L.sg ⊓ (t.red v Y).sg

/-- Full verbatim Solutions class (OAI Tape/Theory.lean:138-156, all 9 fields). -/
class Solutions : Prop where
  sol_nil : t.sol [] = fun _ => ⊤
  deg_sol (B : t.Hist) (w : ℝ) : (S.V w).deg (t.sol B w) = 0
  module_sol (B : t.Hist) : S.Module (t.sol B)
  prefixClosed_sol (B : t.Hist) : S.PrefixClosed (t.sol B)
  sol_act {f : D.R} :
    (letI := D.field; Op.Good D.n f) →
    ∀ {B : t.Hist}, B.On (t.Stable f) →
    ∀ {w w' : ℝ}, (letI := D.field; w + Op.cost D.n f ≤ w') →
    (S.send f w w').map (t.sol B w) ≤ t.sol B w'
  sol_gate (g : Gate) (B : t.Hist) (w : ℝ) :
    letI := D.field; letI := D.idx
    t.sol (B.instCut (t.act (Op.gate g)).map) w =
      (S.send (Op.gate g) w w).map (t.sol B w)
  comap_sol_block {q : Nat.Primes} {B : t.Hist} :
    B.At (fun v => v.1 ≠ q) → ∀ {d w w' : ℝ}, 0 ≤ d → w + d ≤ w' →
    (S.send (D.pow q d) w w').comap (t.sol B w') = t.sol B w
  sol_anti (m : Move D.K t.Cut) (B : t.Hist) (w : ℝ) : t.sol (m :: B) w ≤ t.sol B w
  sol_cons {m : Move D.K t.Cut} : t.Small m.X → ∀ (B : t.Hist) (w : ℝ),
    t.sec B m.X w ≤ t.sol (m :: B) w
  sol_shift (m : Move D.K t.Cut) (B : t.Hist) {f : D.R} :
    (letI := D.field; letI := D.idx; Op.Good D.n f ∧ Op.Scalar f) →
    (letI := D.field; letI := D.idx; Op.DivAt D.n m.v.2.rep m.d f) →
    ∀ {w w' : ℝ}, (letI := D.field; w + Op.cost D.n f ≤ w') →
    (S.send f w w').map (t.sol B w) ≤ t.sol (m :: B) w'

/-- Full verbatim Profiles class (OAI Tape/Theory.lean:159-173, all 7 fields). -/
class Profiles : Prop where
  len_sec_le (B : t.Hist) {X : t.Cut} : t.Small X → ∀ {a b : ℝ}, a ≤ b →
    (letI := t.fullR; letI := S.W.cFull; len (t.sec B X b) ≤ len (t.sec B X a) + (b - a) * len X)
  sec_growth (B : t.Hist) {X : t.Cut} : t.Small X →
    (letI := t.fullR; letI := S.W.cFull; Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
  cheap_top : t.Cheap ⊤
  cheap_bot : t.Cheap ⊥
  small_map {f : D.R} : (letI := D.field; Op.Good D.n f) → ∀ {X : t.Cut}, t.Small X →
    t.Small ((t.act f).map X)
  small_comap {f : D.R} : (letI := D.field; Op.Good D.n f) → ∀ {Y : t.Cut}, t.Small Y →
    t.Small ((t.act f).comap Y)
  deg_grade {f : D.R} : (letI := D.field; Op.Good D.n f) →
    ∀ {B : t.Hist}, B.On (t.Stable f) → ∀ {X Y : t.Cut}, t.Small X → t.Small Y →
    letI := t.fullR; letI := D.field
    let K := X ⊓ (t.act f).comap Y
    let I := (t.act f).map X ⊔ Y
    t.deg B X + t.deg B Y ≤ t.deg B K + t.deg B I + Op.cost D.n f * (len I - len Y)

/-- Full verbatim Tape.Valid (all 9 classes, OAI Tape/Theory.lean:191-192). -/
class Valid : Prop extends Register t, Saturation t, Generation t, Digits t, Vertical t,
  Solutions t, Profiles t, HN t, Colors t

end Tape

/-- Pillar 1: TapeTheory (availability of vertical arithmetic on every square). -/
class TapeTheory : Prop where
  exists_valid {D : Script} (S : Square D) : ∃ t : Tape S, t.Valid

def Square.tape [TapeTheory] {D : Script} (S : Square D) : Tape S :=
  (TapeTheory.exists_valid S).choose

/-! ## Folded Squares (FSq, folded-square struct for guard compliance) -/

namespace Square

variable [TapeTheory] {D : Script} (S : Square D)

structure Core (Good : S.tape.Cut → Prop)
    (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut) : Prop where
  adm {X} : Good X → S.tape.Adm X
  bot : Good ⊥
  top : Good ⊤
  grade {X Y} : Good X → Good Y → ∀ {T : D.R},
    (letI := D.field; Op.Good D.n T) →
    Good (X ⊓ (S.tape.act T).comap Y) ∧ Good ((S.tape.act T).map X ⊔ Y)
  show_grade (s) {X Y} : Good X → Good Y → ∀ {T : D.R},
    (letI := D.field; Op.Good D.n T) →
    view s (X ⊓ (S.tape.act T).comap Y) =
      view s X ⊓ ((S.slot s).vert T).comap (view s Y) ∧
    view s ((S.tape.act T).map X ⊔ Y) =
      ((S.slot s).vert T).map (view s X) ⊔ view s Y
  split (s) {X} : Good X → (S.slot s).Split (view s X)
  len_branch (s σ) {X} : Good X →
    (letI := S.W.cFull; letI := S.tape.fullR;
     len ((S.slot s).branch σ (view s X)) = s.val.width / D.g * len X)
  cal_branch (s σ) {X} : Good X → (S.slot s).Cal ((S.slot s).branch σ (view s X))

structure Kernel (Good : S.tape.Cut → Prop) : Prop where
  ev_kernel {B : S.tape.Hist} :
    (letI := D.field; letI := D.numberField; B.Active) →
    B.On Good → ∀ s w,
    (letI := S.W.cFull;
     len (S.tape.sol B w ⊓ (S.ev s w).ker) = len (S.tape.sol B (w - s.val.width)))

structure Tie (Good : S.tape.Cut → Prop)
    (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut) : Prop
    extends S.Core Good view, S.Kernel Good where
  closed :
    letI := S.tape.fullR.toStrict
    IsClosed {X | Good X}
  dense {X} :
    letI := S.tape.fullR.toStrict
    Good X → X ∈ closure {Y | Good Y ∧ S.tape.Small Y}
  good_hn {B : S.tape.Hist} :
    (letI := D.field; letI := D.numberField; B.Active) →
    B.On Good → ∀ w, Good (S.tape.hn B w)
  ev_le {B : S.tape.Hist} :
    (letI := D.field; letI := D.numberField; B.Active) →
    B.On Good → ∀ s w, (S.ev s w).map (S.tape.sol B w) ≤ view s (S.tape.hn B w)

end Square

structure FSq (D : Script) [TapeTheory] extends Square D where
  Good : toSquare.tape.Cut → Prop
  view : ∀ s, toSquare.tape.Cut → (slot s).obj.Cut
  tie : toSquare.Tie Good view

namespace FSq
variable {D : Script} [TapeTheory] (S : FSq D)

structure Fine (X : S.tape.Cut) : Prop where
  good : S.Good X
  small : S.tape.Small X

structure Nice (X : S.tape.Cut) : Prop extends S.Fine X where
  inv : S.tape.Sp X

structure Valid (B : S.tape.Hist) : Prop where
  active :
    letI := D.field; letI := D.numberField
    B.Active
  fine : B.On S.Fine

def Mask (s : S.menu.carrier) (M : (S.slot s).obj.Cut) : Prop :=
  ∃ X : S.tape.Cut, S.Good X ∧ S.view s X = M

def states : letI := S.tape.fullR; CompleteSublattice S.tape.Cut :=
  letI := S.tape.fullR
  sInf {L | (∀ ⦃X⦄, S.Nice X → X ∈ L) ∧ (∀ g ⦃X⦄, X ∈ L → S.tape.motion g X ∈ L)}

end FSq

/-! ## CabinetPortalTheory (Pillar 2, Via.Theory) -/

abbrev requestAt {I : Type} {D : Script} {A : I → Cabinet D} {M : Menu}
    (h : ∀ i, M ≤ (A i).menu) (t : M.carrier) (i : I) : (A i).menu.carrier :=
  ⟨t.val, h i t.prop⟩

structure ScoreScale.FitsCabinet {I : Type} {D : Script}
    (s : ScoreScale I) (A : I → Cabinet D) (M : Menu) : Prop where
  sub : ∀ i, M ≤ (A i).menu
  reads_V (w : ℝ) :
    s.Reads (fun i => letI := (A i).W.cFull; ((A i).V w).obj.vol) (max w 0)
  reads_slot (t : M.carrier) :
    s.Reads (fun i => letI := (A i).W.cFull; ((A i).slot (requestAt sub t i)).obj.vol) t.val.width
  fee_bound (t : M.carrier) :
    s.Bound (fun i => (A i).ordinary (requestAt sub t i))
  surj (t : M.carrier) :
    ∃ w, ∀ᶠ i in s.filter, Function.Surjective ((A i).ev (requestAt sub t i) w)

structure CabinetPortal {I : Type} {D : Script}
    (s : ScoreScale I) (A : I → Cabinet D) (S : Square D) where
  sub : ∀ i, S.menu ≤ (A i).menu
  cold : StagePortal s (fun i => (A i).W.C) S.W.C
  vLink (w : ℝ) : cold.Link (fun i => ((A i).V w).obj) (S.V w).obj
  sLink (t : S.menu.carrier) : cold.Link (fun i => ((A i).slot (requestAt sub t i)).obj) (S.slot t).obj
  map_ev (t w) :
    (vLink w).map (sLink t) (fun i => (A i).ev (requestAt sub t i) w) = S.ev t w
  map_send (T w w') :
    (vLink w).map (vLink w') (fun i => (A i).send T w w') = S.send T w w'
  map_act (t T) :
    (sLink t).map (sLink t) (fun i => ((A i).slot (requestAt sub t i)).act T) =
      (S.slot t).act T
  map_res (t r) :
    (sLink t).map (sLink r) (fun i => (A i).res (requestAt sub t i) (requestAt sub r i)) =
      S.res t r
  neutral (w X) :
    (∀ᶠ i in s.filter, ((A i).V w).Neutral (X i)) → (S.V w).Neutral ((vLink w).cut X)
  cal (t X) :
    (∀ᶠ i in s.filter, ((A i).slot (requestAt sub t i)).Cal (X i)) →
      (S.slot t).Cal ((sLink t).cut X)
  fee_le {f : Fee D} {b : ℝ} :
    f.Valid S.menu → s.Reads (fun i => (A i).fee f) b → S.fee f ≤ b

/-- Pillar 2: CabinetPortalTheory (existence of an ultraproduct square from a family of cabinets). -/
class CabinetPortalTheory : Prop where
  create {I : Type} {D : Script} {s : ScoreScale I} {A : I → Cabinet D} {M : Menu} :
    s.Free → s.FitsCabinet A M →
    ∃ S : Square D, S.menu = M ∧ Nonempty (CabinetPortal s A S)

end Conjectures.Bsd.ShaFaithfulV3
