import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Cuts.Refutea63b9703b11a217a31427206.Model
import Conjectures.Cuts.Refutea63b9703b11a217a31427206.SubQuot

noncomputable section

namespace Conjectures.Cuts.Refutea63b9703b11a217a31427206

open scoped BigOperators
open Classical
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
open El

/-!
Packaging the graded F2[x]/(x^2)-module model as a Sheet with Ab, Tensor,
Biexact, RightExact, Rectangle, StrictZero, Tag, Length, Ranked, Complete,
ProductLength, and degree Charge.
-/

abbrev G : Sheet where
  Ob := Obj
  El := El
  grp := inferInstance
  adm := IsAdm
  fiber := fiber
  pr := pr
  arrows := arrows
  zero := 0
  plus := Obj.plus
  fst := fst
  snd := snd
  inl := inl
  inr := inr
  adm_bot := isAdm_bot
  adm_inf := isAdm_inf
  adm_sup := isAdm_sup
  adm_fiber := isAdm_fiber
  pr_mem := pr_mem
  pr_self := pr_self
  pr_ne := fun hne hx => pr_ne hne hx
  adm_closed h := h.closed
  adm_finite h := h.finite
  src_rule h := h.src_eq
  tgt_rule h := h.tgt_mem
  adm_map := isAdm_map
  adm_comap := isAdm_comap
  id_rule := isHom_id
  comp_rule := isHom_comp
  fiber_zero := fiber_zero
  fst_rule := fst_isHom
  snd_rule := snd_isHom
  inl_rule := inl_isHom
  inr_rule := inr_isHom
  fst_pair := fst_pair
  snd_pair := snd_pair
  pair_fst_snd := pair_fst_snd
  graph_rule := graph_rule

namespace GInst

theorem arr_ext {f g : G.Arr} (hs : f.src = g.src) (ht : f.tgt = g.tgt) (hr : f.run = g.run) :
    f = g := by
  cases f; cases g
  simp only [Sheet.Arr.mk.injEq] at *
  exact ⟨hs, ht, hr⟩

theorem isGood_of_le_full {X : G.Ob} {U : G.Cut} (h : U ≤ X.full) : IsGood X U.sg := by
  have heq : U.sg ⊓ fiber X = U.sg := inf_eq_left.mpr h
  have hg := U.adm.good_piece X
  rwa [heq] at hg

instance : G.Reg where
  incl X U h :=
    let d := subObjData X U.sg (isGood_of_le_full h)
    ⟨d.val.1, X, d.val.2, d.2.1⟩
  incl_tgt _ _ _ := rfl
  incl_mono X U h := by
    apply Cut.sg_injective
    exact (subObjData X U.sg (isGood_of_le_full h)).2.2.1
  incl_im X U h := by
    apply Cut.sg_injective
    exact (subObjData X U.sg (isGood_of_le_full h)).2.2.2.1

instance : G.Coker where
  proj X U h :=
    let d := quotObjData X U.sg (isGood_of_le_full h)
    ⟨X, d.val.1, d.val.2, d.2.1⟩
  proj_src _ _ _ := rfl
  proj_epi X U h := by
    apply Cut.sg_injective
    exact (quotObjData X U.sg (isGood_of_le_full h)).2.2.1
  proj_ker X U h := by
    apply Cut.sg_injective
    exact (quotObjData X U.sg (isGood_of_le_full h)).2.2.2.1

instance : G.Ab where

instance : G.StrictZero where
  eq_zero X h := by
    have hsg : fiber X = ⊥ := congrArg Cut.sg h
    exact (fiber_eq_bot_iff X).mp hsg
  incl_full X := by
    have hsg : (X.full ⊓ X.full).sg = fiber X := inf_idem (fiber X)
    have hdata := (subObjData X (X.full ⊓ X.full).sg (isGood_of_le_full inf_le_right)).2.2.2.2 hsg
    exact arr_ext hdata.1 rfl hdata.2
  proj_bot X := by
    have hsg : (⊥ ⊓ X.full).sg = ⊥ := bot_inf_eq (fiber X)
    have hdata := (quotObjData X (⊥ ⊓ X.full).sg (isGood_of_le_full inf_le_right)).2.2.2.2 hsg
    exact arr_ext rfl hdata.1 hdata.2

def arrMul (f g : G.Arr) : G.Arr :=
  ⟨f.src * g.src, f.tgt * g.tgt, mulHom f.src g.src f.run g.run, mulHom_isHom f.good g.good⟩

instance : Monoid G.Arr where
  one := (1 : G.Ob).id
  mul := arrMul
  mul_assoc f g h := by
    apply arr_ext (mul_assoc f.src g.src h.src) (mul_assoc f.tgt g.tgt h.tgt)
    have hhom1 : IsHom ((f.src * g.src) * h.src) ((f.tgt * g.tgt) * h.tgt)
        (arrMul (arrMul f g) h).run := (arrMul (arrMul f g) h).good
    have hhom2 : IsHom ((f.src * g.src) * h.src) ((f.tgt * g.tgt) * h.tgt)
        (arrMul f (arrMul g h)).run := by
      rw [mul_assoc f.src g.src h.src, mul_assoc f.tgt g.tgt h.tgt]
      exact (arrMul f (arrMul g h)).good
    refine isHom_ext hhom1 hhom2 fun k hk => ?_
    rw [Obj.mul_basis] at hk
    rcases Finset.mem_image.mp hk with ⟨⟨ab, c⟩, habc, rfl⟩
    rcases Finset.mem_product.mp habc with ⟨hab, hc⟩
    rw [Obj.mul_basis] at hab
    rcases Finset.mem_image.mp hab with ⟨⟨a, b⟩, hab', rfl⟩
    rcases Finset.mem_product.mp hab' with ⟨ha, hb⟩
    change mulHom (f.src * g.src) h.src (mulHom f.src g.src f.run g.run) h.run
        (basisVec ((f.src * g.src) * h.src) ((a * b) * c)) =
      mulHom f.src (g.src * h.src) f.run (mulHom g.src h.src g.run h.run)
        (basisVec ((f.src * g.src) * h.src) ((a * b) * c))
    have hbv : basisVec ((f.src * g.src) * h.src) ((a * b) * c) =
        (basisVec f.src a * basisVec g.src b) * basisVec h.src c := by simp
    have hbv' : basisVec ((f.src * g.src) * h.src) ((a * b) * c) =
        basisVec f.src a * (basisVec g.src b * basisVec h.src c) := by
      rw [hbv, mul_assoc]
    rw [hbv, mulHom_apply_mul (mulHom_isHom f.good g.good) h.good
          (fiber_mul_mem (basisVec_mem_fiber ha) (basisVec_mem_fiber hb)) (basisVec_mem_fiber hc),
        mulHom_apply_mul f.good g.good (basisVec_mem_fiber ha) (basisVec_mem_fiber hb),
        ← hbv, hbv',
        mulHom_apply_mul f.good (mulHom_isHom g.good h.good)
          (basisVec_mem_fiber ha) (fiber_mul_mem (basisVec_mem_fiber hb) (basisVec_mem_fiber hc)),
        mulHom_apply_mul g.good h.good (basisVec_mem_fiber hb) (basisVec_mem_fiber hc),
        mul_assoc]
  one_mul f := by
    apply arr_ext (one_mul f.src) (one_mul f.tgt)
    have hhom1 : IsHom (1 * f.src) (1 * f.tgt) (arrMul (1 : G.Ob).id f).run :=
      (arrMul (1 : G.Ob).id f).good
    have hhom2 : IsHom (1 * f.src) (1 * f.tgt) f.run := by
      rw [one_mul, one_mul]; exact f.good
    refine isHom_ext hhom1 hhom2 fun k hk => ?_
    have hkf : k ∈ f.src.basis := by simpa [one_mul] using hk
    have h1 : (1 : Key) ∈ (1 : Obj).basis := Finset.mem_singleton_self 1
    have hbv : basisVec (1 * f.src) k = basisVec 1 1 * basisVec f.src k := by simp
    change mulHom 1 f.src (pr 1) f.run (basisVec (1 * f.src) k) = f.run (basisVec (1 * f.src) k)
    rw [hbv, mulHom_apply_mul (isHom_id 1) f.good (basisVec_mem_fiber h1) (basisVec_mem_fiber hkf),
        pr_basisVec_self 1 h1, ← one_eq_basisVec, one_mul, one_mul]
  mul_one f := by
    apply arr_ext (mul_one f.src) (mul_one f.tgt)
    have hhom1 : IsHom (f.src * 1) (f.tgt * 1) (arrMul f (1 : G.Ob).id).run :=
      (arrMul f (1 : G.Ob).id).good
    have hhom2 : IsHom (f.src * 1) (f.tgt * 1) f.run := by
      rw [mul_one, mul_one]; exact f.good
    refine isHom_ext hhom1 hhom2 fun k hk => ?_
    have hkf : k ∈ f.src.basis := by simpa [mul_one] using hk
    have h1 : (1 : Key) ∈ (1 : Obj).basis := Finset.mem_singleton_self 1
    have hbv : basisVec (f.src * 1) k = basisVec f.src k * basisVec 1 1 := by simp
    change mulHom f.src 1 f.run (pr 1) (basisVec (f.src * 1) k) = f.run (basisVec (f.src * 1) k)
    rw [hbv, mulHom_apply_mul f.good (isHom_id 1) (basisVec_mem_fiber hkf) (basisVec_mem_fiber h1),
        pr_basisVec_self 1 h1, ← one_eq_basisVec, mul_one, mul_one]

def braidArr (X Y : G.Ob) : G.Arr :=
  ⟨X * Y, Y * X, braidHom X Y, braidHom_isHom X Y⟩

instance : G.Tensor where
  obMonoid := inferInstance
  arrMonoid := inferInstance
  braid := braidArr
  src_mul _ _ := rfl
  tgt_mul _ _ := rfl
  id_one := rfl
  id_mul X Y := by
    refine arr_ext rfl rfl ?_
    refine isHom_ext (isHom_id (X * Y)) (mulHom_isHom (isHom_id X) (isHom_id Y)) fun k hk => ?_
    rw [Obj.mul_basis] at hk
    rcases Finset.mem_image.mp hk with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    change pr (X * Y) (basisVec (X * Y) (a * b)) = mulHom X Y (pr X) (pr Y) (basisVec (X * Y) (a * b))
    rw [pr_basisVec_self (X * Y) (Obj.mul_mem_basis ha hb), ← basisVec_mul,
        mulHom_apply_mul (isHom_id X) (isHom_id Y) (basisVec_mem_fiber ha) (basisVec_mem_fiber hb),
        pr_basisVec_self X ha, pr_basisVec_self Y hb]
  comp_mul_comp {f g h k} hgf hkh := by
    refine arr_ext rfl rfl ?_
    have h1 : IsHom (g.src * k.src) (f.tgt * h.tgt)
        (Arr.comp f g * Arr.comp h k).run := (Arr.comp f g * Arr.comp h k).good
    have h2 : IsHom (g.src * k.src) (f.tgt * h.tgt)
        (Arr.comp (f * h) (g * k)).run := (Arr.comp (f * h) (g * k)).good
    refine isHom_ext h1 h2 fun m hm => ?_
    rw [Obj.mul_basis] at hm
    rcases Finset.mem_image.mp hm with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    dsimp only at ha hb
    change mulHom g.src k.src (f.run.comp g.run) (h.run.comp k.run) (basisVec (g.src * k.src) (a * b)) =
      mulHom f.src h.src f.run h.run (mulHom g.src k.src g.run k.run (basisVec (g.src * k.src) (a * b)))
    have hfg : IsHom g.src f.tgt (f.run.comp g.run) := (Arr.comp f g).good
    have hhk : IsHom k.src h.tgt (h.run.comp k.run) := (Arr.comp h k).good
    rw [← basisVec_mul,
        mulHom_apply_mul hfg hhk (basisVec_mem_fiber ha) (basisVec_mem_fiber hb),
        mulHom_apply_mul g.good k.good (basisVec_mem_fiber ha) (basisVec_mem_fiber hb)]
    have hga : g.run (basisVec g.src a) ∈ fiber f.src := by rw [← hgf]; exact g.good.tgt_mem _
    have hkb : k.run (basisVec k.src b) ∈ fiber h.src := by rw [← hkh]; exact k.good.tgt_mem _
    rw [mulHom_apply_mul f.good h.good hga hkb]
    rfl
  addMul {f g} p h := by
    refine arr_ext rfl rfl ?_
    have h1 : IsHom (f.src * h.src) (f.tgt * h.tgt) ((f + g) * h).run := ((f + g) * h).good
    have h2 : IsHom (f.src * h.src) (f.tgt * h.tgt) (f * h + g * h).run := (f * h + g * h).good
    refine isHom_ext h1 h2 fun m hm => ?_
    rw [Obj.mul_basis] at hm
    rcases Finset.mem_image.mp hm with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    dsimp only at ha hb
    have hfg : ∀ x, (f + g).run x = f.run x + g.run x := by
      intro x
      change f.run x + pr f.tgt (g.run (pr f.src x)) = f.run x + g.run x
      have hsrc : g.run (pr f.src x) = g.run x := by rw [p.src]; exact g.good.src_eq x
      have htgt : pr f.tgt (g.run x) = g.run x := by
        apply pr_self f.tgt; rw [p.tgt]; exact g.good.tgt_mem x
      rw [hsrc, htgt]
    have hfh : ∀ z, (f * h + g * h).run z = (f * h).run z + (g * h).run z := by
      intro z
      change (f * h).run z + pr (f.tgt * h.tgt) ((g * h).run (pr (f.src * h.src) z)) = _
      have hsrc : (g * h).run (pr (f.src * h.src) z) = (g * h).run z := by
        rw [p.src]; exact (g * h).good.src_eq z
      have htgt : pr (f.tgt * h.tgt) ((g * h).run z) = (g * h).run z := by
        apply pr_self (f.tgt * h.tgt); rw [p.tgt]; exact (g * h).good.tgt_mem z
      rw [hsrc, htgt]
    change mulHom f.src h.src (f + g).run h.run (basisVec (f.src * h.src) (a * b)) =
      (f * h + g * h).run (basisVec (f.src * h.src) (a * b))
    have hfg_hom : IsHom f.src f.tgt (f + g).run := (f + g).good
    rw [hfh, ← basisVec_mul,
        mulHom_apply_mul hfg_hom h.good (basisVec_mem_fiber ha) (basisVec_mem_fiber hb),
        hfg, add_mul]
    have hga : basisVec f.src a ∈ fiber g.src := by rw [← p.src]; exact basisVec_mem_fiber ha
    change _ = mulHom f.src h.src f.run h.run (basisVec f.src a * basisVec h.src b) +
      mulHom g.src h.src g.run h.run (basisVec f.src a * basisVec h.src b)
    rw [mulHom_apply_mul f.good h.good (basisVec_mem_fiber ha) (basisVec_mem_fiber hb),
        mulHom_apply_mul g.good h.good hga (basisVec_mem_fiber hb)]
  braid_on X Y := ⟨rfl, rfl⟩
  braid_braid X Y := by
    refine arr_ext rfl rfl ?_
    refine isHom_ext (Arr.comp (braidArr X Y) (braidArr Y X)).good (isHom_id (Y * X)) fun m hm => ?_
    change m ∈ (Y * X).basis at hm
    rw [Obj.mul_basis] at hm
    rcases Finset.mem_image.mp hm with ⟨⟨b, a⟩, hba, rfl⟩
    rcases Finset.mem_product.mp hba with ⟨hb, ha⟩
    dsimp only at hb ha
    change braidHom X Y (braidHom Y X (basisVec (Y * X) (b * a))) = pr (Y * X) (basisVec (Y * X) (b * a))
    rw [pr_basisVec_self (Y * X) (Obj.mul_mem_basis hb ha), ← basisVec_mul,
        braidHom_apply_mul Y X (basisVec_mem_fiber hb) (basisVec_mem_fiber ha),
        braidHom_apply_mul X Y (basisVec_mem_fiber ha) (basisVec_mem_fiber hb)]
  braid_nat f g := by
    refine arr_ext rfl rfl ?_
    refine isHom_ext (Arr.comp (braidArr f.tgt g.tgt) (f * g)).good
        (Arr.comp (g * f) (braidArr f.src g.src)).good fun m hm => ?_
    change m ∈ (f.src * g.src).basis at hm
    rw [Obj.mul_basis] at hm
    rcases Finset.mem_image.mp hm with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    dsimp only at ha hb
    change braidHom f.tgt g.tgt (mulHom f.src g.src f.run g.run (basisVec (f.src * g.src) (a * b))) =
      mulHom g.src f.src g.run f.run (braidHom f.src g.src (basisVec (f.src * g.src) (a * b)))
    rw [← basisVec_mul,
        mulHom_apply_mul f.good g.good (basisVec_mem_fiber ha) (basisVec_mem_fiber hb),
        braidHom_apply_mul f.tgt g.tgt (f.good.tgt_mem _) (g.good.tgt_mem _),
        braidHom_apply_mul f.src g.src (basisVec_mem_fiber ha) (basisVec_mem_fiber hb),
        mulHom_apply_mul g.good f.good (basisVec_mem_fiber hb) (basisVec_mem_fiber ha)]
  braid_mul X Y Z := by
    refine arr_ext (mul_assoc X Y Z) (mul_assoc Z X Y).symm ?_
    have h1 : IsHom ((X * Y) * Z) (Z * (X * Y)) (braidArr (X * Y) Z).run := (braidArr (X * Y) Z).good
    have h2 : IsHom ((X * Y) * Z) (Z * (X * Y))
        (Arr.comp (braidArr X Z * Y.id) (X.id * braidArr Y Z)).run := by
      rw [mul_assoc X Y Z, ← mul_assoc Z X Y]
      exact (Arr.comp (braidArr X Z * Y.id) (X.id * braidArr Y Z)).good
    refine isHom_ext h1 h2 fun m hm => ?_
    rw [Obj.mul_basis] at hm
    rcases Finset.mem_image.mp hm with ⟨⟨ab, c⟩, habc, rfl⟩
    rcases Finset.mem_product.mp habc with ⟨hab, hc⟩
    rw [Obj.mul_basis] at hab
    rcases Finset.mem_image.mp hab with ⟨⟨a, b⟩, hab', rfl⟩
    rcases Finset.mem_product.mp hab' with ⟨ha, hb⟩
    dsimp only at ha hb hc
    change braidHom (X * Y) Z (basisVec ((X * Y) * Z) ((a * b) * c)) =
      mulHom (X * Z) Y (braidHom X Z) (pr Y)
        (mulHom X (Y * Z) (pr X) (braidHom Y Z) (basisVec ((X * Y) * Z) ((a * b) * c)))
    have hbv : basisVec ((X * Y) * Z) ((a * b) * c) =
        (basisVec X a * basisVec Y b) * basisVec Z c := by simp
    have hbv' : basisVec ((X * Y) * Z) ((a * b) * c) =
        basisVec X a * (basisVec Y b * basisVec Z c) := by rw [hbv, mul_assoc]
    rw [hbv, braidHom_apply_mul (X * Y) Z (fiber_mul_mem (basisVec_mem_fiber ha) (basisVec_mem_fiber hb))
          (basisVec_mem_fiber hc),
        ← hbv, hbv',
        mulHom_apply_mul (isHom_id X) (braidHom_isHom Y Z) (basisVec_mem_fiber ha)
          (fiber_mul_mem (basisVec_mem_fiber hb) (basisVec_mem_fiber hc)),
        pr_basisVec_self X ha,
        braidHom_apply_mul Y Z (basisVec_mem_fiber hb) (basisVec_mem_fiber hc)]
    conv_rhs => rw [← mul_assoc]
    rw [mulHom_apply_mul (braidHom_isHom X Z) (isHom_id Y)
          (fiber_mul_mem (basisVec_mem_fiber ha) (basisVec_mem_fiber hc)) (basisVec_mem_fiber hb),
        braidHom_apply_mul X Z (basisVec_mem_fiber ha) (basisVec_mem_fiber hc),
        pr_basisVec_self Y hb, mul_assoc]

instance : G.Biexact where
  flat X f g h := by
    refine ⟨congrArg (· * X) h.mid, ?_⟩
    apply Cut.sg_injective
    have heq : f.im.sg = g.ker.sg := congrArg Cut.sg h.eq
    have hmid := h.mid
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' : w ∈ fiber (f.src * X) := hw
      have htgt : (f * X.id).run w ∈ fiber (g.src * X) := by
        rw [← hmid]; exact (f * X.id).good.tgt_mem w
      refine ⟨htgt, ?_⟩
      change (g * X.id).run ((f * X.id).run w) = 0
      rw [← sum_slice_mul g.tgt X ((g * X.id).good.tgt_mem _)]
      apply Finset.sum_eq_zero
      intro b hb
      change slice g.tgt X b (mulHom g.src X g.run (pr X) ((f * X.id).run w)) * basisVec X b = 0
      rw [slice_mulHom_id g.good hb htgt]
      have hsf : slice f.tgt X b ((f * X.id).run w) = f.run (slice f.src X b w) :=
        slice_mulHom_id f.good hb hw'
      have hmem_im : slice g.src X b ((f * X.id).run w) ∈ f.im.sg := by
        rw [← hmid, hsf]
        exact ⟨slice f.src X b w, slice_mem_fiber f.src X b w, rfl⟩
      rw [heq] at hmem_im
      have hgz : g.run (slice g.src X b ((f * X.id).run w)) = 0 := hmem_im.2
      rw [hgz, zero_mul]
    · rintro ⟨hz, hgz⟩
      have hslice_mem : ∀ b ∈ X.basis, ∃ u ∈ fiber f.src, f.run u = slice f.tgt X b z := by
        intro b hb
        have hker : slice g.src X b z ∈ g.ker.sg := by
          refine ⟨slice_mem_fiber g.src X b z, ?_⟩
          change g.run (slice g.src X b z) = 0
          have hgz' : mulHom g.src X g.run (pr X) z = 0 := hgz
          rw [← slice_mulHom_id g.good hb hz, hgz', map_zero]
        rw [← heq] at hker
        rcases hker with ⟨u, hu, hfu⟩
        exact ⟨u, hu, by rw [hmid]; exact hfu⟩
      choose u hu_mem hu_eq using hslice_mem
      let w : El := ∑ b ∈ X.basis.attach, u b.val b.2 * basisVec X b.val
      refine ⟨w, (fiber (f.src * X)).sum_mem fun b _ =>
        fiber_mul_mem (hu_mem b.val b.2) (basisVec_mem_fiber b.2), ?_⟩
      change mulHom f.src X f.run (pr X) w = z
      simp only [w, map_sum]
      have hterm : ∀ b : X.basis, mulHom f.src X f.run (pr X) (u b.val b.2 * basisVec X b.val) =
          slice f.tgt X b.val z * basisVec X b.val := by
        intro b
        rw [mulHom_apply_mul f.good (isHom_id X) (hu_mem b.val b.2) (basisVec_mem_fiber b.2),
            pr_basisVec_self X b.2, hu_eq b.val b.2]
      rw [Finset.sum_congr rfl fun b _ => hterm b,
          Finset.sum_attach X.basis (fun b => slice f.tgt X b z * basisVec X b)]
      exact sum_slice_mul f.tgt X (by rwa [hmid])

instance : G.RightExact where
  epi X f hf := by
    apply Cut.sg_injective
    have hfe : f.im.sg = fiber f.tgt := congrArg Cut.sg hf
    apply le_antisymm
    · rintro _ ⟨w, _, rfl⟩; exact (f * X.id).good.tgt_mem w
    · intro z hz
      have hslice : ∀ b ∈ X.basis, ∃ u ∈ fiber f.src, f.run u = slice f.tgt X b z := by
        intro b _
        have hm : slice f.tgt X b z ∈ f.im.sg := by
          rw [hfe]; exact slice_mem_fiber f.tgt X b z
        rcases hm with ⟨u, hu, hfu⟩
        exact ⟨u, hu, hfu⟩
      choose u hu_mem hu_eq using hslice
      let w : El := ∑ b ∈ X.basis.attach, u b.val b.2 * basisVec X b.val
      refine ⟨w, (fiber (f.src * X)).sum_mem fun b _ =>
        fiber_mul_mem (hu_mem b.val b.2) (basisVec_mem_fiber b.2), ?_⟩
      change mulHom f.src X f.run (pr X) w = z
      simp only [w, map_sum]
      have hterm : ∀ b : X.basis, mulHom f.src X f.run (pr X) (u b.val b.2 * basisVec X b.val) =
          slice f.tgt X b.val z * basisVec X b.val := by
        intro b
        rw [mulHom_apply_mul f.good (isHom_id X) (hu_mem b.val b.2) (basisVec_mem_fiber b.2),
            pr_basisVec_self X b.2, hu_eq b.val b.2]
      rw [Finset.sum_congr rfl fun b _ => hterm b,
          Finset.sum_attach X.basis (fun b => slice f.tgt X b z * basisVec X b)]
      exact sum_slice_mul f.tgt X hz
  exact X _ _ h _ := Biexact.flat X h

instance : Monoid G.Cut where
  one := (1 : G.Ob).full
  mul U V := ⟨sgMul U.sg V.sg, isAdm_sgMul U.adm V.adm⟩
  mul_assoc U V W := Cut.sg_injective (sgMul_assoc U.sg V.sg W.sg)
  one_mul U := Cut.sg_injective (sgMul_one_mul U.sg)
  mul_one U := Cut.sg_injective (sgMul_mul_one U.sg)

instance : G.Rectangle where
  cutMonoid := inferInstance
  full_one := rfl
  full_mul X Y := Cut.sg_injective (sgMul_fiber X Y).symm
  bot_mul U := by
    apply Cut.sg_injective
    apply le_antisymm _ bot_le
    refine sgMul_le_iff.mpr fun u hu v _ => ?_
    rw [AddSubgroup.mem_bot.mp hu, zero_mul]
    exact AddSubgroup.zero_mem _
  mul_bot U := by
    apply Cut.sg_injective
    apply le_antisymm _ bot_le
    refine sgMul_le_iff.mpr fun u _ v hv => ?_
    rw [AddSubgroup.mem_bot.mp hv, mul_zero]
    exact AddSubgroup.zero_mem _
  sup_mul U V W := by
    apply Cut.sg_injective
    apply le_antisymm
    · refine sgMul_le_iff.mpr fun x hx w hw => ?_
      rcases AddSubgroup.mem_sup.mp hx with ⟨u, hmu, v, hmv, rfl⟩
      rw [add_mul]
      exact AddSubgroup.mem_sup.mpr ⟨_, mul_mem_sgMul hmu hw, _, mul_mem_sgMul hmv hw, rfl⟩
    · refine sup_le ?_ ?_
      · exact sgMul_le_iff.mpr fun u hmu w hw => mul_mem_sgMul (AddSubgroup.mem_sup_left hmu) hw
      · exact sgMul_le_iff.mpr fun v hmv w hw => mul_mem_sgMul (AddSubgroup.mem_sup_right hmv) hw
  mul_sup U V W := by
    apply Cut.sg_injective
    apply le_antisymm
    · refine sgMul_le_iff.mpr fun u hu x hx => ?_
      rcases AddSubgroup.mem_sup.mp hx with ⟨v, hmv, w, hmw, rfl⟩
      rw [mul_add]
      exact AddSubgroup.mem_sup.mpr ⟨_, mul_mem_sgMul hu hmv, _, mul_mem_sgMul hu hmw, rfl⟩
    · refine sup_le ?_ ?_
      · exact sgMul_le_iff.mpr fun u hu v hmv => mul_mem_sgMul hu (AddSubgroup.mem_sup_left hmv)
      · exact sgMul_le_iff.mpr fun u hu w hmw => mul_mem_sgMul hu (AddSubgroup.mem_sup_right hmw)
  map_mul {f g U V} hU hV := by
    apply Cut.sg_injective
    apply le_antisymm
    · rintro _ ⟨z, hz, rfl⟩
      change z ∈ sgMul U.sg V.sg at hz
      induction hz using AddSubgroup.closure_induction with
      | mem w hw =>
        rcases hw with ⟨u, hmu, v, hmv, rfl⟩
        change mulHom f.src g.src f.run g.run (u * v) ∈ _
        rw [mulHom_apply_mul f.good g.good (hU hmu) (hV hmv)]
        exact mul_mem_sgMul ⟨u, hmu, rfl⟩ ⟨v, hmv, rfl⟩
      | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact AddSubgroup.add_mem _ ha hb
      | neg a _ ha => rw [map_neg]; exact AddSubgroup.neg_mem _ ha
    · refine sgMul_le_iff.mpr ?_
      rintro _ ⟨u, hmu, rfl⟩ _ ⟨v, hmv, rfl⟩
      exact ⟨u * v, mul_mem_sgMul hmu hmv,
        mulHom_apply_mul f.good g.good (hU hmu) (hV hmv)⟩
  map_swap {X Y U V} hU hV := by
    apply Cut.sg_injective
    apply le_antisymm
    · rintro _ ⟨z, hz, rfl⟩
      change z ∈ sgMul U.sg V.sg at hz
      induction hz using AddSubgroup.closure_induction with
      | mem w hw =>
        rcases hw with ⟨u, hmu, v, hmv, rfl⟩
        change braidHom X Y (u * v) ∈ _
        rw [braidHom_apply_mul X Y (hU hmu) (hV hmv)]
        exact mul_mem_sgMul hmv hmu
      | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact AddSubgroup.add_mem _ ha hb
      | neg a _ ha => rw [map_neg]; exact AddSubgroup.neg_mem _ ha
    · refine sgMul_le_iff.mpr fun v hmv u hmu => ?_
      exact ⟨u * v, mul_mem_sgMul hmu hmv, braidHom_apply_mul X Y (hU hmu) (hV hmv)⟩

instance : G.Tag where
  tagged X r := Obj.tag X r
  enter X r := ⟨X, Obj.tag X r, enterHom X r, enterHom_isHom X r⟩
  enter_on _ _ := ⟨rfl, rfl⟩
  enter_iso X r := by
    constructor
    · apply Cut.sg_injective
      ext x
      simp only [AddSubgroup.mem_inf, AddSubgroup.mem_comap, AddSubgroup.mem_bot]
      constructor
      · rintro ⟨hx, h0⟩
        have h1 := congrArg (exitHom X r) h0
        rw [map_zero] at h1
        change ((exitHom X r).comp (enterHom X r)) x = 0 at h1
        rw [exit_enter X r, pr_self X hx] at h1
        exact h1
      · rintro rfl; exact ⟨AddSubgroup.zero_mem _, map_zero _⟩
    · apply Cut.sg_injective
      ext y
      constructor
      · rintro ⟨x, _, rfl⟩; exact (enterHom_isHom X r).tgt_mem x
      · intro hy
        refine ⟨exitHom X r y, (exitHom_isHom X r).tgt_mem y, ?_⟩
        change ((enterHom X r).comp (exitHom X r)) y = y
        rw [enter_exit X r, pr_self (Obj.tag X r) hy]
  apart X Y {r s} hrs := by
    exact arr_ext rfl (Obj.tag_mul_comm X Y hrs).symm (braidHom_tag_eq_id X Y hrs)

/-! ### Weighted charge, Length, Ranked, Complete, and ProductLength -/

def fiberWeight (w : ℤ → ℝ) (A : Obj) (U : AddSubgroup El) : ℝ :=
  ∑ n ∈ A.basis.image A.deg, w n * (Module.finrank (ZMod 2) (degSub A n (U ⊓ fiber A)) : ℝ)

theorem fiberWeight_eq_zero_of_inf_bot (w : ℤ → ℝ) {A : Obj} {U : AddSubgroup El}
    (h : U ⊓ fiber A = ⊥) : fiberWeight w A U = 0 := by
  unfold fiberWeight
  apply Finset.sum_eq_zero
  intro n _
  rw [h]
  have hbot : degSub A n ⊥ = ⊥ := by
    ext x
    simp only [mem_degSub_iff, AddSubgroup.mem_bot, Submodule.mem_bot]
    exact ⟨And.left, fun hx => ⟨hx, by rw [hx, map_zero]⟩⟩
  rw [hbot, finrank_bot, Nat.cast_zero, mul_zero]

theorem fiberWeight_eq_sum_superset (w : ℤ → ℝ) (A : Obj) (U : AddSubgroup El)
    (D : Finset ℤ) (hD : A.basis.image A.deg ⊆ D) :
    fiberWeight w A U =
      ∑ n ∈ D, w n * (Module.finrank (ZMod 2) (degSub A n (U ⊓ fiber A)) : ℝ) := by
  unfold fiberWeight
  apply Finset.sum_subset hD
  intro n _ hn
  have hbot : degSub A n (U ⊓ fiber A) = ⊥ := by
    ext x
    simp only [mem_degSub_iff, Submodule.mem_bot]
    constructor
    · rintro ⟨_, hpx⟩
      rw [← hpx]
      change ∑ k ∈ A.basis.filter (fun k => A.deg k = n), _ = 0
      apply Finset.sum_eq_zero
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkb, hkd⟩
      exact False.elim (hn (Finset.mem_image.mpr ⟨k, hkb, hkd⟩))
    · rintro rfl; exact ⟨AddSubgroup.zero_mem _, map_zero _⟩
  rw [hbot, finrank_bot, Nat.cast_zero, mul_zero]

def weightedEval (w : ℤ → ℝ) (U : G.Cut) : ℝ :=
  ∑ A ∈ U.adm.finite.choose, fiberWeight w A U.sg

theorem weightedEval_eq_sum (w : ℤ → ℝ) (U : G.Cut) (s : Finset Obj)
    (hs : ∀ x ∈ U.sg, ∑ A ∈ s, pr A x = x) :
    weightedEval w U = ∑ A ∈ s, fiberWeight w A U.sg := by
  classical
  set t := U.adm.finite.choose
  have ht : ∀ x ∈ U.sg, ∑ A ∈ t, pr A x = x := U.adm.finite.choose_spec
  have hzero_of_notMem : ∀ (r : Finset Obj), (∀ x ∈ U.sg, ∑ A ∈ r, pr A x = x) →
      ∀ A, A ∉ r → U.sg ⊓ fiber A = ⊥ := by
    intro r hr A hAr
    ext x
    simp only [AddSubgroup.mem_inf, AddSubgroup.mem_bot]
    constructor
    · rintro ⟨hxU, hxA⟩
      have h1 := congrArg (pr A) (hr x hxU)
      rw [pr_self A hxA, map_sum] at h1
      have h0 : ∑ B ∈ r, pr A (pr B x) = 0 :=
        Finset.sum_eq_zero fun B hBr => pr_ne (fun (h : A = B) => hAr (h ▸ hBr)) (pr_mem B x)
      rw [h0] at h1
      exact h1.symm
    · rintro rfl; exact ⟨U.sg.zero_mem, AddSubgroup.zero_mem _⟩
  have h1 : ∑ A ∈ t, fiberWeight w A U.sg = ∑ A ∈ t ∪ s, fiberWeight w A U.sg :=
    Finset.sum_subset Finset.subset_union_left fun A _ hAt =>
      fiberWeight_eq_zero_of_inf_bot w (hzero_of_notMem t ht A hAt)
  have h2 : ∑ A ∈ s, fiberWeight w A U.sg = ∑ A ∈ t ∪ s, fiberWeight w A U.sg :=
    Finset.sum_subset Finset.subset_union_right fun A _ hAs =>
      fiberWeight_eq_zero_of_inf_bot w (hzero_of_notMem s hs A hAs)
  exact h1.trans h2.symm

theorem weightedEval_of_le_full (w : ℤ → ℝ) {A : G.Ob} {U : G.Cut} (hU : U ≤ A.full) :
    weightedEval w U = fiberWeight w A U.sg := by
  rw [weightedEval_eq_sum w U {A} (fun x hx => by simp [pr_self A (hU hx)]), Finset.sum_singleton]

def weightedCharge (w : ℤ → ℝ) : G.Charge where
  eval := weightedEval w
  zero := by
    rw [weightedEval_eq_sum w ⊥ ∅ (fun x hx => by simp [AddSubgroup.mem_bot.mp hx])]
    simp
  val U V := by
    classical
    obtain ⟨sU, hsU⟩ := U.adm.finite
    obtain ⟨sV, hsV⟩ := V.adm.finite
    let s := sU ∪ sV
    have hcov : ∀ W : G.Cut, ∀ t : Finset Obj, (∀ x ∈ W.sg, ∑ A ∈ t, pr A x = x) →
        t ⊆ s → ∀ x ∈ W.sg, ∑ A ∈ s, pr A x = x := by
      intro W t ht hts x hx
      trans (∑ A ∈ t, pr A x)
      · symm
        apply Finset.sum_subset hts
        intro A _ hAt
        have h1 := congrArg (pr A) (ht x hx)
        rw [map_sum] at h1
        have h0 : ∑ B ∈ t, pr A (pr B x) = 0 :=
          Finset.sum_eq_zero fun B hBt => pr_ne (fun (h : A = B) => hAt (h ▸ hBt)) (pr_mem B x)
        rw [h0] at h1
        exact h1.symm
      · exact ht x hx
    have hsU' : ∀ x ∈ U.sg, ∑ A ∈ s, pr A x = x := hcov U sU hsU Finset.subset_union_left
    have hsV' : ∀ x ∈ V.sg, ∑ A ∈ s, pr A x = x := hcov V sV hsV Finset.subset_union_right
    have hsInf : ∀ x ∈ (U ⊓ V).sg, ∑ A ∈ s, pr A x = x := fun x hx => hsU' x hx.1
    have hsSup : ∀ x ∈ (U ⊔ V).sg, ∑ A ∈ s, pr A x = x := by
      intro x hx
      rcases AddSubgroup.mem_sup.mp hx with ⟨u, hmu, v, hmv, rfl⟩
      simp only [map_add, Finset.sum_add_distrib, hsU' u hmu, hsV' v hmv]
    rw [weightedEval_eq_sum w (U ⊓ V) s hsInf, weightedEval_eq_sum w (U ⊔ V) s hsSup,
        weightedEval_eq_sum w U s hsU', weightedEval_eq_sum w V s hsV',
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    unfold fiberWeight
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← mul_add, ← mul_add]
    congr 1
    have hinf : (U ⊓ V).sg ⊓ fiber A = (U.sg ⊓ fiber A) ⊓ (V.sg ⊓ fiber A) := by
      ext x
      simp only [AddSubgroup.mem_inf]
      exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, ⟨b, c⟩⟩, fun ⟨⟨a, c⟩, ⟨b, _⟩⟩ => ⟨⟨a, b⟩, c⟩⟩
    have hsup : (U ⊔ V).sg ⊓ fiber A = (U.sg ⊓ fiber A) ⊔ (V.sg ⊓ fiber A) := by
      ext x
      constructor
      · rintro ⟨hx, hxf⟩
        rcases AddSubgroup.mem_sup.mp hx with ⟨u, hmu, v, hmv, rfl⟩
        have hpr : pr A u + pr A v = u + v := by rw [← map_add, pr_self A hxf]
        exact AddSubgroup.mem_sup.mpr
          ⟨pr A u, ⟨U.adm.closed A u hmu, pr_mem A u⟩, pr A v, ⟨V.adm.closed A v hmv, pr_mem A v⟩, hpr⟩
      · intro hx
        rcases AddSubgroup.mem_sup.mp hx with ⟨u, ⟨hmu, huf⟩, v, ⟨hmv, hvf⟩, rfl⟩
        exact ⟨AddSubgroup.mem_sup.mpr ⟨u, hmu, v, hmv, rfl⟩, (fiber A).add_mem huf hvf⟩
    rw [hinf, hsup, degSub_inf, degSub_sup n (U.adm.good_piece A) (V.adm.good_piece A)]
    letI : Module.Finite (ZMod 2) (degSub A n (U.sg ⊓ fiber A)) :=
      moduleFinite_degSub n inf_le_right
    letI : Module.Finite (ZMod 2) (degSub A n (V.sg ⊓ fiber A)) :=
      moduleFinite_degSub n inf_le_right
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq
      (degSub A n (U.sg ⊓ fiber A)) (degSub A n (V.sg ⊓ fiber A))
    have hmod' : (Module.finrank (ZMod 2) ↥(degSub A n (U.sg ⊓ fiber A) ⊓ degSub A n (V.sg ⊓ fiber A)) : ℝ) +
        (Module.finrank (ZMod 2) ↥(degSub A n (U.sg ⊓ fiber A) ⊔ degSub A n (V.sg ⊓ fiber A)) : ℝ) =
        (Module.finrank (ZMod 2) (degSub A n (U.sg ⊓ fiber A)) : ℝ) +
        (Module.finrank (ZMod 2) (degSub A n (V.sg ⊓ fiber A)) : ℝ) := by
      exact_mod_cast (add_comm _ _).trans hmod
    exact hmod'
  map f {U} hU := by
    classical
    have hmap_le : f.map U ≤ f.tgt.full := by
      rintro _ ⟨x, _, rfl⟩; exact f.good.tgt_mem x
    have hker_le : U ⊓ f.ker ≤ f.src.full := inf_le_left.trans hU
    rw [weightedEval_of_le_full w hmap_le, weightedEval_of_le_full w hker_le,
        weightedEval_of_le_full w hU]
    let D := (f.src.basis.image f.src.deg) ∪ (f.tgt.basis.image f.tgt.deg)
    rw [fiberWeight_eq_sum_superset w f.tgt (f.map U).sg D Finset.subset_union_right,
        fiberWeight_eq_sum_superset w f.src (U ⊓ f.ker).sg D Finset.subset_union_left,
        fiberWeight_eq_sum_superset w f.src U.sg D Finset.subset_union_left,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← mul_add]
    congr 1
    have h1 : (f.map U).sg ⊓ fiber f.tgt = U.sg.map f.run := inf_eq_left.mpr hmap_le
    have h2 : (U ⊓ f.ker).sg ⊓ fiber f.src = U.sg ⊓ (⊥ : AddSubgroup El).comap f.run := by
      ext x
      simp only [AddSubgroup.mem_inf, AddSubgroup.mem_comap, AddSubgroup.mem_bot]
      exact ⟨fun ⟨⟨hxU, _, hfx⟩, _⟩ => ⟨hxU, hfx⟩, fun ⟨hxU, hfx⟩ => ⟨⟨hxU, hU hxU, hfx⟩, hU hxU⟩⟩
    have h3 : U.sg ⊓ fiber f.src = U.sg := inf_eq_left.mpr hU
    rw [h1, h2, h3, degSub_map n f.good (isGood_of_le_full hU)]
    let g : degSub f.src n U.sg →ₗ[ZMod 2] El :=
      (toLinearMap f.run).comp (degSub f.src n U.sg).subtype
    have hrange : LinearMap.range g = (degSub f.src n U.sg).map (toLinearMap f.run) := by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map, g, LinearMap.comp_apply,
        Submodule.coe_subtype, Subtype.exists]
      exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
    let eKer : LinearMap.ker g ≃ₗ[ZMod 2] degSub f.src n (U.sg ⊓ (⊥ : AddSubgroup El).comap f.run) :=
      { toFun := fun x => ⟨x.val.val, ⟨x.val.2.1, x.2⟩, x.val.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.val, y.2.1.1, y.2.2⟩, y.2.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    letI : Module.Finite (ZMod 2) (degSub f.src n U.sg) := moduleFinite_degSub n hU
    have hrn := LinearMap.finrank_range_add_finrank_ker g
    rw [hrange, eKer.finrank_eq] at hrn
    exact_mod_cast hrn

def lenCharge : G.Charge := weightedCharge (fun _ => 1)
def degCharge : G.Charge := weightedCharge (fun n => (n : ℝ))

theorem lenCharge_eq_sum_finrank (U : G.Cut) (s : Finset Obj)
    (hs : ∀ x ∈ U.sg, ∑ A ∈ s, pr A x = x) :
    lenCharge U = ∑ A ∈ s, (Module.finrank (ZMod 2) (toSubmodule (U.sg ⊓ fiber A)) : ℝ) := by
  change weightedEval (fun _ => 1) U = _
  rw [weightedEval_eq_sum (fun _ => 1) U s hs]
  refine Finset.sum_congr rfl fun A _ => ?_
  unfold fiberWeight
  simp only [one_mul, ← Nat.cast_sum]
  rw [finrank_eq_sum_degSub (U.adm.good_piece A)]

instance : G.Length where
  toCharge := lenCharge
  mono U V hUV := by
    classical
    obtain ⟨s, hs⟩ := V.adm.finite
    have hsU : ∀ x ∈ U.sg, ∑ A ∈ s, pr A x = x := fun x hx => hs x (hUV hx)
    rw [lenCharge_eq_sum_finrank U s hsU, lenCharge_eq_sum_finrank V s hs]
    refine Finset.sum_le_sum fun A _ => ?_
    letI : Module.Finite (ZMod 2) (toSubmodule (V.sg ⊓ fiber A)) :=
      moduleFinite_of_le_fiber inf_le_right
    have hle : toSubmodule (U.sg ⊓ fiber A) ≤ toSubmodule (V.sg ⊓ fiber A) :=
      fun x hx => ⟨hUV hx.1, hx.2⟩
    exact_mod_cast Submodule.finrank_mono hle

theorem len_eq_lenCharge (U : G.Cut) : len U = lenCharge U := rfl

theorem len_of_le_full {A : G.Ob} {U : G.Cut} (hU : U ≤ A.full) :
    len U = (Module.finrank (ZMod 2) (toSubmodule U.sg) : ℝ) := by
  have hinf : U.sg ⊓ fiber A = U.sg := inf_eq_left.mpr hU
  rw [len_eq_lenCharge, lenCharge_eq_sum_finrank U {A} (fun x hx => by simp [pr_self A (hU hx)]),
      Finset.sum_singleton, hinf]

theorem rk_eq_card (A : G.Ob) : A.rk = (A.basis.card : ℝ) := by
  change len A.full = _
  rw [len_of_le_full le_rfl]
  change (Module.finrank (ZMod 2) (toSubmodule (fiber A)) : ℝ) = _
  rw [finrank_fiber]

instance : G.Ranked where
  strict U V hlt := by
    classical
    obtain ⟨s, hs⟩ := V.adm.finite
    have hle : U ≤ V := hlt.le
    have hsU : ∀ x ∈ U.sg, ∑ A ∈ s, pr A x = x := fun x hx => hs x (hle hx)
    change lenCharge U < lenCharge V
    rw [lenCharge_eq_sum_finrank U s hsU, lenCharge_eq_sum_finrank V s hs]
    have hex : ∃ A ∈ s, toSubmodule (U.sg ⊓ fiber A) < toSubmodule (V.sg ⊓ fiber A) := by
      by_contra hall
      push Not at hall
      apply hlt.ne
      apply le_antisymm hle
      intro x hxV
      rw [← hs x hxV]
      refine U.sg.sum_mem fun A hAs => ?_
      have hprV : pr A x ∈ toSubmodule (V.sg ⊓ fiber A) := ⟨V.adm.closed A x hxV, pr_mem A x⟩
      have hUA_le : toSubmodule (U.sg ⊓ fiber A) ≤ toSubmodule (V.sg ⊓ fiber A) :=
        fun y hy => ⟨hle hy.1, hy.2⟩
      have hUA_eq : toSubmodule (U.sg ⊓ fiber A) = toSubmodule (V.sg ⊓ fiber A) :=
        eq_of_le_of_not_lt hUA_le (hall A hAs)
      exact (hUA_eq ▸ hprV).1
    obtain ⟨A0, hA0s, hA0lt⟩ := hex
    refine Finset.sum_lt_sum (fun A _ => ?_) ⟨A0, hA0s, ?_⟩
    · letI : Module.Finite (ZMod 2) (toSubmodule (V.sg ⊓ fiber A)) :=
        moduleFinite_of_le_fiber inf_le_right
      exact_mod_cast Submodule.finrank_mono (show toSubmodule (U.sg ⊓ fiber A) ≤ toSubmodule (V.sg ⊓ fiber A) from
        fun x hx => ⟨hle hx.1, hx.2⟩)
    · letI : Module.Finite (ZMod 2) (toSubmodule (V.sg ⊓ fiber A0)) :=
        moduleFinite_of_le_fiber inf_le_right
      exact_mod_cast Submodule.finrank_lt_finrank_of_lt hA0lt

theorem finite_Iic (U : G.Cut) : Finite (Set.Iic U) := by
  obtain ⟨s, hs⟩ := U.adm.finite
  have hfinU : Finite U.sg := by
    let f : U.sg → (∀ A : s, toSubmodule (fiber A.val)) :=
      fun x A => ⟨pr A.val x.val, pr_mem A.val x.val⟩
    have hinj : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      rw [← hs x.val x.2, ← hs y.val y.2, ← Finset.sum_attach s, ← Finset.sum_attach s]
      refine Finset.sum_congr rfl fun A _ => congrArg Subtype.val (congrFun hxy A)
    exact Finite.of_injective f hinj
  let g : Set.Iic U → Set U.sg := fun V => { x : U.sg | x.val ∈ V.val.sg }
  have hginj : Function.Injective g := by
    intro V1 V2 h
    apply Subtype.ext
    apply Cut.sg_injective
    ext x
    constructor
    · intro hx
      have hxU : x ∈ U.sg := V1.2 hx
      have hm : (⟨x, hxU⟩ : U.sg) ∈ g V1 := hx
      rw [h] at hm
      exact hm
    · intro hx
      have hxU : x ∈ U.sg := V2.2 hx
      have hm : (⟨x, hxU⟩ : U.sg) ∈ g V2 := hx
      rw [← h] at hm
      exact hm
  exact Finite.of_injective g hginj

instance : G.Complete where
  complete U := by
    have : Finite (Set.Iic U) := finite_Iic U
    exact completeSpace_iff_isComplete_univ.mpr (Set.Finite.isCompact Set.finite_univ).isComplete

instance : G.ProductLength where
  len_one := by
    change (1 : G.Ob).rk = 1
    rw [rk_eq_card, Obj.one_basis, Finset.card_singleton, Nat.cast_one]
  len_mul {X Y U V} hU hV := by
    have hmul : U * V ≤ (X * Y).full := by
      rw [Rectangle.full_mul]
      exact sgMul_le_iff.mpr fun u hu v hv => mul_mem_sgMul (hU hu) (hV hv)
    rw [len_of_le_full hmul, len_of_le_full hU, len_of_le_full hV]
    change (Module.finrank (ZMod 2) (toSubmodule (sgMul U.sg V.sg)) : ℝ) = _
    rw [finrank_sgMul hU hV, Nat.cast_mul]

theorem degCharge_full (A : G.Ob) :
    degCharge.obj A = ∑ k ∈ A.basis, (A.deg k : ℝ) := by
  change weightedEval (fun n => (n : ℝ)) A.full = _
  rw [weightedEval_of_le_full (fun n => (n : ℝ)) le_rfl]
  unfold fiberWeight
  have hinf : A.full.sg ⊓ fiber A = fiber A := inf_idem (fiber A)
  rw [← Finset.sum_fiberwise_of_maps_to (g := A.deg) (t := A.basis.image A.deg)
    (fun k hk => Finset.mem_image_of_mem A.deg hk)]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hconst : ∑ k ∈ A.basis.filter (fun k => A.deg k = n), (A.deg k : ℝ) =
      ∑ _k ∈ A.basis.filter (fun k => A.deg k = n), (n : ℝ) :=
    Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
  rw [hinf, degSub_fiber_finrank, hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem degCharge_mul (A B : G.Ob) :
    degCharge.obj (A * B) = A.rk * degCharge.obj B + degCharge.obj A * B.rk := by
  rw [degCharge_full (A * B), degCharge_full A, degCharge_full B, rk_eq_card A, rk_eq_card B,
      Obj.mul_basis]
  have hinj : ∀ p ∈ A.basis ×ˢ B.basis, ∀ q ∈ A.basis ×ˢ B.basis,
      p.1 * p.2 = q.1 * q.2 → p = q := by
    rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    rcases Finset.mem_product.mp h1 with ⟨ha1, hb1⟩
    rcases Finset.mem_product.mp h2 with ⟨ha2, hb2⟩
    have hl := congrArg (Key.leftSplit A.shape) heq
    have hr := congrArg (Key.rightSplit A.shape) heq
    rw [Key.leftSplit_mul A.shape a1 b1 (A.basis_shape ha1),
        Key.leftSplit_mul A.shape a2 b2 (A.basis_shape ha2)] at hl
    rw [Key.rightSplit_mul A.shape a1 b1 (A.basis_shape ha1),
        Key.rightSplit_mul A.shape a2 b2 (A.basis_shape ha2)] at hr
    exact Prod.ext hl hr
  rw [Finset.sum_image hinj, Finset.sum_product]
  have hterm : ∀ a ∈ A.basis, ∀ b ∈ B.basis, (((A * B).deg (a * b) : ℤ) : ℝ) =
      (A.deg a : ℝ) + (B.deg b : ℝ) := by
    intro a ha b hb
    rw [Obj.mul_deg_apply ha hb, Int.cast_add]
  have hsum : ∑ a ∈ A.basis, ∑ b ∈ B.basis, (((A * B).deg (a * b) : ℤ) : ℝ) =
      ∑ a ∈ A.basis, ∑ b ∈ B.basis, ((A.deg a : ℝ) + (B.deg b : ℝ)) :=
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb
  rw [hsum]
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  ring

end GInst
end Conjectures.Cuts.Refutea63b9703b11a217a31427206
