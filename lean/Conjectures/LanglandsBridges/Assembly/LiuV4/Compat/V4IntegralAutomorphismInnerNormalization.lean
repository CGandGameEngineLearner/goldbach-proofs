-- Adapted from the community proof Conjectures.LanglandsBridges.V4IntegralAutomorphismInnerNormalization in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob a2c7d2d0a3bda690e0f3811b155440f9193ba00b.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Mathlib
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4SeparableTorusRootExtraction
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4EquivariantRootModelIsomorphism
import Conjectures.LanglandsBridges.V4TwistedSatakeSectionConvolution.Roots
import Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity.Local
namespace IAN
noncomputable section
open scoped Classical
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeData
open ICv (mp)
abbrev Mat (n : ℕ) (A : Type) := Matrix (Fin n) (Fin n) A
abbrev U (n : ℕ) (A : Type) [CommRing A] := (Mat n A)ˣ
abbrev Poly (n : ℕ) (A : Type) [CommRing A] := MvPolynomial (Bi n) A
variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (U n K)}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}

open LiuWeyl.WC
def torS (G : Subgroup (U n K)) : Subgroup G := (torGroup G).comap G.subtype
lemma tor_iff {x : G} : x ∈ torS G ↔ WY.diag x.val.val :=
  ⟨fun h => (show T (mats G) x.val.val from h).2,fun h =>
    show T (mats G) x.val.val from ⟨mats_mem x.property,h⟩⟩
lemma tor_root [IsAlgClosed K] (h : model G w D) {x : G} (hx : x ∈ torS G)
    (m : ℕ) (hm : 0 < m) : ∃ y ∈ torS G, y ^ m = x := by
  obtain ⟨a,ha,hax⟩ := h.tor_divisible (x:=x.val) hx hm
  exact ⟨⟨a,of_mem_mats (show T (mats G) a.val from ha).1⟩,ha,Subtype.ext hax⟩
lemma cval (g x : G) :
    (g*x*g⁻¹).val.val = ad g.val.val x.val.val := by
  change g.val.val * x.val.val * g.val.inv = _
  rw [ad, Matrix.inv_eq_left_inv g.val.inv_val]
lemma normal_pow (h : model G w D) (g : G) (hg : normal (mats G) g.val.val) :
    g ^ (Nat.card ↥(WY.WG (SatakeData.group G))) ∈ torS G := by
  let Q := SatakeData.group G
  let y : WY.Norm (mats G) := ⟨g.val.val,hg⟩
  let f : ↥(WY.WG Q) := ⟨onT Q y,⟨y,rfl⟩⟩
  let m := Nat.card ↥(WY.WG Q)
  have hf : f ^ m = 1 := pow_card_eq_one'
  have ht (t : Torus (mats G)) (i : ℕ) :
      ((f^i).val t).val = ad ((g ^ i).val.val) t.val := by
    induction i with
    | zero => simp [ad]
    | succ i ih =>
      rw [pow_succ',Subgroup.coe_mul,Equiv.Perm.mul_apply,pow_succ',Subgroup.coe_mul,
        Units.val_mul,ad_mul,←ih]
      rfl
  obtain ⟨t,he⟩ := h.diag_of_comm (mats_mem (g^m).property) (by
    intro t
    let u : Torus (mats G) := ⟨_,h.2.2.2.2.1 t,tor_diag w t⟩
    have hh := ht u m
    rw [hf] at hh
    change tor w t = (g^m).val.val * tor w t * (g^m).val.val⁻¹ at hh
    apply Eq.symm
    nth_rw 1 [hh]
    rw [Matrix.nonsing_inv_mul_cancel_right _ _ (Q.det (mats_mem (g^m).property))])
  exact tor_iff.mpr (he.symm ▸ tor_diag w t)

abbrev ptG (x : G) := ICv.coord x.val
def Rep (e : G → G) (P : Bi n → Poly n K) :=
  ∀ (x : G) (j : Bi n), ptG (e x) j = MvPolynomial.eval (ptG x) (P j)
def Pol (e : G → G) := ∃ P, Rep e P
def liftP (P : WG.P K n) : Poly n K :=
  MvPolynomial.rename (fun i => (true,i)) P
lemma lift_eval (x : G) (P : WG.P K n) :
    MvPolynomial.eval (ptG x) (liftP P) = ev x.val.val P := by
  rw [liftP,MvPolynomial.eval_rename,ev_self];rfl
lemma Rep.subst {e : G → G} {P : Bi n → Poly n K} (h : Rep e P)
    (f : Poly n K) (x : G) :
    MvPolynomial.eval (ptG x) (MvPolynomial.bind₁ P f) = MvPolynomial.eval (ptG (e x)) f := by
  refine (MvPolynomial.eval₂Hom_bind₁ (RingHom.id K) (ptG x) P f).trans ?_
  exact congrArg (fun g => MvPolynomial.eval g f) (funext fun j => (h x j).symm)
lemma meets [IsAlgClosed K] (h : model G w D) (e : G ≃* G)
    (he : Pol (G:=G) e) :
    ∃ a b x y : G, x.val.val ∈ regTor (mats G) ∧ y.val.val ∈ regTor (mats G) ∧
      e (a*x*a⁻¹) = b*y*b⁻¹ := by
  obtain ⟨f,hf,hu⟩ := regular_open (SatakeData.group G) h.irreducible h.isClosed
    h.param h.maximal (SatakeData.group G) h.irreducible (Set.Subset.refl _)
    (fun _ ht => ht.1) (Set.Subset.refl _) h.isClosed
  obtain ⟨P,hP⟩ := he
  have hn : ¬vanish G (liftP f) := by
    intro hz
    apply hf
    rintro _ ⟨u,hu,rfl⟩
    rw [←ev_self,←lift_eval (G:=G) (x:=⟨u,hu⟩)]
    exact hz u hu
  let q := MvPolynomial.bind₁ P (liftP f)
  have hn' : ¬vanish G q := by
    intro hz
    apply hn
    intro u hu
    obtain ⟨x,hx⟩ := e.surjective ⟨u,hu⟩
    have he : MvPolynomial.eval (ptG x) q = 0 := hz _ x.property
    rw [show q = _ from rfl,hP.subst,hx] at he
    exact he
  have hm : ¬vanish G (liftP f * q) := fun he => (h.1 _ _ he).elim hn hn'
  unfold vanish at hm
  push Not at hm
  obtain ⟨u,hgu,hnz⟩ := hm
  let z : G := ⟨u,hgu⟩
  change MvPolynomial.eval (ptG z) (liftP f * MvPolynomial.bind₁ P (liftP f)) ≠ 0 at hnz
  rw [map_mul,hP.subst,lift_eval,lift_eval] at hnz
  obtain ⟨_,⟨a,ha,rfl⟩,_,hx,hax⟩ := hu _ (mats_mem z.property) (left_ne_zero_of_mul hnz)
  obtain ⟨_,⟨b,hb,rfl⟩,_,hy,hby⟩ := hu _ (mats_mem (e z).property) (right_ne_zero_of_mul hnz)
  obtain ⟨x,hx',ex⟩ := hx.1.1
  obtain ⟨y,hy',ey⟩ := hy.1.1
  subst_vars
  let a' : G := ⟨a,ha⟩
  let b' : G := ⟨b,hb⟩
  have ha' : a'*⟨x,hx'⟩*a'⁻¹ = z := Subtype.ext (Units.ext ((cval _ _).trans hax))
  have hb' : b'*⟨y,hy'⟩*b'⁻¹ = e z := Subtype.ext (Units.ext ((cval _ _).trans hby))
  exact ⟨a',b',⟨x,hx'⟩,⟨y,hy'⟩,hx,hy,by rw [ha',hb']⟩

def Fixes (e : G ≃* G) : Prop := ∀ x ∈ torS G, e x ∈ torS G
lemma aligns [IsAlgClosed K] (h : model G w D) {x y : G}
    (hx : x.val.val ∈ regTor (mats G)) (hy : y.val.val ∈ regTor (mats G))
    (e : G ≃* G) (he : e x = y) : Fixes e := by
  intro t ht
  let m := Nat.card ↥(WY.WG (SatakeData.group G))
  haveI := wg_finite (SatakeData.group G)
  obtain ⟨v,hv,rfl⟩ := tor_root h ht m Nat.card_pos
  rw [map_pow]
  have hm : v * x = x * v :=
    Subtype.ext (Units.ext (comm_diag (tor_iff.mp hv) hx.1.2).eq)
  have hc : e v * y * (e v)⁻¹ = y := by
    rw [←he,←map_mul,hm,map_mul,mul_inv_cancel_right]
  have hA : ad (e v).val.val y.val.val = y.val.val := by rw [←cval,hc]
  apply normal_pow h
  exact regular_normal (SatakeData.group G) h.param h.maximal (mats_mem (e v).property)
    hy.1.2 (discr_Cartan hy.2) (by rw [hA];exact hy.1.2) (by rw [hA];exact discr_Cartan hy.2)
def align (e : G ≃* G) (u : G) := e.trans (MulAut.conj u)
lemma align_apply (e : G ≃* G) (u x : G) : align e u x = u * e x * u⁻¹ := rfl
lemma find_align [IsAlgClosed K] (h : model G w D) (e : G ≃* G)
    (he : Pol (G:=G) e) : ∃ u, Fixes (align e u) ∧ Fixes (align e u).symm := by
  obtain ⟨a,b,x,y,hx,hy,heq⟩ := meets h e he
  let u := b⁻¹ * e a
  have hc : align e u x = y := by
    rw [align_apply]
    rw [map_mul,map_mul,map_inv] at heq
    dsimp [u]
    calc
      _ = b⁻¹ * (e a * e x * (e a)⁻¹) * b := by group
      _ = y := by rw [heq]; group
  exact ⟨u,aligns h hx hy _ hc,aligns h hy hx _ (by rw [←hc,MulEquiv.symm_apply_apply])⟩
open Orbit4 PinnedJet
abbrev SimpR (D : Finset (Lattice r × Lattice r)) (v : Lattice r) :=
  (PinHeight.chosen D v).image Prod.fst
def Reg (D : Finset (Lattice r × Lattice r)) (v : Lattice r) :=
  ∀ d ∈ D, pairing d.1 v ≠ 0
variable {v a b : Lattice r}
lemma pick (hx : a ∈ SimpR D v) : ∃ b, (a,b) ∈ D ∧ 0 < pairing a v := by
  obtain ⟨⟨i,j⟩,hu,e⟩ := Finset.mem_image.mp hx
  change i = a at e
  subst i
  simp only [PinHeight.chosen,Finset.mem_filter] at hu
  exact ⟨j,hu.1⟩
lemma gram_negs [IsAlgClosed K] (h : model G w D) (hr : Reg D v)
    (ha : a ∈ SimpR D v) (hc : b ∈ SimpR D v) (hne : a ≠ b) :
    PinHeight.gram D b a ≤ 0 := by
  have hg : PinBundle.Model G w D := h
  obtain ⟨T,ht⟩ := PinLines.torus hg
  have hA := (PinExtreme.primary_iff hg ht v hr a).mp ha
  have hC := (PinExtreme.primary_iff hg ht v hr b).mp hc
  obtain ⟨x,hx,_⟩ := pick ha
  obtain ⟨y,hy,_⟩ := pick hc
  by_contra! hpos
  have hp := (PinHeight.gram_sign hg hx b).1.mp hpos
  rw [ResearchSupport.Defs.Ramanujan.PinOnlyC3.pairing_comm] at hp
  have ht' := PinExtreme.subtract hg ht hA.1 hx hC.1 hy hne hp
  have reg := (PinHeight.primary hg ht v hr).1 (b-a) ht'
  rcases lt_or_gt_of_ne reg with hlt|hlt
  · have hp' := PinExtreme.other_pos hg hx hy hp
    have ht'' := PinExtreme.subtract hg ht hC.1 hy hA.1 hx hne.symm hp'
    apply hne.symm
    exact hA.2 b (a-b) hC.1 ⟨ht'',by rw [←neg_sub,map_neg];omega⟩ 1 (by decide)
      (by rw [one_smul,add_sub_cancel])
  · apply hne
    exact hC.2 a (b-a) hA.1 ⟨ht',hlt⟩ 1 (by decide) (by rw [one_smul,add_sub_cancel])
lemma gram_swap (D : Finset (Lattice r × Lattice r)) (s t : Lattice r) :
    PinHeight.gram D s t = PinHeight.gram D t s :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _
lemma gram_zero (D : Finset (Lattice r × Lattice r)) (x : Lattice r)
    (h : PinHeight.gram D x x ≤ 0) (v : Lattice r) : PinHeight.gram D v x = 0 := by
  let f := fun d : Lattice r × Lattice r => pairing x d.2 * pairing x d.2
  have hp (d) (_ : d ∈ D) : 0 ≤ f d := mul_self_nonneg _
  have he : ∑ d ∈ D, f d = 0 := le_antisymm h (Finset.sum_nonneg hp)
  apply Finset.sum_eq_zero
  intro d hd
  have he' := (Finset.sum_eq_zero_iff_of_nonneg hp).mp he d hd
  change pairing x d.2 * pairing v d.2 = 0
  exact mul_eq_zero_of_left ((mul_self_eq_zero.mp he')) _

lemma simple_li [IsAlgClosed K] (h : model G w D) (hr : Reg D v) :
    LinearIndependent ℤ (fun i : ↥(SimpR D v) => i.val) := by
  let I := ↥(SimpR D v)
  have pos (i : I) : 0 < PinHeight.gram D (dualHeight w v) i.val := by
    obtain ⟨b,hb,hv⟩ := pick i.property
    exact (PinHeight.gram_sign (show PinBundle.Model G w D from h) hb _).1.mpr
      ((h.gram_pos v hb).mpr hv)
  have aux (z : I → ℤ) (hz : ∑ i, z i • i.val = 0) (j : I) : z j ≤ 0 := by
    let x : Lattice r := ∑ i : I, max (z i) 0 • i.val
    have eq : x = ∑ i : I, max (-z i) 0 • i.val := by
      apply sub_eq_zero.mp
      unfold x
      rw [←Finset.sum_sub_distrib,←hz]
      exact Finset.sum_congr rfl fun i _ => by rw [←sub_smul,show max (z i) 0 - max (-z i) 0 = z i by omega]
    have hp : PinHeight.gram D x x ≤ 0 := by
      change PinHeight.gram D x (∑ i : I, max (z i) 0 • i.val) ≤ 0
      rw [map_sum]
      refine Finset.sum_nonpos fun i _ => ?_
      rw [map_zsmul,zsmul_eq_mul,Int.cast_id,gram_swap,eq,map_sum,Finset.mul_sum]
      apply Finset.sum_nonpos
      intro l _
      rw [map_zsmul,zsmul_eq_mul,Int.cast_id]
      by_cases e : i = l
      · subst l
        rcases le_total (z i) 0 with h1|h1
        · rw [max_eq_right h1, zero_mul]
        · rw [max_eq_right (neg_nonpos.mpr h1),zero_mul,mul_zero]
      · exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
          (mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
            (gram_negs h hr l.property i.property (fun hh => e (Subtype.ext hh.symm))))
    have hz' := gram_zero D x hp (dualHeight w v)
    unfold x at hz'
    rw [map_sum] at hz'
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by
      rw [map_zsmul,zsmul_eq_mul,Int.cast_id]
      exact mul_nonneg (le_max_right _ _) (pos i).le)).mp hz' j (Finset.mem_univ _)
    rw [map_zsmul,zsmul_eq_mul,Int.cast_id] at he
    have := (mul_eq_zero.mp he).resolve_right (pos j).ne'
    omega
  apply Fintype.linearIndependent_iff.mpr
  intro z hz i
  have hu := aux z hz i
  have hv := aux (-z) (by simp only [Pi.neg_apply,neg_smul,Finset.sum_neg_distrib];exact neg_eq_zero.mpr hz) i
  exact le_antisymm hu (neg_nonpos.mp hv)

def divInst (K : Type) [Field K] [IsAlgClosed K] : DivisibleBy (Additive Kˣ) ℤ := by
  have hx (a : Additive Kˣ) (d : ℤ) (hd : d ≠ 0) : ∃ b : Additive Kˣ, d • b = a := by
    rcases lt_or_gt_of_ne hd with h|h
    · obtain ⟨b,hb⟩ := unit_root (neg_pos.mpr h) a.toMul
      refine ⟨-Additive.ofMul b,?_⟩
      rw [←neg_smul_neg]
      exact Additive.toMul.injective (by rw [toMul_zsmul];exact hb)
    · obtain ⟨b,hb⟩ := unit_root h a.toMul
      exact ⟨Additive.ofMul b,Additive.toMul.injective (by rw [toMul_zsmul];exact hb)⟩
  exact ⟨fun a d => if hd : d ≠ 0 then (hx a d hd).choose else 0,fun _ => by simp,
    fun {d} a hd => by rw [dif_pos hd];exact (hx a d hd).choose_spec⟩
lemma scale [IsAlgClosed K] (h : model G w D) (hr : Reg D v)
    (c : ↥(SimpR D v) → Kˣ) :
    ∃ t : Fin r → Kˣ, ∀ x : ↥(SimpR D v), chi t x.val = c x := by
  letI := divInst K
  haveI : Module.Injective ℤ (Additive Kˣ) := (Module.Baer.of_divisible _).injective
  let f := Finsupp.linearCombination ℤ (fun x : ↥(SimpR D v) => x.val)
  let g := Finsupp.linearCombination ℤ (fun x => Additive.ofMul (c x))
  have hi : Function.Injective f := simple_li h hr
  obtain ⟨L,hL⟩ := Module.Injective.out f hi g
  let t := fun j => (L (Pi.single j 1)).toMul
  refine ⟨t,fun x => ?_⟩
  have he := hL (Finsupp.single x 1)
  simp only [f,g,Finsupp.linearCombination_single,one_smul] at he
  have hx : ∑ i, x.val i • (Pi.single i (1:ℤ) : Lattice r) = x.val := by
    funext i; simp [Finset.sum_apply,Pi.single_apply]
  have hy := congrArg Additive.toMul ((congrArg L hx).trans he)
  simp only [map_sum,map_zsmul,toMul_sum,toMul_zsmul] at hy
  exact hy

lemma regular_exists (h : model G w D) : ∃ v, Reg D v := by
  let A := insert (0 : Lattice r) (D.image Prod.fst)
  obtain ⟨t,ht⟩ := FL.sep_height A
  refine ⟨t,fun d hd hz => ?_⟩
  have hzero : pairing 0 t = 0 := by simp [pairing]
  have he : d.1 = 0 := ht (show d.1 ∈ A from Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ hd)) (Finset.mem_insert_self _ _) (hz.trans hzero.symm)
  exact ((h.2.2.2.2.2.2 d.1 d.2).mp hd).1.1 he
lemma Pol.comp {e f : G → G} (hf : Pol f) (he : Pol e) : Pol (fun x => f (e x)) := by
  obtain ⟨P,hP⟩ := he
  obtain ⟨Q,hQ⟩ := hf
  exact ⟨fun i => MvPolynomial.bind₁ P (Q i),fun x i =>
    (hQ (e x) i).trans (hP.subst (Q i) x).symm⟩
def adjP (u : U n K) (i : Bi n) : Poly n K :=
  ∑ b, (∑ a, MvPolynomial.C (u.val i.2.1 a) * MvPolynomial.X (i.1,a,b)) *
    MvPolynomial.C (u.inv b i.2.2)
lemma adj_eval (u x : U n K) (i : Bi n) :
    ICv.coord (u*x*u⁻¹) i = MvPolynomial.eval (ICv.coord x) (adjP u i) := by
  have hinv : (u*x*u⁻¹)⁻¹ = u*x⁻¹*u⁻¹ := by group
  rcases i with ⟨_|_,a,b⟩
  · change ((u*x*u⁻¹)⁻¹).val a b = _
    rw [hinv]
    change (u.val*x.inv*u.inv) a b = _
    simp [adjP, ICv.coord, Matrix.mul_apply]
  · change (u.val*x.val*u.inv) a b = _
    simp [adjP, ICv.coord, Matrix.mul_apply]
lemma pol_conj (u : G) : Pol (G:=G) (MulAut.conj u) :=
  ⟨adjP u.val,fun x i => adj_eval u.val x.val i⟩
lemma pol_align {e : G ≃* G} (he : Pol (G:=G) e) (u : G) : Pol (G:=G) (align e u) :=
  (pol_conj u).comp he
open PinRigidity
lemma memT {x : G} (hx : x ∈ TSet G w) : x ∈ torS G := by
  obtain ⟨t,hx⟩ := hx
  exact tor_iff.mpr (hx.symm ▸ (show WY.diag (PinBundle.tor w t) from tor_diag w t))
lemma tor_comm {x y : G} (hx : x ∈ torS G) (hy : y ∈ torS G) : Commute x y :=
  Subtype.ext (Units.ext (comm_diag (tor_iff.mp hx) (tor_iff.mp hy)).eq)
set_option maxHeartbeats 1600000 in
lemma inner_of_torus [IsAlgClosed K] (h : model G w D) (e : G ≃* G)
    (he : Pol (G:=G) e) (hfix : ∀ x ∈ torS G, e x = x) :
    ∃ g : G, ∀ x, e x = g * x * g⁻¹ := by
  obtain ⟨v,hr⟩ := regular_exists h
  let Δ := SimpR D v
  have hg : PinBundle.Model G w D := h
  obtain ⟨T,ht⟩ := PinLines.torus hg
  have hpick (x : Lattice r) : ∃ b u, x ∈ Δ → (x,b) ∈ D ∧ pinning G w x u := by
    by_cases hx : x ∈ Δ
    · obtain ⟨b,hb,_⟩ := pick hx
      obtain ⟨u,hu⟩ := ((hg.2.2.2.2.2.2 x b).mp hb).1.2
      exact ⟨b,u,fun _ => ⟨hb,hu⟩⟩
    · exact ⟨0,0,fun h' => (hx h').elim⟩
  choose d p hd using hpick
  have ha := fun x hx => (hd x hx).2
  obtain ⟨Y,Z,hp⟩ := PinFlag.family hg ht d (fun x hx => (hd x hx).1) p ha
  have hs (x : ↥Δ) : ∃ c : Kˣ, ∀ s : K, e (Y x s) = Y x (c.val * s) := by
    obtain ⟨F,hF⟩ := he
    have H := (hp x.val x.property).data
    obtain ⟨c,hc⟩ := ray_scalar H.pos e.toMonoidHom
      (fun m hm => hfix m (memT hm)) F (fun m i => (hF m i).symm)
    have hn : c ≠ 0 := by
      intro hz
      have heq : Y x 1 = Y x 0 := e.injective (by
        change e.toMonoidHom _ = e.toMonoidHom _
        rw [hc,hc,hz,zero_mul,zero_mul])
      have bad : (1 : K) = 0 := H.readpos 0 1 0 0 1 1 (by rw [heq])
      exact one_ne_zero bad
    exact ⟨Units.mk0 c hn,hc⟩
  choose c hc using hs
  obtain ⟨t,htc⟩ := scale h hr c
  let g := PinLines.diag T t
  have hgt : g ∈ torS G := memT (w:=w) ⟨t,ht t⟩
  let f := align e g⁻¹
  have hf (m) (hm : m ∈ TSet G w) : f m = m := by
    change g⁻¹ * e m * (g⁻¹)⁻¹ = m
    rw [hfix m (memT hm),(tor_comm ((torS G).inv_mem hgt) (memT hm)).eq]
    group
  have hY (x) (hx : x ∈ Δ) (s : K) : f (Y x s) = Y x s := by
    have hsc := PinLines.scales_of_root (hp x hx).pos t s
    have heq : ST.ev x t = (c ⟨x,hx⟩).val := congrArg Units.val (htc ⟨x,hx⟩)
    rw [heq] at hsc
    change g⁻¹ * e (Y (⟨x,hx⟩ : ↥Δ) s) * (g⁻¹)⁻¹ = _
    rw [hc,inv_inv,mul_assoc]
    exact (congrArg (g⁻¹ * ·) hsc.symm).trans (inv_mul_cancel_left _ _)
  have hr1 := (PinHeight.primary hg ht v hr).1
  have e1 := PinExtreme.primary_iff hg ht v hr
  have hr2 := rigidity ha ⟨Y,Z,fun x => PinFlag.coroot T (d x),fun x hx => (hp x hx).data,
    PinDense.density hg ht ⟨_,hr1,fun x => (e1 x).mpr⟩ hp⟩
  obtain ⟨F,hF⟩ := pol_align he g⁻¹
  have hrel : PinOpen.Realizes w Δ p 1 f.toMonoidHom := by
    refine ⟨fun m t hm => ?_,F,fun m i => (hF m i).symm,fun x hx => ?_⟩
    · change (f m).val.val = _
      rw [hf m ⟨t,hm⟩]
      exact hm
    · have H := (hp x hx).data
      exact PinGraph.jet_curve H.pos.zero H.start H.start F (fun s i =>
        (hF (Y x s) i).symm.trans (congrArg (fun z : G => ptG z i) (hY x hx s)))
  refine ⟨g,fun x => ?_⟩
  have hh : g⁻¹ * e x * (g⁻¹)⁻¹ = x := hr2 f.toMonoidHom hrel x
  exact (show e x = g * (g⁻¹ * e x * (g⁻¹)⁻¹) * g⁻¹ by group).trans
    (congrArg (fun z => g*z*g⁻¹) hh)
variable {S : Set (Poly n ℤ)}
def OverZ (G : Subgroup (U n K)) (S : Set (Poly n ℤ)) :=
  ∀ u, u ∈ G ↔ ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom K) (ICv.coord u) f = 0
lemma coord_map (σ : K →+* K) (x : U n K) :
    σ ∘ ICv.coord x = ICv.coord (mp σ x) := by
  funext i; rw [Function.comp_apply]; unfold ICv.coord; split <;> rfl
lemma OverZ.mem (h : OverZ G S) (σ : K →+* K) (x : G) : mp σ x.val ∈ G := by
  apply (h _).mpr
  intro f hf
  have he := congrArg σ ((h x.val).mp x.property f hf)
  change σ (MvPolynomial.eval₂Hom _ _ f) = σ 0 at he
  rw [MvPolynomial.map_eval₂Hom,map_zero,RingHom.ext_int (σ.comp (Int.castRingHom K)) (Int.castRingHom K)] at he
  rw [←coord_map]
  exact he
def autom (h : OverZ G S) (σ : K ≃+* K) : G ≃* G where
  toFun x := ⟨mp σ.toRingHom x.val,h.mem _ x⟩
  invFun x := ⟨mp σ.symm.toRingHom x.val,h.mem _ x⟩
  left_inv x := Subtype.ext (Units.ext (Matrix.ext fun i j => σ.symm_apply_apply (x.val.val i j)))
  right_inv x := Subtype.ext (Units.ext (Matrix.ext fun i j => σ.apply_symm_apply (x.val.val i j)))
  map_mul' x y := Subtype.ext (map_mul (mp σ.toRingHom) x.val y.val)
lemma autom_pt (h : OverZ G S) (σ : K ≃+* K) (x : G) :
    ptG (autom h σ x) = σ.toRingHom ∘ ptG x := (coord_map σ.toRingHom x.val).symm
def twist (h : OverZ G S) (e : G ≃* G) (σ : K ≃+* K) : G ≃* G :=
  ((autom h σ).symm.trans e).trans (autom h σ)
lemma twist_aut (h : OverZ G S) (e : G ≃* G) (σ : K ≃+* K) (x : G) :
    twist h e σ (autom h σ x) = autom h σ (e x) := by
  simp only [twist,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
lemma twist_rep (h : OverZ G S) {e : G ≃* G} {P : Bi n → Poly n K}
    (hP : Rep (G:=G) e P) (σ : K ≃+* K) :
    Rep (G:=G) (twist h e σ) (fun j => MvPolynomial.map σ.toRingHom (P j)) := by
  intro x j
  obtain ⟨y,rfl⟩ := (autom h σ).surjective x
  rw [twist_aut,autom_pt,Function.comp_apply,hP,MvPolynomial.map_eval,autom_pt]
lemma twist_pol (h : OverZ G S) {e : G ≃* G} (he : Pol (G:=G) e) (σ : K ≃+* K) :
    Pol (G:=G) (twist h e σ) :=
  let ⟨_,hp⟩ := he
  ⟨_,twist_rep h hp σ⟩

def entry {e : G ≃* G} (he : Fixes e) (j : Fin n) : torS G →* K where
  toFun t := (e t.val).val.val j j
  map_one' := by
    change (e 1).val.val j j = 1
    rw [map_one]
    exact Matrix.one_apply_eq _
  map_mul' a b := by
    change (e (a.val * b.val)).val.val j j = _
    rw [map_mul]
    change ((e a.val).val.val * (e b.val).val.val) j j = _
    rw [Matrix.mul_apply,Finset.sum_eq_single j]
    · intro i _ hi
      rw [tor_iff.mp (he a.val a.property) _ _ (Ne.symm hi),zero_mul]
    · simp
lemma finite_chars {T : Type} [Group T] (W : Submodule K (T → K)) [Module.Finite K W] :
    Finite {f : T →* K // (f : T → K) ∈ W} := by
  let X := {f : T →* K // (f : T → K) ∈ W}
  have hi := (linearIndependent_monoidHom T K).comp (fun f : X => f.val) Subtype.val_injective
  exact (hi.codRestrict W (fun f => f.property)).finite
lemma same_on_tor (e : ℕ → G ≃* G) (he : ∀ i, Fixes (e i))
    (W : Submodule K (torS G → K)) [Module.Finite K W]
    (hm : ∀ i (j : Fin n), (fun t : torS G => (e i t.val).val.val j j) ∈ W) :
    ∃ i j : ℕ, i < j ∧ ∀ t ∈ torS G, e i t = e j t := by
  let X := {f : torS G →* K // (f : torS G → K) ∈ W}
  haveI : Finite X := finite_chars W
  let R := fun i => fun j : Fin n => (⟨entry (he i) j,hm i j⟩ : X)
  obtain ⟨i,j,hne,hij⟩ := Finite.exists_ne_map_eq_of_infinite R
  have eq (t) (ht : t ∈ torS G) : e i t = e j t := by
    apply Subtype.ext
    apply Units.ext
    ext a b
    by_cases hab : a = b
    · subst b
      exact congrArg (fun f : X => f.val ⟨t,ht⟩) (congrFun hij a)
    · rw [tor_iff.mp (he i _ ht) _ _ hab,tor_iff.mp (he j _ ht) _ _ hab]
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨_,_,h,eq⟩
  · exact ⟨_,_,h,fun x hx => (eq x hx).symm⟩
abbrev Expo (n : ℕ) := Bi n →₀ ℕ
def evalMon {A : Type} (z : A → G) (m : Expo n) : A → K :=
  fun a => ∏ i ∈ m.support, ptG (z a) i ^ m i
def family {A : Type} (z : A → G) (P : Bi n → Poly n K) : Set (A → K) :=
  evalMon z '' (↑(Finset.univ.biUnion fun i => (P i).support) : Set (Expo n))
lemma family_fin {A : Type} (z : A → G) (P : Bi n → Poly n K) :
    Module.Finite K (Submodule.span K (family z P)) :=
  Module.Finite.span_of_finite _ (Set.Finite.image _ (Finset.finite_toSet _))
lemma mem_family {A : Type} (z : A → G) {P : Bi n → Poly n K}
    {e : G ≃* G} (he : Rep (G:=G) e P) (h : OverZ G S) (σ : K ≃+* K) (i : Bi n) :
    (fun a => ptG (twist h e σ (z a)) i) ∈ Submodule.span K (family z P) := by
  let f := MvPolynomial.map σ.toRingHom (P i)
  have eq : (fun a => ptG (twist h e σ (z a)) i) =
      ∑ m ∈ f.support, f.coeff m • evalMon z m := by
    funext a
    rw [twist_rep h he σ (z a) i, Finset.sum_apply,MvPolynomial.eval_eq]
    rfl
  rw [eq]
  apply Submodule.sum_mem
  intro m hm
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨m,Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_univ _,MvPolynomial.support_map_subset _ _ hm⟩,rfl⟩
lemma mem_outer {A : Type} (W : Submodule K (A → K)) (z : A → U n K)
    (hz : ∀ i j, (fun a => (z a).val i j) ∈ W) (b : U n K) (j : Fin n) :
    (fun a => (b * z a * b⁻¹).val j j) ∈ W := by
  have e : (fun a => (b * z a * b⁻¹).val j j) =
      ∑ i, ∑ l, (b.val j l * b.inv i j) • (fun a => (z a).val l i) := by
    funext a
    change (b.val * (z a).val * b.inv) j j = _
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul, Matrix.mul_apply,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [e]
  exact W.sum_mem fun i _ => W.sum_mem fun l _ => W.smul_mem _ (hz _ _)
variable {H : Subgroup (U n K)}
def move (m : H ≃* G) (e : H ≃* H) : G ≃* G := (m.symm.trans e).trans m
lemma move_pol {m : H ≃* G} {b : U n K} (hm : ∀ y, (m y).val = b*y.val*b⁻¹)
    {e : H ≃* H} (he : Pol (G:=H) e) : Pol (G:=G) (move m e) := by
  obtain ⟨P,hP⟩ := he
  have hs (x : G) : (m.symm x).val = b⁻¹*x.val*(b⁻¹)⁻¹ := by
    obtain ⟨y,rfl⟩ := m.surjective x
    rw [m.symm_apply_apply,hm]; group
  have hq (x : G) : MvPolynomial.eval (ptG x) ∘ adjP b⁻¹ = ptG (m.symm x) := by
    funext i
    unfold ptG
    rw [Function.comp_apply,hs,adj_eval]
  refine ⟨fun i => MvPolynomial.bind₁ (adjP b⁻¹) (MvPolynomial.bind₁ P (adjP b i)),fun x i => ?_⟩
  change ICv.coord (m (e (m.symm x))).val i = _
  rw [hm,adj_eval]
  refine (hP.subst (adjP b i) (m.symm x)).symm.trans ?_
  symm
  refine (MvPolynomial.eval₂Hom_bind₁ (RingHom.id K) (ptG x) _ _).trans ?_
  exact congrArg (fun g => MvPolynomial.eval g _) (hq x)
lemma pol_align_inv {e : G ≃* G} (he : Pol (G:=G) e.symm) (u : G) :
    Pol (G:=G) (align e u).symm := by
  exact he.comp (pol_conj u⁻¹)
lemma same_up_to_inner [IsAlgClosed K] (h : model G w D)
    {m : H ≃* G} {b : U n K} (hm : ∀ y, (m y).val = b*y.val*b⁻¹)
    (hz : OverZ H S) (e : H ≃* H) (he : Pol (G:=H) e) (hf : Pol (G:=H) e.symm)
    (σ : ℕ → K ≃+* K) :
    ∃ i j : ℕ, i < j ∧ ∃ c : H, ∀ x,
      twist hz e (σ j) x = c * twist hz e (σ i) x * c⁻¹ := by
  let E := fun i => move m (twist hz e (σ i))
  have hp (i : ℕ) : Pol (G:=G) (E i) := move_pol hm (twist_pol hz he _)
  have hq (i : ℕ) : Pol (G:=G) (E i).symm := move_pol hm (twist_pol hz hf (σ i))
  choose u hu using fun i => find_align h (E i) (hp i)
  let A := fun i => align (E i) (u i)
  let z : torS G → H := fun t => m.symm t.val
  obtain ⟨P,hP⟩ := he
  let W := Submodule.span K (family z P)
  haveI : Module.Finite K W := family_fin _ _
  have hw (i : ℕ) (j : Fin n) : (fun t : torS G => (A i t.val).val.val j j) ∈ W := by
    let y : torS G → U n K := fun t => (twist hz e (σ i) (z t)).val
    have hy (l k) : (fun t => (y t).val l k) ∈ W := mem_family z hP hz (σ i) (true,l,k)
    have hh (t : torS G) : (A i t.val).val =
        (u i).val * b * y t * ((u i).val * b)⁻¹ := by
      change (u i).val * (m (twist hz e (σ i) (z t))).val * (u i).val⁻¹ = _
      rw [hm]
      dsimp [y]; group
    simp only [hh]
    exact mem_outer W y hy _ _
  obtain ⟨i,j,hij,hij'⟩ := same_on_tor A (fun i => (hu i).1) W hw
  have hfix (t) (ht : t ∈ torS G) : ((A j).trans (A i).symm) t = t := by
    rw [MulEquiv.trans_apply,←hij' t ht,MulEquiv.symm_apply_apply]
  obtain ⟨g,hg⟩ := inner_of_torus h ((A j).trans (A i).symm) ((pol_align_inv (hq i) (u i)).comp (pol_align (hp j) (u j))) hfix
  refine ⟨i,j,hij,m.symm ((u j)⁻¹ * A i g * u i),fun x => m.injective ?_⟩
  rw [map_mul,map_mul,map_inv,m.apply_symm_apply]
  have ha := congrArg (A i) (hg (m x))
  rw [MulEquiv.trans_apply,MulEquiv.apply_symm_apply,map_mul,map_mul,map_inv] at ha
  have hv (l) : A l (m x) = u l * m (twist hz e (σ l) x) * (u l)⁻¹ := by
    simp only [A,align_apply,E,move,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
  rw [hv,hv] at ha
  calc
    _ = (u j)⁻¹ * (u j * m (twist hz e (σ j) x) * (u j)⁻¹) * u j := by group
    _ = _ := by rw [ha];group
namespace KCart
noncomputable section
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC LiuWeyl.WN
open SatakeData
variable {n r : ℕ} {k B E : Type} [Field k] [Field B] [Field E]
  {G : Subgroup (M k n)ˣ}

section Lang
variable {s : Equiv.Perm (Fin n)} {q : ℕ} {a : M k n}
def ff {R : Type} [CommRing R] (s : Equiv.Perm (Fin n)) (q : ℕ) (x : M R n) :=
  Matrix.of fun i j => (x (s.symm i) (s.symm j))^q

lemma ff_map {R T : Type} [CommRing R] [CommRing T] (f : R →+* T)
    (s : Equiv.Perm (Fin n)) (q : ℕ) (x : M R n) :
    (ff s q x).map f = ff s q (x.map f) := by
  ext; simp only [ff,Matrix.map_apply,Matrix.of_apply,map_pow]

def imageL (G : Subgroup (M k n)ˣ) (s : Equiv.Perm (Fin n)) (q : ℕ) (a : M k n) :=
  (fun x => x * a * ff s q x⁻¹) '' mats G

lemma irrL (hi : irred (mats G)) (s : Equiv.Perm (Fin n)) (q : ℕ) (a : M k n) :
    irred (imageL G s q a) := by
  apply irr_image hi (fun _ hx => (SatakeData.group G).det hx)
  apply (ratMat.id.mul (ratMat.const a)).mul
  intro i j
  simp only [ff,Matrix.of_apply]
  induction q with
  | zero => simp only [pow_zero];exact rat_const _
  | succ d ih => simp only [pow_succ];exact ih.mul (rat_inv _ _)


lemma fclear (s : Equiv.Perm (Fin n)) (q : ℕ) (a : M k n) (f : P k n) :
    ∃ v : MvPolynomial (TcV.Z n) k, ∀ (R : Type) [CommRing R] [Algebra k R] (x y : M R n),
      TcV.pairEv x y v = ev (x * a.map (algebraMap k R) * ff s q y) f := by
  let R := MvPolynomial (TcV.Z n) k
  let X (b : Bool) : M R n := Matrix.of fun i j => MvPolynomial.X (b,i,j)
  refine ⟨ev (X true * a.map (algebraMap k R) * ff s q (X false)) f,?_⟩
  intro A _ _ x y
  let u : R →ₐ[k] A := TcV.pairEv x y
  have hx : (X true).map u = x := by
    ext i j;exact MvPolynomial.aeval_X (TcV.pt x y) (_,i,j)
  have hy : (X false).map u = y := by
    ext i j;exact MvPolynomial.aeval_X (TcV.pt x y) (_,i,j)
  have hm : (ff s q (X false)).map u = ff s q y :=
    (ff_map u.toRingHom _ _ _).trans (congrArg _ hy)
  change u _ = _
  rw [ev_map,Matrix.map_mul,Matrix.map_mul,hx,hm,WG.map_base]

lemma fpoint {A : Type} [CommRing A] [Algebra k A] (s : Equiv.Perm (Fin n)) (q : ℕ)
    (a : M k n) {x : M A n} (hx : point (mats G) x) (hu : IsUnit x) :
    point (imageL G s q a) (x * a.map (algebraMap k A) * ff s q x⁻¹) := by
  intro f hf
  obtain ⟨v,hv⟩ := fclear s q a f
  rw [←hv]
  apply TcV.vanPair (G:=G) hx hu
  intro z hz
  have e := hv k z.val z.inv
  rw [TcV.pairEv,MvPolynomial.aeval_eq_eval,ev_self,
    show algebraMap k k = RingHom.id k from rfl] at e
  rw [e,←TcV.un_inv]
  exact hf _ ⟨z.val,mats_mem hz,rfl⟩


lemma ff_jet (p : ℕ) [Fact p.Prime] [CharP k p] (s : Equiv.Perm (Fin n))
    (hp : p ∣ q) (x : M (J k) n) :
    ff s q x = (ff s q (x.map (drop k))).map (algebraMap k (J k)) := by
  obtain ⟨m,rfl⟩ := hp
  ext
  simp only [Matrix.map_apply,ff,Matrix.of_apply,pow_mul]
  rw [jet2_p p,jet2_base,←map_pow]

lemma fullL (p : ℕ) [Fact p.Prime] [CharP k p] (hp : p ∣ q)
    (ha : a ∈ mats G) (hs : ∀ x ∈ mats G,ff s q x ∈ mats G) {x} (hx : x ∈ mats G) :
    fullPath (mats G) (imageL G s q a) (x * a * ff s q x⁻¹) := by
  intro v hv
  have h := SatakeData.group G
  let z := a * ff s q x⁻¹
  have hz : z ∈ mats G := prodG h ha (hs _ (h.group _ hx).2.1)
  rw [Matrix.mul_assoc] at hv ⊢
  change point _ (path (x*z) v) at hv ⊢
  let y := path (x*z) v * z⁻¹.map (algebraMap k (J k))
  have hy : point (mats G) y := point_right h (h.group _ hz).2.1 hv
  have he : y = path x (v*z⁻¹) := by
    unfold y
    rw [←path_zero,path_mul,Matrix.mul_nonsing_inv_cancel_right _ _ (h.det hz),
      Matrix.mul_zero,add_zero]
  have hin : y⁻¹ = path x⁻¹ (-((x⁻¹*(v*z⁻¹))*x⁻¹)) := by
    apply Matrix.inv_eq_right_inv
    rw [he,path_mul,Matrix.mul_nonsing_inv _ (h.det hx),Matrix.mul_neg,
      ←Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_left _ _ (h.det hx),add_neg_cancel,
      path_zero]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hu : IsUnit y := by
    rw [he]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (path_unit (h.det hx) _)
  have hm := fpoint s q a hy hu
  rw [hin,ff_jet p s hp,path_drop,Matrix.mul_assoc,←Matrix.map_mul] at hm
  change point _ (y * z.map (algebraMap k (J k))) at hm
  rw [he,←path_zero,path_mul,Matrix.mul_zero,add_zero,
    Matrix.nonsing_inv_mul_cancel_right _ _ (h.det hz)] at hm
  exact hm


lemma openL [IsAlgClosed k] (hi : irred (mats G)) (hc : closed (mats G))
    (s : Equiv.Perm (Fin n)) (q : ℕ) (a : M k n) :
    ∃ f : P k n, ¬zero (imageL G s q a) f ∧
      ∀ y,point (imageL G s q a) y → ev y f ≠ 0 → y ∈ imageL G s q a := by
  let X (b : Bool) (g : ↥G) := if b then g.val.val else g.val.inv
  obtain ⟨R,_,_,_,u,Z,_,hu,hZ,_⟩ := mat_coords X (fun _ => (0:k))
  let A := Z true
  let B := Z false
  have hx (g) : A.map (u g) = g.val.val := hZ g true
  have hy (g) : B.map (u g) = g.val.inv := hZ g false
  have hab : A*B = 1 := hu.mat fun g => by
    rw [Matrix.map_mul,hx,hy,Units.val_inv]
    exact (Matrix.map_one _ (map_zero _) (map_one _)).symm
  let Y := A * a.map (algebraMap k R) * ff s q B
  have evalY (e : R →ₐ[k] k) : Y.map e = A.map e * a * ff s q (B.map e) := by
    unfold Y
    rw [Matrix.map_mul,Matrix.map_mul,WG.map_base]
    change _ * a * _ = _
    exact congrArg _ (ff_map e.toRingHom s q B)
  have he : Set.range (fun g => Y.map (u g)) = imageL G s q a := by
    ext y
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨_,mats_mem g.property,by dsimp only;rw [evalY,hx,hy,TcV.un_inv]⟩
    rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
    exact ⟨⟨g,hg⟩,by dsimp only;rw [evalY,hx,hy,TcV.un_inv]⟩
  obtain ⟨f,hf,h⟩ := hu.open_sweep Y he (irrL hi s q a)
  refine ⟨f,hf,fun y h1 h2 => ?_⟩
  obtain ⟨e,rfl⟩ := h y h1 h2
  have huA : IsUnit A.det := hu.unit (y:=B) (fun g => by rw [hx,hy,Units.val_inv])
  have hm : A.map e ∈ mats G := hc _ (map_unit huA e)
    (point_map (hu.pt (x:=A) fun g => by rw [hx];exact mats_mem g.property) e)
  have hB : (A.map e)⁻¹ = B.map e := Matrix.inv_eq_right_inv (by
    rw [←Matrix.map_mul,hab,Matrix.map_one _ (map_zero _) (map_one _)])
  exact ⟨_,hm,by dsimp only;rw [hB,evalY]⟩

lemma imageOpen [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (hp : p ∣ q)
    (hi : irred (mats G)) (hc : closed (mats G))
    (hs : ∀ x ∈ mats G,ff s q x ∈ mats G) (ha : a ∈ mats G) :
    ∃ f : P k n, ¬zero (mats G) f ∧ ∀ y ∈ mats G, ev y f ≠ 0 → y ∈ imageL G s q a := by
  have h := SatakeData.group G
  have sub : imageL G s q a ⊆ mats G := by
    rintro _ ⟨x,hx,rfl⟩
    exact prodG h (prodG h hx ha) (hs _ (h.group _ hx).2.1)
  have ne : (imageL G s q a).Nonempty := ⟨_,1,h.one,rfl⟩
  have dn : ∀ f, zero (imageL G s q a) f → zero (mats G) f := by
    apply path_dense ne sub hi (irrL hi s q a)
    intro f hf
    unfold zero at hf
    push Not at hf
    obtain ⟨_,⟨x,hx,rfl⟩,hn⟩ := hf
    exact ⟨_,⟨x,hx,rfl⟩,by rw [ev_self];exact hn,fullL p hp ha hs hx⟩
  obtain ⟨f,hf,ho⟩ := openL hi hc s q a
  exact ⟨f,fun hz => hf fun x hx => hz _ (sub hx),
    fun y hy => ho _ (fun l hl => rational_point hy _ (dn _ hl))⟩


theorem lang [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (hp : p ∣ q)
    (hi : irred (mats G)) (hc : closed (mats G)) (s : Equiv.Perm (Fin n))
    (f : k →+* k) (hf : ∀ x, f x = x^q)
    (hs : ∀ x ∈ mats G, ff s q x ∈ mats G) (ha : a ∈ mats G) :
    ∃ x ∈ mats G, a * ff s q x = x := by
  have h := SatakeData.group G
  obtain ⟨l,hl,hl'⟩ := imageOpen p hp hi hc hs ha
  obtain ⟨m,hm,hm'⟩ := imageOpen p hp hi hc hs h.one
  have hn : ¬zero (mats G) (l*m) := fun hz => (hi _ _ hz).elim hl hm
  unfold zero at hn
  push Not at hn
  obtain ⟨b,hb,hx⟩ := hn
  rw [←ev_self,map_mul,mul_ne_zero_iff] at hx
  obtain ⟨x,hxx,h1⟩ := hl' b hb hx.1
  obtain ⟨z,hz,h2⟩ := hm' b hb hx.2
  let θ : M k n →+* M k n :=
    (Matrix.reindexRingEquiv k s).toRingHom.comp f.mapMatrix
  have e (y : M k n) : ff s q y = θ y := by
    ext i j
    exact (hf _).symm
  have eq := h1.trans h2.symm
  dsimp only at eq
  rw [e,e,mul_one] at eq
  refine ⟨_,prodG h (h.group _ hxx).2.1 hz,?_⟩
  rw [e,map_mul,←Matrix.mul_assoc]
  have hE := congrArg (fun y : M k n => x⁻¹*y*θ z) eq
  rwa [←Matrix.mul_assoc x⁻¹,Matrix.nonsing_inv_mul_cancel_left _ _ (h.det hxx),
    Matrix.mul_assoc x⁻¹ (z * _),Matrix.mul_assoc z,←map_mul,Matrix.nonsing_inv_mul _ (h.det hz),
    map_one,Matrix.mul_one] at hE
end Lang
end
end KCart
section Frob
variable (p : ℕ) [Fact p.Prime] [CharP K p] [IsAlgClosed K]
def fr (h : OverZ G S) (d : ℕ) : G ≃* G := autom h (iterateFrobeniusEquiv K p d)
lemma fr_pt (h : OverZ G S) (d : ℕ) (x : G) :
    ptG (fr p h d x) = iterateFrobenius K p d ∘ ptG x :=
  autom_pt h _ _
lemma fr_add (h : OverZ G S) (i d : ℕ) (x : G) :
    fr p h (i+d) x = fr p h i (fr p h d x) := by
  apply Subtype.ext
  apply Units.ext
  ext k l
  change iterateFrobenius K p (i+d) _ = iterateFrobenius K p i (iterateFrobenius K p d _)
  rw [iterateFrobenius_add]
  rfl
lemma correct (h : OverZ G S) (hi : irred (mats G)) (hc : closed (mats G))
    {d : ℕ} (hd : 0 < d) (c : G) : ∃ x : G, fr p h d x = c * x := by
  have hs : ∀ x ∈ mats G, KCart.ff 1 (p^d) x ∈ mats G := by
    rintro _ ⟨z,hz,rfl⟩
    exact mats_mem (fr p h d ⟨z,hz⟩).property
  obtain ⟨_,⟨x,hx,rfl⟩,hv⟩ := KCart.lang p (dvd_pow_self p hd.ne') hi hc 1
    (iterateFrobenius K p d) (fun _ => rfl) hs (mats_mem (c⁻¹).property)
  exact ⟨⟨x,hx⟩, (inv_mul_eq_iff_eq_mul.mp (show c⁻¹ * fr p h d ⟨x,hx⟩ = ⟨x,hx⟩ from
    Subtype.ext (Units.ext hv)))⟩
lemma normalize_aut (h : OverZ G S)
    (hcl : ∀ x, (∀ f, vanish G f → MvPolynomial.eval (ICv.coord x) f = 0) → x ∈ G)
    (hirr : ∀ f g, vanish G (f*g) → vanish G f ∨ vanish G g)
    (hred : ∀ N : Subgroup G, N.Normal → (∀ g∈N, (g.val.val-1)^n = 0) → N = ⊥)
    (e : G ≃* G) (he : Pol (G:=G) e) (hf : Pol (G:=G) e.symm) :
    ∃ d : ℕ, 0 < d ∧ ∃ (a : G) (B : G ≃* G),
      Pol (G:=G) B ∧ Pol (G:=G) B.symm ∧
      (∀ x, fr p h d (B x) = B (fr p h d x)) ∧ (∀ x, B (e x) = a * x * a⁻¹) := by
  obtain ⟨b,w,hw,hm⟩ := NPGroupRoute.MaxWeights.exists_maximal (SatakeData.group G)
  obtain ⟨r,u,D,_,hg⟩ := TorBasis.ready p hcl hirr hred b hw hm
  let m := G.equivMapOfInjective (MulAut.conj b⁻¹).toMonoidHom (MulAut.conj b⁻¹).injective
  have hM (y) : (m y).val = b⁻¹*y.val*(b⁻¹)⁻¹ := rfl
  let σ := fun i => iterateFrobeniusEquiv K p i
  obtain ⟨i,j,hij,c,hc⟩ := same_up_to_inner hg hM h e he hf σ
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij.le
  have hd : 0 < d := by omega
  let C := (fr p h i).symm c
  have hC (y : G) : fr p h d (e y) = C * e (fr p h d y) * C⁻¹ := by
    apply (fr p h i).injective
    have eq (k) (z : G) : twist h e (σ k) (fr p h k z) = fr p h k (e z) := twist_aut _ _ _ _
    rw [←fr_add,map_mul,map_mul,map_inv,show fr p h i C = c from (fr p h i).apply_symm_apply _]
    rw [←eq (i+d),hc,fr_add,eq]
  obtain ⟨x,hx⟩ := correct p h (TorBasis.into_irred hirr) (TorBasis.into_closed hcl) hd C
  let A := align e x⁻¹
  have hA (y) : fr p h d (A y) = A (fr p h d y) := by
    dsimp only [A,align_apply]
    rw [inv_inv,map_mul,map_mul,map_inv,hx,hC]
    group
  refine ⟨d,hd,e.symm x,A.symm,pol_align_inv hf _,pol_align he _,?_,?_⟩
  · intro z
    apply A.injective
    rw [←hA,A.apply_symm_apply,A.apply_symm_apply]
  · intro z
    apply A.injective
    rw [A.apply_symm_apply]
    dsimp only [A,align_apply]
    rw [map_mul,map_mul,map_inv,e.apply_symm_apply]
    group
end Frob
section Coeff
variable {R : Type} [CommRing R]
lemma coeff_lift (h : OverZ G S) {e : G → G} (he : Pol e)
    (σ : K ≃+* K) (hs : ∀ x, autom h σ (e x) = e (autom h σ x))
    (incl : R →+* K) (hl : ∀ a : K, σ a = a → ∃ b, incl b = a) (i : Bi n) :
    ∃ Q : Poly n R, ∀ x : G, ptG (e x) i = MvPolynomial.eval₂ incl (ptG x) Q := by
  let E := evalMon (G:=G) (fun x : G => x)
  obtain ⟨ι,a,_,ha,hi⟩ := exists_linearIndependent' K E
  let g := fun x : G => ptG (e x) i
  have hg : g ∈ Submodule.span K (Set.range (E ∘ a)) := by
    rw [ha]
    obtain ⟨P,hP⟩ := he
    have eq : g = ∑ m ∈ (P i).support, (P i).coeff m • E m := by
      funext x
      dsimp only [g]
      rw [hP,MvPolynomial.eval_eq,Finset.sum_apply]
      rfl
    rw [eq]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  let s := c.support
  have hex (x : G) : ∑ j ∈ s, c j * E (a j) x = g x := by
    simpa only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
      using congrFun hc x
  have hg' (x : G) : σ (g x) = g (autom h σ x) := by
    unfold g
    rw [←hs,autom_pt]; rfl
  have hE (m) (x : G) : σ (E m x) = E m (autom h σ x) := by
    dsimp only [E,evalMon]
    simp only [map_prod,map_pow,autom_pt,Function.comp_apply]; rfl
  have heq : ∑ j ∈ s, (σ (c j) - c j) • (E ∘ a) j = 0 := by
    funext y
    obtain ⟨x,rfl⟩ := (autom h σ).surjective y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,Pi.zero_apply,
      sub_mul,Finset.sum_sub_distrib,sub_eq_zero]
    rw [hex,←hg',←hex x,map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul,hE]
  have hm (j : ι) : ∃ b, incl b = c j := by
    apply hl
    by_cases hj : j ∈ s
    · exact sub_eq_zero.mp ((linearIndependent_iff'.mp hi) s (fun l => σ (c l) - c l) heq j hj)
    · rw [Finsupp.notMem_support_iff.mp hj,map_zero]
  choose b hb using hm
  refine ⟨∑ j ∈ s, MvPolynomial.monomial (a j) (b j),fun x => ?_⟩
  change g x = MvPolynomial.eval₂Hom incl (ptG x) _
  rw [←hex x,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = MvPolynomial.eval₂ incl (ptG x) (MvPolynomial.monomial (a j) (b j))
  rw [MvPolynomial.eval₂_monomial,hb]
  rfl
end Coeff
namespace ACVal
open Polynomial Filter Topology
variable {E Γ₀ B : Type} [Field E] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued E Γ₀] [Field B] [IsAlgClosed B]
lemma closest {p : E[X]} (hm : p.Monic) (hs : p.Splits) (hp : 0 < p.natDegree) (x : E) :
    ∃ a ∈ p.roots, ((Valued.v (R := E)).restrict) (x-a) ^ p.natDegree ≤ ((Valued.v (R := E)).restrict) (p.eval x) := by
  have he := hs.natDegree_eq_card_roots
  have hne : p.roots.toFinset.Nonempty := by
    obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp (he ▸ hp : 0 < p.roots.card)
    exact ⟨a,Multiset.mem_toFinset.mpr ha⟩
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image _ (fun a => ((Valued.v (R := E)).restrict) (x-a)) hne
  refine ⟨a,Multiset.mem_toFinset.mp ha,?_⟩
  rw [hs.eval_eq_prod_roots_of_monic hm,he,map_multiset_prod,Multiset.map_map]
  have hP (s : Multiset E) : (s.map (fun _ => ((Valued.v (R := E)).restrict) (x-a))).prod = ((Valued.v (R := E)).restrict) (x-a) ^ s.card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons b s ih => rw [Multiset.map_cons,Multiset.prod_cons,ih,Multiset.card_cons,pow_succ']
  rw [←hP]
  exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => zero_le)
    (fun b hb => hmin b (Multiset.mem_toFinset.mpr hb))
lemma approx_split (j : B →+* E) (hj : DenseRange j) {p : E[X]} (hm : p.Monic)
    (R : ((Valued.v (R := E)).ValueGroup₀)) (hr : 1 ≤ R) (δ : ((Valued.v (R := E)).ValueGroup₀)) (hd : 0 < δ) :
    ∃ q : E[X], q.Monic ∧ q.Splits ∧ q.natDegree = p.natDegree ∧
      ∀ x : E, ((Valued.v (R := E)).restrict) x ≤ R → ((Valued.v (R := E)).restrict) (q.eval x - p.eval x) < δ := by
  have ha (i : ℕ) : ∃ a, ((Valued.v (R := E)).restrict) (j a - p.coeff i) < δ / R^i := by
    have hu : 0 < δ / R^i := div_pos hd (pow_pos (zero_lt_one.trans_le hr) _)
    refine hj.mem_nhds (x:=p.coeff i) (s:={y | ((Valued.v (R := E)).restrict) (y-p.coeff i) < δ / R^i}) ?_
    exact Valued.mem_nhds.mpr ⟨Units.mk0 _ hu.ne',Set.Subset.rfl⟩
  choose a ha using ha
  let d := p.natDegree
  let f : B[X] := ∑ i ∈ Finset.range d, C (a i) * X^i
  have hf : f.degree < d := by
    apply lt_of_le_of_lt (degree_sum_le _ _)
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun i hi => ?_
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
  let q := X^d + f
  refine ⟨q.map j,(monic_X_pow_add hf).map j,(IsAlgClosed.splits q).map j,?_,?_⟩
  · rw [natDegree_map,natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]),natDegree_X_pow]
  intro x hx
  have eq : (q.map j).eval x - p.eval x =
      ∑ i ∈ Finset.range d, (j (a i) - p.coeff i) * x^i := by
    change _ - Polynomial.eval x p = _
    conv_lhs => rhs; rw [hm.as_sum]
    simp only [q,f,d,Polynomial.map_add,Polynomial.map_pow,map_X,Polynomial.map_sum,
      Polynomial.map_mul,map_C,eval_add,eval_pow,eval_X,eval_finsetSum,eval_mul,eval_C,
      sub_mul,Finset.sum_sub_distrib]
    ring
  rw [eq]
  apply Valuation.map_sum_lt _ hd.ne'
  intro i _
  rw [map_mul,map_pow]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hx i) zero_le)
    ((lt_div_iff₀ (pow_pos (zero_lt_one.trans_le hr) _)).mp (ha i))
lemma approx_zero (j : B →+* E) (hj : DenseRange j) {p : E[X]} (hm : p.Monic)
    (hp : 0 < p.natDegree) (R : ((Valued.v (R := E)).ValueGroup₀)) (hr : 1 ≤ R) (hr' : ((Valued.v (R := E)).restrict) (p.eval 0) ≤ R)
    (δ : ((Valued.v (R := E)).ValueGroup₀)) (hd : 0 < δ) : ∃ x : E, ((Valued.v (R := E)).restrict) x ≤ R ∧ ((Valued.v (R := E)).restrict) (p.eval x) < δ := by
  have hr0 := zero_lt_one.trans_le hr
  obtain ⟨q,hq,hs,he,hu⟩ := approx_split j hj hm R hr (min δ R) (lt_min hd hr0)
  have hq0 : ((Valued.v (R := E)).restrict) (q.eval 0) ≤ R := by
    have hh := (lt_min_iff.mp (hu 0 (by rw [map_zero];exact zero_le))).2
    exact (show ((Valued.v (R := E)).restrict) (q.eval 0) = ((Valued.v (R := E)).restrict) ((q.eval 0 - p.eval 0) + p.eval 0) by rw [sub_add_cancel]).le.trans
      ((Valuation.map_add _ _ _).trans (max_le hh.le hr'))
  have hqp : 0 < q.natDegree := by rw [he];exact hp
  obtain ⟨x,hx,hh⟩ := closest hq hs hqp 0
  rw [zero_sub,Valuation.map_neg] at hh
  have hx' : ((Valued.v (R := E)).restrict) x ≤ R := (pow_le_pow_iff_left₀ zero_le zero_le hqp.ne').mp
    ((hh.trans hq0).trans (le_self_pow₀ hr hqp.ne'))
  refine ⟨x,hx',?_⟩
  have eq : q.eval x = 0 := (mem_roots hq.ne_zero).mp hx
  have hv := (lt_min_iff.mp (hu x hx')).1
  rwa [eq,zero_sub,Valuation.map_neg] at hv
lemma alg_closed [CompleteSpace E] (j : B →+* E) (hj : DenseRange j) : IsAlgClosed E := by
  apply IsAlgClosed.of_exists_root
  intro p hm hi
  have hp := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi)
  let R := max 1 (((Valued.v (R := E)).restrict) (p.eval 0))
  have hr : 1 ≤ R := le_max_left _ _
  let D : Set E := {x | ((Valued.v (R := E)).restrict) x ≤ R}
  let g : E → E := fun x => p.eval x
  let L := Filter.comap g (𝓝 0)
  have hne : (L ⊓ 𝓟 D).NeBot := by
    apply frequently_mem_iff_neBot.mp
    apply frequently_iff.mpr
    intro U hU
    obtain ⟨S,hS,h⟩ := mem_comap.mp hU
    obtain ⟨r,hs⟩ := Valued.mem_nhds_zero.mp hS
    obtain ⟨x,hx,hv⟩ := approx_zero j hj hm hp R hr (le_max_right _ _) r r.zero_lt
    exact ⟨x,h (hs hv),hx⟩
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (L ⊓ 𝓟 D)
  have hu : Tendsto g (U : Filter E) (𝓝 0) :=
    tendsto_iff_comap.mpr (le_trans hU inf_le_left)
  have hd : ∀ᶠ x in (U : Filter E), ((Valued.v (R := E)).restrict) x ≤ R :=
    le_principal_iff.mp (le_trans hU (inf_le_right (a:=L) (b:=𝓟 D)))
  have hc : Cauchy (U : Filter E) := by
    refine Valued.cauchy_iff.mpr ⟨U.neBot, fun r => ?_⟩
    let δ : ((Valued.v (R := E)).ValueGroup₀) := r.val ^ p.natDegree
    have hd0 : 0 < δ := pow_pos r.zero_lt _
    obtain ⟨q,hq,hs,he,hb⟩ := approx_split j hj hm R hr δ hd0
    have hqp : 0 < q.natDegree := by rw [he];exact hp
    have hv : ∀ᶠ x in (U : Filter E), ((Valued.v (R := E)).restrict) (g x) < δ :=
      hu (Valued.mem_nhds_zero.mpr ⟨Units.mk0 δ hd0.ne',Set.Subset.rfl⟩)
    have hy : ∀ᶠ x in (U : Filter E), ∃ a ∈ (q.roots.toFinset : Set E), ((Valued.v (R := E)).restrict) (x-a) < r.val := by
      filter_upwards [hv,hd] with x h1 h2
      obtain ⟨a,ha,hx⟩ := closest hq hs hqp x
      refine ⟨a,Multiset.mem_toFinset.mpr ha,(pow_lt_pow_iff_left₀ zero_le zero_le hqp.ne').mp ?_⟩
      apply lt_of_le_of_lt hx
      rw [he]
      have h3 := (((Valued.v (R := E)).restrict).map_add (q.eval x - p.eval x) (p.eval x)).trans_lt (max_lt (hb x h2) h1)
      rwa [sub_add_cancel] at h3
    obtain ⟨a,_,ha⟩ := (frequently_exists_finite q.roots.toFinset.finite_toSet).mp hy.frequently
    refine ⟨{x | ((Valued.v (R := E)).restrict) (x-a) < r.val},Ultrafilter.frequently_iff_eventually.mp ha,?_⟩
    intro x hx y hy
    have h3 := (((Valued.v (R := E)).restrict).map_sub (y-a) (x-a)).trans_lt (max_lt hy hx)
    rwa [sub_sub_sub_cancel_right] at h3
  obtain ⟨x,hx⟩ := CompleteSpace.complete hc
  exact ⟨x,tendsto_nhds_unique (p.continuousAt.tendsto.mono_left hx) hu⟩
end ACVal
open LiuWeyl LiuWeyl.WG SatakeData
namespace SmX
noncomputable section
open scoped Classical
variable {B K : Type} [Field B] [IsAlgClosed B] [Field K] [Algebra B K]
    {n r : ℕ} {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ} {w : Fin n → Lattice r}
    {D : Finset (Lattice r × Lattice r)} {S : Set (MvPolynomial (Bi n) B)}
    {A C : Type} [CommRing A] [CommRing C]

abbrev U (n : ℕ) (A : Type) [CommRing A] := ICv.G (Fin n) A
open ICv (mp)
def Cut (S : Set (MvPolynomial (Bi n) B)) (f : B →+* A) (g : U n A) : Prop :=
  ∀ p ∈ S, MvPolynomial.eval₂ f (ICv.coord g) p = 0
lemma spec (B : Type) [Field B] [IsAlgClosed B] [Algebra B K]
    (F : Set K) (hf : F.Finite) :
    ∃ A : Subalgebra B K, F ⊆ A ∧ Nonempty (A →ₐ[B] B) := by
  let A := Algebra.adjoin B F
  haveI : Algebra.FiniteType B A := Algebra.FiniteType.adjoin_of_finite hf
  obtain ⟨ψ,hψ⟩ := SatakeData.alg_specialization B A
  exact ⟨A,Algebra.subset_adjoin,⟨⟨ψ,hψ⟩⟩⟩
lemma keep {A : Subalgebra B K} (φ : A →ₐ[B] B) (x : A)
    (h : (x.val)⁻¹ ∈ A) (hx : x.val ≠ 0) : φ x ≠ 0 := by
  have eq : x * (⟨_,h⟩ : A) = 1 := Subtype.ext (mul_inv_cancel₀ hx)
  exact fun he => zero_ne_one (α := B) (by
    simpa only [map_mul,he,zero_mul,map_one] using congrArg φ eq)
lemma evmap (f : B →+* A) (ϕ : A →+* C) (g : U n A)
    (p : MvPolynomial (Bi n) B) :
    ϕ (MvPolynomial.eval₂ f (ICv.coord g) p) =
    MvPolynomial.eval₂ (ϕ.comp f) (ICv.coord (mp ϕ g)) p := by
  have eq : (fun i => ϕ (ICv.coord g i)) = ICv.coord (mp ϕ g) := by
    funext i; unfold ICv.coord; split <;> rfl
  change ϕ (MvPolynomial.eval₂Hom _ _ p) = _
  rw [MvPolynomial.map_eval₂Hom,eq]
  rfl
lemma Cut.map {g : U n A} {f : B →+* A} (h : Cut S f g) (ϕ : A →+* C) :
    Cut S (ϕ.comp f) (mp ϕ g) := fun p hp => by rw [←evmap,h p hp,map_zero]
lemma Cut.down {A : Subalgebra B K} {g : U n A}
    (h : Cut S (algebraMap B K) (mp A.val.toRingHom g)) : Cut S (algebraMap B A) g := by
  intro p hp
  apply (show Function.Injective A.val.toRingHom from fun _ _ e => Subtype.ext e)
  rw [map_zero,evmap]
  exact h p hp
lemma Cut.back {A : Subalgebra B K} {g : U n A}
    (h : Cut S (algebraMap B K) (mp A.val.toRingHom g))
    (hs : ∀ g, g ∈ G ↔ Cut S (RingHom.id B) g) (φ : A →ₐ[B] B) :
    mp φ.toRingHom g ∈ G := by
  apply (hs _).mpr
  rw [←show φ.toRingHom.comp (algebraMap B A) = RingHom.id B from RingHom.ext φ.commutes]
  exact h.down.map _

lemma constant {g : U n B} (hs : ∀ g, g ∈ G ↔ Cut S (RingHom.id B) g)
    (hg : g ∈ G) (f : B →+* A) : Cut S f (mp f g) := ((hs _).mp hg).map f
abbrev Mat (n : ℕ) (A : Type) := Matrix (Fin n) (Fin n) A
variable {H : Subgroup (U n K)}
structure Data (G : Subgroup (U n B)) (H : Subgroup (U n K))
    (S : Set (MvPolynomial (Bi n) B)) : Prop where
  base : ∀ g, g ∈ G ↔ Cut S (RingHom.id B) g
  ext : ∀ g, g ∈ H ↔ Cut S (algebraMap B K) g
lemma Data.of_base (d : Data G H S) {g : U n B} (hg : g ∈ G) :
    mp (algebraMap B K) g ∈ H :=
  (d.ext _).mpr (constant d.base hg _)
lemma Data.of_spec (d : Data G H S) {A : Subalgebra B K}
    {g : U n A} (hg : mp A.val.toRingHom g ∈ H) (φ : A →ₐ[B] B) :
    mp φ.toRingHom g ∈ G :=
  Cut.back ((d.ext _).mp hg) d.base φ

abbrev Poly (n : ℕ) (A : Type) [CommRing A] := MvPolynomial (Bi n) A
def ev (p : Poly n A) (x : U n A) : A := MvPolynomial.eval (ICv.coord x) p
lemma ev_mp (f : A →+* C) (p : Poly n A) (x : U n A) :
    f (ev p x) = ev (MvPolynomial.map f p) (mp f x) := by
  have he : (⇑f ∘ ICv.coord x) = ICv.coord (mp f x) := by
    funext i; unfold Function.comp ICv.coord; split <;> rfl
  unfold ev
  rw [MvPolynomial.map_eval, he]
lemma mp_const [Algebra B A] [Algebra B C] (φ : A →ₐ[B] C) (x : U n B) :
    mp φ.toRingHom (mp (algebraMap B A) x) = mp (algebraMap B C) x := by
  apply Units.ext; ext i j; exact φ.commutes _
lemma mp_back [Algebra B A] (φ : A →ₐ[B] B) (x : U n B) :
    mp φ.toRingHom (mp (algebraMap B A) x) = x := by
  apply Units.ext; ext i j; exact φ.commutes _
lemma lift_p {A : Subalgebra B K} (p : Poly n K) (h : ∀ c ∈ p.coeffs, c ∈ A) :
    ∃ q : Poly n A, MvPolynomial.map A.val.toRingHom q = p :=
  MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun c hc => ⟨⟨c,h _ hc⟩,rfl⟩
lemma specialize_van {A : Subalgebra B K} (φ : A →ₐ[B] B)
    (p : Poly n A) (hp : ∀ g ∈ G,
      ev (MvPolynomial.map A.val.toRingHom p) (mp (algebraMap B K) g) = 0) :
    vanish G (MvPolynomial.map φ.toRingHom p) := by
  intro x hx
  have h : ev p (mp (algebraMap B A) x) = 0 := by
    apply (show Function.Injective A.val.toRingHom from fun _ _ e => Subtype.ext e)
    rw [map_zero,ev_mp,mp_const A.val]
    exact hp x hx
  change ev _ x = 0
  rw [←mp_back φ x,←ev_mp,h,map_zero]

lemma specialize_ne {A : Subalgebra B K} (φ : A →ₐ[B] B) (p : Poly n A)
    {x : U n K} {a : U n A} (ha : mp A.val.toRingHom a = x)
    (hv : (ev (MvPolynomial.map A.val.toRingHom p) x)⁻¹ ∈ A)
    (hne : ev (MvPolynomial.map A.val.toRingHom p) x ≠ 0) :
    ev (MvPolynomial.map φ.toRingHom p) (mp φ.toRingHom a) ≠ 0 := by
  have he : (ev p a).val = ev (MvPolynomial.map A.val.toRingHom p) x := by
    change A.val.toRingHom _ = _
    rw [ev_mp,ha]
  rw [←ev_mp]
  exact keep φ _ (he.symm ▸ hv) (he.symm ▸ hne)
lemma Data.irred (d : Data G H S) (h : ∀ f g, vanish G (f*g) → vanish G f ∨ vanish G g) (p q : Poly n K)
    (hv : vanish H (p*q)) : vanish H p ∨ vanish H q := by
  by_contra! hn
  obtain ⟨hp,hq⟩ := hn
  unfold vanish at hp hq
  push Not at hp hq
  obtain ⟨x,hx,hpx⟩ := hp
  obtain ⟨y,hy,hqy⟩ := hq
  change ev p x ≠ 0 at hpx
  change ev q y ≠ 0 at hqy
  let F (p : Poly n K) (x : U n K) :=
    insert (ev p x)⁻¹ ((p.coeffs : Set K) ∪ Set.range (ICv.coord x))
  have hf (p x) : (F p x).Finite :=
    (p.coeffs.finite_toSet.union (Set.finite_range _)).insert _
  obtain ⟨A,hA,⟨φ⟩⟩ := spec B (F p x ∪ F q y) ((hf _ _).union (hf _ _))
  obtain ⟨a,ha⟩ := ICv.lift A x (fun i =>
    hA (Or.inl (Set.mem_insert_of_mem _ (Or.inr ⟨i,rfl⟩))))
  obtain ⟨b,hb⟩ := ICv.lift A y (fun i =>
    hA (Or.inr (Set.mem_insert_of_mem _ (Or.inr ⟨i,rfl⟩))))
  obtain ⟨p',hp'⟩ := lift_p (A:=A) p (fun _ hc =>
    hA (Or.inl (Set.mem_insert_of_mem _ (Or.inl hc))))
  obtain ⟨q',hq'⟩ := lift_p (A:=A) q (fun _ hc =>
    hA (Or.inr (Set.mem_insert_of_mem _ (Or.inl hc))))
  have hh := specialize_van (G:=G) φ (p'*q') (by
    rw [map_mul,hp',hq'];intro g hg; exact hv _ (d.of_base hg))
  rw [map_mul] at hh
  rcases h _ _ hh with he|he
  · exact specialize_ne φ p' ha (by rw [hp'];exact hA (.inl (Set.mem_insert _ _)))
      (by rw [hp'];exact hpx) (he _ (d.of_spec (ha.symm ▸ hx) φ))
  · exact specialize_ne φ q' hb (by rw [hq'];exact hA (.inr (Set.mem_insert _ _)))
      (by rw [hq'];exact hqy) (he _ (d.of_spec (hb.symm ▸ hy) φ))
lemma Data.closed (d : Data G H S) (x : U n K)
    (h : ∀ f, vanish H f → MvPolynomial.eval (ICv.coord x) f = 0) : x ∈ H := by
  apply (d.ext x).mpr
  intro p hp
  rw [←MvPolynomial.eval_map]
  apply h
  intro y hy
  rw [MvPolynomial.eval_map]
  exact (d.ext y).mp hy p hp

lemma spec_unip {A : Subalgebra B K} (φ : A →ₐ[B] B) (a : U n A)
    (h : ((mp A.val.toRingHom a).val - 1)^n = 0) :
    ((mp φ.toRingHom a).val - 1)^n = 0 := by
  have he : (a.val - 1)^n = 0 := by
    let i : Mat n A →+* Mat n K := A.val.toRingHom.mapMatrix
    apply (show Function.Injective i from fun _ _ eq => Matrix.ext fun s t =>
      Subtype.ext (congrArg (fun m : Mat n K => m s t) eq))
    rw [map_pow,map_sub,map_one,map_zero]
    exact h
  have e := congrArg (φ.toRingHom.mapMatrix (m:=Fin n)) he
  rw [map_pow,map_sub,map_one,map_zero] at e
  exact e
lemma Data.spec_one (d : Data G H S) (h : ∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val-1)^n = 0) → N = ⊥)
    (N : Subgroup H) (hn : N.Normal)
    (hu : ∀ z ∈ N, (z.val.val-1)^n = 0)
    {A : Subalgebra B K} (φ : A →ₐ[B] B)
    {x : H} (hx : x ∈ N) {a : U n A} (ha : mp A.val.toRingHom a = x.val) :
    mp φ.toRingHom a = 1 := by
  let P (y : G) := ∃ b : U n A, mp φ.toRingHom b = y.val ∧
    ∃ z ∈ N, mp A.val.toRingHom b = z.val
  have hm {y u : G} (hy : P y) (hu : P u) : P (y*u) := by
    obtain ⟨b,hb,z,hz,hbz⟩ := hy
    obtain ⟨c,hc,t,ht,hct⟩ := hu
    exact ⟨b*c,by rw [map_mul,hb,hc];rfl,z*t,N.mul_mem hz ht,by rw [map_mul,hbz,hct];rfl⟩
  have ho : P 1 := ⟨1,map_one _,1,N.one_mem,map_one _⟩
  have hi {y : G} (hy : P y) : P y⁻¹ := by
    obtain ⟨b,hb,z,hz,hbz⟩ := hy
    exact ⟨b⁻¹,by rw [map_inv,hb];rfl,z⁻¹,N.inv_mem hz,by rw [map_inv,hbz];rfl⟩
  let R : Subgroup G := ⟨⟨⟨{y | P y},hm⟩,ho⟩,hi⟩
  have hr : R.Normal := by
    constructor
    intro y hy u
    obtain ⟨b,hb,z,hz,hbz⟩ := (show P y from hy)
    let c := mp (algebraMap B A) u.val
    let t : H := ⟨_,d.of_base u.property⟩
    refine ⟨c*b*c⁻¹,?_,t*z*t⁻¹,hn.conj_mem z hz t,?_⟩
    · rw [map_mul,map_inv,map_mul,hb,mp_back φ];rfl
    · rw [map_mul,map_inv,map_mul,hbz,mp_const A.val];rfl
  have eq : R = ⊥ := by
    apply h R hr
    intro y hy
    obtain ⟨b,hb,z,hz,hbz⟩ := (show P y from hy)
    rw [←hb]
    apply spec_unip
    rw [hbz]
    exact hu z hz
  let u : G := ⟨_,d.of_spec (ha.symm ▸ x.property) φ⟩
  have mem : u ∈ R := ⟨a,rfl,x,hx,ha⟩
  exact congrArg Subtype.val ((R.eq_bot_iff_forall.mp eq) u mem)
lemma Data.red (d : Data G H S) (h : ∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val-1)^n = 0) → N = ⊥)
    (N : Subgroup H) (hn : N.Normal)
    (hu : ∀ z ∈ N, (z.val.val-1)^n = 0) : N = ⊥ := by
  apply N.eq_bot_iff_forall.mpr
  intro x hx
  apply Subtype.ext
  apply Units.ext
  ext i j
  change x.val.val i j = (1 : Mat n K) i j
  by_contra hne
  let z := x.val.val i j - (1 : Mat n K) i j
  obtain ⟨A,hA,⟨φ⟩⟩ := spec B (insert z⁻¹ (Set.range (ICv.coord x.val)))
    ((Set.finite_range _).insert _)
  obtain ⟨a,ha⟩ := ICv.lift A x.val (fun s => hA (Set.mem_insert_of_mem _ ⟨s,rfl⟩))
  have eq := d.spec_one h N hn hu φ hx ha
  have he : (a.val i j - (1 : Mat n A) i j).val = z := by
    change (mp A.val.toRingHom a).val i j - A.val.toRingHom _ = _
    rw [ha,map_identity_entry]
  apply keep φ _ (he.symm ▸ hA (Set.mem_insert _ _)) (he.symm ▸ sub_ne_zero.mpr hne)
  rw [map_sub]
  change (mp φ.toRingHom a).val i j - φ.toRingHom _ = 0
  rw [eq,map_identity_entry]
  exact sub_self _

end
end SmX
lemma cut_iff {B : Type} [Field B] (f : B →+* K) (S : Set (Poly n ℤ)) (x : U n K) :
    SmX.Cut (MvPolynomial.map (Int.castRingHom B) '' S) f x ↔
    ∀ P ∈ S, MvPolynomial.eval₂ (Int.castRingHom K) (ICv.coord x) P = 0 := by
  have h : f.comp (Int.castRingHom B) = Int.castRingHom K := RingHom.ext_int _ _
  constructor
  · intro h' P hP
    have he := h' _ (Set.mem_image_of_mem (MvPolynomial.map (Int.castRingHom B)) hP)
    rwa [MvPolynomial.eval₂_map,h] at he
  · rintro hx _ ⟨P,hP,rfl⟩
    rw [MvPolynomial.eval₂_map,h,hx _ hP]
lemma extend_norm (p : ℕ) [Fact p.Prime] [CharP K p] [IsAlgClosed K]
    {B : Type} [Field B] [IsAlgClosed B] [Algebra B K] {A : Subgroup (U n B)}
    (h : OverZ G S) (ha : OverZ A S)
    (hirr : ∀ f g, vanish A (f*g) → vanish A f ∨ vanish A g)
    (hred : ∀ N : Subgroup A, N.Normal → (∀ g∈N, (g.val.val-1)^n = 0) → N = ⊥)
    (e : G ≃* G) (he : Pol (G:=G) e) (hf : Pol (G:=G) e.symm) :
    ∃ d : ℕ, 0 < d ∧ ∃ (a : G) (B : G ≃* G),
      Pol (G:=G) B ∧ Pol (G:=G) B.symm ∧
      (∀ x, fr p h d (B x) = B (fr p h d x)) ∧ (∀ x, B (e x) = a * x * a⁻¹) := by
  have hd : SmX.Data A G (MvPolynomial.map (Int.castRingHom B) '' S) :=
    ⟨fun x => (ha x).trans (cut_iff _ _ _).symm,fun x => (h x).trans (cut_iff _ _ _).symm⟩
  exact normalize_aut p h hd.closed (hd.irred hirr) (hd.red hred) e he hf
section Residue
open IsLocalRing Filter Topology
variable {E Γ₀ F : Type} [Field E] [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀] [Field F]
abbrev IntRing (f : F →+* E) := (Valuation.comap f (Valued.v (R:=E))).valuationSubring
def core (f : F →+* E) := Subfield.closure (closure (Set.range f))
lemma core_dense (f : F →+* E) (x : core f) : (x : E) ∈ closure (Set.range f) := by
  have hs : core f ≤ f.fieldRange.topologicalClosure :=
    Subfield.closure_le.mpr (Set.Subset.refl _)
  exact hs x.property
lemma res_finite (f : F →+* E) [Finite (ResidueField (IntRing f))] :
    Finite (ResidueField (IntRing (core f).subtype)) := by
  let V := Valued.v (R:=E)
  let O := IntRing (core f).subtype
  let i := f.codRestrict (core f) (fun x => Subfield.subset_closure (subset_closure (Set.mem_range_self x)))
  let j := (i.comp (IntRing f).subtype).codRestrict O (fun x => x.property)
  have hmem (x : IntRing f) : x ∈ maximalIdeal (IntRing f) ↔ V (f x) < 1 :=
    Valuation.mem_maximalIdeal_iff F (V.comap f)
  have hmem' (x : O) : x ∈ maximalIdeal O ↔ V (x.val.val) < 1 :=
    Valuation.mem_maximalIdeal_iff (core f) (V.comap (core f).subtype)
  haveI : IsLocalHom j := ⟨fun x hx => notMem_maximalIdeal.mp (fun hm =>
    notMem_maximalIdeal.mpr hx ((hmem' _).mpr ((hmem x).mp hm)))⟩
  have hsur : Function.Surjective (ResidueField.map j) := by
    intro a
    obtain ⟨x,rfl⟩ := residue_surjective a
    have hn : {y | V.restrict (y-x.val.val) < 1} ∈ 𝓝 x.val.val :=
      Valued.mem_nhds.mpr ⟨1,Set.Subset.rfl⟩
    obtain ⟨_,hy,⟨y,rfl⟩⟩ := mem_closure_iff_nhds.mp (core_dense f x.val) _ hn
    have hh : V (f y - x.val.val) < 1 := V.restrict_lt_one_iff.mp hy
    have hfy : f y ∈ V.valuationSubring := by
      change V (f y) ≤ 1
      have hh' := (V.map_add (f y - x.val.val) x.val.val).trans
        (max_le hh.le (show V x.val.val ≤ 1 from x.property))
      rwa [sub_add_cancel] at hh'
    let z : IntRing f := ⟨y,hfy⟩
    refine ⟨residue _ z,?_⟩
    rw [ResidueField.map_residue,←sub_eq_zero,←map_sub,residue_eq_zero_iff]
    exact (hmem' _).mpr hh
  exact Finite.of_surjective _ hsur
end Residue
section NormField
open IsLocalRing
def inc (V : ValuationSubring K) : K →+* V.valuation.Completion :=
  UniformSpace.Completion.coeRingHom.comp (WithVal.equiv V.valuation).symm.toRingHom
lemma closed_inc [IsAlgClosed K] (V : ValuationSubring K) :
    IsAlgClosed V.valuation.Completion := by
  apply ACVal.alg_closed (inc V)
  intro y
  refine closure_mono ?_ (UniformSpace.Completion.denseRange_coe (α:=WithVal V.valuation) y)
  rintro _ ⟨x,rfl⟩
  exact ⟨x.ofVal,rfl⟩
lemma int_inc {F : Type} [Field F] (V : ValuationSubring K) (f : F →+* K) :
    IntRing ((inc V).comp f) = V.comap f := by
  apply ValuationSubring.ext
  intro x
  change Valued.extensionValuation (↑(WithVal.toVal V.valuation (f x)) : V.valuation.Completion) ≤ 1 ↔ f x ∈ V
  rw [Valued.extensionValuation_apply_coe]
  exact V.valuation_le_one_iff _
lemma count_res (p : ℕ) [Fact p.Prime] [CharP K p] {F : Type} [Field F]
    (V : ValuationSubring K) (f : F →+* K) (v : ValuationSubring F)
    [Finite (ResidueField v)] (hv : V.comap f = v) :
    ∃ t : ℕ, Nat.card (ResidueField (IntRing (core ((inc V).comp f)).subtype)) = p ^ t := by
  let j := (inc V).comp f
  haveI : Finite (ResidueField (IntRing j)) := by
    dsimp only [j]
    rw [int_inc,hv]
    infer_instance
  let O := IntRing (core j).subtype
  haveI : Finite (ResidueField O) := res_finite j
  letI := Fintype.ofFinite (ResidueField O)
  haveI : CharP V.valuation.Completion p := charP_of_injective_ringHom (inc V).injective p
  haveI : CharP O p := ((core j).subtype.comp O.subtype).charP
    (fun _ _ e => Subtype.ext (Subtype.ext e)) p
  haveI : CharP (ResidueField O) p := CharP.of_ringHom_of_ne_zero (residue O) p
    (Fact.out : p.Prime).ne_zero
  obtain ⟨t,_,ht⟩ := FiniteField.card (ResidueField O) p
  exact ⟨t,(Nat.card_eq_fintype_card (α:=ResidueField O)).trans ht⟩
end NormField
lemma pow_fixed {q : ℕ} {x : K} (hx : x^q = x) (m : ℕ) : x^(q^m) = x := by
  induction m with
  | zero => rw [pow_zero,pow_one]
  | succ m ih => rw [pow_succ,pow_mul,ih,hx]
lemma fixed_mem (V : ValuationSubring K) {x : K} {q : ℕ} (hq : 1 < q) (hx : x^q = x) :
    x ∈ V := by
  rw [←V.valuation_le_one_iff]
  by_contra! hn
  have ht := pow_lt_pow_right₀ hn hq
  rw [pow_one,←map_pow,hx] at ht
  exact lt_irrefl _ ht
def extL (D : Subfield K) (q d : ℕ) :=
  Subfield.closure (Set.range D.subtype ∪ {x : K | x^(q^d) = x})
abbrev intL (V : ValuationSubring K) (D : Subfield K) (q d : ℕ) :=
  V.comap (extL D q d).subtype
abbrev toK (V : ValuationSubring K) (D : Subfield K) (q d : ℕ) :=
  (extL D q d).subtype.comp (intL V D q d).subtype
lemma extL_mono (D : Subfield K) (q d l : ℕ) : extL D q d ≤ extL D q (d*l) := by
  apply Subfield.closure_le.mpr
  intro x hx
  apply Subfield.subset_closure
  rcases hx with hx|hx
  · exact .inl hx
  · exact .inr (show x^(q^(d*l)) = x by rw [pow_mul];exact pow_fixed hx l)
def inclO (V : ValuationSubring K) (D : Subfield K) (q d l : ℕ) :
    intL V D q d →+* intL V D q (d*l) :=
  ((Subfield.inclusion (extL_mono D q d l)).comp (intL V D q d).subtype).codRestrict _
    (fun x => x.property)
lemma inL (V : ValuationSubring K) (D : Subfield K) {p q l : ℕ} (hp : p.Prime) (hl : 0 < l)
    (hq : ∃ t : ℕ, q = p ^ t) (d : ℕ) (x : K) (hx : x^(p^l) = x) :
    ∃ b, toK V D q (d*l) b = x := by
  obtain ⟨t,rfl⟩ := hq
  have hL : x ∈ extL D (p^t) (d*l) := by
    apply Subfield.subset_closure
    right
    change x ^ ((p^t)^(d*l)) = x
    rw [←pow_mul,←Nat.mul_assoc,Nat.mul_comm (t*d),pow_mul]
    exact pow_fixed hx _
  exact ⟨⟨⟨x,hL⟩,fixed_mem V (one_lt_pow₀ hp.one_lt hl.ne') hx⟩,rfl⟩
section Reps
variable {R T : Type} [CommRing R] [CommRing T] {ι τ : Type}
lemma eval_put (incl : R →+* K) (X : ι → K) (Y : τ → K)
    (P : τ → MvPolynomial ι R) (hp : ∀ i, Y i = MvPolynomial.eval₂ incl X (P i))
    (F : MvPolynomial τ R) :
    MvPolynomial.eval₂ incl Y F = MvPolynomial.eval₂ incl X (MvPolynomial.bind₁ P F) := by
  symm
  refine (MvPolynomial.eval₂Hom_bind₁ incl X P F).trans ?_
  exact congrArg (fun f => MvPolynomial.eval₂ incl f F) (funext fun i => (hp i).symm)
end Reps
lemma transform {m : ℕ} (p : ℕ) [Fact p.Prime] [CharP K p] [IsAlgClosed K]
    (hz : OverZ G S) (V : ValuationSubring K) (D : Subfield K) (q : ℕ)
    (hq : ∃ t : ℕ, q = p ^ t)
    (H : Subgroup (U n K)) (sub : ∀ x : H, x.val ∈ G) (emb : H → Bi m → K)
    (e : G ≃* G) (l : ℕ) (hl : 0 < l) (a : G) (B : G ≃* G)
    (hb : Pol (G:=G) B) (hc : Pol (G:=G) B.symm)
    (hs : ∀ x, fr p hz l (B x) = B (fr p hz l x)) (ha : ∀ x, B (e x) = a*x*a⁻¹)
    (d : ℕ) (hd : 0 < d)
    (f : Bi n → Poly m (intL V D q d)) (g : Bi m → Poly n (intL V D q d))
    (hin : ∀ x : H,
      (∀ i, ptG (e ⟨x.val,sub x⟩) i = MvPolynomial.eval₂ (toK V D q d) (emb x) (f i)) ∧
      (∀ i, emb x i = MvPolynomial.eval₂ (toK V D q d) (ptG (e ⟨x.val,sub x⟩)) (g i))) :
    ∃ d : ℕ, 0 < d ∧ ∃ (a : U n K) (f : Bi n → Poly m (intL V D q d))
      (g : Bi m → Poly n (intL V D q d)), a ∈ G ∧ ∀ x : H,
      (∀ i, ICv.coord (a*x.val*a⁻¹) i = MvPolynomial.eval₂ (toK V D q d) (emb x) (f i)) ∧
      (∀ i, emb x i = MvPolynomial.eval₂ (toK V D q d) (ICv.coord (a*x.val*a⁻¹)) (g i)) := by
  let j := inclO V D q d l
  let iL := toK V D q (d*l)
  have hu : iL.comp j = toK V D q d := rfl
  let σ := iterateFrobeniusEquiv K p l
  have hσ (x : K) : σ x = x → ∃ b, iL b = x :=
    inL V D (Fact.out : p.Prime) hl hq d x
  have hr (x : G) : fr p hz l (B.symm x) = B.symm (fr p hz l x) := by
    apply B.injective
    rw [←hs,B.apply_symm_apply,B.apply_symm_apply]
  choose P hP using coeff_lift hz hb σ hs iL hσ
  choose Q hQ using coeff_lift hz hc σ hr iL hσ
  let f' := fun i => MvPolynomial.map j (f i)
  refine ⟨d*l,Nat.mul_pos hd hl,a.val,(fun i => MvPolynomial.bind₁ f' (P i)),
    (fun i => MvPolynomial.bind₁ Q (MvPolynomial.map j (g i))),a.property,fun x => ?_⟩
  let z : G := ⟨x.val,sub x⟩
  have eq : ICv.coord (a.val*x.val*a.val⁻¹) = ptG (B (e z)) := by rw [ha];rfl
  rw [eq]
  constructor
  · intro i
    rw [hP]
    refine eval_put iL _ _ f' ?_ (P i)
    intro t
    dsimp only [f']
    rw [MvPolynomial.eval₂_map,hu]
    exact (hin x).1 _
  · intro i
    have ht : ∀ t, ptG (e z) t = MvPolynomial.eval₂ iL (ptG (B (e z))) (Q t) :=
      fun t => by rw [←hQ,B.symm_apply_apply]
    rw [←eval_put iL _ _ Q ht,MvPolynomial.eval₂_map,hu]
    exact (hin x).2 _

end
end IAN
open IAN

set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4IntegralAutomorphismInnerNormalization : (by
  classical
  exact
    ∀ (p n : ℕ) [Fact p.Prime] (F : Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let I := Fin n
    let M := fun R : Type => Matrix I I R
    let Z := fun m : ℕ => Bool × Fin m × Fin m
    let pt := fun {R : Type} [Field R] {m : ℕ} (x : (Matrix (Fin m) (Fin m) R)ˣ) (i : Z m) =>
      if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2
    ∀ (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
      (V : ValuationSubring B) (S : Set (MvPolynomial (Z n) ℤ))
      (G : Subgroup (M B)ˣ) (σ : Γ →* Equiv.Perm I),
    let E := V.valuation.Completion
    let OE := (Valued.v (R := E)).valuationSubring
    let inc := fun x : B => (↑(WithVal.toVal V.valuation x) : E)
    let D := Subfield.closure (closure (Set.range fun x : F => inc (algebraMap F B x)))
    let O := OE.comap D.subtype
    let κ := IsLocalRing.ResidueField O
    let k := AlgebraicClosure κ
    let red := (algebraMap κ k).comp (IsLocalRing.residue O)
    let eqs := fun {R : Type} [Field R] (g : (M R)ˣ) =>
      ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom R) (pt g) f = 0
    let van := fun f : MvPolynomial (Z n) B => ∀ g ∈ G, MvPolynomial.eval (pt g) f = 0
    let desc := fun a : M B => (∀ i j, IsSeparable F (a i j)) ∧
      ∀ g : Γ, ∀ i j, a (σ g i) (σ g j) = g (a i j)
    let loc := closure {a : M E | ∃ b, desc b ∧ ∀ i j, a i j = inc (b i j)}
    0 < n → V.comap (algebraMap F B) = v.val →
    (∀ x, x ∈ G ↔ eqs x) →
    (∀ f h, van (f*h) → van f ∨ van h) →
    (∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val - 1)^n = 0) → N = ⊥) →
    IsOpen (σ.ker : Set Γ) →
    (∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) →
    (∀ g ∈ V.inertiaSubgroup F, σ g.val = 1) →
    ∀ (H : Subgroup (M E)ˣ),
    (∀ x, x ∈ H ↔ eqs x ∧ x.val ∈ loc) →
    ∀ (m : ℕ) (ρ : H →* (Matrix (Fin m) (Fin m) D)ˣ),
    let emb := fun (x : H) (i : Z m) => D.subtype (pt (ρ x) i)
    (
    ∃ (P : Subgroup (M E)ˣ) (sub : ∀ x : H, x.val ∈ P) (e : P ≃* P),
    (∀ z, z ∈ P ↔ eqs z) ∧
    (∀ i : Z n, ∃ b : MvPolynomial (Z n) E, ∀ z : P,
      pt (e z).val i = MvPolynomial.eval (pt z.val) b) ∧
    (∀ i : Z n, ∃ b : MvPolynomial (Z n) E, ∀ z : P,
      pt (e.symm z).val i = MvPolynomial.eval (pt z.val) b) ∧
    ∃ d : ℕ,
      let q := Nat.card κ
      let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d) = x})
      let OL := OE.comap L.subtype
      let inclL := L.subtype.comp OL.subtype
      0 < d ∧ ∃
        (f : Z n → MvPolynomial (Z m) OL) (h : Z m → MvPolynomial (Z n) OL),
        ∀ x : H,
          let y := (e ⟨x.val, sub x⟩).val
          (∀ i, pt y i = MvPolynomial.eval₂ inclL (emb x) (f i)) ∧
          (∀ i, emb x i = MvPolynomial.eval₂ inclL (pt y) (h i))) →
    ∃ d : ℕ,
      let q := Nat.card κ
      let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d) = x})
      let OL := OE.comap L.subtype
      let inclL := L.subtype.comp OL.subtype
      0 < d ∧ ∃ (a : (M E)ˣ)
        (f : Z n → MvPolynomial (Z m) OL) (h : Z m → MvPolynomial (Z n) OL),
        eqs a ∧ ∀ x : H,
          let y := a*x.val*a⁻¹
          (∀ i, pt y i = MvPolynomial.eval₂ inclL (emb x) (f i)) ∧
          (∀ i, emb x i = MvPolynomial.eval₂ inclL (pt y) (h i))) := by
  classical
  intro p n hp F fF alg ff B Γ I M Z pt v V S G σ E OE in0 D O κ k red eqs van desc loc
    hn hv hg hirr hred ho hs hi H hH m ρ emb hin
  obtain ⟨P,sub,e,hP,he,hf,d,hd,f,g,hfg⟩ := hin
  haveI : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  haveI : CharP B p := charP_of_injective_ringHom (algebraMap F B).injective p
  haveI : CharP E p := charP_of_injective_ringHom (IAN.inc V).injective p
  haveI : IsAlgClosed E := closed_inc V
  letI : Algebra B E := (IAN.inc V).toAlgebra
  haveI : Finite (IsLocalRing.ResidueField v.val) := LB4.residue_finite F (ZMod p) v
  have hq : ∃ t : ℕ, Nat.card κ = p ^ t :=
    count_res p V (algebraMap F B) v.val hv
  choose P₁ h₁ using he
  choose P₂ h₂ using hf
  have hz : OverZ P S := hP
  have hz' : OverZ G S := hg
  have he' : Pol (G:=P) e := ⟨P₁,fun x i => h₁ i x⟩
  have hf' : Pol (G:=P) e.symm := ⟨P₂,fun x i => h₂ i x⟩
  obtain ⟨l,hl,a,A,hb,hc,ht,ha⟩ := extend_norm p hz hz' hirr hred e he' hf'
  obtain ⟨d',hd',a',f',g',ha',hs'⟩ := transform p hz OE D (Nat.card κ) hq H sub emb
    e l hl a A hb hc ht ha d hd f g hfg
  exact ⟨d',hd',a',f',g',(hP _).mp ha',hs'⟩
