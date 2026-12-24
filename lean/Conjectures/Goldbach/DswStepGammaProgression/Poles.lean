import Conjectures.Goldbach.DswStepGammaProgression.Conditions

/- Wheel -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

open GpFruit.Nuclear.Block



open Module
variable {z q : ℂ_[p]}

structure Wheel (p : ℕ) [Fact p.Prime] {I : Type} (w : I → PosReal) (q : ℂ_[p]) where
  T : Endo p w
  d : Endo p w
  H : Endo p w
  G : Endo p w
  R : Endo p w
  nuc : IsNuclear T
  dd : ∀ x, d (d x) = 0
  dg : ∀ x, G (d x) = -d (G x)
  dr : ∀ x, R (d x) = d (R x)
  dh : ∀ x, H (d x) = d (H x)
  gg : ∀ x, G (G x) = x
  rr : ∀ x, R (R x) = R x
  gr : ∀ x, R (G x) = G (R x)
  gh : ∀ x, H (G x) = G (H x)
  rh : ∀ x, R (H x) = H (R x)
  td : ∀ x, d (T x) = T (d x)
  tg : ∀ x, G (T x) = T (G x)
  tr : ∀ x, R (T x) = T (R x)
  th : ∀ x, T (H x) = q • H (T x)

namespace Wheel
variable (U : Wheel p w q)

def sign (b : Bool) : ℂ_[p] := if b then -1 else 1

lemma neg_sign (p : ℕ) [Fact p.Prime] (b : Bool) : sign (p:=p) (!b) = -sign b := by
  cases b <;> simp [sign]

lemma sign_sq (p : ℕ) [Fact p.Prime] (b : Bool) : sign (p:=p) b * sign b = 1 := by
  cases b <;> simp [sign]

def cut (b : Bool) : Endo p w :=
  (2:ℂ_[p])⁻¹ • (U.R + sign (p:=p) b • U.G.comp U.R)

lemma cut_val (b : Bool) (x : Sp p w) :
    U.cut b x = (2:ℂ_[p])⁻¹ • (U.R x + sign (p:=p) b • U.G (U.R x)) := by
  rw [cut,smul_apply,add_apply,smul_apply,ContinuousLinearMap.comp_apply]

lemma cut_G (b : Bool) (x : Sp p w) : U.G (U.cut b x) = sign (p:=p) b • U.cut b x := by
  rw [cut_val,map_smul,map_add,map_smul,U.gg,smul_comm (sign b) (2:ℂ_[p])⁻¹,smul_add (sign (p:=p) b),
    smul_smul (sign (p:=p) b),sign_sq,one_smul,add_comm]

lemma cut_R (b : Bool) (x : Sp p w) : U.R (U.cut b x) = U.cut b x := by
  rw [cut_val,map_smul,map_add,map_smul,U.gr,U.rr]

lemma cut_fixed (b : Bool) (x : Sp p w) (hg : U.G x = sign (p:=p) b • x) (hr : U.R x = x) :
    U.cut b x = x := by
  rw [cut_val,hr,hg,smul_smul,sign_sq,one_smul,← two_smul ℂ_[p] x,
    inv_smul_smul₀ (by norm_num : (2:ℂ_[p]) ≠ 0)]

lemma cut_idem (b : Bool) (x : Sp p w) : U.cut b (U.cut b x) = U.cut b x :=
  U.cut_fixed b _ (U.cut_G b x) (U.cut_R b x)

lemma cut_d (b : Bool) (x : Sp p w) : U.d (U.cut b x) = U.cut (!b) (U.d x) := by
  rw [cut_val,cut_val,map_smul,map_add,map_smul,neg_sign,U.dr,U.dg,neg_smul,smul_neg,neg_neg]

lemma cut_T (b : Bool) (x : Sp p w) : U.cut b (U.T x) = U.T (U.cut b x) := by
  rw [cut_val,cut_val,map_smul,map_add,map_smul,U.tr,U.tg]

def slice (b : Bool) : Projected p where
  raw := ⟨I,w,U.T,U.nuc⟩
  proj := U.cut b
  idem := U.cut_idem b
  comm := U.cut_T b

abbrev face (b : Bool) := (U.slice b).part

lemma root_iff (b : Bool) (z : ℂ_[p]) (x : Sp p w) :
    Root (U.face b).op z x ↔ Root U.T z x ∧ U.R x = x ∧ U.G x = sign (p:=p) b • x := by
  change x ∈ roots ((U.cut b).comp U.T) z ↔ _
  rw [projected_roots U.T _ (U.cut_idem b) (U.cut_T b)]
  change (Root U.T z x ∧ U.cut b x - x = 0) ↔ _
  rw [sub_eq_zero]
  refine ⟨fun ⟨hx,hc⟩ => ⟨hx,?_,?_⟩,fun ⟨hx,hr,hg⟩ => ⟨hx,U.cut_fixed _ _ hg hr⟩⟩
  · simpa only [hc] using U.cut_R b x
  · simpa only [hc] using U.cut_G b x

def period : PeriodComplex p where
  even := U.face false
  odd := U.face true
  chain := ⟨U.d.toLinearMap,U.d.toLinearMap,U.dd,U.dd⟩
  even_map x := by
    change U.d (U.cut false (U.T x)) = U.cut true (U.T (U.d x))
    rw [U.cut_d]
    exact congrArg _ (U.td x)
  odd_map x := by
    change U.d (U.cut true (U.T x)) = U.cut false (U.T (U.d x))
    rw [U.cut_d]
    exact congrArg _ (U.td x)

abbrev localAt (z : ℂ_[p]) := U.period.localChain z

lemma localize (b : Bool) {x : Sp p w} (hx : Root U.T z x)
    (hy : Root (U.face (!b)).op z (U.d x)) :
    ∃ y, Root (U.face b).op z y ∧ U.d y = U.d x := by
  have hr := (U.root_iff (!b) z _).mp hy
  refine ⟨U.cut b x,(U.root_iff b z _).mpr ⟨?_,U.cut_R _ _,U.cut_G _ _⟩,?_⟩
  · exact hx.map (f:=(U.cut b).toLinearMap) (U.cut_T b)
  rw [U.cut_d,U.cut_fixed _ _ hr.2.2 hr.2.1]

lemma H_lift (b : Bool) {x : Sp p w} (hx : Root (U.face b).op (q*z) x) :
    Root (U.face b).op z (U.H x) := by
  obtain ⟨hr,hs,hg⟩ := (U.root_iff b _ _).mp hx
  refine (U.root_iff b _ _).mpr ⟨?_,by rw [U.rh,hs],by rw [← U.gh,hg,map_smul]⟩
  have he : Root (q • U.T) z x := by
    unfold Root
    rw [smul_smul,mul_comm z q]
    exact hr
  exact he.map (f:=U.H.toLinearMap) (fun y => by
    change U.H (q • U.T y) = U.T (U.H y)
    rw [map_smul,U.th])

def Hmap (b : Bool) (z : ℂ_[p]) :
    roots (U.face b).op (q*z) →ₗ[ℂ_[p]] roots (U.face b).op z :=
  (U.H.toLinearMap.comp (roots (U.face b).op (q*z)).subtype).codRestrict _
    fun x => U.H_lift b x.property

def link (z : ℂ_[p]) : (U.localAt (q*z)).Arrow (U.localAt z) where
  f := U.Hmap false z
  g := U.Hmap true z
  df x := Subtype.ext (U.dh x.val).symm
  eg x := Subtype.ext (U.dh x.val).symm
end Wheel
end Interior
end GammaProg
end
end

/- Climb -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

open GpFruit.Nuclear.Block



open Module
variable {z q : ℂ_[p]}

namespace Wheel
variable {U : Wheel p w q}

def Vacant (U : Wheel p w q) (z : ℂ_[p]) :=
  ∀ x, Root U.T z x → U.d x = 0 → U.G x = -x → ∃ y, Root U.T z y ∧ U.d y = x

def Faithful (U : Wheel p w q) (z : ℂ_[p]) :=
  ∀ x, Root U.T z x → U.d x = 0 → U.R x = x →
    (∃ b, U.d b = U.H x) → ∃ y, Root U.T z y ∧ U.d y = x

def increase (U : Wheel p w q) (z : ℂ_[p]) : ℤ :=
  (U.face false).dim z - ((U.face true).dim z : ℤ)

lemma folded_exact (h : U.Vacant z) : (U.localAt z).flip.Exact := by
  intro x hx
  obtain ⟨hr,_,hg⟩ := (U.root_iff true z x.val).mp x.property
  have he : U.d x.val = 0 := congrArg Subtype.val hx
  have hm : ∀ u : Sp p w, sign (p:=p) true • u = -u := by
    intro u
    simp [sign]
  obtain ⟨y,hy,hd⟩ := h x.val hr he (hg.trans (hm _))
  obtain ⟨a,ha,hu⟩ := U.localize false hy (by rw [hd];exact x.property)
  exact ⟨⟨a,ha⟩,Subtype.ext (hu.trans hd)⟩

lemma reflect (h : U.Faithful (q*z)) (x) (hx : (U.localAt (q*z)).d x = 0)
    (v) (hv : (U.localAt z).e v = (U.link z).f x) :
    ∃ y, (U.localAt (q*z)).e y = x := by
  obtain ⟨hr,hp,_⟩ := (U.root_iff false _ x.val).mp x.property
  have he : U.d x.val = 0 := congrArg Subtype.val hx
  obtain ⟨y,hy,hd⟩ := h x.val hr he hp ⟨v.val,congrArg Subtype.val hv⟩
  obtain ⟨a,ha,hu⟩ := U.localize true hy (by rw [hd];exact x.property)
  exact ⟨⟨a,ha⟩,Subtype.ext (hu.trans hd)⟩

lemma euler_eq (hz : z ≠ 0) (h : U.Vacant z) :
    U.increase z = (U.localAt z).hdim := by
  have h₁ := (resolved_nuclear U.period.even.nuc hz).1
  have h₂ := (resolved_nuclear U.period.odd.nuc hz).1
  let T := U.localAt z
  have he : T.e.range ≤ T.d.ker := by
    rintro _ ⟨x,rfl⟩
    exact T.de x
  have hk : T.e.ker ≤ T.d.range := fun x hx => folded_exact h x hx
  have h₃ : T.d.range ≤ T.e.ker := by
    rintro _ ⟨x,rfl⟩
    exact T.ed x
  have hd := Submodule.finrank_mono he
  have hb := Submodule.finrank_mono hk
  have hb' := Submodule.finrank_mono h₃
  have hf := T.d.finrank_range_add_finrank_ker
  have hg := T.e.finrank_range_add_finrank_ker
  rw [Folded.hdim_eq]
  change (finrank ℂ_[p] (roots U.period.even.op z) : ℤ) -
    finrank ℂ_[p] (roots U.period.odd.op z) =
    ((finrank ℂ_[p] T.d.ker - finrank ℂ_[p] T.e.range : ℕ) : ℤ)
  omega

lemma euler_le (U : Wheel p w q) (hz : z ≠ 0) :
    U.increase z ≤ (U.localAt z).hdim := by
  have he := U.period.local_euler hz
  change (U.period.even.dim z : ℤ) - U.period.odd.dim z ≤ (U.period.localChain z).hdim
  omega

lemma grows (hq : q ≠ 0) (hz : z ≠ 0) (ht : U.Vacant z) (hs : U.Faithful (q*z)) :
    U.increase (q*z) ≤ U.increase z := by
  have h₁ := (resolved_nuclear U.period.even.nuc (mul_ne_zero hq hz)).1
  have h₂ := (resolved_nuclear U.period.even.nuc hz).1
  rw [euler_eq hz ht]
  exact (U.euler_le (mul_ne_zero hq hz)).trans (Int.ofNat_le.mpr ((U.link z).reflect (reflect hs)))

section
variable {K M N X Y : Type} [Field K] [AddCommGroup M] [AddCommGroup N] [AddCommGroup X]
    [AddCommGroup Y] [Module K M] [Module K N] [Module K X] [Module K Y]
    [FiniteDimensional K M] [FiniteDimensional K X] {P : Folded K M N} {Q : Folded K X Y}

lemma strict (a : P.Arrow Q)
    (h : ∀ x, P.d x = 0 → ∀ v, Q.e v = a.f x → ∃ y, P.e y = x)
    (u : X) (hu : Q.d u = 0) (he : ∀ x v, a.f x - u ≠ Q.e v) :
    P.hdim < Q.hdim := by
  let g := Q.e.range.mkQ.comp a.f
  have hle : P.d.ker.map g < Q.d.ker.map Q.e.range.mkQ := by
    constructor
    · rintro _ ⟨x,hx,rfl⟩
      have hx' : P.d x = 0 := hx
      exact ⟨a.f x,by change Q.d (a.f x) = 0; rw [a.df,hx',map_zero],rfl⟩
    intro hh
    obtain ⟨x,_,hx⟩ := hh (show Q.e.range.mkQ u ∈ Q.d.ker.map Q.e.range.mkQ from ⟨u,hu,rfl⟩)
    change Q.e.range.mkQ (a.f x) = Q.e.range.mkQ u at hx
    rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ] at hx
    obtain ⟨v,hv⟩ := hx
    exact he x v hv.symm
  have hb : P.d.ker ⊓ g.ker ≤ P.e.range := by
    rintro x ⟨hx,hg⟩
    change Q.e.range.mkQ (a.f x) = 0 at hg
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at hg
    obtain ⟨v,hv⟩ := hg
    exact h x hx v hv
  refine lt_of_le_of_lt ?_ (Submodule.finrank_lt_finrank_of_lt hle)
  rw [image_dimension,Folded.hdim_eq]
  exact Nat.sub_le_sub_left (Submodule.finrank_mono hb) _
end

structure Detect (U : Wheel p w q) (z : ℂ_[p]) (φ : Dual p w) : Prop where
  eigen : ∀ x, φ (U.T x) = z⁻¹ * φ x
  hit : ∃ x, U.d x = 0 ∧ φ x ≠ 0
  sign : ∀ x, φ (U.G x) = φ x
  proj : ∀ x, φ (U.R x) = φ x
  vanish : ∀ x, φ (U.d x) = 0
  axis : ∀ x, φ (U.H x) = 0

variable {φ : Dual p w}

lemma Detect.cut (h : U.Detect z φ) (x : Sp p w) : φ (U.cut false x) = φ x := by
  rw [cut_val,map_smul,map_add,map_smul,h.sign,h.proj]
  simp only [Wheel.sign,Bool.false_eq_true,ite_false,one_smul,← two_smul ℂ_[p] (φ x)]
  exact inv_smul_smul₀ (by norm_num : (2:ℂ_[p]) ≠ 0) _

lemma Detect.witness (h : U.Detect z φ) (hz : z ≠ 0) :
    ∃ x : Sp p w, Root (U.face false).op z x ∧ U.d x = 0 ∧ φ x ≠ 0 := by
  obtain ⟨x,hx,hy⟩ := h.hit
  obtain ⟨_,n,hn,hp⟩ := resolved_nuclear U.nuc hz
  obtain ⟨P,hP⟩ := hp (n+1)
  obtain ⟨hr,y,he⟩ := hP x
  have hh : U.d (P x) = 0 := by
    symm
    apply hn.unique ((roots U.T z).zero_mem) (hr.map (f:=U.d.toLinearMap) U.td)
      (w:=U.d ((1-z • U.T) y))
    change 0 - U.d (P x) = _
    rw [← hx,← map_sub,he]
    rw [pow_succ,mul_apply_eq_comp]
    exact intertwine_power (f:=U.d.toLinearMap) U.td z n _
  refine ⟨U.cut false (P x),(U.root_iff _ _ _).mpr
    ⟨hr.map (f:=(U.cut false).toLinearMap) (U.cut_T false),U.cut_R _ _,U.cut_G _ _⟩,
    by rw [cut_d,hh,map_zero],?_⟩
  rw [h.cut]
  have hφ : φ (x - P x) = 0 := by
    rw [he,pow_succ',mul_apply_eq_comp,sub_apply,one_apply_eq_self,smul_apply,map_sub,map_smul,
      h.eigen,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hz,one_mul,sub_self]
  rw [map_sub,sub_eq_zero] at hφ
  exact hφ ▸ hy

theorem grows_strict (hq : q ≠ 0) (hz : z ≠ 0) (ht : U.Vacant z) (hs : U.Faithful (q*z))
    (h : U.Detect z φ) : U.increase (q*z) < U.increase z := by
  have h₁ := (resolved_nuclear U.period.even.nuc (mul_ne_zero hq hz)).1
  have h₂ := (resolved_nuclear U.period.even.nuc hz).1
  rw [euler_eq hz ht]
  obtain ⟨u,hu,hd,hv⟩ := h.witness hz
  refine lt_of_le_of_lt (U.euler_le (mul_ne_zero hq hz))
    (Int.ofNat_lt.mpr (strict (U.link z) (reflect hs) ⟨u,hu⟩ (Subtype.ext hd) ?_))
  intro x v he
  have hw : U.H x.val - u = U.d v.val := congrArg Subtype.val he
  have hc := congrArg φ hw
  rw [map_sub,h.axis x.val,h.vanish v.val,zero_sub,neg_eq_zero] at hc
  exact hv hc
end Wheel
end Interior
end GammaProg
end
end

/- Ascent -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

open GpFruit.Nuclear.Block




open Word
namespace Frame
variable {W : Window p B} {F : Frame p w} {E : Frame p v}
  {A C : Type} [Fintype A] [Fintype C] {X : Family p w A} {Y : Family p v C}

variable {κ z : ℂ_[p]} {u : Sp p (cross W.w w)}

variable {φ : Dual p w} {ψ : Dual p (cross W.w w)} {c : B} {b : ℕ}

lemma lift_eq {U V : Endo p w} (h : ∀ x, U x = V x) (u : Sp p (cross W.w w)) :
    up W U u = up W V u := by rw [ContinuousLinearMap.ext h]

lemma upG (F : Frame p w) (x : Sp p (cross W.w w)) :
    up W F.G (up W F.G x) = x := by
  rw [up_comp]
  have he : F.G.comp F.G = 1 := ContinuousLinearMap.ext F.gg
  rw [he,up,Joint.one,one_apply_eq_self]

lemma upR (F : Frame p w) (x : Sp p (cross W.w w)) :
    up W F.R (up W F.R x) = up W F.R x := by
  rw [up_comp]
  exact lift_eq F.rr x

lemma upRG (F : Frame p w) (x : Sp p (cross W.w w)) :
    up W F.R (up W F.G x) = up W F.G (up W F.R x) := by
  rw [up_comp,up_comp]
  exact lift_eq F.rg x

lemma axis_G (F : Frame p w) (κ : ℂ_[p]) (x : Sp p (cross W.w w)) :
    F.axis W κ (up W F.G x) = up W F.G (F.axis W κ x) := by
  suffices (F.axis W κ).comp (up W F.G) = (up W F.G).comp (F.axis W κ) from
    DFunLike.congr_fun this x
  apply by_pairs
  intro f y
  simp only [axis,ContinuousLinearMap.comp_apply,mul_apply_eq_comp,up_pair,joint_apply,
    Family.offset,sub_apply,smul_apply,one_apply_eq_self,F.yg,F.rg,map_sub,map_add,map_smul]

lemma axis_R (F : Frame p w) (κ : ℂ_[p]) (x : Sp p (cross W.w w)) :
    up W F.R (F.axis W κ x) = F.axis W κ (up W F.R x) := by
  suffices (up W F.R).comp (F.axis W κ) = (F.axis W κ).comp (up W F.R) from
    DFunLike.congr_fun this x
  apply by_pairs
  intro f y
  simp only [axis,ContinuousLinearMap.comp_apply,mul_apply_eq_comp,up_pair,joint_apply,
    Family.offset,sub_apply,smul_apply,one_apply_eq_self,F.rr,F.ry,map_sub,map_add,map_smul]

variable (L : W.Loop Q) [Fintype B] (h : F.Morph Q X.atPoint)
    (k : X.Covariant Q (Family.offset F.Y κ))

def wheel (h : F.Morph Q X.atPoint) (k : X.Covariant Q (Family.offset F.Y κ)) :
    Wheel p (cross W.w w) (Q:ℂ_[p]) where
  T := L.lap X
  d := F.edge W
  H := F.axis W κ
  R := up W F.R
  G := up W F.G
  nuc := L.nuclear X
  dd := F.boundary_square W
  dg := F.ge W
  dr := F.re W
  dh := F.axis_edge W κ
  gg := F.upG
  rr := F.upR
  gr := F.upRG
  gh := F.axis_G κ
  rh := F.axis_R κ
  td := edge_send L h
  tr := fun x => DFunLike.congr_fun (h.commR L).symm x
  tg := fun x => DFunLike.congr_fun (h.commG L).symm x
  th := fun x => DFunLike.congr_fun (h.commH L k) x

lemma vacant (hs : W.Separated) (hc : F.Check X W z) (hz : z ≠ 0) :
    (wheel L h k).Vacant z := fun _ hr he hg => dark_exact L h hs hc k.short hz he hg hr

lemma faithful (hs : W.Separated) (hc : F.Check X W z) (hz : z ≠ 0)
    (ha : ∀ n : ℕ, ¬ F.action.HasEigenvalue (κ - n)) :
    (wheel L h k).Faithful z := fun _ hr he hp hb => quiet_exact L h hs hc k hz ha he hp hr hb

structure TestAt (F : Frame p w) (φ : Dual p w) : Prop where
  proj : ∀ x, φ (F.R x) = φ x
  sign : ∀ x, φ (F.G x) = φ x
  edge : ∀ x, φ (F.D x) = φ (F.A x)
  hit : ∃ x, F.D x = 0 ∧ F.A x = 0 ∧ φ x ≠ 0

variable {θ : Dual p v}

lemma TestAt.tensor (f : F.TestAt φ) (g : E.TestAt θ)
    {ρ : Dual p (cross w v)} (du : ∀ x y, ρ (pair x y) = φ x * θ y) :
    (F.product E).TestAt ρ where
  proj := by
    suffices ρ.comp (kron F.R E.R) = ρ from DFunLike.congr_fun this
    apply by_pairs
    intro x y
    rw [ContinuousLinearMap.comp_apply,act,du,du,f.proj,g.proj]
  sign := by
    suffices ρ.comp (kron F.G E.G) = ρ from DFunLike.congr_fun this
    apply by_pairs
    intro x y
    rw [ContinuousLinearMap.comp_apply,act,du,du,f.sign,g.sign]
  edge := by
    suffices ρ.comp (weave F.D F.G E.D) = ρ.comp (weave F.A F.G E.A)
      from DFunLike.congr_fun this
    apply by_pairs
    intro x y
    simp only [ContinuousLinearMap.comp_apply,wv,map_add,du,f.edge,g.edge]
  hit := by
    obtain ⟨x,hx,hx',hu⟩ := f.hit
    obtain ⟨y,hy,hy',hv⟩ := g.hit
    refine ⟨pair x y,?_,?_,by rw [du]; exact mul_ne_zero hu hv⟩
    · change weave F.D F.G E.D (pair x y) = 0
      rw [wv,hx,hy,p0,q0,add_zero]
    change weave F.A F.G E.A (pair x y) = 0
    rw [wv,hx',hy',p0,q0,add_zero]
end Frame
end Interior
end GammaProg
end
end

/- Detect -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

open GpFruit.Nuclear.Block




open Word
namespace Frame
variable {W : Window p B} {F : Frame p w} {E : Frame p v}
  {A C : Type} [Fintype A] [Fintype C] {X : Family p w A} {Y : Family p v C}

variable {κ z : ℂ_[p]} {u : Sp p (cross W.w w)}

variable {φ : Dual p w} {ψ : Dual p (cross W.w w)} {c : B} {b : ℕ}

open GammaProg.Mahler
variable (f : F.TestAt φ) (g : Residue W c (Family.offset F.Y κ) φ ψ)

include f g
lemma keepG (x : Sp p (cross W.w w)) : ψ (up W F.G x) = ψ x := by
  have hc (x : Sp p w) : Family.offset F.Y κ (F.G x) = F.G (Family.offset F.Y κ x) := by
    simp only [Family.offset,sub_apply,smul_apply,one_apply_eq_self,F.yg,map_sub,map_smul]
  have h := g.passive_edge (V:=(1:Endo p w)) hc (fun _ => rfl) f.sign
  rw [Joint.one] at h
  exact DFunLike.congr_fun h x

lemma keepR (x : Sp p (cross W.w w)) : ψ (up W F.R x) = ψ x := by
  suffices ψ.comp (up W F.R) = ψ from DFunLike.congr_fun this x
  apply by_left
  rintro ⟨a,i⟩ y
  have hk (v : Sp p w) (hv : F.R v = 0) : F.R (weight (Family.offset F.Y κ) i v) = 0 := by
    have hm (k : ℕ) : F.R (Gauge.fall (Family.offset F.Y κ) k v) = 0 := by
      induction k with
      | zero => exact hv
      | succ k ih =>
        rw [Gauge.fall_succ,map_sub,map_smul,ih,smul_zero,sub_zero]
        generalize Gauge.fall (Family.offset F.Y κ) k v = u at ih ⊢
        rw [Family.offset,sub_apply,smul_apply,one_apply_eq_self,map_sub,map_smul,ih,smul_zero,
          sub_zero,← F.ry,ih,map_zero,map_zero]
    rw [Mahler.weight,smul_apply,map_smul,hm,smul_zero]
  have he : φ (weight (Family.offset F.Y κ) i (F.R y)) = φ (weight (Family.offset F.Y κ) i y) := by
    rw [← sub_eq_zero,← map_sub,← map_sub,← f.proj,hk _ (by rw [map_sub,F.rr,sub_self]),map_zero]
  change ψ (up W F.R (pair (W.point a i) y)) = ψ (pair (W.point a i) y)
  rw [up_pair,g.value,g.value,he]

lemma killD (x : Sp p (cross W.w w)) : ψ (F.edge W x) = 0 := by
  have hc (x : Sp p w) : Family.offset F.Y κ (F.D x) =
      F.D (Family.offset F.Y (κ+1) x) + F.D x := by
    simp only [Family.offset,sub_apply,smul_apply,one_apply_eq_self,F.yd,map_sub,map_smul]
    module
  have ha (x : Sp p w) : Family.offset F.Y κ (F.A x) =
      F.A (Family.offset F.Y (κ+1) x) := by
    simp only [Family.offset,sub_apply,smul_apply,one_apply_eq_self,F.ya,map_sub,map_smul]
    module
  rw [edge,vary,sub_apply,map_sub,sub_eq_zero]
  exact DFunLike.congr_fun (g.active_edge hc ha f.edge) x

lemma killH (x : Sp p (cross W.w w)) : ψ (F.axis W κ x) = 0 := by
  rw [axis,mul_apply_eq_comp,keepR f g]
  exact DFunLike.congr_fun g.horizontal x

lemma hitD : ∃ x, F.edge W x = 0 ∧ ψ x ≠ 0 := by
  obtain ⟨x,hd,ha,hx⟩ := f.hit
  refine ⟨pair (W.point (some c) 0) x,?_,?_⟩
  · rw [edge,vary,sub_apply,up_pair,lin_pair,hd,ha,q0,q0,sub_zero]
  rw [g.value,ite_eq_left rfl,weight_zero]
  exact hx

omit f g
lemma whirl (L : W.Loop (p^b)) (hs : W.Separated) (hinj : Function.Injective L.f)
    (g : Residue W c (Family.offset F.Y κ) φ ψ) :
    ψ.comp (kron L.turn (1 : Endo p w)) = ψ := by
  have hi (d : B) (h : W.z d = 1) : d = c := by
    by_contra hd
    have ht := hs _ _ hd
    rw [g.center,h,sub_self,norm_zero] at ht
    exact zero_ne_one ht
  have he (d : B) : L.f d = c ↔ d = c := by
    have hc : L.f c = c := hi _ (by rw [L.step,g.center,one_pow])
    exact ⟨fun h => hinj (h.trans hc.symm),fun h => by rw [h,hc]⟩
  apply by_left
  rintro ⟨a,i⟩ y
  change ψ (kron L.turn (1:Endo p w) (pair (W.point a i) y)) = ψ (pair (W.point a i) y)
  rw [act,L.on_point,one_apply_eq_self,g.value,g.value]
  cases a <;> simp [he]

theorem detects [Fintype B] (L : W.Loop (p^b)) (hs : W.Separated) (hinj : Function.Injective L.f)
    (h : F.Morph (p^b) X.atPoint) (k : X.Covariant (p^b) (Family.offset F.Y κ))
    (f : F.TestAt φ) (g : Residue W c (Family.offset F.Y κ) φ ψ) (he : X.Eigen φ z) :
    (wheel L h k).Detect z⁻¹ ψ where
  eigen x := by
    change ψ (L.lap X x) = _
    rw [L.unveil,mul_apply_eq_comp,← ContinuousLinearMap.comp_apply ψ (kron L.turn _),
      whirl L hs hinj g,inv_inv]
    exact DFunLike.congr_fun (g.eigen k he) x
  hit := hitD f g
  sign := keepG f g
  proj := keepR f g
  vanish := killD f g
  axis := killH f g
end Frame
end Interior
end GammaProg
end
end

/- Poles -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime] {T : ℕ → ℤ} {z : ℂ_[p]} {m : ℤ}

lemma AtOrder.entire {F : PS ℂ_[p]} {n : ℕ} (h : AtOrder F z n) :
    IsPadicEntire p (fun i => PowerSeries.coeff i F) := by
  obtain ⟨a,h₁,_,rfl⟩ := h
  have he := (isPadicEntire_coeff_oneSubInvX_pow z n).mul h₁
  rwa [reassemble] at he

lemma Value.finite {S : ℝ} {s : ℕ} (h : Value z (fun j => (T j:ℂ_[p])) m)
    (hi : IntegralTrace T) (hs : 1 ≤ S) (hg : Orbit.Growth S s T) :
    ∃ (r : Finset ℂ_[p]) (a b : ℂ_[p] → ℕ), PowerData T r a b := by
  obtain ⟨F,G,X,Y,u,v,hf,hg',hu,hv,ht,_⟩ := h
  obtain ⟨a,ha⟩ := hi
  have hz : IsZeta (fun i => (T i : ℂ_[p])) (PowerSeries.mk (fun k => (a k : ℂ_[p]))) := by
    have hi := ha.map (algebraMap ℚ ℂ_[p])
    have hx : PowerSeries.map (algebraMap ℚ ℂ_[p]) (PowerSeries.mk (fun n => (a n : ℚ))) =
        PowerSeries.mk (fun n => (a n : ℂ_[p])) := by
      ext n
      rw [PowerSeries.coeff_map,PowerSeries.coeff_mk,PowerSeries.coeff_mk,map_intCast]
    simpa only [hx,map_intCast] using hi

  have he : PowerSeries.mk (fun k => (a k:ℂ_[p])) * F = G := by
    apply zeta_eq (hz.mul hf) hg'
    intro i hi
    exact (sub_eq_iff_eq_add.mp (ht i hi).symm).symm
  obtain ⟨C,hC,hg⟩ := pure_growth hs hg
  have hc (n : ℕ) : |(a n : ℝ)| ≤ C^n := by
    simpa only [PowerSeries.coeff_mk,Rat.cast_intCast] using arch_zeta ha hg n
  have h0 : PowerSeries.coeff 0 F = 1 := by simpa using hf.1
  obtain ⟨_,_,hQ,hF⟩ := borel_dwork_rational a C hC hc _ _ hv.entire hu.entire h0
    (by rw [reassemble,reassemble,he])
  exact of_rational ha hQ hF

theorem Value.pole (ι : ℂ_[p] ≃+* ℂ) {S : ℝ} {s : ℕ}
    (h : Value z (fun j => (T j:ℂ_[p])) m) (hm : m ≠ 0) (hz : z ≠ 0)
    (hi : IntegralTrace T) (hs : 1 ≤ S) (hg : Orbit.Growth S s T) :
    ‖ι z‖ ≤ S^(s+1) := by
  obtain ⟨r,a,b,hd⟩ := h.finite hi hs hg
  have ht := hd.value one_ne_zero hz
  simp only [one_pow,one_mul,div_one] at ht
  have he := h.unique hz ht
  have hr : z ∈ r := by
    by_contra h'
    exact hm (he.trans (by simp [diffAt,massAt,h']))
  apply hd.poles ι (by linarith) hg hr
  by_contra! hu
  exact hm (he.trans (by simp [diffAt,massAt,hr,hu]))

end GammaProg.Freq
namespace GammaProg.Interior.Wheel
open Freq
variable {p : ℕ} [Fact p.Prime] {I : Type} {w : I → PosReal} {q z : ℂ_[p]}
    (U : Wheel p w q) {D : ℕ} {ζ : ℂ_[p]}

def raw (j : ℕ) := (q^j-1) * ((U.face false).trace j - (U.face true).trace j)

def gain (x : ℂ_[p]) := U.increase (q*x) - U.increase x

lemma raw_value (c : ℂ_[p]) (hc : c ≠ 0) (hq : q ≠ 0) (hz : z ≠ 0) :
    Value z (fun j => c^j * U.raw j) (U.gain (c*z⁻¹)) := by
  have h := (dilated_block (U.face false) (U.face true) (c*q) hz).sub
    (dilated_block (U.face false) (U.face true) c hz)
  rw [show (z/(c*q)) = (q*(c*z⁻¹))⁻¹ by field_simp,
      show (z/c) = (c*z⁻¹)⁻¹ by field_simp] at h
  simp only [signedCount,inv_inv] at h
  refine h.congr fun i _ => ?_
  rw [raw,mul_pow]
  ring

lemma geom (D : ℕ) (ζ : ℂ_[p]) (hζ : IsPrimitiveRoot ζ D) (hd : 1 ≤ D)
    (hq : q ≠ 0) (hz : z ≠ 0) :
    Value z (fun j => if D ∣ j then (D:ℂ_[p]) * U.raw j else 0)
      (∑ i ∈ range D, U.gain (ζ^i*z⁻¹)) := by
  refine (Value.sum (s:=range D) (fun i _ =>
    U.raw_value (ζ^i) (pow_ne_zero _ (hζ.ne_zero (by omega))) hq hz)).congr fun j _ => ?_
  rw [← sum_mul,Orbit.geometric_cycle hζ]
  split <;> simp

def sumRaw {K : Type} [Fintype K] (V : K → Wheel p w q) (D j : ℕ) :=
  if D ∣ j then (D:ℂ_[p]) * ∑ k, (V k).raw j else 0

theorem pole {K : Type} [Fintype K] [Nonempty K] (V : K → Wheel p w q)
    (hd : 1 ≤ D) (hq : q ≠ 0) (hz : z ≠ 0)
    (h : ∀ k, ∀ y : ℂ_[p], ‖y‖ = ‖z⁻¹‖ → (V k).Vacant y ∧ (V k).Faithful (q*y))
    (hit : ∀ k, ∃ φ, (V k).Detect z⁻¹ φ)
    {T : ℕ → ℤ} (he : ∀ j, 1 ≤ j → sumRaw V D j = (T j:ℂ_[p]))
    (ι : ℂ_[p] ≃+* ℂ) {S : ℝ} {s : ℕ} (hi : IntegralTrace T) (hs : 1 ≤ S)
    (hg : Orbit.Growth S s T) : ‖ι z‖ ≤ S^(s+1) := by
  let _ : NeZero D := ⟨by omega⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] D
  have hζ' : ‖ζ‖ = 1 := by
    have hh : ‖ζ‖ ^ D = 1 := by rw [← norm_pow,hζ.pow_eq_one,norm_one]
    rcases lt_trichotomy ‖ζ‖ 1 with ht|ht|ht
    · exact (ne_of_lt (pow_lt_one₀ (norm_nonneg ζ) ht (NeZero.ne D)) hh).elim
    · exact ht
    exact (ne_of_gt (one_lt_pow₀ ht (NeZero.ne D)) hh).elim
  have hh (i : ℕ) : ‖ζ^i*z⁻¹‖ = ‖z⁻¹‖ := by rw [norm_mul,norm_pow,hζ',one_pow,one_mul]
  have hm (k : K) : ∑ i ∈ range D, (V k).gain (ζ^i*z⁻¹) < 0 := by
    refine sum_neg' (fun i _ => ?_) ⟨0,mem_range.mpr hd,?_⟩
    · have ht := h k _ (hh i)
      exact sub_nonpos.mpr (grows hq (mul_ne_zero (pow_ne_zero _ (hζ.ne_zero (NeZero.ne D)))
        (inv_ne_zero hz)) ht.1 ht.2)
    rw [pow_zero,one_mul]
    obtain ⟨φ,hφ⟩ := hit k
    exact sub_neg.mpr (grows_strict hq (inv_ne_zero hz) (h k _ rfl).1 (h k _ rfl).2 hφ)
  have hw := Value.sum (s:=univ) (fun k _ => (V k).geom D ζ hζ hd hq hz)
  have hn := sum_neg (s:=univ) (fun k _ => hm k) univ_nonempty
  refine Value.pole ι (hw.congr ?_) hn.ne hz hi hs hg
  intro j hj
  rw [← he j hj,sumRaw]
  split <;> simp [*,Finset.mul_sum]
end Wheel
end Interior
end GammaProg
end
end
