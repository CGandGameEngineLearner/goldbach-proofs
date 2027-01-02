import Mathlib
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Satake
import Conjectures.LanglandsBridges.V4UniformRadicalWeightContraction.LocalUR
import Conjectures.LanglandsBridges.V4UniformRadicalWeightContraction.FieldUR

-- From wgyhm, Goldbach 5ab07982a0, Apache-2.0. Relocated support module for this proof.
/-!
Descent of the regular representation. Single-place reduction and contraction
of the unipotent radical give a support bound for cusp forms.
-/

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open TMA EnvB Field
variable {m : ℕ} {E D : Type} [Field E] [Field D]

lemma alg_mul {x y : DualSupport.M n (TMA.B F)} (hx : x ∈ alg A.G) (hy : y ∈ alg A.G) :
    x*y ∈ alg A.G := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b,rfl⟩ := hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,rfl⟩ := hx
      exact gmem (a*b)
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x y _ _ h h' => rw [add_mul]; exact Submodule.add_mem _ h h'
    | smul a x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
  | smul a x _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

structure Rep (A : Data F n r) (m : ℕ) where
  b : Fin m → DualSupport.M n (TMA.B F)
  l : Fin m → DualSupport.M n (TMA.B F)
  o : Fin m → F
  frame : Frame A.G (fun g => (A.d g).val) A.σ b
  dual : bi l b
  dualSep : ∀ i, DualSupport.sep (l i)
  unit : lin b (algebraMap F (TMA.B F) ∘ o) = 1
  equations : ∀ x, x ∈ A.G ↔ ICv.good A.S x
  stable : EnvB.stable A.G A.σ

theorem Pinned.rep (hp : Pinned A u τ L) (p : ℕ) [Fact p.Prime] [CharP F p] :
    ∃ m, 0 < m ∧ Nonempty (Rep A m) := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hp.dim
  have hs : EnvB.stable A.G A.σ := fun g => (hp.stable g).2.1
  let d := fun g => (A.d g).val
  have ha : SAct A.G d A.σ := by
    intro g x hx hx'
    simpa only [Data.tw_eq] using! hp.sep g x hx hx'
  have hm : Multi A.G d A.σ := by
    intro g h x hx
    simpa only [Data.tw_eq] using! hp.law g h x hx
  obtain ⟨b,hb⟩ := getFrame p hp.openKer hp.equations hs
    (hp.locallyConstant.comp Subtype.val) (fun g => (A.d g).property) ha hm
  obtain ⟨o,ho⟩ := (hb.fixed 1 (gmem (1 : A.G))).mp (by
    refine ⟨?_,fun g => map_one _⟩
    intro i j
    rw [Matrix.one_apply]
    split <;> rw [←mem_separableClosure_iff] <;> simp)
  obtain ⟨l,hl,_⟩ := hb.dual
  let K := separableClosure F (TMA.B F)
  obtain ⟨q,hq⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K (TMA.B F))
    (LinearMap.ker_eq_bot.mpr (algebraMap K (TMA.B F)).injective)
  let f := (Algebra.linearMap K (TMA.B F)).comp q
  have hf : f 1 = 1 := by
    simpa only [f,LinearMap.comp_apply,Algebra.linearMap_apply,LinearMap.id_apply,map_one] using
      congrArg (Algebra.linearMap K (TMA.B F)) (LinearMap.congr_fun hq 1)
  let l' := fun i => (l i).map f
  refine ⟨_,(dimBounds A.G).1,⟨b,l',o,hb,?_,fun i j t =>
    mem_separableClosure_iff.mp (q (l i j t)).property,ho.symm,hp.equations,hs⟩⟩
  intro i j
  have he : proj (l' i) (b j) = f (proj (l i) (b j)) := by
    simp only [proj,l',Matrix.map_apply,map_sum]
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl fun w _ => ?_)
    let a : K := ⟨_,mem_separableClosure_iff.mpr ((hb.fix j).1 v w)⟩
    exact (f.map_smul a (l i v w)).symm
  rw [he,hl]
  split <;> simp [hf]

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open TMA EnvB Field
variable {m : ℕ} {E D : Type} [Field E] [Field D]

variable (P : Rep A m) (e : TMA.B F →+* E)

structure Arr (n m : ℕ) (E : Type) where
  a : Fin m → Fin m → M n E

def Arr.run (T : Arr n m E) (e : E →+* D) (x : M n D) : M m D :=
  Matrix.of fun i j => proj (e.mapMatrix (T.a i j)) x

abbrev Arr.runB (T : Arr n m E) := T.run (RingHom.id E)

def Arr.over (T : Arr n m E) (e : E →+* D) : Arr n m D :=
  ⟨fun i j => e.mapMatrix (T.a i j)⟩

lemma Arr.natural (T : Arr n m E) (e : E →+* D) (x : M n E) :
    T.run e (e.mapMatrix x) = e.mapMatrix (T.runB x) := by
  ext i j
  simp only [Arr.runB,Arr.run,proj,Matrix.of_apply,RingHom.mapMatrix_apply,
    Matrix.map_apply,map_sum,map_mul,RingHom.id_apply]

lemma Arr.run_one (T : Arr n m E) (e : E →+* D) (h : T.runB 1 = 1) :
    T.run e 1 = 1 := by
  have ht := T.natural e 1
  rwa [h,map_one,map_one] at ht

lemma Arr.run_sub (T : Arr n m E) (e : E →+* D) (x y : M n D) :
    T.run e (x-y) = T.run e x - T.run e y := by
  ext i j
  simp only [Arr.run,proj,Matrix.of_apply,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]

def Rep.enc : Arr n m (B F) :=
  ⟨fun i j => Matrix.of fun a b => ∑ t, P.b j b t * P.l i a t⟩

def Rep.dec : Arr m n (B F) :=
  ⟨fun i j => Matrix.of fun a b => (algebraMap F (B F) (P.o b)) * P.b a i j⟩

lemma Rep.enc_apply (x : M n E) (i j : Fin m) :
    P.enc.run e x i j = proj (e.mapMatrix (P.l i)) (x * e.mapMatrix (P.b j)) := by
  simp only [enc,Arr.run,proj,Matrix.of_apply,RingHom.mapMatrix_apply,
    Matrix.map_apply,map_sum,map_mul,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma Rep.dec_apply (x : M m E) :
    P.dec.run e x = lin (e.mapMatrix ∘ P.b)
      (x.mulVec (e ∘ algebraMap F (B F) ∘ P.o)) := by
  ext i j
  simp only [dec,Arr.run,proj,Matrix.of_apply,RingHom.mapMatrix_apply,
    Matrix.map_apply,map_mul,lin,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.mulVec,dotProduct,Function.comp_apply,Finset.sum_mul,mul_assoc]

lemma Rep.enc_sep (i j : Fin m) : DualSupport.sep (P.enc.a i j) := by
  intro a b
  rw [←mem_separableClosure_iff]
  change ∑ t, P.b j b t * P.l i a t ∈ _
  exact sum_mem fun t _ => mul_mem (mem_separableClosure_iff.mpr ((P.frame.fix j).1 b t))
    (mem_separableClosure_iff.mpr (P.dualSep i a t))

lemma Rep.dec_sep (i j : Fin n) : DualSupport.sep (P.dec.a i j) := by
  intro a b
  rw [←mem_separableClosure_iff]
  exact mul_mem (IntermediateField.algebraMap_mem _ (P.o b))
    (mem_separableClosure_iff.mpr ((P.frame.fix a).1 i j))

lemma Rep.map_lin (c : Fin m → B F) :
    lin (e.mapMatrix ∘ P.b) (e ∘ c) = e.mapMatrix (lin P.b c) := by
  simp only [lin,map_sum,Function.comp_apply,EnvB.mapScale]

lemma Rep.unitE : lin (e.mapMatrix ∘ P.b) (e ∘ algebraMap F (B F) ∘ P.o) = 1 := by
  rw [P.map_lin,P.unit,map_one]

lemma Rep.enc_one : P.enc.run e 1 = 1 := by
  ext i j
  rw [P.enc_apply,one_mul,Matrix.one_apply]
  exact (P.dual.map e) i j

def Rep.InSpan (x : M n E) : Prop := ∃ c, lin (e.mapMatrix ∘ P.b) c = x

lemma Rep.over {x : GM n E} (hx : ICv.good A.S x) : P.InSpan e x.val := by
  obtain ⟨c,hc,_⟩ := P.frame.over P.dual P.equations e x hx
  exact ⟨c,hc.symm⟩

lemma Rep.read {x : M n E} (hx : P.InSpan e x) :
    lin (e.mapMatrix ∘ P.b) (fun i => proj (e.mapMatrix (P.l i)) x) = x := by
  obtain ⟨c,rfl⟩ := hx
  have ht : (fun i => proj (e.mapMatrix (P.l i)) (lin (e.mapMatrix ∘ P.b) c)) = c :=
    funext ((P.dual.map e).read c)
  rw [ht]

lemma Rep.span_mul {x : M n E} (hx : P.InSpan e x) (j : Fin m) :
    P.InSpan e (x * e.mapMatrix (P.b j)) := by
  obtain ⟨c,rfl⟩ := hx
  choose d hd using fun i => P.frame.combine _ (alg_mul (P.frame.mem i) (P.frame.mem j))
  refine ⟨fun k => ∑ i, c i * e (d i k),?_⟩
  unfold lin
  simp only [Finset.sum_smul,mul_smul,Finset.sum_mul,smul_mul_assoc,Function.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Finset.smul_sum]
  exact congrArg (c i • ·) ((P.map_lin e (d i)).trans (by rw [hd,map_mul]))

lemma Rep.action {x : M n E} (hx : P.InSpan e x) (c : Fin m → E) :
    lin (e.mapMatrix ∘ P.b) ((P.enc.run e x).mulVec c) =
      x * lin (e.mapMatrix ∘ P.b) c := by
  simp only [lin,Matrix.mulVec,dotProduct,P.enc_apply,Finset.sum_smul,
    Matrix.mul_sum,mul_smul_comm,Function.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [lin,Finset.smul_sum,←mul_smul,Function.comp_apply,mul_comm (c i)] using
    congrArg (c i • ·) (P.read e (P.span_mul e hx i))

lemma Rep.dec_enc {x : M n E} (hx : P.InSpan e x) :
    P.dec.run e (P.enc.run e x) = x := by
  rw [P.dec_apply,P.action e hx,P.unitE,mul_one]

lemma Rep.enc_mul {x : M n E} (hx : P.InSpan e x) (y : M n E) (hy : P.InSpan e y) :
    P.enc.run e (x*y) = P.enc.run e x * P.enc.run e y := by
  ext i j
  rw [P.enc_apply,mul_assoc,←P.read e (P.span_mul e hy j),←P.action e hx]
  change proj ((e.mapMatrix ∘ P.l) i) (lin _ _) = _
  rw [(P.dual.map e).read]
  simp only [Matrix.mul_apply,Matrix.mulVec,dotProduct,P.enc_apply]

lemma Rep.enc_tw (g : TMA.G F) (x : M n (B F)) (hx : x ∈ alg A.G) :
    P.enc.runB (A.tw g x) = g.toRingEquiv.toRingHom.mapMatrix (P.enc.runB x) := by
  ext i j
  obtain ⟨c,hc⟩ := P.frame.combine _ (alg_mul hx (P.frame.mem j))
  have ht : A.tw g (lin P.b c) = lin P.b (g ∘ c) := by
    simp only [lin,Data.tw_eq,map_sum,tw_smul,Function.comp_apply]
    exact Finset.sum_congr rfl fun a _ =>
      congrArg (g (c a) • ·) ((P.frame.fix a).2 g)
  have hb : A.tw g (P.b j) = P.b j := by
    rw [Data.tw_eq]; exact (P.frame.fix j).2 g
  rw [hc,map_mul,hb] at ht
  change P.enc.runB (A.tw g x) i j = g (P.enc.runB x i j)
  rw [Arr.runB,P.enc_apply,P.enc_apply]
  change proj (P.l i) (A.tw g x * P.b j) = g (proj (P.l i) (x * P.b j))
  rw [ht,←hc,P.dual.read,P.dual.read]
  rfl

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open TMA EnvB Field
variable {m : ℕ} {E D : Type} [Field E] [Field D]

variable (P : Rep A m) (e : TMA.B F →+* E)

namespace Rep

def ambient (P : Rep A m) (e : B F →+* E) : Subgroup (GM n E) := by
  let := e.toAlgebra
  exact (ICv.groupE e A.S A.G P.equations).choose

lemma mem_ambient (x : GM n E) :
    x ∈ P.ambient e ↔ ICv.good A.S x := by
  let := e.toAlgebra
  exact (ICv.groupE e A.S A.G P.equations).choose_spec x

include P e in
lemma good_inv {x : GM n E} (hx : ICv.good A.S x) :
    ICv.good A.S x⁻¹ :=
  (P.mem_ambient e _).mp ((P.ambient e).inv_mem ((P.mem_ambient e _).mpr hx))

def embed (x : GM n E) (hx : ICv.good A.S x) : GM m E :=
  ⟨P.enc.run e x.val, P.enc.run e x.inv,
    by have hi : P.InSpan e x.inv := P.over e (P.good_inv e hx)
       rw [←P.enc_mul e (P.over e hx) _ hi,x.val_inv,P.enc_one],
    by have hi : P.InSpan e x.inv := P.over e (P.good_inv e hx)
       rw [←P.enc_mul e hi _ (P.over e hx),x.inv_val,P.enc_one]⟩

def image : Subgroup (GM m E) where
  carrier := {X | ∃ x, ICv.good A.S x ∧ X.val = P.enc.run e x.val}
  one_mem' := ⟨1,(P.mem_ambient e _).mp (P.ambient e).one_mem,(P.enc_one e).symm⟩
  mul_mem' := by
    rintro X Y ⟨x,hx,hX⟩ ⟨y,hy,hY⟩
    refine ⟨x*y,(P.mem_ambient e _).mp ((P.ambient e).mul_mem
      ((P.mem_ambient e _).mpr hx) ((P.mem_ambient e _).mpr hy)),?_⟩
    rw [Units.val_mul,hX,hY,Units.val_mul,P.enc_mul e (P.over e hx) _ (P.over e hy)]
  inv_mem' := by
    rintro X ⟨x,hx,hX⟩
    obtain rfl : X = P.embed e x hx := Units.ext hX
    exact ⟨x⁻¹,P.good_inv e hx,rfl⟩

lemma mem_image (X : GM m E) :
    X ∈ P.image e ↔ ∃ x, ICv.good A.S x ∧ X.val = P.enc.run e x.val := Iff.rfl

lemma embed_mem (x : GM n E) (hx : ICv.good A.S x) :
    P.embed e x hx ∈ P.image e := ⟨x,hx,rfl⟩

lemma dec_val (x : GM n E) (hx : ICv.good A.S x) :
    P.dec.run e (P.embed e x hx).val = x.val := P.dec_enc e (P.over e hx)

lemma dec_inv (x : GM n E) (hx : ICv.good A.S x) :
    P.dec.run e (P.embed e x hx).inv = x.inv := P.dec_enc e (P.over e (P.good_inv e hx))

abbrev geom (P : Rep A m) := P.image (RingHom.id _)

def homB : A.G →* P.geom where
  toFun x := ⟨_,P.embed_mem (RingHom.id _) x.val ((P.equations _).mp x.property)⟩
  map_one' := Subtype.ext (Units.ext (P.enc_one _))
  map_mul' x y := Subtype.ext (Units.ext
    (P.enc_mul _ (P.over _ ((P.equations _).mp x.property)) _
      (P.over _ ((P.equations _).mp y.property))))

lemma homB_val (x : A.G) : (P.homB x).val.val = P.enc.runB x.val.val := rfl

lemma homB_bij : Function.Bijective P.homB := by
  constructor
  · intro x y he
    apply Subtype.ext
    apply Units.ext
    exact (P.dec_val (RingHom.id _) x.val ((P.equations _).mp x.property)).symm.trans
      ((congrArg (fun z : P.geom => P.dec.runB z.val.val) he).trans
        (P.dec_val (RingHom.id _) y.val ((P.equations _).mp y.property)))
  · intro X
    obtain ⟨x,hx,hX⟩ := X.property
    exact ⟨⟨x,(P.equations _).mpr hx⟩,Subtype.ext (Units.ext hX.symm)⟩

lemma gal (g : TMA.G F) (X) (hX : X ∈ P.geom) :
    Matrix.GeneralLinearGroup.map g.toRingEquiv.toRingHom X ∈ P.geom := by
  obtain ⟨x,hx,hX⟩ := hX
  obtain ⟨y,hy⟩ := EnvB.twisted P.equations P.stable (fun g => (A.d g).property)
    g x ((P.equations _).mpr hx)
  refine ⟨y.val,(P.equations _).mp y.property,?_⟩
  change g.toRingEquiv.toRingHom.mapMatrix X.val = _
  rw [hX,hy]
  have ht := P.enc_tw g x.val (gmem (⟨x,(P.equations _).mpr hx⟩ : A.G))
  rw [Data.tw_eq] at ht
  exact ht.symm

end Rep

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} 
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open TMA EnvB Field
variable {m : ℕ} {E D : Type} [Field E] [Field D]

variable (P : Rep A m) (e : TMA.B F →+* E)

open MvPolynomial ResearchSupport.Defs.Ramanujan.C3 InnerForms

def Arr.varp (T : Arr n m E) (a : MatrixSlot m) : Reg n E :=
  ∑ i, ∑ j, X (a.1,i,j) * MvPolynomial.C (T.a a.2.1 a.2.2 i j)

def Arr.pull (T : Arr n m E) : Reg m E →+* Reg n E := eval₂Hom MvPolynomial.C T.varp

lemma Arr.pull_C (T : Arr n m E) (x : E) : T.pull (MvPolynomial.C x) = MvPolynomial.C x :=
  eval₂Hom_C _ _ _

lemma Arr.pull_X (T : Arr n m E) (a : MatrixSlot m) : T.pull (X a) = T.varp a := by
  change eval₂ _ _ _ = _
  rw [eval₂_X]

lemma Arr.pull_map (T : Arr n m E) (f : E →+* D) (q : Reg m E) :
    MvPolynomial.map f (T.pull q) = (T.over f).pull (MvPolynomial.map f q) := by
  suffices (MvPolynomial.map f).comp T.pull = (T.over f).pull.comp (MvPolynomial.map f) from
    DFunLike.congr_fun this q
  apply MvPolynomial.ringHom_ext
  · intro x
    simp only [RingHom.comp_apply,pull_C,map_C]
  intro a
  simp only [RingHom.comp_apply,pull_X,map_X,varp,map_sum,map_mul,map_C,Arr.over,
    RingHom.mapMatrix_apply,Matrix.map_apply]

lemma Arr.varp_val (T : Arr n m E) (f : E →+* D) (x : GM n D) (i j : Fin m) :
    eval₂Hom f (entriesInv x) (T.varp (true,i,j)) = T.run f x.val i j := by
  simp [Arr.run,proj,varp,map_sum,entriesInv]

lemma Arr.varp_inv (T : Arr n m E) (f : E →+* D) (x : GM n D) (i j : Fin m) :
    eval₂Hom f (entriesInv x) (T.varp (false,i,j)) = T.run f x.inv i j := by
  simp [Arr.run,proj,varp,map_sum,entriesInv]

lemma Arr.pull_eval (T : Arr n m E) (f : E →+* D) {x : GM n D} {y : GM m D}
    (hv : T.run f x.val = y.val) (hi : T.run f x.inv = y.inv) (q : Reg m E) :
    eval₂Hom f (entriesInv x) (T.pull q) = eval₂Hom f (entriesInv y) q := by
  suffices (eval₂Hom f (entriesInv x)).comp T.pull = eval₂Hom f (entriesInv y) from
    DFunLike.congr_fun this q
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply,pull_C,eval₂Hom_C]
  rintro ⟨b,i,j⟩
  rw [RingHom.comp_apply,pull_X]
  cases b
  · rw [T.varp_inv,hi]
    simp [entriesInv]
  · rw [T.varp_val,hv]
    simp [entriesInv]

lemma Rep.pull_eval (x : GM n E) (hx : ICv.good A.S x) (q : Reg m (B F)) :
    eval₂Hom e (entriesInv x) (P.enc.pull q) = eval₂Hom e (entriesInv (P.embed e x hx)) q :=
  P.enc.pull_eval e (y := P.embed e x hx) rfl rfl q

lemma Rep.push_eval (x : GM n E) (hx : ICv.good A.S x) (q : Reg n (B F)) :
    eval₂Hom e (entriesInv (P.embed e x hx)) (P.dec.pull q) = eval₂Hom e (entriesInv x) q :=
  P.dec.pull_eval e (P.dec_val e x hx) (P.dec_inv e x hx) q

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} 
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open TMA EnvB Field
variable {m : ℕ} {E D : Type} [Field E] [Field D]

variable (P : Rep A m) (e : TMA.B F →+* E)

open MvPolynomial ResearchSupport.Defs.Ramanujan.C3 InnerForms

open IntermediateField

def Arr.entries (T : Arr n m E) : Set E :=
  Set.range fun i : Fin m × Fin m × Fin n × Fin n => T.a i.1 i.2.1 i.2.2.1 i.2.2.2

omit [Field E] in
lemma Arr.entries_finite (T : Arr n m E) : T.entries.Finite := Set.finite_range _

lemma Arr.entries_sep (T : Arr n m (B F)) (hs : ∀ i j, DualSupport.sep (T.a i j)) :
    T.entries ⊆ (separableClosure F (B F) : Set (B F)) := by
  rintro _ ⟨i,rfl⟩
  exact mem_separableClosure_iff.mpr (hs _ _ _ _)

lemma Arr.descend (T : Arr n m (B F)) (D : IntermediateField F (B F))
    (h : T.entries ⊆ D) : ∃ S : Arr n m D, S.over D.val.toRingHom = T := by
  refine ⟨⟨fun i j => Matrix.of fun a b => ⟨T.a i j a b,h ⟨(i,j,a,b),rfl⟩⟩⟩,?_⟩
  rfl

lemma Rep.spread :
    ∃ D : IntermediateField F (B F), FiniteDimensional F D ∧ Algebra.IsSeparable F D ∧
    ∃ (T : Arr n m D) (S : Arr m n D), T.over D.val.toRingHom = P.enc ∧ S.over D.val.toRingHom = P.dec := by
  let s := P.enc.entries ∪ P.dec.entries
  let D := IntermediateField.adjoin F s
  have : Finite s := P.enc.entries_finite.union P.dec.entries_finite
  refine ⟨D,finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x),?_,?_⟩
  · apply (le_separableClosure_iff F (B F) D).mp
    exact adjoin_le_iff.mpr (Set.union_subset (P.enc.entries_sep P.enc_sep) (P.dec.entries_sep P.dec_sep))
  obtain ⟨T,hT⟩ := P.enc.descend D (fun _ hx => subset_adjoin F s (Or.inl hx))
  obtain ⟨S,hS⟩ := P.dec.descend D (fun _ hx => subset_adjoin F s (Or.inr hx))
  exact ⟨T,S,hT,hS⟩

lemma Rep.geom_span (p : ℕ) [Fact p.Prime] [CharP F p] :
    vanI (pts A.G) ≤ Ideal.comap P.dec.pull (extIdeal (P.geom : Set (GM m (B F)))) := by
  obtain ⟨D,hfd,hs,T,S,hT,hS⟩ := P.spread
  apply SieD.descendFrob p (base F) _ _ (SieD.frob_stable p P.equations)
  intro u hu
  let q := S.pull (MvPolynomial.map (algebraMap F D) u)
  have hq : MvPolynomial.map D.val.toRingHom q = P.dec.pull (MvPolynomial.map (base F) u) := by
    unfold q
    rw [Arr.pull_map,hS,MvPolynomial.map_map]
    rfl
  rw [Ideal.mem_comap,←hq]
  apply poly_descent _ P.gal
  intro X hX
  obtain ⟨x,hx,hX⟩ := hX
  obtain rfl : X = P.embed (RingHom.id _) x hx := Units.ext hX
  rw [hq]
  change eval₂Hom (RingHom.id _) (entriesInv _) _ = _
  rw [P.push_eval]
  simpa only [aeval_eq_eval] using! (EnvB.memI.mp hu x ((P.equations _).mpr hx))

set_option maxHeartbeats 750000 in
lemma Rep.pull_comp (u : Reg m (B F)) :
    P.dec.pull (P.enc.pull u) - u ∈ extIdeal (P.geom : Set (GM m (B F))) := by
  obtain ⟨D,hfd,hs,T,S,hT,hS⟩ := P.spread
  let j := Ideal.Quotient.mk (extIdeal (P.geom : Set (GM m (B F))))
  suffices j.comp (P.dec.pull.comp P.enc.pull) = j from
    Ideal.Quotient.eq.mp (DFunLike.congr_fun this u)
  apply MvPolynomial.ringHom_ext
  · intro x
    simp only [RingHom.comp_apply,Arr.pull_C]
  intro a
  rw [RingHom.comp_apply,RingHom.comp_apply,Ideal.Quotient.eq]
  let q := S.pull (T.pull (X a)) - X a
  have hq : MvPolynomial.map D.val.toRingHom q = P.dec.pull (P.enc.pull (X a)) - X a := by
    unfold q
    rw [map_sub,Arr.pull_map,Arr.pull_map,hS,hT,map_X]
  rw [←hq]
  apply poly_descent _ P.gal
  intro X' hX
  obtain ⟨x,hx,hX⟩ := hX
  obtain rfl : X' = P.embed (RingHom.id _) x hx := Units.ext hX
  rw [hq,map_sub]
  change eval₂Hom (RingHom.id _) (entriesInv _) _ - _ = _
  rw [P.push_eval,P.pull_eval _ _ hx]
  exact sub_self _

set_option maxHeartbeats 750000 in
lemma Rep.ideal (p : ℕ) [Fact p.Prime] [CharP F p] (u : Reg m (B F))
    (hu : ∀ X ∈ P.geom, eval (entriesInv X) u = 0) :
    u ∈ extIdeal (P.geom : Set (GM m (B F))) := by
  have h : P.enc.pull u ∈ vanI (pts A.G) := by
    apply EnvB.memI.mpr
    intro y hy
    rw [aeval_eq_eval]
    change eval₂Hom (RingHom.id _) (entriesInv y) _ = _
    rw [P.pull_eval _ _ ((P.equations _).mp hy)]
    exact hu _ (P.embed_mem _ _ _)
  have hh := Ideal.mem_comap.mp (P.geom_span p h)
  simpa only [sub_sub_cancel] using (extIdeal (P.geom : Set (GM m (B F)))).sub_mem hh (P.pull_comp u)

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} 
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open TMA EnvB Field
variable {m : ℕ} {E D : Type} [Field E] [Field D]

variable (P : Rep A m) (e : TMA.B F →+* E)

open MvPolynomial ResearchSupport.Defs.Ramanujan.C3 InnerForms

def Arr.inverseEq (T : Arr n m E) (i j : Fin m) : Reg n E :=
  (∑ t, T.varp (true,i,t) * T.varp (false,t,j)) -
    MvPolynomial.C ((1 : M m E) i j)

lemma Arr.inverseEq_iff (T : Arr n m E) (f : E →+* D) (x : GM n D) :
    (∀ i j, eval₂Hom f (entriesInv x) (T.inverseEq i j) = 0) ↔
      T.run f x.val * T.run f x.inv = 1 := by
  rw [←Matrix.ext_iff]
  simp only [inverseEq,map_sub,map_sum,map_mul,varp_val,varp_inv,eval₂Hom_C,
    sub_eq_zero,Matrix.mul_apply,Matrix.one_apply,apply_ite f,map_one,map_zero]

namespace Rep

def geomSet : Set (GM m (B F)) := P.geom

def Zeros (X : GM m E) : Prop :=
  ∀ q : Reg m (B F), (∀ x ∈ P.geom, eval (entriesInv x) q = 0) →
    eval₂Hom e (entriesInv X) q = 0

lemma zeros_inv {X : GM m E} (hX : P.Zeros e X) :
    P.dec.run e X.val * P.dec.run e X.inv = 1 := by
  apply (P.dec.inverseEq_iff _ _).mp
  intro i j
  apply hX
  intro Y hY
  obtain ⟨x,hx,hY⟩ := hY
  obtain rfl : Y = P.embed (RingHom.id _) x hx := Units.ext hY
  apply (P.dec.inverseEq_iff (RingHom.id _) _).mpr _ i j
  rw [P.dec_val,P.dec_inv,x.val_inv]

lemma zeros_good {X : GM m E} (hX : P.Zeros e X) {y : GM n E}
    (hv : P.dec.run e X.val = y.val) (hi : P.dec.run e X.inv = y.inv) :
    ICv.good A.S y := by
  intro f hf
  let q := MvPolynomial.map (Int.castRingHom (B F)) f
  have hq : ∀ Y ∈ P.geom, eval (entriesInv Y) (P.dec.pull q) = 0 := by
    intro Y hY
    obtain ⟨x,hx,hY⟩ := hY
    obtain rfl : Y = P.embed (RingHom.id _) x hx := Units.ext hY
    change eval₂Hom (RingHom.id _) (entriesInv _) _ = _
    rw [P.push_eval]
    exact (eval_map _ _ f).trans (hx f hf)
  have h := hX _ hq
  unfold q at h
  rw [Arr.pull_eval _ _ hv hi,eval₂Hom_map_hom,
    RingHom.ext_int (e.comp (Int.castRingHom (B F))) (Int.castRingHom E)] at h
  exact h

lemma zeros_eq {X : GM m E} (hX : P.Zeros e X) {y : GM n E}
    (hv : P.dec.run e X.val = y.val) (hi : P.dec.run e X.inv = y.inv) :
    X.val = P.enc.run e y.val := by
  have hy := P.zeros_good e hX hv hi
  ext i j
  let q : Reg m (B F) := MvPolynomial.X (true,i,j)
  have ht : ∀ Y ∈ P.geom, eval (entriesInv Y) (P.dec.pull (P.enc.pull q) - q) = 0 := by
    intro Y hY
    obtain ⟨x,hx,hY⟩ := hY
    obtain rfl : Y = P.embed (RingHom.id _) x hx := Units.ext hY
    rw [map_sub]
    change eval₂Hom (RingHom.id _) (entriesInv _) _ - _ = _
    rw [P.push_eval,P.pull_eval _ _ hx]
    exact sub_self _
  have h := hX _ ht
  rw [map_sub,sub_eq_zero,Arr.pull_eval _ _ hv hi,P.pull_eval _ _ hy] at h
  simpa [q,entriesInv,embed] using h.symm

lemma zeros_image (X : GM m E) : P.Zeros e X ↔ X ∈ P.image e := by
  constructor
  · intro hX
    have hv := P.zeros_inv e hX
    let y : GM n E := ⟨_,_,hv,mul_eq_one_comm.mp hv⟩
    exact ⟨y,P.zeros_good e hX rfl rfl,P.zeros_eq e hX rfl rfl⟩
  rintro ⟨x,hx,hX⟩ q hq
  obtain rfl : X = P.embed e x hx := Units.ext hX
  rw [←P.pull_eval e x hx]
  apply SieD.eval_lift P.equations e _ _ x hx
  intro z hz
  change eval₂Hom (RingHom.id _) (entriesInv z) _ = _
  rw [P.pull_eval _ _ ((P.equations _).mp hz)]
  exact hq _ (P.embed_mem _ _ _)

lemma cut (p : ℕ) [Fact p.Prime] [CharP F p] [Algebra F E]
    (i : B F →ₐ[F] E) (X : GM m E) :
    (∀ f ∈ eqns P.geomSet, eval₂ (algebraMap F E) (entriesInv X) f = 0) ↔
      X ∈ P.image i.toRingHom := by
  rw [←P.zeros_image]
  constructor
  · intro hx q hq
    have hi : extIdeal P.geomSet ≤ RingHom.ker (eval₂Hom i.toRingHom (entriesInv X)) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨u,hu,rfl⟩
      exact (base_eq i X u).trans (hx u hu)
    exact hi (P.ideal p q hq)
  intro hx f hf
  rw [←base_eq i]
  exact hx _ hf

end Rep

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} 
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open TMA EnvB Field
variable {m : ℕ} {E D : Type} [Field E] [Field D]

variable (P : Rep A m) (e : TMA.B F →+* E)

open MvPolynomial ResearchSupport.Defs.Ramanujan.C3 InnerForms

open Matrix.GeneralLinearGroup

namespace Rep

lemma ext_cut (p : ℕ) [Fact p.Prime] [CharP F p] [Algebra F D]
    (i : B F →+* E) (j : D →+* E) (h : i.comp (base F) = j.comp (algebraMap F D))
    (x : GM m D) :
    (∀ f ∈ eqns P.geomSet, eval₂ (algebraMap F D) (entriesInv x) f = 0) ↔
      Matrix.GeneralLinearGroup.map j x ∈ P.image i := by
  let := (j.comp (algebraMap F D)).toAlgebra
  let i' : B F →ₐ[F] E := { i with commutes' := fun a => DFunLike.congr_fun h a }
  refine Iff.trans ?_ (P.cut p i' (Matrix.GeneralLinearGroup.map j x))
  have he : entriesInv (Matrix.GeneralLinearGroup.map j x) = j ∘ entriesInv x := by
    funext t
    unfold entriesInv
    rw [←map_inv,Function.comp_apply]
    split <;> rfl
  rw [he]
  apply forall_congr'
  intro u
  apply forall_congr'
  intro _
  change _ ↔ eval₂ (j.comp (algebraMap F D)) _ _ = _
  rw [←eval₂_comp_left]
  exact (map_eq_zero_iff _ j.injective).symm

lemma group (p : ℕ) [Fact p.Prime] [CharP F p] (D : Type) [Field D] [Algebra F D] :
    ∃ H : Subgroup (GM m D), ∀ x, x ∈ H ↔
      ∀ f ∈ eqns P.geomSet, eval₂ (algebraMap F D) (entriesInv x) f = 0 := by
  let E := AlgebraicClosure D
  let i : B F →ₐ[F] E := IsAlgClosed.lift
  let j := IsScalarTower.toAlgHom F D E
  refine ⟨(P.image i.toRingHom).comap (Matrix.GeneralLinearGroup.map j.toRingHom),
    fun x => (P.ext_cut p i.toRingHom j.toRingHom ?_ x).symm⟩
  exact RingHom.ext fun a => (i.commutes a).trans (j.commutes a).symm

structure Form (H : GroupModel F m) : Prop where
  geomEq : H.geom = P.geom
  points : ∀ {D E : Type} [Field D] [Field E] [Algebra F D]
    (i : B F →+* E) (j : D →+* E), i.comp (base F) = j.comp (algebraMap F D) →
      ∀ x : GM m D, x ∈ H.points D ↔ Matrix.GeneralLinearGroup.map j x ∈ P.image i

theorem form (p : ℕ) [Fact p.Prime] [CharP F p] :
    ∃ H : GroupModel F m, P.Form H := by
  let H (D : Type) [Field D] [Algebra F D] := (P.group p D).choose
  have hH (D : Type) [Field D] [Algebra F D] (x : GM m D) :
      x ∈ H D ↔ ∀ f ∈ eqns P.geomSet, eval₂ (algebraMap F D) (entriesInv x) f = 0 :=
    (P.group p D).choose_spec x
  have he : H (B F) = P.geom := by
    ext x : 1
    exact (hH (B F) x).trans (P.cut p (AlgHom.id F (B F)) x)
  let M : GroupModel F m :=
    { equations := eqns P.geomSet
      points := H
      cut := hH
      geometricIdeal := fun f hf => P.ideal p f (fun x hx => hf x (he.symm ▸ hx)) }
  exact ⟨M,he,fun {D E} _ _ _ i j hij x => (hH D x).trans (P.ext_cut p i j hij x)⟩

end Rep

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} 
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open TMA EnvB Field
variable {m : ℕ} {E D : Type} [Field E] [Field D]

variable (P : Rep A m) (e : TMA.B F →+* E)

open MvPolynomial ResearchSupport.Defs.Ramanujan.C3 InnerForms

namespace Rep

lemma dec_mul {x : M n E} (hx : P.InSpan e x) (Y : M m E) :
    P.dec.run e (P.enc.run e x * Y) = x * P.dec.run e Y := by
  rw [P.dec_apply,←Matrix.mulVec_mulVec,P.action e hx,P.dec_apply]

lemma dec_one : P.dec.run e 1 = 1 := by
  rw [P.dec_apply,Matrix.one_mulVec,P.unitE]

lemma dec_zero : P.dec.run e 0 = 0 := by
  rw [←sub_self (1 : M m E),Arr.run_sub,sub_self]

lemma dec_pow {x : M n E} (hx : P.InSpan e x) (t : ℕ) :
    P.dec.run e ((P.enc.run e x - 1) ^ t) = (x - 1) ^ t := by
  induction t with
  | zero => rw [pow_zero,pow_zero,P.dec_one]
  | succ t ih =>
    rw [pow_succ',pow_succ',sub_mul,one_mul,Arr.run_sub,P.dec_mul _ hx,ih,sub_mul,one_mul]

lemma irreducible (hm : model A.G A.w A.D) : ZIrreducible P.geom := by
  rintro q t ⟨X,hX,hq⟩ ⟨Y,hY,ht⟩
  by_contra hn
  have hv : SatakeData.vanish A.G (P.enc.pull q * P.enc.pull t) := by
    intro z hz
    change eval₂Hom (RingHom.id _) (entriesInv z) _ = _
    have hg := (P.equations _).mp hz
    rw [map_mul,P.pull_eval _ _ hg,P.pull_eval _ _ hg]
    by_contra h
    exact hn ⟨_,P.embed_mem _ _ hg,(mul_ne_zero_iff.mp h).1,(mul_ne_zero_iff.mp h).2⟩
  have hz (X : GM m (B F)) (hX : X ∈ P.geom) (s : Reg m (B F))
      (hs : SatakeData.vanish A.G (P.enc.pull s)) : eval (entriesInv X) s = 0 := by
    obtain ⟨x,hx,hX⟩ := hX
    obtain rfl : X = P.embed (RingHom.id _) x hx := Units.ext hX
    change eval₂Hom (RingHom.id _) (entriesInv _) _ = _
    rw [←P.pull_eval]
    exact hs _ ((P.equations _).mpr hx)
  rcases hm.1 _ _ hv with h|h
  · exact hq (hz X hX q h)
  · exact ht (hz Y hY t h)

set_option maxHeartbeats 650000 in
lemma no_normal (hm : model A.G A.w A.D) (N : Subgroup (GM m (B F))) (hn : NormalIn N P.geom)
    (hu : AllUnipotent N) : N = ⊥ := by
  let f := P.geom.subtype.comp P.homB
  have hn' : (N.comap f).Normal := by
    constructor
    intro x hx g
    change f (g*x*g⁻¹) ∈ N
    rw [map_mul,map_mul,map_inv]
    exact hn.2 (f g) (P.homB g).property (f x) hx
  have hu' (x : A.G) (hx : x ∈ N.comap f) : (x.val.val - 1)^n = 0 := by
    obtain ⟨t,ht⟩ := hu (f x) hx
    apply SieD.nil_power
    refine ⟨t,?_⟩
    have h : P.InSpan (RingHom.id _) x.val.val :=
      P.over _ ((P.equations _).mp x.property)
    rw [←P.dec_pow _ h]
    change P.dec.runB (((f x).val - 1) ^ t) = 0
    rw [ht]
    exact P.dec_zero _
  have hz := hm.2.2.1 (N.comap f) hn' hu'
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro y hy
  obtain ⟨x,hx⟩ := P.homB_bij.2 ⟨y,hn.1 hy⟩
  have he : f x = y := congrArg Subtype.val hx
  have hx : x ∈ N.comap f := by
    change f x ∈ N
    rwa [he]
  rw [←he,(Subgroup.eq_bot_iff_forall _).mp hz x hx,map_one]

theorem Form.red {P : Rep A m} {H : GroupModel F m} (h : P.Form H)
    (hm : model A.G A.w A.D) : GeomReductive H.geom := by
  refine ⟨modelClosed H,?_,?_⟩
  · rw [h.geomEq]
    exact P.irreducible hm
  · rw [h.geomEq]
    exact fun N _ _ hn hu => P.no_normal hm N hn hu

end Rep

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open TMA EnvB Field
variable {m : ℕ} {E D : Type} [Field E] [Field D]

variable (P : Rep A m) (e : TMA.B F →+* E)

open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open Matrix.GeneralLinearGroup
open InnerTransport.Pure.Reduction
variable (hc : Valid A C) (v : Place F) {H : GroupModel F m}

def Sites.unj (C : Sites V n) (v : Place F) : C.H v →* GM n (TMA.E (V v)) :=
  (MulAut.conj (C.j v)⁻¹).toMonoidHom.comp (C.H v).subtype

lemma Sites.unj_eq (x : C.H v) : C.unj v x = (C.j v)⁻¹ * x.val * C.j v := by
  change MulAut.conj (C.j v)⁻¹ _ = _
  rw [MulAut.conj_apply,inv_inv]
  rfl

lemma Sites.unj_inj : Function.Injective (C.unj v) := by
  intro x y h
  rw [C.unj_eq,C.unj_eq,mul_left_inj,mul_right_inj] at h
  exact Subtype.ext h

include P hc in
lemma Valid.unj_good (x : C.H v) :
    ICv.good A.S (C.unj v x) ∧ (C.unj v x).val ∈ closure
      (TMA.source (fun g => (A.d g).val) A.σ (TMA.coeV (V v))) := by
  rw [C.unj_eq]
  have hx := (hc.subgroup v x.val).mp x.property
  rw [localSet_eq] at hx
  refine ⟨?_,hx.2⟩
  let e := TMA.coeV (V v)
  let T := P.ambient e
  exact (P.mem_ambient e _).mp (T.mul_mem (T.mul_mem
    (T.inv_mem ((P.mem_ambient e _).mpr (hc.chart v).1)) ((P.mem_ambient e _).mpr hx.1))
    ((P.mem_ambient e _).mpr (hc.chart v).1))

abbrev Valid.inc := SieD.inc v (V v) (hc.comap v)

namespace Rep

def atV : C.H v →* GM m (TMA.E (V v)) where
  toFun x := P.embed (TMA.coeV (V v)) (C.unj v x) (hc.unj_good P v x).1
  map_one' := by
    apply Units.ext
    change P.enc.run _ (C.unj v 1).val = _
    rw [map_one,Units.val_one,P.enc_one]
    rfl
  map_mul' x y := by
    apply Units.ext
    change P.enc.run _ (C.unj v (x*y)).val =
      P.enc.run _ (C.unj v x).val * P.enc.run _ (C.unj v y).val
    rw [map_mul,Units.val_mul]
    exact P.enc_mul _ (P.over _ (hc.unj_good P v x).1) _ (P.over _ (hc.unj_good P v y).1)

lemma atV_val (x : C.H v) :
    (P.atV hc v x).val = P.enc.run (TMA.coeV (V v)) (C.unj v x).val := rfl

lemma dec_atV (x : C.H v) :
    P.dec.run (TMA.coeV (V v)) (P.atV hc v x).val = (C.unj v x).val :=
  P.dec_val _ _ (hc.unj_good P v x).1

lemma atV_inj : Function.Injective (P.atV hc v) := by
  intro x y h
  apply C.unj_inj
  apply Units.ext
  rw [←P.dec_atV hc,←P.dec_atV hc,h]

lemma atV_mem (x : C.H v) : P.atV hc v x ∈ P.image (TMA.coeV (V v)) :=
  P.embed_mem _ _ (hc.unj_good P v x).1

lemma atV_ground (x : C.H v) (i j : Fin m) :
    (P.atV hc v x).val i j ∈ closure (Set.range (TMA.emb (V v))) := by
  let e := TMA.coeV (V v)
  let z := (C.unj v x).val * e.mapMatrix (P.b j)
  have hz : z ∈ Loc (fun g => (A.d g).val) A.σ e :=
    TMA.smulM _ _ _ (hc.unj_good P v x).2 (subset_closure ⟨P.b j,P.frame.fix j,rfl⟩)
  have h : P.InSpan e z := P.span_mul e (P.over e (hc.unj_good P v x).1) j
  rw [←P.read e h] at hz
  rw [P.atV_val,P.enc_apply]
  exact (P.frame.localLin _ _).mp hz i

lemma lift (hF : P.Form H) (hcmp : IsCompact (LocalIntegers v : Set (LocalField v)))
    (x : C.H v) :
    ∃ y ∈ H.localPoints v, P.atV hc v x = Matrix.GeneralLinearGroup.map (hc.inc v) y := by
  obtain ⟨y,hy⟩ := InnerForms.lift_matrix (hc.inc v) (P.atV hc v x)
    (fun i j => SieD.inc_range v (V v) (hc.comap v) hcmp _ (P.atV_ground hc v x i j))
  refine ⟨y,?_,hy.symm⟩
  let _ : Algebra F (LocalField v) := (embedLocal v).toAlgebra
  have he : (TMA.coeV (V v)).comp (InnerForms.base F) =
      (hc.inc v).comp (algebraMap F (LocalField v)) :=
    RingHom.ext fun a => (SieD.inc_at v _ (hc.comap v) a).symm
  exact (hF.points _ _ he y).mpr (hy.symm ▸ P.atV_mem hc v x)

end Rep

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open TMA EnvB Field
variable {m : ℕ} {E D : Type} [Field E] [Field D]

variable (P : Rep A m) (e : TMA.B F →+* E)

open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open Matrix.GeneralLinearGroup
open InnerTransport.Pure.Reduction
variable (hc : Valid A C) (v : Place F) {H : GroupModel F m}

variable (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]

lemma Arr.regular (T : Arr n m E) (f : E →+* D) (W : ValuationSubring D)
    (hT : ∀ i j, TMA.reg W (f.mapMatrix (T.a i j))) {x : M n D} (hx : TMA.reg W x) :
    TMA.reg W (T.run f x) := by
  intro i j
  simp only [Arr.run,Matrix.of_apply,proj]
  exact sum_mem fun a _ => sum_mem fun b _ => mul_mem (hx a b) (hT i j a b)

lemma Arr.cont (T : Arr n m E) (f : E →+* D)
    [TopologicalSpace D] [T2Space D] [IsTopologicalDivisionRing D] :
    Continuous (T.run f) := continuous_matrix fun i j => TMA.pc (f.mapMatrix (T.a i j))

include p hc in
lemma Arr.ae_reg {a b : ℕ} (T : Arr a b (B F)) :
    ∀ᶠ v in cofinite, ∀ i j, TMA.reg (O (V v)) ((TMA.coeV (V v)).mapMatrix (T.a i j)) :=
  eventually_all.mpr fun i => eventually_all.mpr fun j => eReg (ZMod p) V hc.comap (T.a i j)

namespace Rep

def restore (z : M m (LocalField v)) :=
  TMA.iso (C.j v) (P.dec.run (TMA.coeV (V v)) ((hc.inc v).mapMatrix z))

lemma restore_cont : Continuous (P.restore hc v) :=
  (TMA.cd _).comp ((P.dec.cont _).comp
    (continuous_id.matrix_map (SieD.inc_cont v _ (hc.comap v))))

lemma restore_eq {x : C.H v} {z : GM m (LocalField v)}
    (h : P.atV hc v x = Matrix.GeneralLinearGroup.map (hc.inc v) z) :
    P.restore hc v z.val = x.val.val := by
  change TMA.iso (C.j v) (P.dec.run _ (Matrix.GeneralLinearGroup.map (hc.inc v) z).val) = _
  rw [←h,P.dec_atV,C.unj_eq]
  change (C.j v * ((C.j v)⁻¹ * x.val * C.j v) * (C.j v)⁻¹).val = _
  rw [←mul_assoc,mul_inv_cancel_left,mul_inv_cancel_right]

lemma atV_iff (h1 : ∀ i j, (C.j v).val i j ∈ O (V v) ∧ (C.j v).inv i j ∈ O (V v))
    (h2 : ∀ i j, TMA.reg (O (V v)) ((TMA.coeV (V v)).mapMatrix (P.enc.a i j)))
    (h3 : ∀ i j, TMA.reg (O (V v)) ((TMA.coeV (V v)).mapMatrix (P.dec.a i j)))
    {x : C.H v} {z : GM m (LocalField v)}
    (h : P.atV hc v x = Matrix.GeneralLinearGroup.map (hc.inc v) z) :
    TMA.reg (O (V v)) x.val.val ↔ TMA.reg (LocalIntegers v) z.val := by
  have ha : TMA.reg (O (V v)) (C.j v).val := fun i j => (h1 i j).1
  have hb : TMA.reg (O (V v)) (C.j v).inv := fun i j => (h1 i j).2
  constructor
  · intro hx
    have hm : TMA.reg (O (V v)) (C.unj v x).val := by
      rw [C.unj_eq]
      exact rmul (rmul hb hx) ha
    have he : TMA.reg (O (V v)) (P.atV hc v x).val := P.enc.regular _ _ h2 hm
    rw [h] at he
    exact fun i j => (SieD.inc_int v _ (hc.comap v) _).mp (he i j)
  intro hz
  rw [←P.restore_eq hc v h]
  exact rmul (rmul ha (P.dec.regular _ _ h3
    (fun i j => (SieD.inc_int v _ (hc.comap v) _).mpr (hz i j)))) hb

include p in
theorem integral :
    ∀ᶠ v in cofinite, ∀ (x : C.H v) (z : GM m (LocalField v)),
      P.atV hc v x = Matrix.GeneralLinearGroup.map (hc.inc v) z →
      (x ∈ C.K v ↔ z ∈ integralGL (LocalIntegers v) m) := by
  filter_upwards [hc.integral,P.enc.ae_reg hc p,P.dec.ae_reg hc p] with v ha hb hd x z h
  have h' := P.atV_iff hc v ha hb hd h
  have h'' := P.atV_iff hc v ha hb hd (x := x⁻¹) (z := z⁻¹) (by rw [map_inv,h,map_inv])
  rw [hc.level]
  exact ⟨fun hx => ⟨h'.mp (fun i j => (hx i j).1), h''.mp (fun i j => (hx i j).2)⟩,
    fun hz i j => ⟨h'.mpr hz.1 _ _,h''.mpr hz.2 _ _⟩⟩

include p in
theorem lift_ad (hF : P.Form H) (x : C.Ad) :
    ∃ b : ∀ v, GM m (LocalField v), (∀ v, b v ∈ H.localPoints v) ∧
      (∀ᶠ v in cofinite, b v ∈ integralGL (LocalIntegers v) m) ∧
      ∀ v, P.atV hc v (x v) = Matrix.GeneralLinearGroup.map (hc.inc v) (b v) := by
  choose b hb he using fun v =>
    P.lift hc v hF (GroupModel.compact_localIntegers (ZMod p) v) (x v)
  refine ⟨b,hb,?_,he⟩
  filter_upwards [P.integral hc p,x.property] with v hv hx
  exact (hv _ _ (he v)).mp hx

end Rep

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open TMA EnvB Field
variable {m : ℕ} {E D : Type} [Field E] [Field D]

variable (P : Rep A m) (e : TMA.B F →+* E)

open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open Matrix.GeneralLinearGroup
open InnerTransport.Pure.Reduction
variable (hc : Valid A C) (v : Place F) {H : GroupModel F m}

variable (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]

namespace Rep

lemma local_compact (hclosed : IsClosed (C.H v : Set (GM n (TMA.E (V v)))))
    (W : Set (GM m (LocalField v))) (hw : IsCompact W) :
    ∃ T : Set (C.H v), IsCompact T ∧ ∀ x, ∀ z ∈ W,
      P.atV hc v x = Matrix.GeneralLinearGroup.map (hc.inc v) z → x ∈ T := by
  let f := fun z : GM m (LocalField v) => P.restore hc v z.val
  let g := fun z : GM m (LocalField v) => P.restore hc v z.inv
  have hf := hw.image ((P.restore_cont hc v).comp Units.continuous_val)
  have hg := hw.image ((P.restore_cont hc v).comp Units.continuous_coe_inv)
  have h : IsCompact ((f '' W) ×ˢ (MulOpposite.unop ⁻¹' (g '' W))) :=
    hf.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hg)
  refine ⟨_,hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage
    (Units.isClosedEmbedding_embedProduct.isCompact_preimage h),?_⟩
  intro x z hz he
  exact ⟨⟨z,hz,P.restore_eq hc v he⟩,z,hz,
    P.restore_eq hc v (x := x⁻¹) (z := z⁻¹) (by rw [map_inv,he,map_inv])⟩

include p in
theorem compact (hp : Pinned A u τ L) (W : CompactLevel F m) :
    ∃ T : Set C.Ad, IsCompact T ∧ ∀ x : C.Ad,
      (∀ v, ∃ z ∈ W.C v, P.atV hc v (x v) = Matrix.GeneralLinearGroup.map (hc.inc v) z) → x ∈ T := by
  let good := {v | W.C v ⊆ integralGL (LocalIntegers v) m ∧
      ∀ (x : C.H v) (z : GM m (LocalField v)),
      P.atV hc v x = Matrix.GeneralLinearGroup.map (hc.inc v) z →
      (x ∈ C.K v ↔ z ∈ integralGL (LocalIntegers v) m)}
  have hg : goodᶜ.Finite := mem_cofinite.mp (W.integral.and (P.integral hc p))
  choose T hT hT' using fun v => P.local_compact hc v (hc.topology p hp v).1 _ (W.compact v)
  let R (v : Place F) := if v ∈ good then (C.K v : Set (C.H v)) else T v
  have hR (v) : IsCompact (R v) := by
    unfold R
    split
    · exact (hc.topology p hp v).2.2
    exact hT v
  refine ⟨_,ULevel.closedBoxCompact (fun v => ↥(C.H v)) (fun v => (C.K v : Set (C.H v)))
    R good hg hR (fun v h => ite_eq_left h),?_⟩
  intro y hy v
  obtain ⟨z,hz,he⟩ := hy v
  unfold R
  split
  · rename_i h
    exact (h.2 _ z he).mpr (h.1 hz)
  exact hT' v _ z hz he

end Rep

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open TMA EnvB Field
variable {m : ℕ} {E D : Type} [Field E] [Field D]

variable (P : Rep A m) (e : TMA.B F →+* E)

open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open Matrix.GeneralLinearGroup
open InnerTransport.Pure.Reduction
variable (hc : Valid A C) (v : Place F) {H : GroupModel F m}

variable (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]

open InnerTransport.Pure

namespace Rep

lemma dec_ds (q : M m F) :
    A.ds (P.dec.runB ((algebraMap F (B F)).mapMatrix q)) := by
  rw [Data.ds_iff,Arr.runB,P.dec_apply]
  have he : ((algebraMap F (B F)).mapMatrix q).mulVec
      (algebraMap F (B F) ∘ P.o) = algebraMap F (B F) ∘ (q.mulVec P.o) := by
    funext i
    simp only [Matrix.mulVec,dotProduct,Function.comp_apply,map_sum,map_mul,
      RingHom.mapMatrix_apply,Matrix.map_apply]
  change TMA.fixM _ _ (TMA.lin P.b (((algebraMap F (B F)).mapMatrix q).mulVec
    (algebraMap F (B F) ∘ P.o)))
  rw [he]
  exact EnvB.fsum P.frame.fix _

lemma at_rational (q : GM m F) :
    Matrix.GeneralLinearGroup.map (hc.inc v) (atLocal v q) =
      Matrix.GeneralLinearGroup.map (TMA.coeV (V v)) (base q) :=
  Units.ext (Matrix.ext fun i j => SieD.inc_at v _ (hc.comap v) (q.val i j))

include P hc in
lemma conj_mem (z : GM n (B F)) (hz : ICv.good A.S z) (hds : A.ds z.val) :
    C.j v * Matrix.GeneralLinearGroup.map (TMA.coeV (V v)) z * (C.j v)⁻¹ ∈ C.H v := by
  rw [hc.subgroup,localSet_eq]
  let e := TMA.coeV (V v)
  let T := P.ambient e
  have hj := (P.mem_ambient e _).mpr (hc.chart v).1
  refine ⟨(P.mem_ambient e _).mp (T.mul_mem (T.mul_mem hj
    ((P.mem_ambient e _).mpr (ICv.go e hz))) (T.inv_mem hj)),?_⟩
  change ((C.j v)⁻¹ * (C.j v * Matrix.GeneralLinearGroup.map e z * (C.j v)⁻¹) *
    C.j v).val ∈ _
  rw [←mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right]
  exact subset_closure ⟨z.val,(A.ds_iff _).mp hds,rfl⟩

include P hc p in
theorem rat_at (z : GM n (B F)) (hz : ICv.good A.S z) (hds : A.ds z.val) :
    ∃ q : C.Ad, C.rat A q ∧ ∀ v,
      C.unj v (q v) = Matrix.GeneralLinearGroup.map (TMA.coeV (V v)) z := by
  let q : ∀ v, C.H v := fun v => ⟨_,P.conj_mem hc v z hz hds⟩
  have hq : ∀ᶠ v in cofinite, q v ∈ C.K v := by
    filter_upwards [hc.integral,eReg (ZMod p) V hc.comap z.val,
      eReg (ZMod p) V hc.comap z.inv] with v hj ha hb
    have h1 : TMA.reg (O (V v)) (C.j v).val := fun i j => (hj i j).1
    have h2 : TMA.reg (O (V v)) (C.j v).inv := fun i j => (hj i j).2
    exact (hc.level v _).mpr fun i j =>
      ⟨rmul (rmul h1 ha) h2 i j,rmul h1 (rmul hb h2) i j⟩
  refine ⟨⟨q,hq⟩,⟨z.val,hds,fun _ => rfl⟩,fun v => ?_⟩
  rw [C.unj_eq]
  change (C.j v)⁻¹ * (C.j v * _ * (C.j v)⁻¹) * C.j v = _
  rw [←mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right]

include p in
lemma rat_lift (hF : P.Form H) (q : GM m F) (hq : q ∈ H.points F) :
    ∃ a : C.Ad, C.rat A a ∧ ∀ v,
      P.atV hc v (a v) = Matrix.GeneralLinearGroup.map (hc.inc v) (atLocal v q) := by
  have he : base q ∈ P.geom := by
    rw [←hF.geomEq]
    exact (modelBaseChange H (Algebra.ofId F (B F)) q).mpr hq
  obtain ⟨z,hz,he⟩ := he
  have hd := P.dec_ds q.val
  change A.ds (P.dec.runB (base q).val) at hd
  rw [he,Arr.runB,P.dec_enc _ (P.over _ hz)] at hd
  obtain ⟨a,ha,haj⟩ := P.rat_at hc p z hz hd
  refine ⟨a,ha,fun v => ?_⟩
  rw [at_rational]
  apply Units.ext
  rw [P.atV_val,haj]
  change P.enc.run _ ((TMA.coeV (V v)).mapMatrix z.val) =
    (TMA.coeV (V v)).mapMatrix (base q).val
  rw [he,Arr.natural]

end Rep

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open TMA EnvB Field
variable {m : ℕ} {E D : Type} [Field E] [Field D]

variable (P : Rep A m) (e : TMA.B F →+* E)

open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open Matrix.GeneralLinearGroup
open InnerTransport.Pure.Reduction
variable (hc : Valid A C) (v : Place F) {H : GroupModel F m}

variable (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]

open InnerTransport.Pure
variable {U : GM m F} {d d' : Fin m → ℤ} {s : Fˣ}

def diagCo (U : GM m E) (t : Eˣ) (d : Fin m → ℤ) :=
  U * torus (ULevel.power t d) * U⁻¹

lemma diagCo_add (U : GM m E) (t : Eˣ) (d d' : Fin m → ℤ) :
    diagCo U t (d + d') = diagCo U t d * diagCo U t d' := by
  unfold diagCo
  rw [←mul_assoc,←mul_assoc,inv_mul_cancel_right,mul_assoc U _ (torus (ULevel.power t d')),
    ULevel.torus_mul]
  rw [show ULevel.power t (d+d') = fun i => ULevel.power t d i * ULevel.power t d' i from
    funext fun i => zpow_add t (d i) (d' i)]

lemma diagCo_zero (U : GM m E) (t : Eˣ) : diagCo U t 0 = 1 := by
  have hh := diagCo_add U t 0 0
  rw [add_zero] at hh
  exact (mul_left_cancel (hh.symm.trans (mul_one _).symm))

lemma diagCo_neg (U : GM m E) (t : Eˣ) (d : Fin m → ℤ) :
    diagCo U t (-d) = (diagCo U t d)⁻¹ := by
  exact eq_inv_of_mul_eq_one_left (by rw [←diagCo_add,neg_add_cancel,diagCo_zero])

lemma diagCo_sub (U : GM m E) (t : Eˣ) (d d' : Fin m → ℤ) :
    diagCo U t (d - d') = diagCo U t d * (diagCo U t d')⁻¹ := by
  rw [sub_eq_add_neg,diagCo_add,diagCo_neg]

lemma diagCo_map (f : E →+* D) (U : GM m E) (t : Eˣ) (d : Fin m → ℤ) :
    Matrix.GeneralLinearGroup.map f (diagCo U t d) =
      diagCo (Matrix.GeneralLinearGroup.map f U) (Units.map f t) d := by
  unfold diagCo ULevel.power
  rw [map_mul,map_mul,map_inv,PI.CQ.torus_map]
  simp only [map_zpow]
  rfl

lemma diagCo_base (U : GM m F) (t : Fˣ) (d : Fin m → ℤ) :
    base (diagCo U t d) = diagCo (base U) (Units.map (algebraMap F (B F)) t) d :=
  diagCo_map _ _ _ _

namespace Rep

def Dir (U : GM m F) (d : Fin m → ℤ) := ∀ t : (B F)ˣ, diagCo (base U) t d ∈ P.geom

lemma Dir.neg {P : Rep A m} (h : P.Dir U d) : P.Dir U (-d) := fun t => by
  rw [diagCo_neg]
  exact P.geom.inv_mem (h t)

lemma Dir.sub {P : Rep A m} (h : P.Dir U d) (h' : P.Dir U d') : P.Dir U (d-d') := fun t => by
  rw [diagCo_sub]
  exact P.geom.mul_mem (h t) (P.geom.inv_mem (h' t))

def Step (U : GM m F) (s : Fˣ) (d : Fin m → ℤ) (y : C.H v) : Prop :=
  P.atV hc v y = Matrix.GeneralLinearGroup.map (hc.inc v) (atLocal v (diagCo U s (-d)))

lemma Step.sub {P : Rep A m} {hc : Valid A C} {v} {y y' : C.H v}
    (h : P.Step hc v U s d y) (h' : P.Step hc v U s d' y') :
    P.Step hc v U s (d-d') (y*y'⁻¹) := by
  unfold Step
  rw [map_mul,map_inv,h,h',neg_sub',diagCo_sub,map_mul,map_inv,map_mul,map_inv]

include p in
theorem step_exists (hF : P.Form H) (s : Fˣ) (hd : P.Dir U d) :
    ∃ y, P.Step hc v U s d y := by
  have hq : diagCo U s (-d) ∈ H.points F := by
    apply (modelBaseChange H (Algebra.ofId F (B F)) _).mp
    change base _ ∈ H.geom
    rw [hF.geomEq,diagCo_base]
    exact hd.neg _
  obtain ⟨q,hq,he⟩ := P.rat_lift hc p hF _ hq
  exact ⟨q v,he v⟩

end Rep

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open TMA EnvB Field
variable {m : ℕ} {E D : Type} [Field E] [Field D]

variable (P : Rep A m) (e : TMA.B F →+* E)

open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open Matrix.GeneralLinearGroup
open InnerTransport.Pure.Reduction
variable (hc : Valid A C) (v : Place F) {H : GroupModel F m}

variable (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]

open InnerTransport.Pure
variable {U : GM m F} {d d' : Fin m → ℤ} {s : Fˣ}

section

open GRSingle PI.CQ ULevel
set_option maxHeartbeats 1100000 in
theorem specified (k F : Type) [Field k] [Finite k] [Field F]
    [Algebra (RatFunc k) F] [FunctionField k F] {n : ℕ}
    (H : GroupModel F n) (hr : GeomReductive H.geom) :
    ∀ w : Place F, ∃ s : Fˣ, (s⁻¹).val ∉ w.val ∧ boundedCosets H w s := by
  let i := (algebraMap F (AlgebraicClosure F)).comp
    ((algebraMap (RatFunc k) F).comp (algebraMap k (RatFunc k)))
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  have : CharP (AlgebraicClosure F) (ringChar k) :=
    charP_of_injective_ringHom i.injective _
  let : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  let : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Infinite (RatFunc k) := Infinite.of_injective _ (RatFunc.algebraMap_injective k)
  have : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc k) F).injective
  obtain ⟨t,ht,hf,hs⟩ := Parameter.coordinate k F
  intro w
  have := AlgebraicCurve.isCurveOver_of_transcendental ht hf hs
  have hg := genusFromParameter (Order.curve w k) t ht hf hs
  obtain ⟨s,hs',hs₀⟩ := uniform k w
  obtain ⟨m,I,fi,R,hR,sep,hsm⟩ := PI.CQ.Seal.exact_rep (ringChar k) H hr
  exact ⟨s,hs₀,from_family k R hR sep hsm hg (InnerForms.integers_compact k) w s hs'⟩

end

theorem finiteRightReps {Y : Type} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    (S : Set Y) (hc : IsCompact S) (L : Subgroup Y) (ho : IsOpen (L : Set Y)) :
    ∃ R : Finset Y, (∀ y ∈ R, y ∈ S) ∧ ∀ x ∈ S, ∃ y ∈ R, ∃ a ∈ L, x = y*a := by
  classical
  let U := fun y : ↥S => {x : Y | y.val⁻¹ * x ∈ L}
  have hu : ∀ y, IsOpen (U y) := fun y =>
    ho.preimage (continuous_const.mul continuous_id)
  have hs : S ⊆ ⋃ y, U y := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
    change x⁻¹ * x ∈ L
    rw [inv_mul_cancel]
    exact L.one_mem
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U hu hs
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro y hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
    exact z.property
  · intro x hx
    obtain ⟨z,hz,h⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact ⟨z.val, Finset.mem_image.mpr ⟨z,hz,rfl⟩, z.val⁻¹ * x, h,
      (mul_inv_cancel_left z.val x).symm⟩

open scoped Pointwise
namespace Rep

lemma scaled_atV {y : C.H v} (hy : P.Step hc v U s d y) (w : Place F) :
    P.atV hc w (RestrictedProduct.mulSingle C.K v y w) =
      Matrix.GeneralLinearGroup.map (hc.inc w)
        (atLocal w U * scaled v (ULevel.power s (-d)) w * atLocal w U⁻¹) := by
  by_cases h : w = v
  · subst w
    rw [RestrictedProduct.mulSingle_eq_same,hy,Reduction.scaled,ite_eq_left rfl,diagCo,map_mul (atLocal v),map_mul (atLocal v)]
  rw [RestrictedProduct.mulSingle_eq_of_ne C.K y h,map_one,Reduction.scaled,ite_eq_right h,
    mul_one,←map_mul,mul_inv_cancel,map_one,map_one]

include p in
set_option maxHeartbeats 900000 in
theorem cover (hF : P.Form H) (hp : Pinned A u τ L) (J : Subgroup C.Ad)
    (ho : IsOpen (J : Set C.Ad)) :
    ∃ s : Fˣ, (s⁻¹).val ∉ v.val ∧ ∃ B : Set (GM m F), B.Finite ∧
    ∃ T : Finset C.Ad, ∀ x : C.Ad, ∃ q, C.rat A q ∧ ∃ U ∈ B, ∃ d, P.Dir U d ∧
      ∃ y, P.Step hc v U s d y ∧ ∃ z ∈ T, ∃ j ∈ J,
        x = q * RestrictedProduct.mulSingle C.K v y * z * j := by
  let : Fact (∀ w, IsOpen (C.K w : Set (C.H w))) := ⟨fun w => (hc.topology p hp w).2.1⟩
  let : IsTopologicalGroup C.Ad := RestrictedProduct.isTopologicalGroup _ (B := C.K)
  obtain ⟨s,hs,W,B,hB,hW⟩ := specified (ZMod p) F H (hF.red hp.modelG) v
  obtain ⟨W',hW'⟩ := ULevel.shifted_tail (ULevel.away p) W B hB
  obtain ⟨S,hS,h⟩ := P.compact hc p hp W'
  obtain ⟨T,_,ht⟩ := finiteRightReps _ hS.inv J ho
  refine ⟨s,hs,B,hB,T,fun x => ?_⟩
  obtain ⟨b,hb,hi,he⟩ := P.lift_ad hc p hF x⁻¹
  obtain ⟨U,hU,a,ha,e,hd,hfit⟩ := hW b hb hi
  have hd' : P.Dir U e := fun t => hF.geomEq ▸ hd t
  obtain ⟨q,hq,hqv⟩ := P.rat_lift hc p hF a ha
  obtain ⟨y,hy⟩ := P.step_exists hc v p hF s hd'.neg
  let g := q * RestrictedProduct.mulSingle C.K v y
  have hmem : x⁻¹ * g ∈ S := by
    apply h
    intro w
    refine ⟨_,hW' w _ (hfit w) U hU,?_⟩
    change P.atV hc w ((x⁻¹) w * (q w * RestrictedProduct.mulSingle C.K v y w)) = _
    rw [map_mul,map_mul,he,hqv,P.scaled_atV hc v hy,neg_neg,←map_mul,←map_mul,map_mul (atLocal w) a U]
    simp only [mul_assoc]
  have hmem' : g⁻¹ * x ∈ S⁻¹ := by
    change (g⁻¹ * x)⁻¹ ∈ S
    rwa [mul_inv_rev,inv_inv]
  obtain ⟨z,hz,j,hj,hej⟩ := ht _ hmem'
  refine ⟨q,hq,U,hU,-e,hd'.neg,y,hy,z,hz,j,hj,?_⟩
  change x = g * z * j
  rw [mul_assoc,←hej,mul_inv_cancel_left]

end Rep

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open TMA EnvB Field
variable {m : ℕ} {E D : Type} [Field E] [Field D]

variable (P : Rep A m) (e : TMA.B F →+* E)

open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open Matrix.GeneralLinearGroup
open InnerTransport.Pure.Reduction
variable (hc : Valid A C) (v : Place F) {H : GroupModel F m}

variable (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]

open InnerTransport.Pure
variable {U : GM m F} {d d' : Fin m → ℤ} {s : Fˣ}

lemma choose_weight_columns (b : Fin m → M n E) (c : Fin m → E)
    (ho : TMA.lin b c = 1) :
    ∃ f : Fin n → Fin m, (Matrix.of fun i j => b (f j) i j).det ≠ 0 := by
  have selection (s : Finset (Fin n)) : ∃ A : M n E, A.det ≠ 0 ∧
      (∀ j ∈ s, ∃ a : Fin m, ∀ i, A i j = b a i j) ∧
      ∀ j ∉ s, ∀ i, A i j = (1 : M n E) i j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by simp,by simp,by simp⟩
    | @insert j s hj ih =>
      obtain ⟨A,hd,hc,hi⟩ := ih
      let f : (Fin n → E) →ₗ[E] E :=
        { toFun := fun x => (A.updateCol j x).det
          map_add' := Matrix.det_updateCol_add A j
          map_smul' := Matrix.det_updateCol_smul A j }
      have hex : ∃ a, (A.updateCol j (fun i => b a i j)).det ≠ 0 := by
        by_contra! hn
        have he : (∑ a, c a • (fun i => b a i j)) = fun i => A i j := by
          funext i
          rw [hi j hj,←ho]
          simp only [lin,Finset.sum_apply,Matrix.sum_apply,Pi.smul_apply,Matrix.smul_apply]
        have hz : f (fun i => A i j) = 0 := by
          rw [←he,map_sum]
          exact Finset.sum_eq_zero fun a _ => by
            rw [map_smul,show f (fun i => b a i j) = 0 from hn a,smul_zero]
        change (A.updateCol j (fun i => A i j)).det = 0 at hz
        rw [Matrix.updateCol_eq_self] at hz
        exact hd hz
      obtain ⟨a,ha⟩ := hex
      refine ⟨_,ha,?_,?_⟩
      · intro k hk
        by_cases h : k = j
        · subst k
          exact ⟨a,fun _ => Matrix.updateCol_self⟩
        obtain ⟨a',ha'⟩ := hc k ((Finset.mem_insert.mp hk).resolve_left h)
        exact ⟨a',fun i => (Matrix.updateCol_ne h).trans (ha' i)⟩
      intro k hk i
      rw [Finset.mem_insert,not_or] at hk
      rw [Matrix.updateCol_ne hk.1,hi k hk.2]
  obtain ⟨A,hd,hc,_⟩ := selection Finset.univ
  choose f hf using fun j => hc j (Finset.mem_univ _)
  have he : Matrix.of (fun i j => b (f j) i j) = A := Matrix.ext fun i j => (hf j i).symm
  exact ⟨f,by rwa [he]⟩

lemma lin_mulVec (b : Fin m → M n E) (T : M m E) (c : Fin m → E) :
    TMA.lin (fun i => TMA.lin b (fun j => T j i)) c = TMA.lin b (T.mulVec c) := by
  simp only [TMA.lin,Matrix.mulVec,dotProduct,Finset.sum_smul,Finset.smul_sum,
    ←mul_smul,mul_comm (c _)]
  exact Finset.sum_comm

lemma diagCo_vec (U : GM m E) (t : Eˣ) (d : Fin m → ℤ) (i : Fin m) :
    (diagCo U t d).val.mulVec (fun j => U.val j i) = (t ^ d i).val • (fun j => U.val j i) := by
  have he : diagCo U t d * U = U * torus (ULevel.power t d) := by
    rw [diagCo,inv_mul_cancel_right]
  funext j
  change ((diagCo U t d).val * U.val) j i = (t ^ d i).val * U.val j i
  rw [←Units.val_mul,he,Units.val_mul,PI.CQ.torus_val,Matrix.mul_diagonal,mul_comm]
  rfl

namespace Rep

def blockVec (U : GM m F) (i : Fin m) : M n (B F) :=
  lin P.b (fun j => (base U).val j i)

lemma blockVec_sep (U : GM m F) (i : Fin m) :
    DualSupport.sep (P.blockVec U i) :=
  (EnvB.fsum P.frame.fix (fun j => U.val j i)).1

lemma blockVec_unit (U : GM m F) :
    ∃ c, lin (P.blockVec U) c = 1 := by
  refine ⟨(base U).inv.mulVec (algebraMap F (B F) ∘ P.o),?_⟩
  unfold blockVec
  rw [lin_mulVec,Matrix.mulVec_mulVec,Units.val_inv,Matrix.one_mulVec,P.unit]

lemma blockVec_eigen (hd : P.Dir U d) (t : (B F)ˣ) (i : Fin m) :
    P.dec.runB (diagCo (base U) t d).val * P.blockVec U i = (t ^ d i).val • P.blockVec U i := by
  obtain ⟨x,hx,ex⟩ := hd t
  let c := fun j => (base U).val j i
  have h : P.InSpan (RingHom.id _) x.val := P.over _ hx
  have he : lin P.b ((diagCo (base U) t d).val.mulVec c) = x.val * lin P.b c := by
    rw [ex]
    exact P.action _ h c
  rw [ex,Arr.runB,P.dec_enc _ h]
  change x.val * lin P.b c = _ • lin P.b c
  rw [←he,show (diagCo (base U) t d).val.mulVec c = _ from diagCo_vec (base U) t d i]
  simp only [lin,Finset.smul_sum,Pi.smul_apply,smul_eq_mul,mul_smul,c]

theorem simultaneous (hd : P.Dir U d) :
    ∃ (c : GM n (B F)) (w : Fin n → ℤ), DualSupport.sep c.val ∧
    ∀ t : (B F)ˣ, P.dec.runB (diagCo (base U) t d).val = (diagCo c t w).val := by
  obtain ⟨a,ha⟩ := P.blockVec_unit U
  obtain ⟨f,hf⟩ := choose_weight_columns (P.blockVec U) a ha
  let c := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hf
  refine ⟨c,d ∘ f,fun i j => P.blockVec_sep U (f j) i j,fun t => ?_⟩
  apply c.isUnit.mul_left_inj.mp
  rw [←Units.val_mul,show diagCo c t (d ∘ f) * c = c * torus (ULevel.power t (d ∘ f)) by
    rw [diagCo,inv_mul_cancel_right],Units.val_mul,PI.CQ.torus_val]
  ext i j
  rw [Matrix.mul_diagonal,mul_comm]
  exact congrArg (fun x : M n (B F) => x i j) (P.blockVec_eigen hd t (f j))

end Rep

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open TMA EnvB Field
variable {m : ℕ} {E D : Type} [Field E] [Field D]

variable (P : Rep A m) (e : TMA.B F →+* E)

open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open Matrix.GeneralLinearGroup
open InnerTransport.Pure.Reduction
variable (hc : Valid A C) (v : Place F) {H : GroupModel F m}

variable (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]

open InnerTransport.Pure
variable {U : GM m F} {d d' : Fin m → ℤ} {s : Fˣ}

open LiuWeyl.WY

lemma diagCo_val (c : GM n E) (t : Eˣ) (w : Fin n → ℤ) :
    (diagCo c t w).val = LiuWeyl.WC.ad c.val (pt w t) := by
  rw [diagCo,Units.val_mul,Units.val_mul,PI.CQ.torus_val,LiuWeyl.WC.ad,
    Matrix.inv_eq_right_inv c.val_inv]
  rfl

lemma diagCo_align (c y : GM n E) {w z : Fin n → ℤ}
    (h : RPar.Aligns w z (y.val * c.val)) (t : Eˣ) :
    diagCo c t z = diagCo y⁻¹ t w := by
  have he : diagCo (y*c) t z = torus (ULevel.power t w) :=
    Units.ext ((diagCo_val _ _ _).trans (h t))
  unfold diagCo at he ⊢
  rw [←he,mul_inv_rev,←mul_assoc,←mul_assoc,←mul_assoc,inv_mul_cancel_left,
    inv_inv,mul_assoc _ y⁻¹ y,inv_mul_cancel,mul_one]

include p in
theorem split_co (hp : Pinned A u τ L) (c : GM n (B F)) (w : Fin n → ℤ)
    (hs : DualSupport.sep c.val) (he : ∀ t : (B F)ˣ, diagCo c t w ∈ A.G) :
    ∃ b : Lattice r, ∃ a : A.G, DualSupport.sep a.val.val ∧
      ∀ t, diagCo c t w = diagCo a.val t (grade A.w b) := by
  let K := separableClosure F (B F)
  have : Infinite (RatFunc (ZMod p)) := Infinite.of_injective _ (RatFunc.algebraMap_injective _)
  have : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc (ZMod p)) F).injective
  have : Infinite K := Infinite.of_injective _ (algebraMap F K).injective
  have : CharP (B F) p := charP_of_injective_ringHom
    (((algebraMap F (B F)).comp (algebraMap (RatFunc (ZMod p)) F)).comp
      (algebraMap (ZMod p) (RatFunc (ZMod p)))).injective _
  let σ : (B F ≃ₐ[K] B F) →* Equiv.Perm (Fin n) := 1
  have ho : IsOpen (σ.ker : Set (B F ≃ₐ[K] B F)) := by
    rw [show (σ.ker : Set (B F ≃ₐ[K] B F)) = Set.univ from
      Set.eq_univ_of_forall (fun _ => rfl)]
    exact isOpen_univ
  have hc : USieg.Columns σ c.val := by
    intro g i j
    let a : K := ⟨_,mem_separableClosure_iff.mpr (hs i j)⟩
    exact (g.commutes a).symm
  have hr : RPar.sep K c.val := fun i j => mem_separableClosure_iff.mpr ((hs i j).tower_top K)
  have ht' (t : (B F)ˣ) : LiuWeyl.WC.ad c.val (pt w t) ∈ mats A.G :=
    ⟨_,he t,diagCo_val _ _ _⟩
  obtain ⟨t,ht⟩ := USieg.parameter p F
  obtain ⟨y,hy,hy',b,_,hal⟩ := USieg.conj_one p ⟨A.S,hp.equations⟩ hp.modelG ho
    (fun _ x hx => ⟨x,hx,fun _ _ => rfl⟩) hp.regular (fun _ _ => rfl)
    t ht ((Matrix.isUnit_iff_isUnit_det _).mp c.isUnit) hr hc ht'
  have hsep : DualSupport.sep y.val := fun i j =>
    IsSeparable.of_algebra_isSeparable_of_isSeparable F
      (mem_separableClosure_iff.mp (hy'.1 i j))
  exact ⟨b,⟨y⁻¹,A.G.inv_mem hy⟩,SieD.sep_inv hsep,diagCo_align c y hal⟩

namespace Rep

def Corresponds (U : GM m F) (d : Fin m → ℤ) (a : A.G) (b : Lattice r) : Prop :=
  ∀ t : (B F)ˣ, P.dec.runB (diagCo (base U) t d).val = (diagCo a.val t (grade A.w b)).val

include p in
theorem conjugate (hp : Pinned A u τ L) (hd : P.Dir U d) :
    ∃ b : Lattice r, ∃ a : A.G, DualSupport.sep a.val.val ∧ P.Corresponds U d a b := by
  obtain ⟨c,w,hs,he⟩ := P.simultaneous hd
  have hg (t : (B F)ˣ) : diagCo c t w ∈ A.G := by
    obtain ⟨x,hx,h⟩ := hd t
    have hv := he t
    rw [h,Arr.runB,P.dec_enc _ (P.over _ hx)] at hv
    rw [←show x = diagCo c t w from Units.ext hv]
    exact (P.equations _).mpr hx
  obtain ⟨b,a,ha,hh⟩ := split_co p hp c w hs hg
  exact ⟨b,a,ha,fun t => (he t).trans (congrArg Units.val (hh t))⟩

lemma Corresponds.ds {P : Rep A m} {a : A.G} {b : Lattice r}
    (h : P.Corresponds U d a b) (t : Fˣ) : A.ds (A.ch b a t) := by
  have hd := P.dec_ds (diagCo U t d).val
  change A.ds (P.dec.runB (base (diagCo U t d)).val) at hd
  rw [diagCo_base,h,diagCo,Units.val_mul,Units.val_mul,PI.CQ.torus_val] at hd
  simpa only [ULevel.power,Units.val_zpow_eq_zpow_val,Units.coe_map] using! hd

end Rep

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open TMA EnvB Field
variable {m : ℕ} {E D : Type} [Field E] [Field D]

variable (P : Rep A m) (e : TMA.B F →+* E)

open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open Matrix.GeneralLinearGroup
open InnerTransport.Pure.Reduction
variable (hc : Valid A C) (v : Place F) {H : GroupModel F m}

variable (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]

open InnerTransport.Pure
variable {U : GM m F} {d d' : Fin m → ℤ} {s : Fˣ}

variable {a : A.G} {b : Lattice r}

namespace Rep

def basisV (U : GM m F) := e.mapMatrix ∘ P.blockVec U

def ub (e : B F →+* E) (U : GM m F) :=
  Matrix.GeneralLinearGroup.map e (base U)

lemma basis_eq (U : GM m F) (j : Fin m) :
    P.basisV e U j = lin (e.mapMatrix ∘ P.b) (fun i => (ub e U).val i j) := by
  exact (P.map_lin e (fun i => (base U).val i j)).symm

lemma basis_lin (U : GM m F) (c : Fin m → E) :
    lin (P.basisV e U) c = lin (e.mapMatrix ∘ P.b) ((ub e U).val.mulVec c) := by
  rw [show P.basisV e U = fun j => lin (e.mapMatrix ∘ P.b)
      (fun i => (ub e U).val i j) from funext (P.basis_eq e U)]
  exact lin_mulVec _ _ _

lemma basis_inj (U : GM m F) {c : Fin m → E} (h : lin (P.basisV e U) c = 0) : c = 0 := by
  rw [P.basis_lin] at h
  have he : (ub e U).val.mulVec c = 0 := by
    funext i
    rw [←(P.dual.map e).read ((ub e U).val.mulVec c) i,h]
    simp [proj]
  have hx := congrArg (ub e U).inv.mulVec he
  rw [Matrix.mulVec_mulVec,Units.inv_val,Matrix.one_mulVec,Matrix.mulVec_zero] at hx
  exact hx

lemma basis_mul (U : GM m F) {x : M n E} (hx : P.InSpan e x) (j : Fin m) :
    lin (P.basisV e U) (fun i =>
      ((ub e U).inv * P.enc.run e x * (ub e U).val) i j) = x * P.basisV e U j := by
  rw [P.basis_lin,P.basis_eq,←P.action _ hx]
  apply congrArg
  funext i
  change ((ub e U).val * ((ub e U).inv * P.enc.run e x * (ub e U).val)) i j =
    (P.enc.run e x * (ub e U).val) i j
  rw [←mul_assoc,←mul_assoc,Units.val_inv,one_mul]

lemma basis_sub (U : GM m F) {x : M n E} (hx : P.InSpan e x) (j : Fin m) :
    lin (P.basisV e U) (fun i =>
      ((ub e U).inv * P.enc.run e x * (ub e U).val - 1) i j) = (x-1) * P.basisV e U j := by
  rw [sub_mul,one_mul,←P.basis_mul e U hx]
  simp only [lin,Matrix.sub_apply,sub_smul,Finset.sum_sub_distrib]
  simp [Matrix.one_apply,ite_smul]

lemma basis_weight (hd : P.Dir U d) (h : P.Corresponds U d a b)
    (t : (B F)ˣ) (ht : Function.Injective (fun z : ℤ => t ^ z))
    (l j : Fin n) (i : Fin m) (hne : grade A.w b l ≠ d i) :
    (a.val.inv * P.blockVec U i) l j = 0 := by
  have he := P.blockVec_eigen hd t i
  rw [h,diagCo,Units.val_mul,Units.val_mul,PI.CQ.torus_val] at he
  have eq := congrArg (a.val.inv * ·) he
  rw [←mul_assoc,←mul_assoc,←mul_assoc,Units.inv_val,one_mul,mul_assoc,
    mul_smul_comm] at eq
  have hx := congrArg (fun z : M n (B F) => z l j) eq
  rw [Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul] at hx
  exact (mul_eq_mul_right_iff.mp hx).resolve_left (fun ha => hne (ht (Units.ext ha)))

lemma basis_support (hd : P.Dir U d) (h : P.Corresponds U d a b)
    (t : (B F)ˣ) (ht : Function.Injective (fun z : ℤ => t ^ z))
    (l j : Fin n) (i : Fin m) (hne : grade A.w b l ≠ d i) :
    (e.mapMatrix a.val.inv * P.basisV e U i) l j = 0 := by
  change (e.mapMatrix a.val.inv * e.mapMatrix (P.blockVec U i)) l j = _
  rw [←map_mul,RingHom.mapMatrix_apply,Matrix.map_apply,P.basis_weight hd h t ht l j i hne,map_zero]

end Rep

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open TMA EnvB Field
variable {m : ℕ} {E D : Type} [Field E] [Field D]

variable (P : Rep A m) (e : TMA.B F →+* E)

open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open Matrix.GeneralLinearGroup
open InnerTransport.Pure.Reduction
variable (hc : Valid A C) (v : Place F) {H : GroupModel F m}

variable (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]

open InnerTransport.Pure
variable {U : GM m F} {d d' : Fin m → ℤ} {s : Fˣ}

variable {a : A.G} {b : Lattice r}

lemma raised_coordinates (D : Fin m → M n E) (c : Fin m → E) (d : Fin m → ℤ)
    (A : GM n E) (w : Fin n → ℤ) (j : Fin m)
    (hs : ∀ l k i, w l ≠ d i → (A.inv * D i) l k = 0)
    (hi : ∀ y, lin D y = 0 → y = 0)
    (hc : ∀ l k, w l ≤ d j → (A.inv * lin D c) l k = 0) :
    ∀ i, d i ≤ d j → c i = 0 := by
  let f := fun i => if d i ≤ d j then c i else 0
  have he : A.inv * lin D f = 0 := by
    ext l k
    by_cases h : w l ≤ d j
    · rw [Matrix.zero_apply,←hc l k h]
      simp only [lin,Matrix.mul_sum,mul_smul_comm,Matrix.sum_apply,Matrix.smul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases he : w l = d i
      · rw [show f i = c i from ite_eq_left (he ▸ h)]
      rw [hs l k i he,smul_zero,smul_zero]
    simp only [lin,Matrix.mul_sum,mul_smul_comm,Matrix.sum_apply,Matrix.smul_apply,Matrix.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases he : w l = d i
    · rw [show f i = 0 from ite_eq_right (he ▸ h),zero_smul]
    rw [hs l k i he,smul_zero]
  have hz : lin D f = 0 := by
    have ht := congrArg (A.val * ·) he
    rwa [←mul_assoc,A.val_inv,one_mul,mul_zero] at ht
  intro i h
  exact (show f i = c i from ite_eq_left h).symm.trans (congrFun (hi _ hz) i)

lemma raised_product (A : GM n E) (w : Fin n → ℤ) (X Y : M n E) (j : ℤ)
    (hx : ∀ l k, w l ≤ w k → (A.inv * X * A.val) l k = (1 : M n E) l k)
    (hy : ∀ l k, w l ≠ j → (A.inv * Y) l k = 0) :
    ∀ l k, w l ≤ j → (A.inv * ((X-1) * Y)) l k = 0 := by
  have he : A.inv * ((X-1) * Y) = (A.inv * X * A.val - 1) * (A.inv * Y) := by
    rw [sub_mul,sub_mul,one_mul,one_mul,mul_sub,mul_assoc (A.inv * X),←mul_assoc A.val,
      A.val_inv,one_mul,mul_assoc]
  intro l k h
  rw [he,Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hn : w i = j
  · rw [Matrix.sub_apply,hx l i (hn.symm ▸ h),sub_self,zero_mul]
  rw [hy i k hn,mul_zero]

namespace Rep

lemma step_high (hd : P.Dir U d) (h : P.Corresponds U d a b)
    (t : (B F)ˣ) (ht : Function.Injective (fun z : ℤ => t ^ z))
    (x : GM n E) (hx : ICv.good A.S x)
    (hr : ∀ i j, grade A.w b i ≤ grade A.w b j →
      (e.mapMatrix a.val.inv * x.val * e.mapMatrix a.val.val) i j = (1 : M n E) i j)
    (i j : Fin m) (hij : d i ≤ d j) :
    ((ub e U).inv * P.enc.run e x.val * (ub e U).val) i j = (1 : M m E) i j := by
  rw [←sub_eq_zero,←Matrix.sub_apply]
  let c := fun i => ((ub e U).inv * P.enc.run e x.val * (ub e U).val - 1) i j
  let g := Matrix.GeneralLinearGroup.map e a.val
  apply raised_coordinates (P.basisV e U) c d g (grade A.w b) j
    (P.basis_support e hd h t ht) (fun _ => P.basis_inj e U) _ i hij
  unfold c
  rw [P.basis_sub e U (P.over e hx)]
  exact raised_product g _ x.val _ _ hr (fun l k => P.basis_support e hd h t ht l k j)

def rotV (U : GM m F) (x : C.H v) : GM m (TMA.E (V v)) :=
  (ub (TMA.coeV (V v)) U)⁻¹ * P.atV hc v x * ub (TMA.coeV (V v)) U

include p in
lemma radical_high (hd : P.Dir U d) (h : P.Corresponds U d a b)
    (x : C.H v) (hx : C.rad A b a (RestrictedProduct.mulSingle C.K v x))
    (i j : Fin m) (hij : d i ≤ d j) :
    (P.rotV hc v U x).val i j = (1 : M m (TMA.E (V v))) i j := by
  obtain ⟨t,ht⟩ := USieg.parameter p F
  apply P.step_high (TMA.coeV (V v)) hd h t ht _ (hc.unj_good P v x).1 _ i j hij
  intro l k hl
  have he := hx v l k hl
  rw [RestrictedProduct.mulSingle_eq_same] at he
  rw [C.unj_eq,Units.val_mul,Units.val_mul]
  simpa only [mul_assoc] using! he

end Rep

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open TMA EnvB Field
variable {m : ℕ} {E D : Type} [Field E] [Field D]

variable (P : Rep A m) (e : TMA.B F →+* E)

open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open Matrix.GeneralLinearGroup
open InnerTransport.Pure.Reduction
variable (hc : Valid A C) (v : Place F) {H : GroupModel F m}

variable (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]

open InnerTransport.Pure
variable {U : GM m F} {d d' : Fin m → ℤ} {s : Fˣ}

variable {a : A.G} {b : Lattice r}

open Topology

namespace Rep

def rotMap (U : GM m F) : C.H v →* GM m (TMA.E (V v)) where
  toFun := P.rotV hc v U
  map_one' := by simp [rotV]
  map_mul' x y := by
    simp only [rotV,map_mul]
    group

def rotTop (U : GM m F) :
    C.H v →* (⊤ : Subgroup (GM m (TMA.E (V v)))) :=
  (P.rotMap hc v U).codRestrict _ (fun _ => Subgroup.mem_top _)

lemma atV_cont : Continuous (P.atV hc v) := by
  have h : Continuous (C.unj v) := by
    rw [show ⇑(C.unj v) = fun x : C.H v => (C.j v)⁻¹ * x.val * C.j v
      from funext (C.unj_eq v)]
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  have hg : Continuous fun x => (P.atV hc v x).val :=
    (P.enc.cont _).comp (Units.continuous_val.comp h)
  apply Units.continuous_iff.mpr
  exact ⟨hg,by simp_rw [←map_inv]; exact hg.comp continuous_inv⟩

lemma rot_cont (U : GM m F) : Continuous (P.rotTop hc v U) :=
  Continuous.subtype_mk ((continuous_const.mul (P.atV_cont hc v)).mul continuous_const) _

def undoRot (U : GM m F) (z : M m (TMA.E (V v))) : M n (TMA.E (V v)) :=
  TMA.iso (C.j v) (P.dec.run (TMA.coeV (V v)) (TMA.iso (ub (TMA.coeV (V v)) U) z))

lemma undoRot_cont (U : GM m F) : Continuous (P.undoRot (C:=C) v U) :=
  (TMA.cd _).comp ((P.dec.cont _).comp (TMA.cd _))

lemma undoRot_eq (U : GM m F) (x : C.H v) :
    P.undoRot (C:=C) v U (P.rotTop hc v U x).val.val = x.val.val := by
  let z := ub (TMA.coeV (V v)) U
  change TMA.iso (C.j v) (P.dec.run _ (z * (z⁻¹ * P.atV hc v x * z) * z⁻¹).val) = _
  rw [←mul_assoc,mul_inv_cancel_right,mul_inv_cancel_left,P.dec_atV,C.unj_eq]
  change (C.j v * ((C.j v)⁻¹ * x.val * C.j v) * (C.j v)⁻¹).val = _
  rw [←mul_assoc,mul_inv_cancel_left,mul_inv_cancel_right]

lemma rot_embed (U : GM m F) : IsEmbedding (P.rotTop hc v U) := by
  let R := (⊤ : Subgroup (GM m (TMA.E (V v))))
  let f : R → M n (TMA.E (V v)) × (M n (TMA.E (V v)))ᵐᵒᵖ := fun x =>
    (P.undoRot (C:=C) v U x.val.val,MulOpposite.op (P.undoRot (C:=C) v U x.val.inv))
  have hf : Continuous f :=
    ((P.undoRot_cont (C:=C) v U).comp (Units.continuous_val.comp continuous_subtype_val)).prodMk
      (MulOpposite.continuous_op.comp ((P.undoRot_cont (C:=C) v U).comp
        (Units.continuous_coe_inv.comp continuous_subtype_val)))
  apply IsEmbedding.of_comp (P.rot_cont hc v U) hf
  have he : f ∘ (P.rotTop hc v U) = (Units.embedProduct _) ∘ Subtype.val := by
    funext x
    apply Prod.ext
    · exact P.undoRot_eq hc v U x
    have h := P.undoRot_eq hc v U x⁻¹
    rw [map_inv] at h
    exact congrArg MulOpposite.op h
  rw [he]
  exact Units.isClosedEmbedding_embedProduct.isEmbedding.comp IsEmbedding.subtypeVal

end Rep

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open TMA EnvB Field
variable {m : ℕ} {E D : Type} [Field E] [Field D]

variable (P : Rep A m) (e : TMA.B F →+* E)

open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open Matrix.GeneralLinearGroup
open InnerTransport.Pure.Reduction
variable (hc : Valid A C) (v : Place F) {H : GroupModel F m}

variable (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]

open InnerTransport.Pure
variable {U : GM m F} {d d' : Fin m → ℤ} {s : Fˣ}

variable {a : A.G} {b : Lattice r}

open Topology UniformRad

lemma Sites.single_nhds (hk : IsOpen (C.K v : Set (C.H v))) {J : Subgroup C.Ad}
    (ho : IsOpen (J : Set C.Ad)) :
    {x : C.H v | RestrictedProduct.mulSingle C.K v x ∈ J} ∈ 𝓝 1 := by
  let f := fun x : C.K v => RestrictedProduct.mulSingle C.K v x.val
  have hf : Continuous f := by
    let g := RestrictedProduct.structureMap (fun j => ↥(C.H j))
      (fun j => (C.K j : Set (C.H j))) cofinite
    have he : f = g ∘ (fun x : C.K v => (Pi.mulSingle v x : ∀ j, C.K j)) := by
      funext x
      apply RestrictedProduct.ext
      intro w
      change RestrictedProduct.mulSingle C.K v x.val w = ((Pi.mulSingle v x : ∀ j, C.K j) w).val
      by_cases h : w = v
      · subst w
        rw [RestrictedProduct.mulSingle_eq_same,Pi.mulSingle_eq_same]
      rw [Pi.mulSingle_eq_of_ne h,RestrictedProduct.mulSingle_eq_of_ne C.K _ h]
      rfl
    rw [he]
    exact RestrictedProduct.isEmbedding_structureMap.continuous.comp
      (continuous_mulSingle (A := fun j => ↥(C.K j)) v)
  have ht := (hk.isOpenMap_subtype_val _ (ho.preimage hf)).mem_nhds (show (1 : C.H v) ∈
    Subtype.val '' (f ⁻¹' (J : Set C.Ad)) from ⟨1,by
      change RestrictedProduct.mulSingle C.K v 1 ∈ J
      rw [RestrictedProduct.mulSingle_one]
      exact J.one_mem,rfl⟩)
  apply mem_of_superset ht
  rintro _ ⟨x,hx,rfl⟩
  exact hx

namespace Rep

lemma rotStep {y : C.H v} (hy : P.Step hc v U s d y) :
    (P.rotTop hc v U y⁻¹).val.val = Matrix.diagonal (fun i => (unitInc (V v) s).val ^ d i) := by
  have he : P.atV hc v y⁻¹ =
      Matrix.GeneralLinearGroup.map (TMA.coeV (V v)) (base (diagCo U s d)) := by
    rw [map_inv,hy,at_rational,diagCo_neg,map_inv,map_inv,inv_inv]
  rw [diagCo_base,diagCo_map] at he
  let z := ub (TMA.coeV (V v)) U
  let t := unitInc (V v) s
  change P.atV hc v y⁻¹ = diagCo z t d at he
  change (z⁻¹ * P.atV hc v y⁻¹ * z).val = _
  rw [he,diagCo,←mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right,PI.CQ.torus_val]
  simp only [ULevel.power,t,Units.val_zpow_eq_zpow_val]

include p in
lemma contract (hd : P.Dir U d) (h : P.Corresponds U d a b) (hs : (s⁻¹).val ∉ v.val)
    (T W : Set (C.H v)) (ht : IsCompact T) (hw : W ∈ 𝓝 1) :
    ∃ M : ℤ, ∀ d' : Fin m → ℤ, (∀ i j, d j < d i → M < d' i - d' j) →
      ∀ y, P.Step hc v U s d' y → ∀ x ∈ T,
        C.rad A b a (RestrictedProduct.mulSingle C.K v x) → y⁻¹ * x * y ∈ W := by
  rw [(P.rot_embed hc v U).isInducing.nhds_eq_comap 1,map_one,Filter.mem_comap] at hw
  obtain ⟨S,hS,hsw⟩ := hw
  let : IsDiscreteValuationRing v.val := v.property
  obtain ⟨M,hM⟩ := UniformRad.local_contraction d _ S (ht.image (P.rot_cont hc v U)) hS _
    (unitInc_tendsto v.val (V v) (hc.comap v) s hs)
  refine ⟨M,fun d' hg y hy x hx hx' => hsw ?_⟩
  change P.rotTop hc v U (y⁻¹ * x * y) ∈ S
  rw [map_mul,map_mul]
  have he := hM d' (fun i j hij => (hg i j hij).le) _ (P.rotStep hc v hy) _
    (Set.mem_image_of_mem _ hx) (P.radical_high hc v p hd h x hx')
  rwa [←map_inv,inv_inv] at he

end Rep

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open TMA EnvB Field
variable {m : ℕ} {E D : Type} [Field E] [Field D]

variable (P : Rep A m) (e : TMA.B F →+* E)

open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open Matrix.GeneralLinearGroup
open InnerTransport.Pure.Reduction
variable (hc : Valid A C) (v : Place F) {H : GroupModel F m}

variable (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]

open InnerTransport.Pure
variable {U : GM m F} {d d' : Fin m → ℤ} {s : Fˣ}

variable {a : A.G} {b : Lattice r}

namespace Rep

lemma step_unj (h : P.Corresponds U d a b) {y : C.H v} (hy : P.Step hc v U s d y) :
    C.unj v y⁻¹ = Matrix.GeneralLinearGroup.map (TMA.coeV (V v))
      (diagCo a.val (Units.map (algebraMap F (B F)) s) (grade A.w b)) := by
  have he : P.atV hc v y⁻¹ =
      Matrix.GeneralLinearGroup.map (TMA.coeV (V v)) (base (diagCo U s d)) := by
    rw [map_inv,hy,at_rational,diagCo_neg,map_inv,map_inv,inv_inv]
  apply Units.ext
  rw [←P.dec_atV hc v,he,diagCo_base]
  change P.dec.run _ ((TMA.coeV (V v)).mapMatrix _) = _
  rw [Arr.natural,h]
  rfl

include P in
lemma central_diag (hp : Pinned A u τ L) (hz : ∀ q ∈ A.D, SatakeData.pairing q.1 b = 0)
    (t : (B F)ˣ) (x : GM n E) (hx : ICv.good A.S x) :
    x * Matrix.GeneralLinearGroup.map e (diagCo a.val t (grade A.w b)) =
      Matrix.GeneralLinearGroup.map e (diagCo a.val t (grade A.w b)) * x := by
  let g := Matrix.GeneralLinearGroup.map e a.val
  let z := g⁻¹ * x * g
  let T := P.ambient e
  have hg : g ∈ T := (P.mem_ambient e _).mpr (ICv.go e ((P.equations _).mp a.property))
  have hz' : ICv.good A.S z := (P.mem_ambient e _).mp
    (T.mul_mem (T.mul_mem (T.inv_mem hg) ((P.mem_ambient e _).mpr hx)) hg)
  let q := torus (ULevel.power (Units.map e.toMonoidHom t) (grade A.w b))
  have hq : z * q = q * z := by
    apply Units.ext
    change z.val * q.val = q.val * z.val
    unfold q
    rw [PI.CQ.torus_val]
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases he : grade A.w b i = grade A.w b j
    · unfold ULevel.power
      rw [he,mul_comm]
    rw [USieg.central_entries P.equations hp.modelG _ hz e hz' i j he,zero_mul,mul_zero]
  rw [diagCo_map]
  change x * (g * q * g⁻¹) = g * q * g⁻¹ * x
  have he := congrArg (fun z => g * z * g⁻¹) hq
  dsimp only [z] at he
  simpa only [←mul_assoc,mul_inv_cancel_left,mul_inv_cancel_right,inv_mul_cancel_right,
    mul_inv_cancel,one_mul,mul_one] using he

lemma step_proper (hp : Pinned A u τ L) (h : P.Corresponds U d a b) {y : C.H v}
    (hy : P.Step hc v U s d y) (hn : y ∉ Subgroup.center (C.H v)) :
    ∃ q ∈ A.D, SatakeData.pairing q.1 b ≠ 0 := by
  by_contra! hz
  apply hn
  apply (Subgroup.center (C.H v)).inv_mem_iff.mp
  rw [Subgroup.mem_center_iff]
  intro x
  apply C.unj_inj
  rw [map_mul,map_mul,P.step_unj hc v h hy]
  exact P.central_diag _ hp hz _ _ (hc.unj_good P v x).1

end Rep

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open scoped Classical
variable {V : Type} {m : ℕ}

def Tame (p : V → ℤ) (T : Set V) :=
  (∀ x ∈ T, {y ∈ T | p x < p y}.Finite) ∨ (∀ b : ℤ, {y ∈ T | p y ≤ b}.Finite)

theorem Tame.subset {p : V → ℤ} {T S : Set V} (h : Tame p S) (hT : T ⊆ S) : Tame p T := by
  rcases h with h|h
  · exact Or.inl fun x hx => (h x (hT hx)).subset (fun _ hy => ⟨hT hy.1,hy.2⟩)
  · exact Or.inr fun b => (h b).subset (fun _ hy => ⟨hT hy.1,hy.2⟩)

theorem thin_one (p : V → ℤ) (S : Set V) (hS : S.Infinite) :
    ∃ T ⊆ S, T.Infinite ∧ Tame p T := by
  by_cases hr : ∀ b, {y ∈ S | p y ≤ b}.Finite
  · exact ⟨S,Set.Subset.rfl,hS,Or.inr hr⟩
  push Not at hr
  obtain ⟨b,hb⟩ := hr
  by_cases h : ∀ c, {y ∈ S | p y = c}.Finite
  · refine ⟨{y ∈ S | p y ≤ b},fun _ hy => hy.1,hb,Or.inl ?_⟩
    intro x _
    exact ((Set.finite_Icc (p x) b).biUnion (fun c _ => h c)).subset fun y hy =>
      Set.mem_biUnion ⟨hy.2.le,hy.1.2⟩ ⟨hy.1.1,rfl⟩
  push Not at h
  obtain ⟨c,hc⟩ := h
  refine ⟨{y ∈ S | p y = c},fun _ hy => hy.1,hc,Or.inl ?_⟩
  intro x hx
  refine Set.finite_empty.subset (fun y hy => ?_)
  exact False.elim (hy.2.ne (hx.2.trans hy.1.2.symm))

theorem thin_set (P : Set (V → ℤ)) (hP : P.Finite) (S : Set V) (hS : S.Infinite) :
    ∃ T ⊆ S, T.Infinite ∧ ∀ p ∈ P, Tame p T := by
  induction P, hP using Set.Finite.induction_on with
  | empty => exact ⟨S,Set.Subset.rfl,hS,by simp⟩
  | @insert p P _ _ ih =>
    obtain ⟨T,ht,hi,h⟩ := ih
    obtain ⟨U,hu,hj,hm⟩ := thin_one p T hi
    refine ⟨U,hu.trans ht,hj,fun q hq => ?_⟩
    rcases Set.mem_insert_iff.mp hq with rfl|hq
    · exact hm
    · exact (h q hq).subset hu

theorem divergent_pair (S : Set V) (hS : S.Infinite) (D : V → Fin m → ℤ) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∀ M : ℤ, ∃ z ∈ S, ∀ i j,
      (D x - D y) j < (D x - D y) i → M < D z i - D z j := by
  let f := fun p : Fin m × Fin m => fun x => D x p.1 - D x p.2
  let P := Set.range f
  have hP := Set.finite_range f
  obtain ⟨T,hT,hi,ht⟩ := thin_set P hP S hS
  obtain ⟨x,hx⟩ := hi.nonempty
  let B := {p ∈ P | ∀ z ∈ T, {y ∈ T | p z < p y}.Finite}
  have bFin : B.Finite := hP.subset fun _ h => h.1
  obtain ⟨y,hy,hy'⟩ := ((hi.sdiff (Set.finite_singleton x)).sdiff
    (bFin.biUnion (fun _ hp => hp.2 x hx))).nonempty
  refine ⟨y,hT hy.1,x,hT hx,hy.2,fun M => ?_⟩
  let A := {p ∈ P | p x < p y}
  have aFin : A.Finite := hP.subset fun _ h => h.1
  have hh : ∀ p ∈ A, {z ∈ T | p z ≤ M}.Finite := by
    intro p hp
    rcases ht p hp.1 with h|h
    · exact False.elim (hy' (Set.mem_biUnion (show p ∈ B from ⟨hp.1,h⟩) ⟨hy.1,hp.2⟩))
    · exact h _
  obtain ⟨z,hz,hz'⟩ := (hi.sdiff (aFin.biUnion hh)).nonempty
  refine ⟨z,hT hz,fun i j hij => ?_⟩
  have h : f (i,j) ∈ A := by
    refine ⟨Set.mem_range_self _,?_⟩
    simp only [f,Pi.sub_apply] at hij ⊢
    omega
  exact lt_of_not_ge fun he => hz' (Set.mem_biUnion h ⟨hz,he⟩)

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open TMA EnvB Field
variable {m : ℕ} {E D : Type} [Field E] [Field D]

variable (P : Rep A m) (e : TMA.B F →+* E)

open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open Matrix.GeneralLinearGroup
open InnerTransport.Pure.Reduction
variable (hc : Valid A C) (v : Place F) {H : GroupModel F m}

variable (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]

open InnerTransport.Pure
variable {U : GM m F} {d d' : Fin m → ℤ} {s : Fˣ}

variable {a : A.G} {b : Lattice r}

variable {J : Subgroup C.Ad} {f : C.Ad → ℂ}

structure Test (A : Data F n r) (J : Subgroup C.Ad) (f : C.Ad → ℂ) : Prop where
  left : ∀ q, C.rat A q → ∀ x, f (q * x) = f x
  right : ∀ j ∈ J, tr j f = f
  cusp : C.cusp A f

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1500000 in
lemma Test.on_orbit (hf : Test (C:=C) A J f) (q x j : C.Ad) (hq : C.rat A q) (hj : j ∈ J) :
    f (q * x * j) = f x :=
  (congrFun (hf.right j hj) (q*x)).trans (hf.left q hq x)

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1500000 in
lemma Sites.rad_trivial (b : Lattice r) (a : A.G) : C.rad A b a 1 := by
  intro v
  dsimp only
  let g := C.j v * Matrix.GeneralLinearGroup.map (TMA.coeV (V v)) a.val
  intro i j _
  change (g.inv * 1 * g.val) i j = _
  rw [mul_one,g.inv_val]

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1500000 in
lemma Test.zero (hf : Test (C:=C) A J f)
    (hb : ∃ q ∈ A.D, SatakeData.pairing q.1 b ≠ 0) (ha : DualSupport.sep a.val.val)
    (hd : ∀ t, A.ds (A.ch b a t)) (x : C.Ad)
    (hinv : ∀ z, C.rad A b a z → ∃ q, C.rat A q ∧ ∃ j ∈ J, z * x = q * x * j) :
    f x = 0 := by
  obtain ⟨R,hR,hr,hs⟩ := hf.cusp b hb a ha hd x
  have h := hs 1 (C.rad_trivial b a)
  have he : (∑ y ∈ R, f (y * 1 * x)) = ∑ _ ∈ R, f x := by
    apply Finset.sum_congr rfl
    intro y hy
    obtain ⟨q,hq,j,hj,h⟩ := hinv y (hr y hy)
    rw [mul_one,h,hf.on_orbit q x j hq hj]
  rw [he,Finset.sum_const,nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hR.card_pos.ne')

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1500000 in
lemma Sites.single_comm_at {x : C.Ad} (hx : x v = 1) (y : C.H v) :
    x * RestrictedProduct.mulSingle C.K v y = RestrictedProduct.mulSingle C.K v y * x := by
  apply RestrictedProduct.ext
  intro w
  change x w * RestrictedProduct.mulSingle C.K v y w =
    RestrictedProduct.mulSingle C.K v y w * x w
  by_cases h : w = v
  · subst w
    rw [hx,one_mul,mul_one]
  rw [RestrictedProduct.mulSingle_eq_of_ne C.K _ h,mul_one,one_mul]

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1500000 in
lemma Sites.single_push (t y : C.H v) :
    RestrictedProduct.mulSingle C.K v t * RestrictedProduct.mulSingle C.K v (t⁻¹ * y * t) =
      RestrictedProduct.mulSingle C.K v y * RestrictedProduct.mulSingle C.K v t := by
  rw [←RestrictedProduct.mulSingle_mul,←RestrictedProduct.mulSingle_mul,←mul_assoc,
    mul_inv_cancel_left]

namespace Rep

include p in
set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 1500000 in
theorem vanish (hp : Pinned A u τ L) (hR : BoundedRad A C)
    (hs : (s⁻¹).val ∉ v.val) (ho : IsOpen (J : Set C.Ad)) (z : C.Ad)
    (hd : P.Dir U d) (hn : ∃ y, P.Step hc v U s d y ∧ y ∉ Subgroup.center (C.H v)) :
    ∃ M : ℤ, ∀ d' : Fin m → ℤ, (∀ i j, d j < d i → M < d' i - d' j) →
      ∀ t, P.Step hc v U s d' t → ∀ f : C.Ad → ℂ, Test (C:=C) A J f →
        f (RestrictedProduct.mulSingle C.K v t * z) = 0 := by
  let : Fact (∀ w, IsOpen (C.K w : Set (C.H w))) := ⟨fun w => (hc.topology p hp w).2.1⟩
  let : IsTopologicalGroup C.Ad := RestrictedProduct.isTopologicalGroup _ (B := C.K)
  obtain ⟨y,hy,hn⟩ := hn
  obtain ⟨b,a,ha,h⟩ := P.conjugate p hp hd
  have hb := P.step_proper hc v hp h hy hn
  let W := J.comap (MulAut.conj z⁻¹).toMonoidHom
  have hw : IsOpen (W : Set C.Ad) :=
    ho.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨T,hT,he⟩ := hR b hb a ha h.ds v W hw
  obtain ⟨M,hM⟩ := P.contract hc v p hd h hs T _ hT
    (Sites.single_nhds v (hc.topology p hp v).2.1 hw)
  refine ⟨M,fun d' hg t ht f hf => hf.zero hb ha h.ds _ ?_⟩
  intro x hx
  obtain ⟨q,hq,r,hr,hr',j,hj,hj',rfl⟩ := he x hx
  let u := RestrictedProduct.mulSingle C.K v (t⁻¹*r*t)
  have hu : u ∈ W := hM d' hg t ht r hr hr'
  refine ⟨q,hq,z⁻¹ * (u*j) * z,?_,?_⟩
  · have h' : MulAut.conj z⁻¹ (u*j) ∈ J := W.mul_mem hu hj
    rwa [MulAut.conj_apply,inv_inv] at h'
  have hu' := Sites.single_push (C:=C) v t r
  let t' := RestrictedProduct.mulSingle C.K v t
  let r' := RestrictedProduct.mulSingle C.K v r
  change t' * u = r' * t' at hu'
  change q * r' * j * (t' * z) = q * (t' * z) * (z⁻¹ * (u*j) * z)
  have hj'' : j * t' = t' * j := Sites.single_comm_at v hj' _
  simp only [←mul_assoc,mul_inv_cancel_right]
  rw [mul_assoc (q*r') j t',hj'',←mul_assoc,mul_assoc q r' t',←hu']
  simp only [mul_assoc]

end Rep

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open TMA EnvB Field
variable {m : ℕ} {E D : Type} [Field E] [Field D]

variable (P : Rep A m) (e : TMA.B F →+* E)

open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open Matrix.GeneralLinearGroup
open InnerTransport.Pure.Reduction
variable (hc : Valid A C) (v : Place F) {H : GroupModel F m}

variable (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]

open InnerTransport.Pure
variable {U : GM m F} {d d' : Fin m → ℤ} {s : Fˣ}

variable {a : A.G} {b : Lattice r}

variable {J : Subgroup C.Ad}
namespace Rep

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 180000 in
def Live (U : GM m F) (s : Fˣ) (J : Subgroup C.Ad) (z : C.Ad) (y : C.H v)
    (d : Fin m → ℤ) : Prop :=
  P.Dir U d ∧ P.Step hc v U s d y ∧ ∃ f : C.Ad → ℂ, Test (C:=C) A J f ∧
    f (RestrictedProduct.mulSingle C.K v y * z) ≠ 0

include p in
set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma live_finite {I : Type} (hp : Pinned A u τ L) (hR : BoundedRad A C)
    (hs : (s⁻¹).val ∉ v.val) (ho : IsOpen (J : Set C.Ad)) (z : C.Ad)
    (y : I → C.H v) (d : I → Fin m → ℤ) (hd : ∀ i, P.Live hc v U s J z (y i) (d i))
    (hi : ∀ i j, i ≠ j → y i * (y j)⁻¹ ∉ Subgroup.center (C.H v)) :
    Finite I := by
  by_contra! hinf
  obtain ⟨i,_,j,_,hij,he⟩ := divergent_pair Set.univ (Set.infinite_univ (α:=I)) d
  have hdir := (hd i).1.sub (hd j).1
  have hstep := (hd i).2.1.sub (hd j).2.1
  obtain ⟨M,hM⟩ := P.vanish hc v p hp hR hs ho z hdir ⟨_,hstep,hi i j hij⟩
  obtain ⟨k,_,hk⟩ := he M
  obtain ⟨f,hf,hn⟩ := (hd k).2.2
  exact hn (hM (d k) hk _ (hd k).2.1 f hf)

include p in
set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma live_reps (hp : Pinned A u τ L) (hR : BoundedRad A C)
    (hs : (s⁻¹).val ∉ v.val) (ho : IsOpen (J : Set C.Ad)) (U : GM m F) (z : C.Ad) :
    ∃ T : Set (C.H v), T.Finite ∧ ∀ y, ∀ d, P.Live hc v U s J z y d →
      ∃ c ∈ Subgroup.center (C.H v), ∃ u ∈ T, y = c * u := by
  let Z := Subgroup.center (C.H v)
  let π := QuotientGroup.mk' Z
  let I := {i | ∃ y d, P.Live hc v U s J z y d ∧ π y = i}
  choose y d hd he using fun i : I => i.property
  have hi (i j : I) (h : i ≠ j) : y i * (y j)⁻¹ ∉ Z := by
    intro h'
    apply h
    apply Subtype.ext
    rw [←he,←he]
    exact (QuotientGroup.eq_iff_div_mem (N:=Z)).mpr (by rwa [div_eq_mul_inv])
  have : Finite I := P.live_finite hc v p hp hR hs ho z y d hd hi
  refine ⟨Set.range y,Set.finite_range _,fun x d hx => ?_⟩
  let i : I := ⟨π x,x,d,hx,rfl⟩
  exact ⟨x / y i,(QuotientGroup.eq_iff_div_mem (N:=Z)).mp (he i).symm,
    y i,Set.mem_range_self _,(div_mul_cancel _ _).symm⟩

include p hc in
set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 180000 in
theorem small (hF : P.Form H) (hp : Pinned A u τ L) (hR : BoundedRad A C) :
    SmallModCenter A C := by
  intro v J ho
  obtain ⟨s,hs,B,hB,T,hT⟩ := P.cover hc v p hF hp J ho
  choose D hD hd using fun U z => P.live_reps hc v p hp hR hs ho U z
  let R := ⋃ U ∈ B, ⋃ z ∈ (T : Set C.Ad),
    (fun t => RestrictedProduct.mulSingle C.K v t * z) '' (D U z)
  have hr : R.Finite := hB.biUnion fun U _ =>
    T.finite_toSet.biUnion fun z _ => (hD U z).image _
  refine ⟨hr.toFinset,?_⟩
  intro f hl hj hcus x hx
  have hf : Test (C:=C) A J f := ⟨hl,hj,hcus⟩
  obtain ⟨q,hq,U,hU,d,hdir,y,hy,z,hz,j,hj',rfl⟩ := hT x
  have he : f (RestrictedProduct.mulSingle C.K v y * z) ≠ 0 := by
    rw [mul_assoc q _ z,hf.on_orbit _ _ _ hq hj'] at hx
    exact hx
  obtain ⟨c,hc,u,hu,rfl⟩ := hd U z y d ⟨hdir,hy,f,hf,he⟩
  refine ⟨q,hq,c,hc,RestrictedProduct.mulSingle C.K v u * z,hr.mem_toFinset.mpr ?_,j,hj',?_⟩
  · exact Set.mem_biUnion hU (Set.mem_biUnion hz (Set.mem_image_of_mem _ hu))
  rw [RestrictedProduct.mulSingle_mul]
  simp only [mul_assoc]

end Rep

set_option synthInstance.maxHeartbeats 160000 in
include p hc in
set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 180000 in
theorem smallModCenter (hp : Pinned A u τ L) (hR : BoundedRad A C) : SmallModCenter A C := by
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p
    (Fact.out : p.Prime).ne_zero
  obtain ⟨m,_,⟨P⟩⟩ := hp.rep p
  obtain ⟨H,hF⟩ := P.form p
  exact P.small hc p hF hp hR

end
end DualSupport
end
