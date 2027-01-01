import Part04

section SourceAdjointShiftGroup
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} {C : PinnedAction D} (A : CompactPin C)

theorem isometry_shift {P y g : GLPoints m ℂ}
    (h : g ∈ isometries (changeGram P y).val) :
    y * g * y⁻¹ ∈ isometries P.val := by
  change star g.val * (star y.val * P.val * y.val) * g.val = star y.val * P.val * y.val at h
  change star (y.val * g.val * (y⁻¹).val) * P.val * (y.val * g.val * (y⁻¹).val) = P.val
  calc
    _ = star (y⁻¹).val * (star g.val * (star y.val * P.val * y.val) * g.val) * (y⁻¹).val := by
      simp only [star_mul,mul_assoc]
    _ = _ := by
      rw [h,← mul_assoc,← mul_assoc,← star_mul,Units.mul_inv,star_one,one_mul,
        mul_assoc,Units.mul_inv,mul_one]

def CompactPin.K := neutral B ⊓ isometries A.P.val

theorem CompactPin.sub : A.K ≤ neutral B := inf_le_left

theorem CompactPin.bound : ∃ R : ℝ, ∀ g ∈ A.K, ∀ i j, ‖g.val i j‖ ≤ R := by
  obtain ⟨P,hp⟩ := gram_basis A.positive
  exact conjugated_bound P _ (fun g h => preserves_of_gram P g hp h.2)

theorem CompactPin.shift_mem (L : Subgroup (GLPoints m ℂ))
    (ht : D.target.t.range ≤ L) (hk : A.K ≤ L) (t : SplitPoints r ℂ) (g : GLPoints m ℂ)
    (hg : g ∈ neutral B) (h : g ∈ isometries (changeGram A.P (D.target.t t)).val) :
    g ∈ L := by
  let y := D.target.t t
  have hy : y ∈ neutral B := D.target.inside ⟨t,rfl⟩
  have hl : y ∈ L := ht ⟨t,rfl⟩
  have he : y*g*y⁻¹ ∈ L :=
    hk ⟨(neutral B).mul_mem ((neutral B).mul_mem hy hg) ((neutral B).inv_mem hy),isometry_shift h⟩
  simpa only [mul_assoc,inv_mul_cancel,one_mul,mul_one,inv_mul_cancel_left] using
    L.mul_mem (L.inv_mem hl) (L.mul_mem he hl)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointShiftGroup


section SourceAdjointBoth
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} {C : PinnedAction D} (A : CompactPin C)

theorem CompactPin.both (hp : PositiveCoefficient) (L : Subgroup (GLPoints m ℂ))
    (ht : D.target.t.range ≤ L) (hk : A.K ≤ L) (b : SimpleIndex D) :
    C.pin b.val 1 ∈ L ∧ adjRoot A.P (C.pin b.val) 1 ∈ L := by
  obtain ⟨t,φ,hu,hv⟩ := A.integrate hp b
  let P := changeGram A.P (D.target.t t)
  have h := pinned_positive (C := C) b
  have k := A.shift_lower b t
  have hm := pair_range φ hu hv (neutral B) h.2.2.2.1 k.2.2.2.1
  have he : adjointAt φ P.val (elementary 1) := by
    unfold adjointAt
    rw [show dagger (elementary 1) = negative 1 by
      simpa only [negative,star_one] using dagger_elementary 1,hu,hv]
    simpa only [star_one] using adjRoot_eq P (C.pin b.val) 1
  have hr : polynomialRoots φ := by
    apply polynomial_opposite
    simp_rw [hu]
    exact h.2.2.2.2.1
  have hall : L.comap φ = ⊤ := by
    apply Conjectures.GeneralizedRamanujan.UnitaryDiagonalGeneration
    · intro g hg
      apply A.shift_mem L ht hk t _ (hm ⟨g,rfl⟩)
      exact gram_invariant _ (shifted_positive _ _ A.positive).isHermitian
        (adjoint_one φ hr he) g hg
    · exact fun g h₀ h₁ => ht (pair_diagonal φ hu hv h k g h₀ h₁)
  have hl (g : RankOne) : φ g ∈ L := by
    change g ∈ L.comap φ
    rw [hall]
    trivial
  refine ⟨hu 1 ▸ hl (elementary 1),?_⟩
  have hx := hl (negative 1)
  rw [hv,adjRoot_shift A.P h A.torus] at hx
  exact root_line (A.lower b) (fun s => ht ⟨_,rfl⟩) ⟨_,by
    exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (star_ne_zero.mpr (Units.ne_zero _))) one_ne_zero,hx⟩ 1

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointBoth


section SourceAdjointSeparateData
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} {C : PinnedAction D} (A : CompactPin C)

theorem CompactPin.full (hp : PositiveCoefficient) (L : Subgroup (GLPoints m ℂ))
    (ht : D.target.t.range ≤ L) (hk : A.K ≤ L) : neutral B ≤ L :=
  A.generate L ht (fun b => (A.both hp L ht hk b).1) (fun b => (A.both hp L ht hk b).2)

def CompactPin.data (hp : PositiveCoefficient) : CompactData D := by
  letI : CompactSpace A.K.topologicalClosure :=
    compact_bound A.K A.bound.choose A.bound.choose_spec
  let u := closureMap D A.sub
  have hc : A.K ≤ (compactHom (B := B) u).range := closure_range D A.sub
  apply CompactData.ofRotations D u (closure_continuous D A.sub)
    (fun i => hc ⟨D.target.inside ⟨_,rfl⟩,A.torus i⟩)
  intro b v _ hv
  refine ⟨1,one_ne_zero,A.full hp (withTorus D u) ?_ ?_ ?_⟩
  · exact fun _ h => Subgroup.subset_closure (Or.inr h)
  · exact fun _ h => Subgroup.subset_closure (Or.inl (hc h))
  · exact hv.elim (fun hu => hu.2.2.2.1 1) (fun hu => hu.2.2.2.1 1)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointSeparateData


section SourceAdjointCommunity
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} {C : PinnedAction D} (A : CompactPin C)

def CompactPin.simultaneous (hi : IndependentSimple D) : TangentForm C :=
  A.form Conjectures.GeneralizedRamanujan.AdjointBracketPositive
    Conjectures.GeneralizedRamanujan.WeightNormPrescription hi

def CompactPin.compactData : CompactData D :=
  A.data Conjectures.GeneralizedRamanujan.AdjointBracketPositive

include A in
theorem CompactPin.split (d : ℕ) : SplitFiniteTranslations B.G B.J d :=
  A.compactData.generating.split A.hgen d

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointCommunity


section SourceAdjointBigCell
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D) (P : GLPoints m ℂ)

def bigCell : Set (GLPoints m ℂ) :=
  {x | ∃ a ∈ pinUpper C, ∃ t, ∃ b ∈ pinUpper C, x = gramAdj P a * D.target.t t * b}

structure OpenPin (C : PinnedAction D) where
  P : GLPoints m ℂ
  positive : P.val.PosDef
  torus : ∀ i : Fin r, D.target.t (Pi.mulSingle i rotation) ∈ isometries P.val
  inside : ∀ b : SimpleIndex D, adjRoot P (C.pin b.val) 1 ∈ neutral B
  cell : ∃ p : Reg m ℂ, (∃ y ∈ neutral B, MvPolynomial.eval (entriesInv y) p ≠ 0) ∧
    ∀ x ∈ neutral B, MvPolynomial.eval (entriesInv x) p ≠ 0 → x ∈ bigCell C P

variable {C} (A : OpenPin C)

def OpenPin.compactPin : CompactPin C where
  P := A.P
  positive := A.positive
  torus := A.torus
  inside := A.inside
  generate := by
    intro L ht hu hv
    obtain ⟨p,hp,h⟩ := A.cell
    apply generate_of_open D.red.2.1 p hp
    intro x hx ex
    obtain ⟨a,ha,t,b,hb,rfl⟩ := h x hx ex
    exact L.mul_mem (L.mul_mem (adjoint_in C A.P A.torus L ht hv a ha) (ht ⟨t,rfl⟩))
      (upper_in C L ht hu hb)

include A in
theorem OpenPin.split (d : ℕ) : SplitFiniteTranslations B.G B.J d :=
  A.compactPin.split d

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointBigCell


section SourceTorusCoefficients
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} (T : TorusChart r J)

structure TorusCoefficients (T : TorusChart r J) where
  support : Finset (Weight r)
  coeff : Weight r → Square m
  expand : ∀ t i j, (T.t t).val i j =
    ∑ a ∈ support, coeff a i j * weightCharacter ℂ a t

def torusCoefficients : TorusCoefficients T := by
  classical
  let I (i j : Fin m) := (T.regular i j).choose
  let c (i j : Fin m) := (T.regular i j).choose_spec.choose
  let S := Finset.univ.biUnion (fun i => Finset.univ.biUnion (I i))
  refine ⟨S,fun a => Matrix.of fun i j => if a ∈ I i j then c i j a else 0,?_⟩
  intro t i j
  have e := (T.regular i j).choose_spec.choose_spec t
  change (T.t t).val i j = ∑ a ∈ I i j, c i j a * weightCharacter ℂ a t at e
  rw [e]
  have hs : I i j ⊆ S := by
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_univ _,ha⟩⟩
  simp only [Matrix.of_apply,ite_mul,zero_mul,← Finset.sum_filter]
  rw [show S.filter (fun a => a ∈ I i j) = I i j from Finset.ext fun a =>
    Finset.mem_filter.trans ⟨And.right,fun h => ⟨hs h,h⟩⟩]

theorem character_injective : Function.Injective (weightCharacter (r := r) ℂ) := by
  intro a b e
  funext i
  apply rotation_injective
  apply Units.ext
  have he := DFunLike.congr_fun e (lattice rotation (Multiplicative.ofAdd (Pi.single i (1 : ℤ))))
  simpa [weightCharacter,wtEval,lattice,Pi.single_apply,apply_ite] using he

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTorusCoefficients


section SourceTorusEigen
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

variable (A : TorusCoefficients T)

theorem TorusCoefficients.eigen (t : SplitPoints r ℂ) (i j : Fin m)
    (a : Weight r) (ha : a ∈ A.support) :
    (A.coeff a * (T.t t).val) i j = A.coeff a i j * weightCharacter ℂ a t := by
  let f := fun b : Weight r => (A.coeff b * (T.t t).val) i j -
    A.coeff b i j * weightCharacter ℂ b t
  have hi := (linearIndependent_monoidHom (SplitPoints r ℂ) ℂ).comp _
    (character_injective (r := r))
  apply sub_eq_zero.mp
  refine linearIndependent_iff'.mp hi A.support f ?_ a ha
  funext s
  simp only [Finset.sum_apply,Function.comp_apply,Pi.smul_apply,smul_eq_mul,
    Pi.zero_apply,f,sub_mul,Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  calc
    _ = (T.t s * T.t t).val i j := by
      simp only [Units.val_mul,Matrix.mul_apply,A.expand s,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by rw [← map_mul,mul_comm s t,A.expand]; simp only [map_mul,mul_assoc]

theorem TorusCoefficients.total (i j : Fin m) :
    ∑ a ∈ A.support, A.coeff a i j = (1 : Square m) i j := by
  simpa using (A.expand 1 i j).symm

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTorusEigen


section SourceReflectedRootLine
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Polynomial
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b a : Weight r} {u : ℂ → GLPoints m ℂ}

theorem reflected_weight (h : pairing b a = 2) (t : SplitPoints r ℂ) :
    wtEval b (t * coEval a (wtEval b t)⁻¹) = wtEval (-b) t := by
  have e : ∀ x y : SplitPoints r ℂ, wtEval b (x*y) = wtEval b x * wtEval b y := by
    intros
    simp only [wtEval,Pi.mul_apply,mul_zpow,Finset.prod_mul_distrib]
  rw [e,eval_pair,h,show wtEval (-b) t = (wtEval b t)⁻¹ by simp [wtEval]]
  group

def reflectedLine (g : GLPoints m ℂ) (u : ℂ → GLPoints m ℂ) (z : ℂ) := g⁻¹ * u z * g

theorem reflected_polynomial (hu : RootMap T J b u) (g : GLPoints m ℂ) (i j : Fin m) :
    ∃ p : ℂ[X], ∀ z, (reflectedLine g u z).val i j = p.eval z := by
  choose p hp using hu.2.2.2.2.1
  refine ⟨∑ l, (∑ k, C ((g⁻¹).val i k) * p k l) * C (g.val l j),?_⟩
  intro z
  simp only [reflectedLine,Units.val_mul,Matrix.mul_apply,hp,eval_finsetSum,eval_mul,eval_C]

theorem reflected_root (hu : RootMap T J b u) (hc : CorootOf T b a) :
    ∃ g ∈ J, RootMap T J (-b) (reflectedLine g u) := by
  obtain ⟨h,g,hg,he⟩ := hc
  refine ⟨g,hg,neg_ne_zero.mpr hu.1,?_,?_,?_,reflected_polynomial hu g,?_,?_⟩
  · simp [reflectedLine,hu.2.1]
  · intro x y
    unfold reflectedLine
    rw [hu.2.2.1]
    group
  · exact fun x => J.mul_mem (J.mul_mem (J.inv_mem hg) (hu.2.2.2.1 x)) hg
  · obtain ⟨p,hp⟩ := hu.2.2.2.2.2.1
    refine ⟨MvPolynomial.bind₁ (readConjugate g⁻¹) p,?_⟩
    intro z
    rw [eval_conjugate,show (g⁻¹)⁻¹ * reflectedLine g u z * g⁻¹ = u z by
      unfold reflectedLine; group,hp]
  · intro t x
    unfold reflectedLine
    rw [← reflected_weight h,← hu.2.2.2.2.2.2,← he]
    group

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReflectedRootLine


section SourceOppositeGram
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

structure OppositeLines (D : BasedDual G B r) where
  v : SimpleIndex D → ℂ → GLPoints m ℂ
  root : ∀ b, RootMap D.target (neutral B) (-b.val) (v b)

def reflectedLines : OppositeLines D :=
  let h (b : SimpleIndex D) := reflected_root (pinned_positive (C := C) b)
    (D.hasDualCoroot b.val b.property).choose_spec
  ⟨fun b => reflectedLine (h b).choose (C.pin b.val),fun b => (h b).choose_spec.2⟩

variable (V : OppositeLines D) (P : GLPoints m ℂ) (c : SimpleIndex D → ℂˣ)

def GramEquations : Prop :=
  (∀ i : Fin r, D.target.t (Pi.mulSingle i rotation) ∈ isometries P.val) ∧
  ∀ b : SimpleIndex D, star (C.pin b.val 1).val * P.val = P.val * (V.v b (c b)).val

theorem gram_line_one (h : GramEquations C V P c) (b : SimpleIndex D) :
    adjRoot P (C.pin b.val) 1 = V.v b (c b) := by
  have e := adjRoot_eq P (C.pin b.val) 1
  rw [star_one,h.2 b] at e
  exact mul_left_cancel (a := P) (Units.ext e.symm)

theorem gram_line_all (h : GramEquations C V P c) (b : SimpleIndex D) (z : ℂ) :
    adjRoot P (C.pin b.val) z = V.v b (z * c b) := by
  have hv := V.root b
  have hu := pinned_positive (C := C) b
  by_cases hz : z = 0
  · simp [hz,adjRoot,hu.2.1,hv.2.1]
  obtain ⟨t,e⟩ := weight_onto hv.1 (Units.mk0 z hz)
  have k := adjRoot_weight P hu h.1 t 1
  rw [gram_line_one C V P c h,hv.2.2.2.2.2.2,e,Units.val_mk0,mul_one] at k
  exact k.symm

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceOppositeGram


section SourceOppositeRange
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

variable (V : OppositeLines D) (P : GLPoints m ℂ) (c : SimpleIndex D → ℂˣ)

def pinLower : Subgroup (GLPoints m ℂ) :=
  Subgroup.closure {x | ∃ (b : SimpleIndex D) (z : ℂ), V.v b z = x}

theorem gram_range (h : GramEquations C V P c) (x : GLPoints m ℂ) :
    x ∈ pinLower V ↔ ∃ a ∈ pinUpper C, gramAdj P a = x := by
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨b,z,rfl⟩ := hy
      let w := z / (c b : ℂ)
      refine ⟨C.pin b.val (star w),Subgroup.subset_closure ⟨b,star w,rfl⟩,?_⟩
      change adjRoot P (C.pin b.val) w = _
      rw [gram_line_all C V P c h,show w * (c b : ℂ) = z from div_mul_cancel₀ _ (c b).ne_zero]
    | one => exact ⟨1,(pinUpper C).one_mem,by simp [gramAdj]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a,ha,rfl⟩ := hx
      obtain ⟨b,hb,rfl⟩ := hy
      exact ⟨b*a,(pinUpper C).mul_mem hb ha,gramAdj_mul P b a⟩
    | inv x _ hx =>
      obtain ⟨a,ha,rfl⟩ := hx
      exact ⟨a⁻¹,(pinUpper C).inv_mem ha,gramAdj_inv P a⟩
  · rintro ⟨a,ha,rfl⟩
    induction ha using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨b,z,rfl⟩ := hy
      have e := gram_line_all C V P c h b (star z)
      unfold adjRoot at e
      rw [star_star] at e
      exact Subgroup.subset_closure ⟨b,_,e.symm⟩
    | one => simp [gramAdj]
    | mul x y _ _ hx hy => rw [gramAdj_mul]; exact (pinLower V).mul_mem hy hx
    | inv x _ hx => rw [gramAdj_inv]; exact (pinLower V).inv_mem hx

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceOppositeRange


section SourceOppositeCell
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

variable (V : OppositeLines D)

def RootCell : Prop :=
  ∃ p : Reg m ℂ, (∃ y ∈ neutral B, MvPolynomial.eval (entriesInv y) p ≠ 0) ∧
    ∀ x ∈ neutral B, MvPolynomial.eval (entriesInv x) p ≠ 0 →
      ∃ a ∈ pinLower V, ∃ t, ∃ b ∈ pinUpper C, x = a * D.target.t t * b

def rootOpenPin (P : GLPoints m ℂ) (c : SimpleIndex D → ℂˣ)
    (hp : P.val.PosDef) (h : GramEquations C V P c) (hc : RootCell C V) : OpenPin C where
  P := P
  positive := hp
  torus := h.1
  inside := fun b => by
    rw [gram_line_one C V P c h]
    exact (V.root b).2.2.2.1 _
  cell := by
    obtain ⟨p,hp',hf⟩ := hc
    refine ⟨p,hp',?_⟩
    intro x hx e
    obtain ⟨a,ha,t,b,hb,rfl⟩ := hf x hx e
    obtain ⟨y,hy,rfl⟩ := (gram_range C V P c h a).mp ha
    exact ⟨y,hy,t,b,hb,rfl⟩

theorem open_pin_iff_gram : Nonempty (OpenPin C) ↔
    ∃ W : OppositeLines D, RootCell C W ∧ ∃ P : GLPoints m ℂ, P.val.PosDef ∧
      ∃ c, GramEquations C W P c := by
  constructor
  · rintro ⟨A⟩
    let W : OppositeLines D := ⟨fun b => adjRoot A.P (C.pin b.val),
      fun b => adjRoot_map A.P (pinned_positive (C := C) b) A.torus (A.inside b)⟩
    have h : GramEquations C W A.P 1 := by
      refine ⟨A.torus,?_⟩
      intro b
      simpa only [star_one,Pi.one_apply,Units.val_one,W] using adjRoot_eq A.P (C.pin b.val) 1
    refine ⟨W,?_,A.P,A.positive,1,h⟩
    obtain ⟨p,hp,hc⟩ := A.cell
    refine ⟨p,hp,?_⟩
    intro x hx e
    obtain ⟨y,hy,t,b,hb,rfl⟩ := hc x hx e
    exact ⟨_,(gram_range C W A.P 1 h _).mpr ⟨y,hy,rfl⟩,t,b,hb,rfl⟩
  · rintro ⟨W,hc,P,hp,c,h⟩
    exact ⟨rootOpenPin C W P c hp h hc⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceOppositeCell


section SourcePhaseSeparation
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

def Phase (t : SplitPoints r ℂ) : Prop := ∀ a : Weight r, ‖(wtEval a t : ℂ)‖ = 1

theorem phase_sep (a b : Weight r) (h : a ≠ b) :
    ∃ t : SplitPoints r ℂ, Phase t ∧ star (wtEval a t : ℂ) * (wtEval b t : ℂ) = -1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (sub_ne_zero.mpr h.symm)
  change (b-a) i ≠ 0 at hi
  obtain ⟨u,hu⟩ := unit_power ((b-a) i) hi (-1)
  have hu' : ‖(u : ℂ)‖ = 1 := by
    have e : (u : ℂ) ^ ((b-a) i) = -1 := by
      simpa using congrArg (fun x : ℂˣ => (x : ℂ)) hu
    have e' := congrArg (fun x : ℂ => ‖x‖) e
    simp only [norm_zpow,norm_neg,norm_one] at e'
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Int.natAbs_pos.mpr hi).ne').mp
    rcases le_total ((b-a) i) 0 with l|l
    · rw [zpow_eq_inv_pow_natAbs _ l,inv_pow,inv_eq_one] at e'
      exact e'
    · rw [← zpow_natCast,Int.natCast_natAbs,abs_of_nonneg l,e']
  let t := lattice u (Multiplicative.ofAdd (Pi.single i (1 : ℤ)))
  have k (d : Weight r) : wtEval d t = u ^ d i := by
    simp [wtEval,t,lattice,Pi.single_apply,apply_ite]
  have p : Phase t := by
    intro d
    rw [k]
    simp [norm_zpow,hu']
  refine ⟨t,p,?_⟩
  rw [Complex.star_def,← Complex.inv_eq_conj (p a),k,k,mul_comm]
  rw [Pi.sub_apply,_root_.zpow_sub] at hu
  simpa using congrArg (fun x : ℂˣ => (x : ℂ)) hu

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePhaseSeparation


section SourcePhaseBlock
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

variable (A : TorusCoefficients T)

theorem TorusCoefficients.left_eigen (t : SplitPoints r ℂ) (i j : Fin m)
    (a : Weight r) (ha : a ∈ A.support) :
    ((T.t t).val * A.coeff a) i j = A.coeff a i j * weightCharacter ℂ a t := by
  let f := fun b : Weight r => ((T.t t).val * A.coeff b) i j -
    A.coeff b i j * weightCharacter ℂ b t
  have hi := (linearIndependent_monoidHom (SplitPoints r ℂ) ℂ).comp _
    (character_injective (r := r))
  apply sub_eq_zero.mp
  refine linearIndependent_iff'.mp hi A.support f ?_ a ha
  funext s
  simp only [Finset.sum_apply,Function.comp_apply,Pi.smul_apply,smul_eq_mul,
    Pi.zero_apply,f,sub_mul,Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  calc
    _ = (T.t t * T.t s).val i j := by
      simp only [Units.val_mul,Matrix.mul_apply,A.expand s,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by rw [← map_mul,A.expand]; simp only [map_mul,mul_assoc]


def blockForm (P X Y : Square m) := Xᴴ * P * Y

theorem TorusCoefficients.block_phase (P : Square m) (a b : ↥A.support) (t : SplitPoints r ℂ) :
    blockForm ((T.t t).valᴴ * P * (T.t t).val) (A.coeff a) (A.coeff b) =
      (star (wtEval a.val t : ℂ) * (wtEval b.val t : ℂ)) •
        blockForm P (A.coeff a) (A.coeff b) := by
  have e (w : ↥A.support) :
      (T.t t).val * A.coeff w = (wtEval w.val t : ℂ) • A.coeff w := by
    ext i j
    exact (A.left_eigen t i j w w.property).trans (mul_comm _ _)
  unfold blockForm
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← conjTranspose_mul,Matrix.mul_assoc _ (T.t t).val,
    e,e,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePhaseBlock


section SourcePhaseElimination
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

variable (A : TorusCoefficients T)

theorem TorusCoefficients.kill_blocks (S : Square m → Prop) (hs : ∃ P, S P)
    (hadd : ∀ P t, S P → Phase t → S (P + (T.t t).valᴴ * P * (T.t t).val))
    (I : Finset (↥A.support × ↥A.support)) :
    ∃ P, S P ∧ ∀ p ∈ I, p.1 ≠ p.2 → blockForm P (A.coeff p.1) (A.coeff p.2) = 0 := by
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨P,h⟩ := hs
    exact ⟨P,h,by simp⟩
  | @insert p I _ ih =>
    obtain ⟨P,hP,h⟩ := ih
    by_cases e : p.1 = p.2
    · refine ⟨P,hP,?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl|h'
      · exact fun hn => (hn e).elim
      · exact h q h'
    obtain ⟨t,ht,he⟩ := phase_sep p.1.val p.2.val (fun eq => e (Subtype.ext eq))
    refine ⟨_,hadd P t hP ht,?_⟩
    intro q hq hn
    have hsum (X Y M : Square m) : blockForm (P+M) X Y = blockForm P X Y + blockForm M X Y := by
      simp only [blockForm,Matrix.mul_add,Matrix.add_mul]
    rw [hsum,A.block_phase]
    rcases Finset.mem_insert.mp hq with rfl|h'
    · rw [he]; simp
    · simp [h q h' hn]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePhaseElimination


section SourcePhaseFixed
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

variable (A : TorusCoefficients T)

theorem TorusCoefficients.block_ext (P Q : Square m)
    (h : ∀ a b : ↥A.support, blockForm P (A.coeff a) (A.coeff b) =
      blockForm Q (A.coeff a) (A.coeff b)) : P = Q := by
  have e : (∑ a : ↥A.support, A.coeff a) = 1 := by
    ext i j
    rw [Matrix.sum_apply,← A.total,← Finset.sum_attach A.support]
    rfl
  calc
    P = (∑ a : ↥A.support, A.coeff a)ᴴ * P * (∑ a : ↥A.support, A.coeff a) := by rw [e]; simp
    _ = (∑ a : ↥A.support, A.coeff a)ᴴ * Q * (∑ a : ↥A.support, A.coeff a) := by
      rw [conjTranspose_sum,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => h a b
    _ = Q := by rw [e]; simp

theorem phase_fixed (T : TorusChart r J) (S : Square m → Prop) (hs : ∃ P, S P)
    (hadd : ∀ P t, S P → Phase t → S (P + (T.t t).valᴴ * P * (T.t t).val)) :
    ∃ P, S P ∧ ∀ t, Phase t → T.t t ∈ isometries P := by
  let A := torusCoefficients T
  obtain ⟨P,hP,h⟩ := A.kill_blocks S hs hadd Finset.univ
  refine ⟨P,hP,?_⟩
  intro t ht
  apply A.block_ext
  intro a b
  rw [star_eq_conjTranspose,A.block_phase]
  by_cases e : a = b
  · subst b
    rw [Complex.star_def,← Complex.inv_eq_conj (ht _),inv_mul_cancel₀ (wtEval a.val t).ne_zero,one_smul]
  · rw [h (a,b) (Finset.mem_univ _) e,smul_zero]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePhaseFixed


section SourcePhaseLine
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Polynomial
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b a : Weight r} {u : ℂ → GLPoints m ℂ}

variable {v : ℂ → GLPoints m ℂ} (H : Square m) (c : ℂ)

theorem line_natural (hu : RootMap T J b u) (hv : RootMap T J (-b) v)
    (he : star (u 1).val * H = H * (v c).val) (n : ℕ) :
    star (u n).val * H = H * (v ((n : ℂ)*c)).val := by
  induction n with
  | zero => simp [hu.2.1,hv.2.1]
  | succ n ih =>
    rw [Nat.cast_succ,hu.2.2.1,Units.val_mul,star_mul,mul_assoc,ih,← mul_assoc,he,
      add_mul,one_mul,add_comm ((n : ℂ)*c),hv.2.2.1,Units.val_mul,mul_assoc]

theorem line_extend (hu : RootMap T J b u) (hv : RootMap T J (-b) v)
    (he : star (u 1).val * H = H * (v c).val) (x : ℂ) :
    star (u x).val * H = H * (v (star x * c)).val := by
  choose p h using hu.2.2.2.2.1
  choose q k using hv.2.2.2.2.1
  apply Matrix.ext
  intro i j
  let f := ∑ l, (p l i).map (starRingEnd ℂ) * C (H l j)
  let g := ∑ l, C (H i l) * (q l j).comp (X * C c)
  have hf (z : ℂ) : (star (u z).val * H) i j = f.eval (star z) := by
    simp [f,Matrix.mul_apply,h,eval_finsetSum]
  have hg (z : ℂ) : (H * (v (z*c)).val) i j = g.eval z := by
    simp [g,Matrix.mul_apply,k,eval_finsetSum,eval_comp,mul_comm c z]
  have e : f = g := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
    rintro _ ⟨n,rfl⟩
    change f.eval (n : ℂ) = g.eval (n : ℂ)
    simpa only [hf,hg,star_natCast] using
      congrArg (fun M : Square m => M i j) (line_natural H c hu hv he n)
  rw [hf,hg,e]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePhaseLine


section SourcePhaseTransport
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Polynomial
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b a : Weight r} {u : ℂ → GLPoints m ℂ}

variable {v : ℂ → GLPoints m ℂ} (H : Square m) (c : ℂ)

theorem line_phase (hu : RootMap T J b u) (hv : RootMap T J (-b) v)
    (he : star (u 1).val * H = H * (v c).val) (t : SplitPoints r ℂ) (ht : Phase t) :
    star (u 1).val * ((T.t t).valᴴ * H * (T.t t).val) =
      ((T.t t).valᴴ * H * (T.t t).val) * (v c).val := by
  have k := hu.2.2.2.2.2.2 t 1
  rw [mul_one] at k
  have f : (T.t t).val * (u 1).val = (u (wtEval b t)).val * (T.t t).val :=
    congrArg Units.val (mul_inv_eq_iff_eq_mul.mp k)
  have g : (T.t t).val * (v c).val = (v ((wtEval (-b) t : ℂ)*c)).val * (T.t t).val :=
    congrArg Units.val (mul_inv_eq_iff_eq_mul.mp (hv.2.2.2.2.2.2 t c))
  have e := line_extend H c hu hv he (wtEval b t)
  rw [show star (wtEval b t : ℂ) = (wtEval (-b) t : ℂ) by
    rw [Complex.star_def,← Complex.inv_eq_conj (ht _)]
    simp [wtEval,Finset.prod_inv_distrib]] at e
  rw [← star_eq_conjTranspose,← mul_assoc,← mul_assoc,← star_mul,f,star_mul,
    mul_assoc _ (star _),e]
  simp only [mul_assoc,g]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePhaseTransport


section SourceRootMetric
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

variable (V : OppositeLines D) (c : SimpleIndex D → ℂˣ)

def RootMetric (H : Square m) : Prop :=
  H.PosDef ∧ ∀ b : SimpleIndex D, star (C.pin b.val 1).val * H = H * (V.v b (c b)).val

theorem root_metric_average (H : Square m) (h : RootMetric C V c H) :
    ∃ P : GLPoints m ℂ, P.val.PosDef ∧ GramEquations C V P c := by
  have hadd (Q : Square m) (t : SplitPoints r ℂ) (hq : RootMetric C V c Q) (ht : Phase t) :
      RootMetric C V c (Q + (D.target.t t).valᴴ * Q * (D.target.t t).val) := by
    constructor
    · apply hq.1.add
      apply hq.1.conjTranspose_mul_mul_same
      intro x y e
      simpa [Matrix.mulVec_mulVec] using congrArg (fun z => ((D.target.t t)⁻¹).val *ᵥ z) e
    · intro b
      rw [Matrix.mul_add,Matrix.add_mul,hq.2 b,
        line_phase Q (c b) (pinned_positive (C := C) b) (V.root b) (hq.2 b) t ht]
  obtain ⟨Q,hq,ht⟩ := phase_fixed D.target (RootMetric C V c) ⟨H,h⟩ hadd
  obtain ⟨P,rfl⟩ := hq.1.isUnit
  refine ⟨P,hq.1,?_,hq.2⟩
  intro i
  apply ht
  intro a
  have he : (Pi.mulSingle i rotation : SplitPoints r ℂ) =
      lattice rotation (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) := by
    funext j
    by_cases e : j = i <;> simp [lattice,e]
  rw [he]
  exact rotation_weight a _

theorem open_pin_iff_metric : Nonempty (OpenPin C) ↔
    ∃ W : OppositeLines D, RootCell C W ∧ ∃ d H, RootMetric C W d H := by
  rw [open_pin_iff_gram]
  constructor
  · rintro ⟨W,hc,P,hp,d,h⟩
    exact ⟨W,hc,d,P.val,hp,h.2⟩
  · rintro ⟨W,hc,d,H,h⟩
    obtain ⟨P,hp,hg⟩ := root_metric_average C W d H h
    exact ⟨W,hc,P,hp,d,hg⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRootMetric


section SourceOppositeDerivative
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow

theorem opposite_derivative {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (Y E N : Module.End ℂ V) (hne : E ≠ 0)
    (h : ∀ z, ∃ c : ℂˣ, conjMap (exponentialUnit Y z) E = (c : ℂ) • E ∧
      conjMap (exponentialUnit Y z) N = (↑c⁻¹ : ℂ) • N)
    (d : ℂ) (hd : Y * E - E * Y = d • E) :
    Y * N - N * Y = (-d) • N := by
  obtain ⟨l,hl⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ E).mp hne)
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro k
  have e : (fun z => l (conjMap (exponentialUnit Y z) E) * k (conjMap (exponentialUnit Y z) N)) =
      fun _ => l E * k N := by
    funext z
    obtain ⟨c,a,b⟩ := h z
    rw [a,b,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_mul_mul_comm,Units.mul_inv,one_mul]
  have a := ((conjugation_velocity Y E) l).mul ((conjugation_velocity Y N) k)
  have q := a.unique (e.symm ▸ (hasDerivAt_const (0 : ℂ) (l E * k N)))
  have z : exponentialUnit Y 0 = 1 := Units.ext (expLine_zero Y)
  have u (X : Module.End ℂ V) : conjMap (exponentialUnit Y 0) X = X := by
    rw [z]
    change (1 : Module.End ℂ V) * X * ((1 : (Module.End ℂ V)ˣ)⁻¹).val = X
    simp
  simp only [u,hd,map_smul,smul_eq_mul] at q
  rw [map_sub,map_smul,smul_eq_mul]
  apply mul_left_cancel₀ hl
  linear_combination q

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceOppositeDerivative


section SourceOppositeWeight
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

theorem opposite_bracket_weight (hu : RootMap T (neutral B) b u)
    (hv : RootMap T (neutral B) (-b) v) (hw : RootMap T (neutral B) (-b) w)
    (d : ℂ) (hd : let Y := velocity u * velocity v - velocity v * velocity u
                  Y * velocity u - velocity u * Y = d • velocity u) :
    let Y := velocity u * velocity v - velocity v * velocity u
    Y * velocity w - velocity w * Y = (-d) • velocity w := by
  dsimp only at hd ⊢
  apply Matrix.toLinAlgEquiv'.injective
  simp only [map_sub,map_mul,map_smul]
  apply opposite_derivative
  · exact (map_ne_zero_iff _ Matrix.toLinAlgEquiv'.injective).mpr (velocity_nonzero hu)
  · intro z
    obtain ⟨t,e⟩ := exp_in_torus (pair_tangent hu hv) (fixed_bracket hu hv) z
    refine ⟨wtEval b t,?_,?_⟩
    · rw [← e]
      exact lin_weight hu t
    · rw [← e]
      simpa only [show wtEval (-b) t = (wtEval b t)⁻¹ by simp [wtEval,Finset.prod_inv_distrib]]
        using lin_weight hw t
  · simpa only [map_sub,map_mul,map_smul] using congrArg Matrix.toLinAlgEquiv' hd

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceOppositeWeight


section SourceRootTraceScale
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

theorem root_trace_scale (hu : RootMap T (neutral B) b u)
    (hv : RootMap T (neutral B) (-b) v)
    (ht : LinearMap.trace ℂ _ (lin (velocity u) * lin (velocity v)) ≠ 0) :
    ∃ d : ℂ, d ≠ 0 ∧
      let Y := velocity u * velocity v - velocity v * velocity u
      Y * velocity u - velocity u * Y = d • velocity u := by
  obtain ⟨d,hd⟩ := root_bracket_line hu hv
  refine ⟨d,?_,hd⟩
  rintro rfl
  rw [zero_smul,sub_eq_zero] at hd
  apply ht
  apply Conjectures.GeneralizedRamanujan.NilpotentDoubleTrace
  · exact (velocity_nilpotent hu).map (Matrix.toLinAlgEquiv' (R := ℂ))
  · simpa only [map_mul,map_sub] using congrArg Matrix.toLinAlgEquiv' hd.symm

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRootTraceScale


section SourceRootSlTriple
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing

theorem root_sl2 (hu : RootMap T (neutral B) b u)
    (hv : RootMap T (neutral B) (-b) v)
    (scale : ∃ d : ℂ, d ≠ 0 ∧
      let Y := velocity u * velocity v - velocity v * velocity u
      Y * velocity u - velocity u * Y = d • velocity u) :
    ∃ a : ℂ, IsSl2Triple ⁅velocity u, a • velocity v⁆ (velocity u) (a • velocity v) ∧
      ∀ w, RootMap T (neutral B) (-b) w →
        ⁅⁅velocity u, a • velocity v⁆, velocity w⁆ = (-2 : ℂ) • velocity w := by
  obtain ⟨d,hn,hd⟩ := scale
  let a := 2 / d
  have ha : a * d = 2 := div_mul_cancel₀ _ hn
  have he : ⁅⁅velocity u, a • velocity v⁆, velocity u⁆ = (2 : ℂ) • velocity u := by
    rw [lie_smul,smul_lie,LieRing.of_associative_ring_bracket,
      LieRing.of_associative_ring_bracket,hd,smul_smul,ha]
  have hw (w) (h : RootMap T (neutral B) (-b) w) :
      ⁅⁅velocity u, a • velocity v⁆, velocity w⁆ = (-2 : ℂ) • velocity w := by
    rw [lie_smul,smul_lie,LieRing.of_associative_ring_bracket,
      LieRing.of_associative_ring_bracket,opposite_bracket_weight hu hv h d hd,smul_smul,mul_neg,ha]
  refine ⟨a,⟨?_,rfl,by rw [he,two_smul,two_smul],?_⟩,hw⟩
  · intro e
    rw [e,zero_lie] at he
    exact (smul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (velocity_nonzero hu)) he.symm
  · rw [lie_smul,hw v hv,neg_smul,two_smul,two_smul,smul_neg,smul_add]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRootSlTriple


section SourceTraceUniqueVelocity
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing

def OppositeCriterion : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L] (h e f : L),
    IsSl2Triple h e f → ∀ (x : L) (c : ℂ), ⁅h, x⁆ = (-2 : ℂ) • x →
    (x = c • f ↔ ⁅e, ⁅e, x⁆⁆ = (-2 * c : ℂ) • e)

theorem scale_unique_velocity (crit : OppositeCriterion) (hu : RootMap T (neutral B) b u)
    (hv : RootMap T (neutral B) (-b) v) (hw : RootMap T (neutral B) (-b) w)
    (scale : ∃ d : ℂ, d ≠ 0 ∧
      let Y := velocity u * velocity v - velocity v * velocity u
      Y * velocity u - velocity u * Y = d • velocity u) :
    ∃ a : ℂˣ, velocity w = (a : ℂ) • velocity v := by
  obtain ⟨k,hk,he⟩ := root_sl2 hu hv scale
  obtain ⟨c,hc⟩ := root_bracket_line hu hw
  have e : velocity w = (c/2) • k • velocity v := by
    apply (crit _ _ _ _ hk _ _ (he w hw)).mpr
    rw [← lie_skew,LieRing.of_associative_ring_bracket,LieRing.of_associative_ring_bracket,
      hc,show -2 * (c / 2) = -c by ring,neg_smul]
  rw [smul_smul] at e
  have hn : c/2*k ≠ 0 := by
    intro h
    rw [h,zero_smul] at e
    exact velocity_nonzero hw e
  exact ⟨Units.mk0 _ hn,e⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTraceUniqueVelocity


section SourceRootLineUnique
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

open scoped Matrix.Norms.Operator
theorem line_derivative_right (hu : RootMap T (neutral B) b u) (t : ℂ) :
    HasDerivAt (fun z => (u z).val) ((u t).val * velocity u) t := by
  have a := (show HasDerivAt (fun z => (u z).val) (velocity u) (t-t) by
    simpa using velocity_deriv hu).comp_sub_const t t
  have e (x : ℂ) : (u t).val * (u (x-t)).val = (u x).val := by
    rw [← Units.val_mul,← hu.2.2.1,add_sub_cancel]
  simpa only [e] using! a.const_mul (u t).val

theorem line_derivative_left (hu : RootMap T (neutral B) b u) (t : ℂ) :
    HasDerivAt (fun z => (u z).val) (velocity u * (u t).val) t := by
  have a := (show HasDerivAt (fun z => (u z).val) (velocity u) (t-t) by
    simpa using velocity_deriv hu).comp_sub_const t t
  have e (x : ℂ) : (u (x-t)).val * (u t).val = (u x).val := by
    rw [← Units.val_mul,← hu.2.2.1,sub_add_cancel]
  simpa only [e] using! a.mul_const (u t).val

theorem line_unique (hv : RootMap T (neutral B) b v) (hw : RootMap T (neutral B) b w)
    (a : ℂ) (e : velocity w = a • velocity v) (z : ℂ) : w z = v (a*z) := by
  let f := fun x : ℂ => (w x).val * (v (-a*x)).val
  have hd (x : ℂ) : HasDerivAt f 0 x := by
    have h := (line_derivative_left hv (-a*x)).scomp x ((hasDerivAt_id' x).const_mul (-a))
    have k := (line_derivative_right hw x).mul h
    simpa only [f,Function.comp_def,Pi.mul_def,e,mul_one,neg_smul,mul_neg,
      mul_smul_comm,smul_mul_assoc,mul_assoc,add_neg_cancel] using! k
  have eq := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) z 0
  have he : w z * v (-a*z) = 1 := Units.ext (by simpa [f,hw.2.1,hv.2.1] using eq)
  apply mul_right_cancel (b := v (-a*z))
  rw [he,← hv.2.2.1,neg_mul,add_neg_cancel,hv.2.1]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRootLineUnique


section SourceAdjointLineUnique
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

open scoped ComplexOrder

theorem trace_line_unique (crit : OppositeCriterion) (hu : RootMap T (neutral B) b u)
    (hv : RootMap T (neutral B) (-b) v) (hw : RootMap T (neutral B) (-b) w)
    (ht : LinearMap.trace ℂ _ (lin (velocity u) * lin (velocity v)) ≠ 0) :
    ∃ a : ℂˣ, ∀ z, w z = v ((a : ℂ)*z) := by
  obtain ⟨a,e⟩ := scale_unique_velocity crit hu hv hw (root_trace_scale hu hv ht)
  exact ⟨a,line_unique hv hw _ e⟩

theorem adjoint_line_unique (crit : OppositeCriterion) (hu : RootMap T (neutral B) b u)
    (P : GLPoints m ℂ) (hp : P.val.PosDef)
    (hv : RootMap T (neutral B) (-b) (adjRoot P u)) (hw : RootMap T (neutral B) (-b) w) :
    ∃ a : ℂˣ, ∀ z, w z = adjRoot P u ((a : ℂ)*z) := by
  obtain ⟨Q,e⟩ := gram_basis hp
  have he := adjRoot_pair P hu hv
  rw [e] at he
  obtain ⟨d,hd⟩ := root_bracket_line hu hv
  have pos : PositiveCoefficient := Conjectures.GeneralizedRamanujan.AdjointBracketPositive
  obtain ⟨x,hx,rfl⟩ := pos m Q _ _ d (velocity_nonzero hu) (velocity_nilpotent hu) he hd
  obtain ⟨a,ha⟩ := scale_unique_velocity crit hu hv hw ⟨(x : ℂ),by exact_mod_cast hx.ne',hd⟩
  exact ⟨a,line_unique hv hw _ ha⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointLineUnique


section SourceFixedOpposite
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

theorem pin_gram_any (crit : OppositeCriterion) (A : OpenPin C) (W : OppositeLines D) :
    ∃ c, GramEquations C W A.P c := by
  have e (b : SimpleIndex D) := adjoint_line_unique crit (pinned_positive (C := C) b) A.P
    A.positive (adjRoot_map A.P (pinned_positive (C := C) b) A.torus (A.inside b)) (W.root b)
  choose a ha using e
  refine ⟨fun b => (a b)⁻¹,A.torus,?_⟩
  intro b
  rw [ha b,Units.mul_inv]
  simpa only [star_one] using adjRoot_eq A.P (C.pin b.val) 1

theorem pin_cell_any (crit : OppositeCriterion) (A : OpenPin C) (W : OppositeLines D) :
    RootCell C W := by
  obtain ⟨c,h⟩ := pin_gram_any C crit A W
  obtain ⟨p,hp,hc⟩ := A.cell
  refine ⟨p,hp,?_⟩
  intro x hx e
  obtain ⟨y,hy,t,b,hb,rfl⟩ := hc x hx e
  exact ⟨_,(gram_range C W A.P c h _).mpr ⟨y,hy,rfl⟩,t,b,hb,rfl⟩

theorem open_pin_fixed (crit : OppositeCriterion) (W : OppositeLines D) :
    Nonempty (OpenPin C) ↔ RootCell C W ∧ ∃ d H, RootMetric C W d H := by
  constructor
  · rintro ⟨A⟩
    obtain ⟨c,h⟩ := pin_gram_any C crit A W
    exact ⟨pin_cell_any C crit A W,c,A.P.val,A.positive,h.2⟩
  · exact fun h => (open_pin_iff_metric C).mpr ⟨W,h⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceFixedOpposite


section SourceReflectedCommunity
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

theorem community_criterion : OppositeCriterion :=
  Conjectures.GeneralizedRamanujan.OppositeLineRigidity

theorem reflected_open_pin : Nonempty (OpenPin C) ↔
    RootCell C (reflectedLines C) ∧ ∃ d H, RootMetric C (reflectedLines C) d H :=
  open_pin_fixed C community_criterion (reflectedLines C)

theorem trace_unique_line {u v w : ℂ → GLPoints m ℂ} {b : Weight r}
    (hu : RootMap D.target (neutral B) b u)
    (hv : RootMap D.target (neutral B) (-b) v) (hw : RootMap D.target (neutral B) (-b) w)
    (ht : LinearMap.trace ℂ _ (lin (velocity u) * lin (velocity v)) ≠ 0) :
    ∃ a : ℂˣ, ∀ z, w z = v ((a : ℂ)*z) :=
  trace_line_unique community_criterion hu hv hw ht

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReflectedCommunity


section SourceSeparateRootChoices
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

def MetricExists (W : OppositeLines D) := ∃ d H, RootMetric C W d H

theorem metric_transfer (W V : OppositeLines D) (h : MetricExists C W) : MetricExists C V := by
  obtain ⟨d,H,h⟩ := h
  obtain ⟨P,hp,he⟩ := root_metric_average C W d H h
  have hv (b : SimpleIndex D) := pinned_positive (C := C) b
  have ha (b : SimpleIndex D) : RootMap D.target (neutral B) (-b.val) (adjRoot P (C.pin b.val)) := by
    apply adjRoot_map P (hv b) he.1
    rw [gram_line_one C W P d he]
    exact (W.root b).2.2.2.1 _
  choose a e using fun b => adjoint_line_unique community_criterion (hv b) P hp (ha b) (V.root b)
  refine ⟨fun b => (a b)⁻¹,P.val,hp,?_⟩
  intro b
  rw [e b,Units.mul_inv]
  simpa only [star_one] using adjRoot_eq P (C.pin b.val) 1

theorem separate_open_pin : Nonempty (OpenPin C) ↔
    (∃ W : OppositeLines D, RootCell C W) ∧ ∃ V, MetricExists C V := by
  constructor
  · intro h
    obtain ⟨W,hc,hm⟩ := (open_pin_iff_metric C).mp h
    exact ⟨⟨W,hc⟩,W,hm⟩
  · rintro ⟨⟨W,hc⟩,V,hm⟩
    exact (open_pin_fixed C community_criterion W).mpr ⟨hc,metric_transfer C V W hm⟩

def separatePin (cell : ∃ W, RootCell C W) (metric : ∃ V, MetricExists C V) : OpenPin C :=
  Classical.choice ((separate_open_pin C).mpr ⟨cell,metric⟩)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSeparateRootChoices


section SourcePositiveLineUnique
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

open scoped ComplexOrder

theorem adjRoot_involution (P : GLPoints m ℂ) (hp : P.val.PosDef) (u : ℂ → GLPoints m ℂ) :
    adjRoot P (adjRoot P u) = u := by
  have hs : star P = P := Units.ext hp.isHermitian
  funext z
  unfold adjRoot
  rw [star_star,star_mul,star_mul,star_star,star_inv,hs]
  group

theorem positive_line_unique (hu : RootMap T (neutral B) b u)
    (P : GLPoints m ℂ) (hp : P.val.PosDef)
    (hv : RootMap T (neutral B) (-b) (adjRoot P u)) (hw : RootMap T (neutral B) b w) :
    ∃ a : ℂˣ, ∀ z, w z = u ((a : ℂ)*z) := by
  have h : RootMap T (neutral B) (- -b) (adjRoot P (adjRoot P u)) := by
    rw [neg_neg,adjRoot_involution P hp]
    exact hu
  have k := adjoint_line_unique community_criterion hv P hp h (w := w) (by rwa [neg_neg])
  rwa [adjRoot_involution P hp] at k

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePositiveLineUnique


section SourcePinGenerates
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

theorem pin_generates (P : GLPoints m ℂ) (hp : P.val.PosDef)
    (hv : ∀ b : SimpleIndex D, RootMap D.target (neutral B) (-b.val) (adjRoot P (C.pin b.val)))
    (L : Subgroup (GLPoints m ℂ)) (ht : D.target.t.range ≤ L)
    (hu : ∀ b : SimpleIndex D, C.pin b.val 1 ∈ L)
    (ha : ∀ b : SimpleIndex D, adjRoot P (C.pin b.val) 1 ∈ L) :
    Subgroup.closure D.simpleGenerators ≤ L := by
  rw [Subgroup.closure_le]
  rintro _ (h|⟨b,w,z,hb,h,rfl⟩)
  · exact ht h
  let i : SimpleIndex D := ⟨b,hb⟩
  have k := pinned_positive (C := C) i
  rcases h with h|h
  · obtain ⟨a,e⟩ := positive_line_unique k P hp (hv i) h
    rw [e]
    exact root_line k (fun t => ht ⟨t,rfl⟩) ⟨1,one_ne_zero,hu i⟩ _
  · obtain ⟨a,e⟩ := adjoint_line_unique community_criterion k P hp (hv i) h
    rw [e]
    exact root_line (hv i) (fun t => ht ⟨t,rfl⟩) ⟨1,one_ne_zero,ha i⟩ _

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePinGenerates


section SourceGeneratedPin
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

def generatedPin (hg : neutral B ≤ Subgroup.closure D.simpleGenerators)
    (hm : ∃ W, MetricExists C W) : CompactPin C := by
  let W := hm.choose
  let d := hm.choose_spec.choose
  let H := hm.choose_spec.choose_spec.choose
  have h : RootMetric C W d H := hm.choose_spec.choose_spec.choose_spec
  let q := root_metric_average C W d H h
  let P := q.choose
  have hp : P.val.PosDef := q.choose_spec.1
  have e : GramEquations C W P d := q.choose_spec.2
  have ha (b : SimpleIndex D) : adjRoot P (C.pin b.val) 1 ∈ neutral B := by
    rw [gram_line_one C W P d e]
    exact (W.root b).2.2.2.1 _
  exact ⟨P,hp,e.1,ha,fun L ht hu hv => hg.trans (pin_generates C P hp
    (fun b => adjRoot_map P (pinned_positive (C := C) b) e.1 (ha b)) L ht hu hv)⟩

theorem compact_pin_iff : Nonempty (CompactPin C) ↔
    neutral B ≤ Subgroup.closure D.simpleGenerators ∧ ∃ W, MetricExists C W := by
  constructor
  · rintro ⟨A⟩
    let W : OppositeLines D := ⟨fun b => adjRoot A.P (C.pin b.val),A.lower⟩
    refine ⟨A.hgen,W,1,A.P.val,A.positive,?_⟩
    intro b
    simpa only [star_one,Pi.one_apply,Units.val_one,W] using adjRoot_eq A.P (C.pin b.val) 1
  · exact fun h => ⟨generatedPin C h.1 h.2⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceGeneratedPin


section SourceSimpleWord
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

inductive SimpleWord (D : BasedDual G B r) (S : Type) [CommRing S] [Algebra ℂ S]
    : (Params ℂ S → GLPoints m ℂ) → Prop where
  | torus (t : Fin r → Sˣ) : SimpleWord D S (fun g => D.target.t (torusParam t g))
  | root (b : SimpleIndex D) (u : ℂ → GLPoints m ℂ)
      (h : RootMap D.target (neutral B) b.val u ∨ RootMap D.target (neutral B) (-b.val) u)
      (a : S) : SimpleWord D S (fun g => u (g a))
  | mul {u v} : SimpleWord D S u → SimpleWord D S v → SimpleWord D S (fun g => u g * v g)
  | inv {u} : SimpleWord D S u → SimpleWord D S (fun g => (u g)⁻¹)

variable {u : Params ℂ S → GLPoints m ℂ}

theorem SimpleWord.regular (h : SimpleWord D S u) : RegularFamily u := by
  induction h with
  | torus t => exact regular_torus D.target t
  | root b v hv a => exact hv.elim (fun k => regular_root k a) (fun k => regular_root k a)
  | mul _ _ a b => exact regular_mul a b
  | inv _ a => exact regular_inv a

theorem SimpleWord.generated (h : SimpleWord D S u) (g : Params ℂ S) :
    u g ∈ Subgroup.closure D.simpleGenerators := by
  induction h with
  | torus t => exact Subgroup.subset_closure (Or.inl ⟨_,rfl⟩)
  | root b v hv a =>
    exact Subgroup.subset_closure (Or.inr ⟨_,_,g a,b.property,hv,rfl⟩)
  | mul _ _ a b => exact Subgroup.mul_mem _ a b
  | inv _ a => exact Subgroup.inv_mem _ a

theorem simple_inside (D : BasedDual G B r) : Subgroup.closure D.simpleGenerators ≤ neutral B := by
  rw [Subgroup.closure_le]
  rintro _ (h|⟨b,v,z,_,h,rfl⟩)
  · exact D.target.inside h
  · exact h.elim (fun k => k.2.2.2.1 z) (fun k => k.2.2.2.1 z)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSimpleWord


section SourceDenseSimpleWord
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

variable [IsDomain S] [Algebra.FiniteType ℂ S]

theorem SimpleWord.quotients {u : Params ℂ S → GLPoints m ℂ}
    (h : SimpleWord D S u) (hd : DenseFamily (neutral B) u)
    (x : GLPoints m ℂ) (hx : x ∈ neutral B) : ∃ a b, x = u a * (u b)⁻¹ :=
  dense_family_quotients D.red.2.1 h.regular (fun g => simple_inside D (h.generated g)) hd x hx

def DenseSimpleWord (D : BasedDual G B r) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (_ : IsDomain A)
    (_ : Algebra.FiniteType ℂ A) (u : Params ℂ A → GLPoints m ℂ),
    SimpleWord D A u ∧ DenseFamily (neutral B) u

theorem DenseSimpleWord.generates (h : DenseSimpleWord D) :
    neutral B ≤ Subgroup.closure D.simpleGenerators := by
  obtain ⟨A,_,_,_,_,u,hu,hd⟩ := h
  intro x hx
  obtain ⟨a,b,rfl⟩ := hu.quotients hd x hx
  exact Subgroup.mul_mem _ (hu.generated a) (Subgroup.inv_mem _ (hu.generated b))

def densePin (C : PinnedAction D) (h : DenseSimpleWord D) (hm : ∃ W, MetricExists C W) :
    CompactPin C := generatedPin C h.generates hm

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceDenseSimpleWord


section SourceWordLaurent
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

variable {A : Type} [CommRing A] [Algebra ℂ A]

theorem SimpleWord.pull {u : Params ℂ S → GLPoints m ℂ} (h : SimpleWord D S u)
    (i : S →ₐ[ℂ] A) : SimpleWord D A (fun g => u (g.comp i)) := by
  induction h with
  | torus t =>
    have e (g : Params ℂ A) : torusParam t (g.comp i) =
        torusParam (fun j => Units.map i.toMonoidHom (t j)) g := by
      funext j
      apply Units.ext
      rfl
    simp_rw [e]
    exact .torus _
  | root b v hv a => exact .root b v hv (i a)
  | mul _ _ p q => exact .mul p q
  | inv _ p => exact .inv p

open LaurentPolynomial

def laurentIncl : S →ₐ[ℂ] LaurentPolynomial S :=
  { LaurentPolynomial.C with commutes' := fun _ => rfl }

def extendPoint (g : Params ℂ S) (z : ℂˣ) : Params ℂ (LaurentPolynomial S) :=
  { LaurentPolynomial.eval₂ g.toRingHom z with
    commutes' := fun x => by
      exact (LaurentPolynomial.eval₂_C g.toRingHom z (algebraMap ℂ S x)).trans (g.commutes x) }

theorem extend_restrict (g : Params ℂ S) (z : ℂˣ) :
    (extendPoint g z).comp laurentIncl = g := by
  ext a
  exact LaurentPolynomial.eval₂_C g.toRingHom z a

def laurentVar (S : Type) [CommRing S] : (LaurentPolynomial S)ˣ :=
  ⟨T 1,T (-1),by rw [← T_add,add_neg_cancel,T_zero],by rw [← T_add,neg_add_cancel,T_zero]⟩

theorem extend_var (g : Params ℂ S) (z : ℂˣ) :
    extendPoint g z (laurentVar S).val = (z : ℂ) := by
  change LaurentPolynomial.eval₂ g.toRingHom z (T 1) = _
  simpa only [zpow_one] using LaurentPolynomial.eval₂_T g.toRingHom z 1

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceWordLaurent


section SourceWordIdeal
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

structure WordData (D : BasedDual G B r) where
  A : Type
  [ring : CommRing A]
  [alg : Algebra ℂ A]
  [domain : IsDomain A]
  [finite : Algebra.FiniteType ℂ A]
  u : Params ℂ A → GLPoints m ℂ
  word : SimpleWord D A u
  anchor : ∃ g, u g = 1

attribute [instance] WordData.ring WordData.alg WordData.domain WordData.finite

def trivialWord (D : BasedDual G B r) : WordData D where
  A := ℂ
  u := fun _ => 1
  word := by
    have e (g : Params ℂ ℂ) : torusParam (1 : Fin r → ℂˣ) g = 1 := by
      funext i
      simp [torusParam]
    have h := SimpleWord.torus (S := ℂ) (D := D) 1
    simpa only [e,map_one] using h
  anchor := ⟨AlgHom.id ℂ ℂ,rfl⟩

variable (W : WordData D)

def WordData.ideal : Ideal (Reg m ℂ) :=
  RingHom.ker (regular_coordinates W.word.regular).choose

instance WordData.prime : W.ideal.IsPrime :=
  RingHom.ker_isPrime (regular_coordinates W.word.regular).choose

theorem WordData.mem (p : Reg m ℂ) : p ∈ W.ideal ↔
    ∀ g, MvPolynomial.eval (entriesInv (W.u g)) p = 0 := by
  let f := (regular_coordinates W.word.regular).choose
  have e (g : Params ℂ W.A) : g (f p) = MvPolynomial.eval (entriesInv (W.u g)) p := by
    simpa only [AlgHom.comp_apply,pointEval,MvPolynomial.aeval_eq_eval,f] using
      DFunLike.congr_fun ((regular_coordinates W.word.regular).choose_spec g) p
  change f p = 0 ↔ _
  simp_rw [← e]
  exact ⟨fun h g => by rw [h,map_zero],detect_points _⟩

theorem minimal_word (D : BasedDual G B r) :
    ∃ W : WordData D, ∀ V : WordData D, V.ideal ≤ W.ideal → W.ideal ≤ V.ideal := by
  obtain ⟨_,⟨W,rfl⟩,h⟩ := wellFounded_lt.has_min
    (Set.range fun W : WordData D => W.ideal.height) ⟨_,trivialWord D,rfl⟩
  refine ⟨W,fun V he => ?_⟩
  by_contra hn
  exact h _ ⟨V,rfl⟩ (Ideal.height_strict_mono_of_isPrime (lt_of_le_not_ge he hn))

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceWordIdeal


section SourceWordShift
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

variable (W : WordData D)

def WordData.attachLeft (v : Params ℂ (LaurentPolynomial W.A) → GLPoints m ℂ)
    (h : SimpleWord D (LaurentPolynomial W.A) v)
    (e : ∀ g : Params ℂ W.A, v (extendPoint g 1) = 1) : WordData D where
  A := LaurentPolynomial W.A
  finite := Algebra.FiniteType.trans W.finite (by infer_instance)
  u := fun g => v g * W.u (g.comp laurentIncl)
  word := .mul h (W.word.pull laurentIncl)
  anchor := by
    obtain ⟨g,hg⟩ := W.anchor
    exact ⟨extendPoint g 1,by rw [e,extend_restrict,hg,one_mul]⟩

def WordData.stable (x : GLPoints m ℂ) : Prop :=
  ∀ p ∈ W.ideal, MvPolynomial.bind₁ (leftSlots x) p ∈ W.ideal

theorem WordData.shift (hm : ∀ V : WordData D, V.ideal ≤ W.ideal → W.ideal ≤ V.ideal)
    (v : Params ℂ (LaurentPolynomial W.A) → GLPoints m ℂ)
    (h : SimpleWord D (LaurentPolynomial W.A) v)
    (e : ∀ g : Params ℂ W.A, v (extendPoint g 1) = 1)
    (x : GLPoints m ℂ) (z : ℂˣ) (ex : ∀ g : Params ℂ W.A, v (extendPoint g z) = x) :
    W.stable x := by
  let V := W.attachLeft v h e
  have sub : V.ideal ≤ W.ideal := by
    intro p hp
    rw [W.mem]
    intro g
    have a := (V.mem p).mp hp (extendPoint g 1)
    change MvPolynomial.eval (entriesInv (v (extendPoint g 1) *
      W.u ((extendPoint g 1).comp laurentIncl))) p = 0 at a
    rwa [e,extend_restrict,one_mul] at a
  intro p hp
  rw [W.mem]
  intro g
  rw [eval_leftShift]
  have a := (V.mem p).mp (hm V sub hp) (extendPoint g z)
  change MvPolynomial.eval (entriesInv (v (extendPoint g z) *
    W.u ((extendPoint g z).comp laurentIncl))) p = 0 at a
  rwa [ex,extend_restrict] at a

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceWordShift


section SourceWordAxes
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]
variable (W : WordData D)
  (hm : ∀ V : WordData D, V.ideal ≤ W.ideal → W.ideal ≤ V.ideal)

include hm in
theorem WordData.root_shift (b : SimpleIndex D) (u : ℂ → GLPoints m ℂ)
    (h : RootMap D.target (neutral B) b.val u ∨ RootMap D.target (neutral B) (-b.val) u)
    (z : ℂ) : W.stable (u z) := by
  let a := ((laurentVar W.A).val - 1) * algebraMap ℂ (LaurentPolynomial W.A) z
  have k (g : Params ℂ W.A) (t : ℂˣ) : extendPoint g t a = ((t : ℂ)-1)*z := by
    unfold a
    rw [map_mul,map_sub,map_one,extend_var,AlgHom.commutes]
    rfl
  refine W.shift hm (fun g => u (g a)) (.root b u h a) ?_ _ (Units.mk0 2 (by norm_num)) ?_
  · intro g
    rw [k,Units.val_one,sub_self,zero_mul]
    exact h.elim (fun j => j.2.1) (fun j => j.2.1)
  · intro g
    rw [k,Units.val_mk0,show (2 : ℂ) - 1 = 1 by norm_num,one_mul]

include hm in
theorem WordData.axis_shift (i : Fin r) (z : ℂˣ) :
    W.stable (D.target.t (Pi.mulSingle i z)) := by
  let t : Fin r → (LaurentPolynomial W.A)ˣ := Pi.mulSingle i (laurentVar W.A)
  have e (g : Params ℂ W.A) (a : ℂˣ) : torusParam t (extendPoint g a) = Pi.mulSingle i a := by
    funext j
    by_cases h : j = i
    · subst j
      apply Units.ext
      simp only [torusParam,t,Pi.mulSingle_eq_same]
      exact extend_var g a
    · simp [torusParam,t,Pi.mulSingle_eq_of_ne h]
  refine W.shift hm _ (.torus t) ?_ _ z ?_
  · intro g
    rw [e,Pi.mulSingle_one,map_one]
  · intro g
    rw [e]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceWordAxes


section SourceWordStable
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]
variable (W : WordData D)
  (hm : ∀ V : WordData D, V.ideal ≤ W.ideal → W.ideal ≤ V.ideal)

theorem WordData.stable_one : W.stable 1 := by
  intro p hp
  rw [W.mem]
  intro g
  rw [eval_leftShift,one_mul]
  exact (W.mem _).mp hp g

theorem WordData.stable_mul {x y : GLPoints m ℂ} (hx : W.stable x) (hy : W.stable y) :
    W.stable (x*y) := by
  intro p hp
  have h := hy _ (hx p hp)
  rw [W.mem] at h ⊢
  intro g
  simpa only [eval_leftShift,mul_assoc] using h g

include hm in
theorem WordData.torus_shift (t : SplitPoints r ℂ) : W.stable (D.target.t t) := by
  let M : Submonoid (SplitPoints r ℂ) := {
    carrier := {a | W.stable (D.target.t a)}
    one_mem' := by change W.stable (D.target.t 1); rw [map_one]; exact W.stable_one
    mul_mem' := by
      intro x y hx hy
      change W.stable (D.target.t (x*y))
      rw [map_mul]
      exact W.stable_mul hx hy }
  change t ∈ M
  rw [← Finset.univ_prod_mulSingle t]
  exact M.prod_mem fun i _ => W.axis_shift hm i (t i)

include hm in
theorem WordData.simple_shift (x : GLPoints m ℂ) (hx : x ∈ D.simpleGenerators) :
    W.stable x ∧ W.stable x⁻¹ := by
  rcases hx with ⟨t,rfl⟩|⟨b,u,z,hb,hu,rfl⟩
  · rw [← map_inv]
    exact ⟨W.torus_shift hm t,W.torus_shift hm t⁻¹⟩
  · have e : (u z)⁻¹ = u (-z) := by
      apply inv_eq_of_mul_eq_one_right
      rcases hu with h|h <;> rw [← h.2.2.1,add_neg_cancel,h.2.1]
    rw [e]
    exact ⟨W.root_shift hm ⟨b,hb⟩ u hu z,W.root_shift hm ⟨b,hb⟩ u hu (-z)⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceWordStable


section SourceSimpleDense
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]
variable (W : WordData D)
  (hm : ∀ V : WordData D, V.ideal ≤ W.ideal → W.ideal ≤ V.ideal)

include hm in
theorem WordData.detect (x : GLPoints m ℂ) (hx : x ∈ Subgroup.closure D.simpleGenerators) :
    ∀ p ∈ W.ideal, MvPolynomial.eval (entriesInv x) p = 0 := by
  induction hx using Subgroup.closure_induction_left with
  | one =>
    obtain ⟨g,e⟩ := W.anchor
    intro p hp
    rw [← e]
    exact (W.mem p).mp hp g
  | mul_left a ha y _ ih =>
    intro p hp
    rw [← eval_leftShift]
    exact ih _ ((W.simple_shift hm a ha).1 p hp)
  | inv_mul_cancel a ha y _ ih =>
    intro p hp
    rw [← eval_leftShift]
    exact ih _ ((W.simple_shift hm a ha).2 p hp)

def SimpleDense (D : BasedDual G B r) : Prop :=
  ∀ p : Reg m ℂ, (∀ y ∈ Subgroup.closure D.simpleGenerators,
    MvPolynomial.eval (entriesInv y) p = 0) →
      ∀ x ∈ neutral B, MvPolynomial.eval (entriesInv x) p = 0

theorem SimpleDense.finite_word (h : SimpleDense D) : DenseSimpleWord D := by
  obtain ⟨V,hv⟩ := minimal_word D
  refine ⟨V.A,V.ring,V.alg,V.domain,V.finite,V.u,V.word,?_⟩
  intro p hp
  exact h p fun y hy => V.detect hv y hy p ((V.mem p).mpr hp)

theorem simple_dense_iff (D : BasedDual G B r) :
    SimpleDense D ↔ neutral B ≤ Subgroup.closure D.simpleGenerators := by
  constructor
  · exact fun h => h.finite_word.generates
  · exact fun h p hp x hx => hp x (h hx)

theorem compact_dense_iff (C : PinnedAction D) :
    Nonempty (CompactPin C) ↔ SimpleDense D ∧ ∃ V, MetricExists C V := by
  rw [compact_pin_iff,simple_dense_iff]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSimpleDense


section SourceWordOpen
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]
variable (W : WordData D)
  (hm : ∀ V : WordData D, V.ideal ≤ W.ideal → W.ideal ≤ V.ideal)

def wordSubgroup (D : BasedDual G B r) := Subgroup.closure D.simpleGenerators

include hm in
theorem WordData.ideal_iff (p : Reg m ℂ) :
    p ∈ W.ideal ↔ ∀ y ∈ wordSubgroup D, MvPolynomial.eval (entriesInv y) p = 0 :=
  ⟨fun hp y hy => W.detect hm y hy p hp,
    fun h => (W.mem p).mpr fun g => h _ (W.word.generated g)⟩

theorem word_irreducible (D : BasedDual G B r) : ZIrreducible (wordSubgroup D) := by
  obtain ⟨V,hv⟩ := minimal_word D
  rintro p q ⟨x,hx,hp⟩ ⟨y,hy,hq⟩
  by_contra h
  have e : p*q ∈ V.ideal := by
    rw [V.ideal_iff hv]
    intro z hz
    rw [map_mul]
    by_cases k : MvPolynomial.eval (entriesInv z) p = 0
    · rw [k,zero_mul]
    · rw [show MvPolynomial.eval (entriesInv z) q = 0 from
        by_contra fun t => h ⟨z,hz,k,t⟩,mul_zero]
  rcases V.prime.mem_or_mem e with a|a
  · exact hp ((V.ideal_iff hv _).mp a x hx)
  · exact hq ((V.ideal_iff hv _).mp a y hy)

theorem word_open (D : BasedDual G B r) :
    ∃ p : Reg m ℂ, (∃ y ∈ wordSubgroup D, MvPolynomial.eval (entriesInv y) p ≠ 0) ∧
      ∀ x : GLPoints m ℂ, (∀ q : Reg m ℂ,
        (∀ y ∈ wordSubgroup D, MvPolynomial.eval (entriesInv y) q = 0) →
          MvPolynomial.eval (entriesInv x) q = 0) →
        MvPolynomial.eval (entriesInv x) p ≠ 0 → x ∈ wordSubgroup D := by
  obtain ⟨V,hv⟩ := minimal_word D
  let f := (regular_coordinates V.word.regular).choose
  obtain ⟨p,hp,h⟩ := point_patch f
  refine ⟨p,?_,?_⟩
  · by_contra! he
    exact hp ((V.ideal_iff hv p).mpr he)
  intro x hx he
  have k : RingHom.ker f ≤ RingHom.ker (pointEval x) := by
    intro q hq
    rw [RingHom.mem_ker]
    simpa only [pointEval,MvPolynomial.aeval_eq_eval] using hx q ((V.ideal_iff hv q).mp hq)
  obtain ⟨g,hg⟩ := h (pointEval x) k (by simpa only [pointEval,MvPolynomial.aeval_eq_eval] using he)
  have eq := pointEval_injective (((regular_coordinates V.word.regular).choose_spec g).symm.trans hg)
  rw [← eq]
  exact V.word.generated g

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceWordOpen


section SourceWordClosed
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open MvPolynomial

def reverseSlots (i : MatrixSlot m) : Reg m ℂ := X (!i.1,i.2)

theorem reverse_eval (p : Reg m ℂ) (x : GLPoints m ℂ) :
    eval (entriesInv x) (bind₁ reverseSlots p) = eval (entriesInv x⁻¹) p := by
  have e (i : MatrixSlot m) : eval (entriesInv x) (reverseSlots i) = entriesInv x⁻¹ i := by
    rcases i with ⟨b,j,k⟩
    cases b <;> simp [reverseSlots,entriesInv]
  simpa only [aeval_eq_eval,e] using aeval_bind₁ (entriesInv x) reverseSlots p

def rightShift (p : Reg m ℂ) (y : GLPoints m ℂ) :=
  bind₁ reverseSlots (bind₁ (leftSlots y⁻¹) (bind₁ reverseSlots p))

theorem eval_rightShift (p : Reg m ℂ) (x y : GLPoints m ℂ) :
    eval (entriesInv x) (rightShift p y) = eval (entriesInv (x*y)) p := by
  rw [rightShift,reverse_eval,eval_leftShift,reverse_eval,_root_.mul_inv_rev,inv_inv,inv_inv]

theorem closed_of_patch (L : Subgroup (GLPoints m ℂ)) (p : Reg m ℂ)
    (hp : ∃ y ∈ L, eval (entriesInv y) p ≠ 0)
    (h : ∀ x : GLPoints m ℂ, (∀ q : Reg m ℂ, (∀ y ∈ L, eval (entriesInv y) q = 0) →
        eval (entriesInv x) q = 0) → eval (entriesInv x) p ≠ 0 → x ∈ L) : ZClosed L := by
  intro x hx
  have e : ∃ y ∈ L, eval (entriesInv (x*y)) p ≠ 0 := by
    by_contra! hn
    obtain ⟨y,hy,he⟩ := hp
    have k := hx (bind₁ reverseSlots (rightShift (bind₁ (leftSlots x) p) y)) (by
      intro z hz
      rw [reverse_eval,eval_rightShift,eval_leftShift]
      exact hn _ (L.mul_mem (L.inv_mem hz) hy))
    rw [reverse_eval,eval_rightShift,eval_leftShift,mul_inv_cancel_left] at k
    exact he k
  obtain ⟨y,hy,he⟩ := e
  have a : x*y ∈ L := by
    refine h _ ?_ he
    intro q hq
    rw [← eval_rightShift]
    apply hx
    intro z hz
    rw [eval_rightShift]
    exact hq _ (L.mul_mem hz hy)
  simpa using L.mul_mem a (L.inv_mem hy)

theorem word_closed (D : BasedDual G B r) : ZClosed (wordSubgroup D) := by
  obtain ⟨p,hp,h⟩ := word_open D
  exact closed_of_patch _ p hp h

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceWordClosed


section SourceWordHeight
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open MvPolynomial

def matrixIdeal (J : Subgroup (GLPoints m ℂ)) : Ideal (Reg m ℂ) where
  carrier := {p | ∀ x ∈ J, eval (entriesInv x) p = 0}
  add_mem' := by
    intro p q hp hq x hx
    rw [map_add,hp x hx,hq x hx,add_zero]
  zero_mem' := fun x _ => map_zero _
  smul_mem' := by
    intro p q hq x hx
    rw [smul_eq_mul,map_mul,hq x hx,mul_zero]

theorem matrixIdeal_prime {J : Subgroup (GLPoints m ℂ)} (h : ZIrreducible J) :
    (matrixIdeal J).IsPrime := by
  constructor
  · intro he
    have a : (1 : Reg m ℂ) ∈ matrixIdeal J := he.symm ▸ (Submodule.mem_top)
    have k : eval (entriesInv (1 : GLPoints m ℂ)) (1 : Reg m ℂ) = 0 := a _ J.one_mem
    exact one_ne_zero ((map_one _).symm.trans k)
  · intro p q hpq
    by_contra! k
    have ep : ∃ x ∈ J, eval (entriesInv x) p ≠ 0 := by
      by_contra! a
      exact k.1 a
    have eq : ∃ x ∈ J, eval (entriesInv x) q ≠ 0 := by
      by_contra! a
      exact k.2 a
    obtain ⟨x,hx,a,b⟩ := h p q ep eq
    exact mul_ne_zero a b ((map_mul (eval (entriesInv x)) p q).symm.trans (hpq x hx))

theorem word_height_iff (D : BasedDual G B r) :
    (matrixIdeal (wordSubgroup D)).height ≤ (matrixIdeal (neutral B)).height ↔
    neutral B ≤ Subgroup.closure D.simpleGenerators := by
  have h : wordSubgroup D ≤ neutral B := simple_inside D
  constructor
  · intro ht
    have h₁ := matrixIdeal_prime D.red.2.1
    have h₂ := matrixIdeal_prime (word_irreducible D)
    have hsub : matrixIdeal (neutral B) ≤ matrixIdeal (wordSubgroup D) :=
      fun _ hp x hx => hp x (h hx)
    have e : matrixIdeal (wordSubgroup D) ≤ matrixIdeal (neutral B) := by
      by_contra hn
      exact (not_lt_of_ge ht) (Ideal.height_strict_mono_of_isPrime (lt_of_le_not_ge hsub hn))
    intro x hx
    exact word_closed D x (fun p hp => e (show p ∈ matrixIdeal (wordSubgroup D) from hp) x hx)
  · intro hg
    rw [le_antisymm h hg]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceWordHeight


section SourceMatrixCoord
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

abbrev Coord := Reg m ℂ ⧸ matrixIdeal J
abbrev polyClass : Reg m ℂ →ₐ[ℂ] Coord J := Ideal.Quotient.mkₐ ℂ (matrixIdeal J)

def atPoint (x : J) : Coord J →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ (matrixIdeal J) (pointEval x.val) (by
    intro p hp
    simpa only [pointEval,aeval_eq_eval] using hp x.val x.property)

theorem at_poly (x : J) (p : Reg m ℂ) : atPoint J x (polyClass J p) = eval (entriesInv x.val) p := by
  change pointEval x.val p = _
  simp only [pointEval,aeval_eq_eval]

theorem coord_repr (a : Coord J) : ∃ p, polyClass J p = a := Ideal.Quotient.mk_surjective a

theorem coord_detect (a : Coord J) (h : ∀ x, atPoint J x a = 0) : a = 0 := by
  obtain ⟨p,rfl⟩ := coord_repr J a
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  intro x hx
  exact (at_poly J ⟨x,hx⟩ p).symm.trans (h _)

theorem coord_ext {a b : Coord J} (h : ∀ x, atPoint J x a = atPoint J x b) : a = b := by
  apply sub_eq_zero.mp
  exact coord_detect J _ (fun x => by rw [map_sub,h,sub_self])

theorem coord_ft : Algebra.FiniteType ℂ (Coord J) := by infer_instance

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceMatrixCoord


section SourceCoordTranslate
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

def translate (y : J) : Coord J →ₐ[ℂ] Coord J :=
  Ideal.Quotient.liftₐ (matrixIdeal J) ((polyClass J).comp (aeval (leftSlots y.val))) (by
    intro p hp
    rw [AlgHom.comp_apply]
    apply coord_detect
    intro x
    rw [at_poly]
    exact (eval_leftShift y.val x.val p).trans (hp _ (J.mul_mem y.property x.property)))

theorem translate_at (y x : J) (p : Coord J) :
    atPoint J x (translate J y p) = atPoint J (y*x) p := by
  obtain ⟨q,rfl⟩ := coord_repr J p
  change atPoint J x (polyClass J (aeval (leftSlots y.val) q)) = _
  rw [at_poly,at_poly]
  exact eval_leftShift y.val x.val q

theorem translate_mul (y z : J) (p : Coord J) :
    translate J z (translate J y p) = translate J (y*z) p := by
  apply coord_ext
  intro x
  rw [translate_at,translate_at,translate_at,mul_assoc]

theorem translate_one (p : Coord J) : translate J 1 p = p := by
  apply coord_ext
  intro x
  rw [translate_at,one_mul]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceCoordTranslate


section SourceCoordSum
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

def slotClass (i : MatrixSlot m) : Coord J := polyClass J (X i)

theorem slot_at (i : MatrixSlot m) (x : J) :
    atPoint J x (slotClass J i) = entriesInv x.val i := by
  rw [slotClass,at_poly,eval_X]

theorem slot_product (b : Bool) (i j : Fin m) :
    ∃ a c : Fin m → Coord J, ∀ y : J,
      translate J y (slotClass J (b,i,j)) = ∑ k, atPoint J y (a k) • (c k) := by
  cases b
  · refine ⟨fun k => slotClass J (false,k,j),fun k => slotClass J (false,i,k),?_⟩
    intro y
    apply coord_ext
    intro x
    rw [translate_at,map_sum]
    simp only [map_smul,smul_eq_mul,slot_at,entriesInv,Bool.false_eq_true,ite_false,
      Subgroup.coe_mul,_root_.mul_inv_rev,Units.val_mul,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · refine ⟨fun k => slotClass J (true,i,k),fun k => slotClass J (true,k,j),?_⟩
    intro y
    apply coord_ext
    intro x
    rw [translate_at,map_sum]
    simp only [map_smul,smul_eq_mul,slot_at,entriesInv,ite_true,
      Subgroup.coe_mul,Units.val_mul,Matrix.mul_apply]

theorem slot_sum (i : MatrixSlot m) :
    FiniteSum (atPoint J) (fun y => translate J y (slotClass J i)) := by
  rcases i with ⟨b,i,j⟩
  obtain ⟨a,c,h⟩ := slot_product J b i j
  simp_rw [h]
  exact FiniteSum.sum _ (fun k y => atPoint J y (a k) • c k) fun _ => tensor_piece _ _ _

theorem translate_sum (p : Coord J) : FiniteSum (atPoint J) (fun y => translate J y p) := by
  obtain ⟨q,rfl⟩ := coord_repr J p
  induction q using MvPolynomial.induction_on with
  | C c =>
    have e (y : J) : translate J y (polyClass J (C c)) = algebraMap ℂ (Coord J) c :=
      (congrArg (translate J y) ((polyClass J).commutes c)).trans ((translate J y).commutes c)
    simp_rw [e]
    exact tensor_const _ _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul]
    exact hp.mul (slot_sum J i)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceCoordSum


section SourceCoordOperator
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

theorem inverse_coord (p : Coord J) : ∃ q : Coord J, ∀ y, atPoint J y⁻¹ p = atPoint J y q := by
  obtain ⟨a,rfl⟩ := coord_repr J p
  refine ⟨polyClass J (bind₁ reverseSlots a),?_⟩
  intro y
  rw [at_poly,at_poly,reverse_eval]
  rfl

theorem inverse_sum (p : Coord J) :
    FiniteSum (atPoint J) (fun y => translate J y⁻¹ p) := by
  obtain ⟨n,h⟩ := translate_sum J p
  suffices ∀ f : J → Coord J, Separated (atPoint J) n f →
      Separated (atPoint J) n (fun y => f y⁻¹) from ⟨n,this _ h⟩
  clear h
  intro f hf
  induction hf with
  | zero => exact .zero
  | step a b _ ih =>
    obtain ⟨q,hq⟩ := inverse_coord J b
    simp_rw [hq]
    exact .step a q ih

variable (l : Coord J →ₗ[ℂ] ℂ)
theorem translate_coeff (p : Coord J) :
    ∃ q : Coord J, ∀ y, atPoint J y q = l (translate J y p) := by
  obtain ⟨n,h⟩ := translate_sum J p
  suffices ∀ f : J → Coord J, Separated (atPoint J) n f →
      ∃ q : Coord J, ∀ y, atPoint J y q = l (f y) from this _ h
  clear h
  intro f hf
  induction hf with
  | zero => exact ⟨0,fun _ => by simp⟩
  | step a b _ ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨l a • b + q,?_⟩
    intro y
    rw [map_add,map_smul,hq,map_add,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

def invariantOp : Coord J →ₗ[ℂ] Coord J where
  toFun p := (translate_coeff J l p).choose
  map_add' p q := by
    apply coord_ext
    intro y
    rw [map_add,(translate_coeff J l _).choose_spec,(translate_coeff J l _).choose_spec,
      (translate_coeff J l _).choose_spec,map_add,map_add]
  map_smul' c p := by
    apply coord_ext
    intro y
    rw [map_smul,(translate_coeff J l _).choose_spec,(translate_coeff J l _).choose_spec,
      map_smul,map_smul]
    rfl

theorem invariant_at (p : Coord J) (y : J) :
    atPoint J y (invariantOp J l p) = l (translate J y p) :=
  (translate_coeff J l p).choose_spec y

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceCoordOperator


section SourceCoordPoints
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

def entryMatrix (f : Coord J →ₐ[ℂ] ℂ) (b : Bool) : Square m :=
  Matrix.of fun i j => f (polyClass J (X (b,i,j)))

theorem entry_product (f : Coord J →ₐ[ℂ] ℂ) (b : Bool) :
    entryMatrix J f b * entryMatrix J f (!b) = 1 := by
  ext i j
  have e : (∑ k, polyClass J (X (b,i,k)) * polyClass J (X (!b,k,j))) =
      algebraMap ℂ (Coord J) ((1 : Square m) i j) := by
    apply coord_ext
    intro x
    rw [map_sum,AlgHom.commutes]
    simp only [map_mul,at_poly,eval_X]
    change (∑ k, entriesInv x.val (b,i,k) * entriesInv x.val (!b,k,j)) = (1 : Square m) i j
    cases b
    · exact congrArg (fun M : Square m => M i j) x.val.inv_val
    · exact congrArg (fun M : Square m => M i j) x.val.val_inv
  have k := congrArg f e
  rw [map_sum,AlgHom.commutes] at k
  simp only [map_mul] at k
  exact k

def pointUnit (f : Coord J →ₐ[ℂ] ℂ) : GLPoints m ℂ :=
  ⟨entryMatrix J f true,entryMatrix J f false,entry_product J f true,entry_product J f false⟩

theorem unit_eval (f : Coord J →ₐ[ℂ] ℂ) (p : Reg m ℂ) :
    f (polyClass J p) = eval (entriesInv (pointUnit J f)) p := by
  have e : f.comp (polyClass J) = pointEval (pointUnit J f) := by
    ext i
    rw [pointEval,aeval_X]
    rcases i with ⟨b,i,j⟩
    cases b <;> rfl
  simpa only [pointEval,AlgHom.comp_apply,aeval_eq_eval] using DFunLike.congr_fun e p

theorem coord_points (hc : ZClosed J) (f : Coord J →ₐ[ℂ] ℂ) : ∃ x, f = atPoint J x := by
  have hx : pointUnit J f ∈ J := by
    apply hc
    intro p hp
    have e : polyClass J p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
    rw [← unit_eval,e,map_zero]
  refine ⟨⟨_,hx⟩,?_⟩
  apply AlgHom.ext
  intro a
  obtain ⟨p,rfl⟩ := coord_repr J a
  rw [unit_eval,at_poly]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceCoordPoints


section SourceCosetDirections
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

variable (H : Subgroup (GLPoints m ℂ))

def JetContained : Prop :=
  ∀ d : Coord J →ₐ[ℂ] DualNumber ℂ, (∀ p, (d p).fst = atPoint J 1 p) →
    ∀ p : Coord J, (∀ x : J, x.val ∈ H → atPoint J x p = 0) → (d p).snd = 0

def sameCoset (x y : J) : Prop := y.val⁻¹ * x.val ∈ H

def slopeMap (d : Coord J →ₐ[ℂ] DualNumber ℂ) : Coord J →ₗ[ℂ] ℂ where
  toFun p := (d p).snd
  map_add' a b := by rw [map_add]; rfl
  map_smul' c p := by rw [map_smul]; rfl

theorem invariant_along (ht : JetContained J H)
    (d : Coord J →ₐ[ℂ] DualNumber ℂ) (e : ∀ p, (d p).fst = atPoint J 1 p) :
    Along (atPoint J) (sameCoset J H) (invariantOp J (slopeMap J d)) := by
  intro y p hp x hx
  rw [invariant_at]
  apply ht d e
  intro z hz
  rw [translate_at]
  apply hp
  change y.val⁻¹ * (x.val * z.val) ∈ H
  rw [← mul_assoc]
  exact H.mul_mem hx hz

theorem enough_coset (hc : ZClosed J) (ht : JetContained J H) :
    EnoughDirections (atPoint J) (sameCoset J H) := by
  intro d
  obtain ⟨x,hx⟩ := coord_points J hc ((TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp d)
  have e (p) : (d p).fst = atPoint J x p := DFunLike.congr_fun hx p
  let v := d.comp (translate J x⁻¹)
  have hv (p) : (v p).fst = atPoint J 1 p := by
    rw [show v p = d (translate J x⁻¹ p) from rfl,e,translate_at,inv_mul_cancel]
  refine ⟨x,_,invariant_along J H ht v hv,e,?_⟩
  intro p
  rw [invariant_at]
  change (d p).snd = (d (translate J x⁻¹ (translate J x p))).snd
  rw [translate_mul,mul_inv_cancel,translate_one]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceCosetDirections


section SourceSubgroupJets
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

variable (H : Subgroup (GLPoints m ℂ))

theorem subgroup_of_jets (hc : ZClosed J) (hj : ZIrreducible J)
    (hh : ZClosed H) (ht : JetContained J H) : J ≤ H := by
  have := matrixIdeal_prime hj
  have hd := enough_coset J H hc ht
  have hr (x : J) : sameCoset J H x x := by
    unfold sameCoset
    rw [inv_mul_cancel]
    exact H.one_mem
  intro z hz
  apply hh
  intro p hp
  obtain ⟨n,hn⟩ := inverse_sum J (polyClass J p)
  have vanish (y x : J) (h : sameCoset J H x y) :
      atPoint J x (translate J y⁻¹ (polyClass J p)) = 0 := by
    rw [translate_at,at_poly]
    exact hp _ h
  have k := hd.rigidity (coord_detect J) hr n _ hn vanish 1
  rw [inv_one,translate_one] at k
  rw [← at_poly J ⟨z,hz⟩ p,k,map_zero]

theorem jets_of_subgroup (h : J ≤ H) : JetContained J H := by
  intro d _ p hp
  rw [coord_detect J p (fun x => hp x (h x.property)),map_zero]
  rfl

theorem subgroup_iff_jets (hc : ZClosed J) (hj : ZIrreducible J)
    (hh : ZClosed H) : J ≤ H ↔ JetContained J H :=
  ⟨jets_of_subgroup J H,subgroup_of_jets J H hc hj hh⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSubgroupJets


section SourceInverseJet
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

variable (d : Coord J →ₐ[ℂ] DualNumber ℂ)

def jetMatrix (b : Bool) : Square m :=
  Matrix.of fun i j => (d (slotClass J (b,i,j))).snd

theorem dual_product :
    (Matrix.of fun i j => d (slotClass J (true,i,j))) *
      (Matrix.of fun i j => d (slotClass J (false,i,j))) = (1 : Matrix (Fin m) (Fin m) (DualNumber ℂ)) := by
  ext i j : 1
  have e : (∑ k, slotClass J (true,i,k) * slotClass J (false,k,j)) =
      algebraMap ℂ (Coord J) ((1 : Square m) i j) := by
    apply coord_ext
    intro x
    rw [map_sum,AlgHom.commutes]
    simp only [map_mul,slot_at]
    exact congrArg (fun M : Square m => M i j) x.val.val_inv
  have h := congrArg d e
  rw [map_sum,AlgHom.commutes] at h
  simp only [map_mul,Matrix.one_apply] at h
  simp only [Matrix.mul_apply,Matrix.of_apply,Matrix.one_apply,h]
  split <;> simp

theorem inverse_jet (he : ∀ p, (d p).fst = atPoint J 1 p) :
    jetMatrix J d false = - jetMatrix J d true := by
  have h (b : Bool) (i j : Fin m) : (d (slotClass J (b,i,j))).fst = (1 : Square m) i j := by
    rw [he,slot_at]
    cases b <;> simp [entriesInv]
  have e : jetMatrix J d false + jetMatrix J d true = 0 := by
    calc
      _ = (1 : Square m) * jetMatrix J d false + jetMatrix J d true * 1 := by simp
      _ = 0 := by
        ext i j
        have k := congrArg (fun M : Matrix (Fin m) (Fin m) (DualNumber ℂ) => (M i j).snd)
          (dual_product J d)
        simp only [Matrix.mul_apply,Matrix.of_apply,TrivSqZeroExt.snd_sum,TrivSqZeroExt.snd_mul,
          h,Finset.sum_add_distrib] at k
        rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply]
        change _ = (0 : ℂ)
        have t : ((1 : Matrix (Fin m) (Fin m) (DualNumber ℂ)) i j).snd = 0 := by
          rw [Matrix.one_apply]; split <;> simp
        rw [t] at k
        exact k
  exact eq_neg_of_add_eq_zero_left e

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceInverseJet


section SourceMatrixDifferential
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

def deltaSlot (i : MatrixSlot m) : Module.Dual ℂ (Square m) where
  toFun Y := if i.1 then Y i.2.1 i.2.2 else -Y i.2.1 i.2.2
  map_add' a b := by split <;> simp [add_comm]
  map_smul' c a := by split <;> simp

def baseSlot (i : MatrixSlot m) := entriesInv (1 : GLPoints m ℂ) i

def lineSlots (Y : Square m) (t : ℂ) (i : MatrixSlot m) := baseSlot i + t * deltaSlot i Y

theorem line_slots_deriv (Y : Square m) (i : MatrixSlot m) :
    HasDerivAt (fun t => lineSlots Y t i) (deltaSlot i Y) 0 := by
  simpa only [lineSlots,zero_add,one_mul] using (hasDerivAt_const (𝕜 := ℂ) 0 (baseSlot i)).fun_add
    ((hasDerivAt_id' (0 : ℂ)).mul_const (deltaSlot i Y))

theorem diff_exists (p : Reg m ℂ) : ∃ l : Module.Dual ℂ (Square m), ∀ Y,
    HasDerivAt (fun t => eval (lineSlots Y t) p) (l Y) 0 := by
  obtain ⟨l,h⟩ := UniCurve.first_order p baseSlot deltaSlot
  exact ⟨l,fun Y => h Y (lineSlots Y) (by funext i; simp [lineSlots]) (line_slots_deriv Y)⟩

def matrixDiff (p : Reg m ℂ) := (diff_exists p).choose

theorem matrix_diff (p : Reg m ℂ) (Y : Square m) :
    HasDerivAt (fun t => eval (lineSlots Y t) p) (matrixDiff p Y) 0 := (diff_exists p).choose_spec Y

def lieSpace : Submodule ℂ (Square m) :=
  ⨅ p : matrixIdeal J, LinearMap.ker (matrixDiff p.val)

theorem mem_lieSpace (Y : Square m) :
    Y ∈ lieSpace J ↔ ∀ p ∈ matrixIdeal J, matrixDiff p Y = 0 := by
  simp only [lieSpace,Submodule.mem_iInf,LinearMap.mem_ker,Subtype.forall]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceMatrixDifferential


section SourceJetEquation
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

variable (d : Coord J →ₐ[ℂ] DualNumber ℂ)

theorem jet_slot (he : ∀ p, (d p).fst = atPoint J 1 p) (i : MatrixSlot m) :
    (d (slotClass J i)).snd = deltaSlot i (jetMatrix J d true) := by
  rcases i with ⟨b,j,k⟩
  cases b
  · exact congrArg (fun M : Square m => M j k) (inverse_jet J d he)
  · rfl

theorem jet_equation (he : ∀ p, (d p).fst = atPoint J 1 p) (p : Reg m ℂ) :
    (d (polyClass J p)).snd = matrixDiff p (jetMatrix J d true) := by
  let Y := jetMatrix J d true
  suffices HasDerivAt (fun t => eval (lineSlots Y t) p) (d (polyClass J p)).snd 0 from
    this.unique (matrix_diff p Y)
  have e (q : Reg m ℂ) : eval (lineSlots Y 0) q = (d (polyClass J q)).fst := by
    rw [he,at_poly,show lineSlots Y 0 = entriesInv (1 : GLPoints m ℂ) by
      funext i; simp [lineSlots,baseSlot]]
    rfl
  induction p using MvPolynomial.induction_on with
  | C c =>
    have k : d (polyClass J (C c)) = algebraMap ℂ (DualNumber ℂ) c :=
      (congrArg d ((polyClass J).commutes c)).trans (d.commutes c)
    simp only [k,eval_C]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.fun_add hq
  | mul_X p i hp =>
    have k := hp.fun_mul (line_slots_deriv Y i)
    rw [e,show lineSlots Y 0 i = (d (polyClass J (X i))).fst by
      simpa only [eval_X] using e (X i),show deltaSlot i Y =
        (d (polyClass J (X i))).snd from (jet_slot J d he i).symm] at k
    simp only [map_mul,eval_X]
    rw [TrivSqZeroExt.snd_mul,add_comm]
    exact k

theorem jet_in_space (he : ∀ p, (d p).fst = atPoint J 1 p) :
    jetMatrix J d true ∈ lieSpace J := by
  rw [mem_lieSpace]
  intro p hp
  rw [← jet_equation J d he,show polyClass J p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero]
  rfl

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceJetEquation


section SourceSubgroupLie
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

variable (H : Subgroup (GLPoints m ℂ))

theorem lie_mono (h : H ≤ J) : lieSpace H ≤ lieSpace J := by
  intro Y hy
  rw [mem_lieSpace] at hy ⊢
  exact fun p hp => hy p (fun x hx => hp x (h hx))

theorem jets_of_lie (h : H ≤ J) (ht : lieSpace J ≤ lieSpace H) : JetContained J H := by
  intro d he a ha
  obtain ⟨p,rfl⟩ := coord_repr J a
  rw [jet_equation J d he]
  apply (mem_lieSpace H _).mp (ht (jet_in_space J d he))
  intro x hx
  exact (at_poly J ⟨x,h hx⟩ p).symm.trans (ha _ hx)

theorem subgroup_of_lie (hc : ZClosed J) (hj : ZIrreducible J)
    (hh : ZClosed H) (h : H ≤ J) (ht : lieSpace J ≤ lieSpace H) : J ≤ H :=
  subgroup_of_jets J H hc hj hh (jets_of_lie J H h ht)

theorem subgroup_of_rank (hc : ZClosed J) (hj : ZIrreducible J)
    (hh : ZClosed H) (h : H ≤ J)
    (hr : Module.finrank ℂ (lieSpace J) ≤ Module.finrank ℂ (lieSpace H)) : J ≤ H := by
  have e := Submodule.eq_of_le_of_finrank_le (lie_mono J H h) hr
  exact subgroup_of_lie J H hc hj hh h e.ge

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSubgroupLie


section SourceCurveLie
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

theorem diff_curve (p : Reg m ℂ) (Y : Square m) (f : ℂ → MatrixSlot m → ℂ)
    (h0 : f 0 = baseSlot) (h : ∀ i, HasDerivAt (fun t => f t i) (deltaSlot i Y) 0) :
    HasDerivAt (fun t => eval (f t) p) (matrixDiff p Y) 0 := by
  obtain ⟨l,hl⟩ := UniCurve.first_order p baseSlot deltaSlot
  have el : matrixDiff p Y = l Y := (matrix_diff p Y).unique
    (hl Y (lineSlots Y) (by funext i; simp [lineSlots]) (line_slots_deriv Y))
  rw [el]
  exact hl Y f h0 h

theorem zero_slope {v : ℂ} {f : ℂ → ℂ} (h : HasDerivAt f v 0) (e : ∀ t, f t = 0) : v = 0 := by
  rw [show f = fun _ => 0 from funext e] at h
  exact h.unique (hasDerivAt_const _ _)

theorem slots_lie (u : ℂ → GLPoints m ℂ) (hu : ∀ z, u z ∈ J)
    (h0 : u 0 = 1) (Y : Square m)
    (a : ∀ i, HasDerivAt (fun t => entriesInv (u t) i) (deltaSlot i Y) 0) :
    Y ∈ lieSpace J := by
  rw [mem_lieSpace]
  intro p hp
  have k := diff_curve p Y (fun t => entriesInv (u t)) (by rw [h0]; rfl) a
  apply zero_slope k
  change ∀ x ∈ J, eval (entriesInv x) p = 0 at hp
  exact fun t => hp _ (hu t)

open scoped Matrix.Norms.Operator
theorem curve_lie (u : ℂ → GLPoints m ℂ) (hu : ∀ z, u z ∈ J)
    (h0 : u 0 = 1) (hi : ∀ z, (u z)⁻¹ = u (-z)) (Y : Square m)
    (hd : HasDerivAt (fun z => (u z).val) Y 0) : Y ∈ lieSpace J := by
  have h (i j : Fin m) : HasDerivAt (fun z => (u z).val i j) (Y i j) 0 := by
    change HasDerivAt (fun z i j => (u z).val i j) (fun i j => Y i j) 0 at hd
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j
  apply slots_lie J u hu h0 Y
  intro i
  ·
    rcases i with ⟨b,i,j⟩
    cases b
    · change HasDerivAt (fun t => ((u t)⁻¹).val i j) (-Y i j) 0
      simp_rw [hi]
      have k : HasDerivAt (fun z => (u z).val i j) (Y i j) (-0) := by
        rw [neg_zero]
        exact h i j
      simpa [Function.comp_def] using k.comp 0 (hasDerivAt_id' (0 : ℂ)).fun_neg
    · exact h i j
end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceCurveLie


section SourceConjugateCurve
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

open scoped Matrix.Norms.Operator

theorem conjugate_curve (u : ℂ → GLPoints m ℂ) (hu : ∀ z, u z ∈ J)
    (h0 : u 0 = 1) (hi : ∀ z, (u z)⁻¹ = u (-z)) (Y : Square m)
    (hd : HasDerivAt (fun z => (u z).val) Y 0) (g : GLPoints m ℂ) (hg : g ∈ J) :
    g.val * Y * (g⁻¹).val ∈ lieSpace J := by
  apply curve_lie J (fun z => g * u z * g⁻¹)
  · exact fun z => J.mul_mem (J.mul_mem hg (hu z)) (J.inv_mem hg)
  · simp [h0]
  · intro z
    rw [mul_inv_rev,mul_inv_rev,hi,inv_inv,mul_assoc]
  · exact (hd.const_mul g.val).mul_const (g⁻¹).val

theorem conjugate_root {r : ℕ} {T : TorusChart r J} {b : Weight r}
    {u : ℂ → GLPoints m ℂ} (hu : RootMap T J b u)
    (L : Subgroup (GLPoints m ℂ)) (hl : ∀ z, u z ∈ L) (g : GLPoints m ℂ) (hg : g ∈ L) :
    g.val * velocity u * (g⁻¹).val ∈ lieSpace L := by
  apply conjugate_curve L u hl hu.2.1 _ _ (velocity_deriv hu) g hg
  intro z
  apply inv_eq_of_mul_eq_one_right
  rw [← hu.2.2.1,add_neg_cancel,hu.2.1]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceConjugateCurve


section SourceConjugateSlots
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

def conjSlots (g : GLPoints m ℂ) (i : MatrixSlot m) : Reg m ℂ :=
  ∑ k, (∑ j, C (g.val i.2.1 j) * X (i.1,j,k)) * C ((g⁻¹).val k i.2.2)

def actMatrix (g : GLPoints m ℂ) (Y : Square m) := g.val * Y * (g⁻¹).val

def readBlock (p : MatrixSlot m → ℂ) (b : Bool) : Square m := Matrix.of fun i j => p (b,i,j)

theorem conj_eval (p : MatrixSlot m → ℂ) (g : GLPoints m ℂ) (q : Reg m ℂ) :
    eval p (bind₁ (conjSlots g) q) =
    eval (fun i => actMatrix g (readBlock p i.1) i.2.1 i.2.2) q := by
  have e (i : MatrixSlot m) :
      eval p (conjSlots g i) = actMatrix g (readBlock p i.1) i.2.1 i.2.2 := by
    simp [conjSlots,actMatrix,readBlock,Matrix.mul_apply]
  simpa only [aeval_eq_eval,e] using aeval_bind₁ p (conjSlots g) q

theorem line_conj_eval (Y : Square m) (t : ℂ) (g : GLPoints m ℂ) (q : Reg m ℂ) :
    eval (lineSlots Y t) (bind₁ (conjSlots g) q) =
      eval (lineSlots (actMatrix g Y) t) q := by
  have e (b : Bool) : readBlock (lineSlots Y t) b =
      1 + t • (if b then Y else -Y) := by
    ext i j
    cases b <;> simp [readBlock,lineSlots,baseSlot,entriesInv,deltaSlot]
  rw [conj_eval]
  congr 2
  funext i
  rcases i with ⟨b,i,j⟩
  cases b <;> simp [e,actMatrix,Matrix.mul_add,Matrix.add_mul,
    lineSlots,baseSlot,entriesInv,deltaSlot]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceConjugateSlots


section SourceLieConjugate
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

theorem conjugate_ideal (g : GLPoints m ℂ) (hg : g ∈ J) (p : Reg m ℂ)
    (hp : p ∈ matrixIdeal J) : bind₁ (conjSlots g) p ∈ matrixIdeal J := by
  intro x hx
  rw [conj_eval]
  have e : (fun i : MatrixSlot m => actMatrix g (readBlock (entriesInv x) i.1) i.2.1 i.2.2) =
      entriesInv (g*x*g⁻¹) := by
    funext i
    rcases i with ⟨b,i,j⟩
    cases b
    · change (g.val * (x⁻¹).val * (g⁻¹).val) i j = ((g*x*g⁻¹)⁻¹).val i j
      rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc]
      rfl
    · rfl
  rw [e]
  exact hp _ (J.mul_mem (J.mul_mem hg hx) (J.inv_mem hg))

theorem lie_conjugate (g : GLPoints m ℂ) (hg : g ∈ J) (Y : Square m) (hy : Y ∈ lieSpace J) :
    actMatrix g Y ∈ lieSpace J := by
  rw [mem_lieSpace] at hy ⊢
  intro p hp
  have h := matrix_diff (bind₁ (conjSlots g) p) Y
  rw [hy _ (conjugate_ideal J g hg p hp)] at h
  simp_rw [line_conj_eval] at h
  exact (matrix_diff _ _).unique h

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceLieConjugate


section SourceOrbitExpansion
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} (T : TorusChart r J)


theorem orbit_expansion (Y : Square m) (i j : Fin m) :
    ∃ (s : Finset (Weight r)) (c : Weight r → ℂ), ∀ t,
      actMatrix (T.t t) Y i j = ∑ b ∈ s, c b * weightCharacter ℂ b t := by
  have h : (fun t => actMatrix (T.t t) Y i j) ∈ weightSpan ℂ r := by
    simp only [actMatrix,Matrix.mul_apply]
    apply weight_sum
    intro l
    refine weightSpan.mul ?_ (T.entries_span (false,l,j))
    apply weight_sum
    intro k
    exact weightSpan.mul (T.entries_span (true,i,k)) (weight_const (Y k l))
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  refine ⟨c.support,c,?_⟩
  intro t
  simpa only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using (congrFun hc t).symm

structure OrbitExpansion (Y : Square m) where
  support : Finset (Weight r)
  coeff : Weight r → Square m
  expand : ∀ t i j, actMatrix (T.t t) Y i j =
    ∑ a ∈ support, coeff a i j * weightCharacter ℂ a t

def orbitExpansion (Y : Square m) : OrbitExpansion T Y := by
  classical
  let I (i j : Fin m) := (orbit_expansion T Y i j).choose
  let c (i j : Fin m) := (orbit_expansion T Y i j).choose_spec.choose
  let S := Finset.univ.biUnion (fun i => Finset.univ.biUnion (I i))
  refine ⟨S,fun a => Matrix.of fun i j => if a ∈ I i j then c i j a else 0,?_⟩
  intro t i j
  have e := (orbit_expansion T Y i j).choose_spec.choose_spec t
  change actMatrix (T.t t) Y i j = ∑ a ∈ I i j, c i j a * weightCharacter ℂ a t at e
  rw [e]
  have hs : I i j ⊆ S := by
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_univ _,ha⟩⟩
  simp only [Matrix.of_apply,ite_mul,zero_mul,← Finset.sum_filter]
  rw [show S.filter (fun a => a ∈ I i j) = I i j from Finset.ext fun a =>
    Finset.mem_filter.trans ⟨And.right,fun h => ⟨hs h,h⟩⟩]


end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceOrbitExpansion


section SourceOrbitComponents
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

variable {Y : Square m} (A : OrbitExpansion T Y)

theorem OrbitExpansion.matrix_sum (t : SplitPoints r ℂ) :
    actMatrix (T.t t) Y = ∑ b ∈ A.support, (weightCharacter ℂ b t) • A.coeff b := by
  ext i j
  rw [Matrix.sum_apply,A.expand]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem OrbitExpansion.total : Y = ∑ b ∈ A.support, A.coeff b := by
  simpa [actMatrix] using A.matrix_sum 1

theorem OrbitExpansion.zero (f : Weight r → ℂ)
    (h : ∀ t, ∑ b ∈ A.support, f b * weightCharacter ℂ b t = 0)
    (b : Weight r) (hb : b ∈ A.support) : f b = 0 := by
  have hi := (linearIndependent_monoidHom (SplitPoints r ℂ) ℂ).comp _
    (character_injective (r := r))
  refine linearIndependent_iff'.mp hi A.support f ?_ b hb
  funext s
  simpa only [Finset.sum_apply,Function.comp_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using h s

theorem OrbitExpansion.in_lie (hy : Y ∈ lieSpace J) (b : Weight r) (hb : b ∈ A.support) :
    A.coeff b ∈ lieSpace J := by
  rw [mem_lieSpace]
  intro p hp
  apply A.zero (fun a => matrixDiff p (A.coeff a)) _ b hb
  intro t
  have h := (mem_lieSpace J _).mp (lie_conjugate J _ (T.inside ⟨t,rfl⟩) Y hy) p hp
  rw [A.matrix_sum,map_sum] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro a _
  rw [map_smul,smul_eq_mul,mul_comm]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceOrbitComponents


section SourceTorusOrbitWeight
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
  {Y : Square m} (A : OrbitExpansion T Y)

theorem OrbitExpansion.eigen (t : SplitPoints r ℂ) (b : Weight r) (hb : b ∈ A.support) :
    actMatrix (T.t t) (A.coeff b) = (wtEval b t : ℂ) • A.coeff b := by
  let f := LinearMap.mulLeftRight ℂ ((T.t t).val,((T.t t)⁻¹).val)
  have e (s : SplitPoints r ℂ) : f (actMatrix (T.t s) Y) = actMatrix (T.t (t*s)) Y := by
    rw [map_mul]
    change (T.t t).val * actMatrix (T.t s) Y * ((T.t t)⁻¹).val = _
    simp only [actMatrix,mul_inv_rev,Units.val_mul,mul_assoc]
  have he (l : Module.Dual ℂ (Square m)) :
      l (f (A.coeff b)) - l (A.coeff b) * weightCharacter ℂ b t = 0 := by
    apply A.zero (fun i => l (f (A.coeff i)) - l (A.coeff i) * weightCharacter ℂ i t) _ b hb
    intro s
    have h := congrArg l (e s)
    rw [A.matrix_sum,A.matrix_sum] at h
    simp only [map_sum,map_smul,smul_eq_mul,map_mul] at h
    simp only [sub_mul,Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    refine Eq.trans (Finset.sum_congr rfl ?_) (h.trans (Finset.sum_congr rfl ?_))
    · intro i _;exact mul_comm _ _
    · intro i _;ring
  apply (Module.finBasis ℂ (Square m)).repr.injective
  ext i
  let l := (Module.finBasis ℂ (Square m)).coord i
  change l (f (A.coeff b)) = l (_ • _)
  rw [map_smul,smul_eq_mul,mul_comm]
  exact sub_eq_zero.mp (he l)


end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTorusOrbitWeight


section SourceLieTangent
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
open MvPolynomial
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {Y : Square m}

def testSlot (l : Module.Dual ℂ (Module.End ℂ (Fin m → ℂ))) : Reg m ℂ :=
  ∑ i, ∑ j, X (true,i,j) * C (l (lin (Matrix.single i j 1)))

theorem eval_testSlot (v : MatrixSlot m → ℂ) (l : Module.Dual ℂ (Module.End ℂ (Fin m → ℂ))) :
    eval v (testSlot l) = l (lin (readBlock v true)) := by
  let M := readBlock v true
  have e : M = ∑ i, ∑ j, (M i j) • Matrix.single i j (1 : ℂ) := by
    simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using Matrix.matrix_eq_sum_single M
  change _ = l (lin M)
  rw [e]
  simp only [testSlot,map_sum,map_mul,eval_X,eval_C,lin,map_smul,smul_eq_mul]
  rfl

theorem eval_test_poly (v : MatrixSlot m → ℂ) (p : MatrixTest (Fin m → ℂ)) :
    eval v (bind₁ testSlot p) = test p (lin (readBlock v true)) := by
  simpa only [aeval_eq_eval,eval_testSlot,test] using aeval_bind₁ v testSlot p

theorem lie_tangent (h : Y ∈ lieSpace (neutral B)) : Tangent B.J (lin Y) := by
  intro p hp
  have k : bind₁ testSlot p ∈ matrixIdeal (neutral B) := by
    intro x hx
    rw [eval_test_poly]
    exact hp (asGL m x) hx
  have hd := matrix_diff (bind₁ testSlot p) Y
  rw [(mem_lieSpace _ _).mp h _ k] at hd
  have e (t : ℂ) : readBlock (lineSlots Y t) true = 1 + t • Y := by
    ext i j
    simp [readBlock,lineSlots,baseSlot,entriesInv,deltaSlot]
  simpa only [eval_test_poly,e,lin,map_add,map_one,map_smul] using hd

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceLieTangent


section SourceZeroWeightLie
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
open MvPolynomial
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {Y : Square m}

def expMatrix (Y : Square m) (z : ℂ) :=
  (asGL m).symm (exponentialUnit (lin Y) z)

open scoped Matrix.Norms.Operator
theorem expMatrix_deriv (Y : Square m) :
    HasDerivAt (fun z => (expMatrix Y z).val) Y 0 := by
  let l (i j : Fin m) : Module.Dual ℂ (Module.End ℂ (Fin m → ℂ)) :=
    (deltaSlot (true,i,j)).comp Matrix.toLinAlgEquiv'.symm.toLinearMap
  have e (i j : Fin m) (z : ℂ) :
      l i j (expLine (lin Y) z) = (expMatrix Y z).val i j := rfl
  have k (i j : Fin m) : l i j (lin Y) = Y i j := by
    change (Matrix.toLinAlgEquiv'.symm (Matrix.toLinAlgEquiv' Y)) i j = _
    rw [AlgEquiv.symm_apply_apply]
  change HasDerivAt (fun z i j => (expMatrix Y z).val i j) (fun i j => Y i j) 0
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  simpa only [e,k] using expLine_velocity (lin Y) (l i j)

theorem zero_weight_lie (h : Y ∈ lieSpace (neutral B)) (hc : ∀ t, actMatrix (T.t t) Y = Y) :
    Y ∈ lieSpace T.t.range := by
  apply curve_lie _ (expMatrix Y) _ _ _ _ (expMatrix_deriv Y)
  · intro z
    have he (t) : Commute (asGL m (T.t t)).val (lin Y) := by
      have e := congrArg (fun M : Square m => M * (T.t t).val) (hc t)
      simp only [actMatrix,mul_assoc,Units.inv_mul,mul_one] at e
      change lin (T.t t).val * lin Y = lin Y * lin (T.t t).val
      rw [← map_mul,← map_mul,e]
    obtain ⟨t,ht⟩ := exp_in_torus (T := T) (lie_tangent h) he z
    exact ⟨t,(asGL m).eq_symm_apply.mpr ht⟩
  · have e : exponentialUnit (lin Y) 0 = 1 := Units.ext (expLine_zero _)
    rw [expMatrix,e,map_one]
  · intro z
    rw [expMatrix,expMatrix,← map_inv]
    exact congrArg (asGL m).symm (Units.ext rfl)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceZeroWeightLie


section SourceExpTruncated
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

theorem op_pow (Y : Module.End ℂ V) (n : ℕ) : toOp (Y^n) = toOp Y ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ,pow_succ,← ih]
    rfl

theorem exp_truncated (Y : Module.End ℂ V) (n : ℕ) (h : Y^n = 0) (z : ℂ) :
    expLine Y z = truncated n Y z := by
  apply toOp.injective
  change NormedSpace.exp (z • toOp Y) = _
  simp only [NormedSpace.exp_eq_tsum ℂ]
  rw [tsum_eq_sum (s := Finset.range n)]
  · unfold truncated
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,op_pow,smul_pow,smul_smul,div_eq_mul_inv,mul_comm]
  · intro i hi
    have e := pow_eq_zero_of_le (le_of_not_gt (mt Finset.mem_range.mpr hi)) h
    rw [smul_pow,← op_pow,e,map_zero,smul_zero,smul_zero]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceExpTruncated
