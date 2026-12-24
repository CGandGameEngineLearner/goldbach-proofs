import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.Unary
import Conjectures.Bsd.ClosureP03TowerExistence.WidthLinear
import Conjectures.Bsd.ClosureP03TowerExistence.Riemann

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from EC/RR/Inputs.lean -/

section

namespace Conjectures.Bsd.SeedEcTower.RRAux

open CategoryTheory AG AG.Space

section Coh

variable {F : Type} [Field F] {X Y : Space F}

private theorem point (L : Line (pt F)) : L.euler = 1 := by
  let e : L.sects ≃ₗ[F] F := LinearEquiv.ofBijective
    (L.Γeval (show pt F (LR.self F) from ())) (L.eval_bijective (Universal.pt F))
  rw [Line.euler, euler_concentrated _ _ 0 (L.acyclic_of_affine (IsAffine.pt F)),
      ← L.equivH0.finrank_eq, e.finrank_eq, Module.finrank_self, pow_zero, Nat.cast_one, mul_one]

variable [Cohigher] [X.Projective] [Y.Projective]

private theorem finite (L : Line X) (i : ℕ) : FiniteDimensional F (L.H i) :=
  (Cohigher.field L.bundle).finite i

private theorem divisor {L M : Line X} {s : X.Fn} (hs : s ∈ (M - L).sects)
    {f : Y ⟶ X} (hd : Divisor s f) :
    M.euler = L.euler + (M.pull f).euler := by
  have h := Line.les hs hd
  have := finite L
  have := finite M
  have := finite (M.pull f)
  exact euler_add
    (Filter.eventually_atTop.mpr L.H_bounded)
    (Filter.eventually_atTop.mpr M.H_bounded)
    (Filter.eventually_atTop.mpr (M.pull f).H_bounded)
    _ _ _ h.inj_zero h.exact_b h.exact_c h.exact_a

end Coh

theorem cohomology [Cohigher] : Coh where
  euler_pt := point
  euler_iso L e := euler_equiv (L.HpullEquiv e)
  euler_divisor L T s hs hc _ hi hz :=
    divisor (s := s) (by rwa [sub_sub_cancel]) ⟨hc, fun _ => hi, hz⟩
  of_fibers L q h := Cohigher.of_fibers L.bundle q h
  of_pic h q _ := (Line.nonempty_H_equiv h q).some.injective.subsingleton
  of_pull L f g q hi _ := by
    refine ⟨fun x y => hi ?_⟩
    rw [← L.Hpull_Hpull, ← L.Hpull_Hpull,
      Subsingleton.elim (L.Hpull f q x) (L.Hpull f q y)]
  outerProduct_concentrated := Cohigher.concentrated_pi
  outerProduct_vanishes := Cohigher.vanishes_pi
  projective_pi _ _ := inferInstance
  finrank_sects L := L.equivH0.finrank_eq

theorem elliptic [Curve.ThetaPositive] [UnaryCover] [UnaryCoh] :
    EllInput where
  projective _ _ _ _ := inferInstance
  cartier E _ _ _ _ := E.cartier_sz_fst _ _
  injective L _ hn q := Line.injective_Hpull_zsmul_pi _ hn L q
  nonzero_double E F _ _ _ := by
    have := UnaryCover.infinite E F
    obtain ⟨x,hx⟩ := exists_ne (0 : E.Point F)
    obtain ⟨y,rfl⟩ := E.nsmul_surjective_algClosed F (n := 2) (by decide) x
    exact ⟨E.points F y, by rwa [← map_nsmul, Ne, EmbeddingLike.map_eq_zero_iff]⟩

theorem diagonalization : DiagInput where
  safe h _ hp hne := by
    obtain ⟨B,C,n,_,hn,hB,hC,e,_,d⟩ := h.exists_diag_p hp hne
    exact ⟨B,C,n,hn,hB,hC,e,d⟩

section Width

variable {E : Curve} {F : Type} [Field F] [E.Smooth F]

variable {I : OptI F} {ι : Type} [Fintype ι] {c : ι → Color}

variable {L : Line (E.powX F c)} {W : HMat ι}

private theorem width_insert (h : E.HasWidth I c L W)
    (j : ι) (b : pt F ⟶ (coord E c j).X F) :
    E.HasWidth I (tailColor c j) (L.pull (insertAxis E c j b))
      (W.select (Subtype.val : {i // i ≠ j} → ι)) := by
  let f : {i // i ≠ j} → ι := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have hi : (QMat.select f).Integral I.isSome (c ∘ f) c := .select (fun _ => rfl)
  have k := h.affine hi.adj ((0 : pt F ⟶ _) ≫ insertAxis E c j b)
  rw [E.lin_select_adj I c hf, HMat.pull_adj] at k
  let g : E.powX F (tailColor c j) ⟶ E.powX F c := E.pad F c f
  have e : insertAxis E c j b = g ≫ Space.translate (0 ≫ insertAxis E c j b) := by
    refine Curve.axes_ext (fun i => ?_)
    rw [Space.comp_translate, (E.axis_additive ..).add_comp, Category.assoc, Category.assoc]
    by_cases hj : i = j
    · subst i
      have h0 : g ≫ E.axis F c j = 0 :=
        E.pad_axis_of_notMem F c (f := f) (fun ⟨a, ha⟩ => a.property ha)
      rw [insertAxis_self, h0, zero_add]
      rfl
    · rw [insertAxis_ne E c j b hj, (E.axis_additive ..).zero_comp, Hom.comp_zero, add_zero]
      exact (E.pad_axis F c hf ⟨i,hj⟩).symm
  rw [e]
  exact k

private theorem double_model [CubeLaw] (h : E.HasWidth I c L W) (hd : W.Diagonal) :
    ∃ d, (∀ j, (d j : ℝ) = 4 * W.diagonal j) ∧ DoubleModel L d := by
  obtain ⟨p,hp⟩ := h.normal
  have hd' : ((4:ℕ) • W).Diagonal := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact hd.smul _
  refine ⟨fun j => ⌊((4:ℕ) • W).diagonal j⌋, fun j => ?_, fun j => p ≫ E.axis F c j, ?_⟩
  · obtain ⟨a,ha⟩ := (h.integral.nsmul 4).int_diagonal j
    dsimp only
    rw [← ha, Int.floor_intCast, ha, ← Nat.cast_smul_eq_nsmul ℝ, HMat.diagonal_smul,
      Nat.cast_ofNat]
  · rw [hp, E.width_of_diag I c (HMat.on_univ _) hd', map_sum, Curve.pairing_fintype,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_zsmul, Category.id_comp, Category.assoc]

private theorem facts [CubeLaw] : WidthFacts E I c where
  integral h := h.integral
  linear h _ hb := h.pull hb
  comp hb hc n e := by
    have ho : (1 : QMat ι ι).Integral I.isSome c c := .one
    rw [← E.lin_mul I hb hc, e, E.lin_nsmul I ho, E.lin_one]
  width_wall j b := by
    have h := Curve.HasWidth.theta_affine (E := E) (I := I) (c := c) (.unitRow j) (-b)
    rw [E.row_unitRow, Space.comp_translate, Hom.comp_neg, ← sub_eq_add_neg] at h
    exact h
  insert := width_insert
  model := double_model

end Width

theorem widths [CubeLaw] : WidthInput where
  get _ _ _ _ _ _ _ _ := facts
  base h _ _ _ φ := h.base φ

end Conjectures.Bsd.SeedEcTower.RRAux

end


/- Adapted from EC/Coord/WidthRank.lean -/

section

section

namespace Conjectures.Bsd.SeedEcTower.Curve

open AG

class WidthRank : Prop where
  finite (E : Curve) {F : Type} [Field F] [E.Smooth F] (I : OptI F)
    {ι : Type} (c : ι → Color) (W : HMat ι) :
    Module.Finite F (E.width I c W).sects
  finrank (E : Curve) {F : Type} [Field F] [E.Smooth F] (I : OptI F)
    {ι : Type} {c : ι → Color} {W : HMat ι} {s : Finset ι}
    (hW : W.Standard I.isSome c) (hs : W.On s) (hp : W.PosDefOn s) :
    (Module.finrank F (E.width I c W).sects : ℝ) = (W.restr s).det

end Conjectures.Bsd.SeedEcTower.Curve

end

end


/- Adapted from EC/Coord/RankProof.lean -/

section

namespace Conjectures.Bsd.SeedEcTower.Curve

open AG

private noncomputable def sectsRestr (E : Curve)
    {F : Type} [Field F] [E.Smooth F] (I : OptI F)
    {ι : Type} (c : ι → Color) {W : HMat ι} {s : Finset ι} (h : W.On s) :
    (E.width I (c ∘ ((↑) : s → ι)) (W.restr s)).sects ≃ₗ[F]
      (E.width I c W).sects := by
  rw [← E.width_restr_of_on I c h]
  exact LinearEquiv.ofBijective _ (E.axes_Γpull_bijective c Subtype.val_injective _)

theorem widthRank [CubeLaw] [RR] [Cohigher] : WidthRank where
  finite E {F} _ _ I {ι} c W := by
    obtain ⟨s,hs⟩ := W.exists_on
    refine (Module.Finite.equiv_iff (E.sectsRestr I c hs)).mp ?_
    have := RR.projective E F (c ∘ ((↑) : s → ι))
    exact Line.GoodBaseChange.finite_sects (Cohigher.field _)
  finrank E {_} _ _ I {_ c _ s} h hs hp := by
    rw [← (E.sectsRestr I c hs).finrank_eq]
    exact (E.hasWidth I (h.restr s)).finrank_sects hp.restr

end Conjectures.Bsd.SeedEcTower.Curve

end


namespace Conjectures.Bsd.SeedEcTower.Curve

theorem infinitePointsKB (E : Curve) : Infinite (E.Point KB) := by
  have sur : Function.Surjective (fun P : E.Point KB => P.x) := by
    intro x
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq
      (x ^ 3 + E.a * x + E.b : KB) (show 0 < (2 : ℕ) by decide)
    exact ⟨E.affine x y hy, rfl⟩
  exact Infinite.of_surjective _ sur

end Conjectures.Bsd.SeedEcTower.Curve

/- Adapted from EC/Coord/Detect.lean -/

section

section

namespace Conjectures.Bsd.SeedEcTower

open CategoryTheory AG AG.Space

theorem AG.Space.Dense.sect_ext {A : Type} [CommRing A] [IsLocalRing A]
    {X : Space A} (h : X.Dense Set.univ)
    {L : Line X} {s t : X.Fn} (hs : s ∈ L.sects) (ht : t ∈ L.sects)
    (e : ∀ x : X (LR.self A), s x = t x) : s = t :=
  sub_eq_zero.mp (h.eq_zero_value (L.sects.sub_mem hs ht) fun p _ =>
    sub_eq_zero.mpr (e (value p)))

namespace Curve

variable (E : Curve) {ι : Type}

theorem dense_X_kb : (E.X KB).Dense Set.univ := by
  letI := Conjectures.Bsd.SeedEcTower.Curve.infinitePointsKB E
  have := Infinite.of_injective _ (E.points KB).injective
  exact dense_of_infinite Set.infinite_univ

theorem dense_powX_kb (c : ι → Color) : (E.powX KB c).Dense Set.univ :=
  (AG.Space.Dense.pi fun i => ((c i).curve E).dense_X_kb).mono (Set.subset_univ _)

theorem width_point {F : Type} [Field F] [E.Smooth F]
    (I : OptI F) (c : ι → Color) (W : HMat ι) (p : pt F ⟶ E.powX F c) :
    (E.width I c W).pull p = 0 := by
  obtain ⟨s,h⟩ := W.exists_on
  rw [E.width_of_on I c h]
  simp only [Line.pull_sum]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [widthTerm]
  split
  · rw [Line.pull_zsmul, axisLine, ← Line.pull_comp, theta_pt, smul_zero]
  simp only [cross, poincare, Line.pull_add, Line.pull_zsmul, Line.pull_sub,
    ← Line.pull_comp, theta_pt, add_zero, sub_zero, smul_zero]

end Curve

end Conjectures.Bsd.SeedEcTower

end

end


/- Adapted from EC/Coord/Kunneth.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open CategoryTheory AG AG.Space

open scoped TensorProduct

private lemma interpolate {k : Type} [Field k] {M : Type*} [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] {ι : Type*} (ev : ι → M →ₗ[k] k)
    (detect : ∀ x, (∀ i, ev i x = 0) → x = 0) :
    ∃ s : Finset ι, ∃ u : s → M, ∀ x : M, ∑ i : s, ev i x • u i = x := by
  classical
  let f (s : Finset ι) : M →ₗ[k] (s → k) :=
    LinearMap.pi (fun i : s => ev i)
  have mem (s : Finset ι) (x) : x ∈ (f s).ker ↔ ∀ i ∈ s, ev i x = 0 :=
    LinearMap.mem_ker.trans (funext_iff.trans Subtype.forall)
  obtain ⟨_, ⟨s,rfl⟩, h⟩ := WellFoundedLT.exists_minimal inferInstance
    (Set.range (fun s => (f s).ker)) ⟨_,∅,rfl⟩
  have hz : (f s).ker = ⊥ := by
    refine le_bot_iff.mp fun x hx => detect x (fun i => ?_)
    have le : (f s).ker ≤ (f (insert i s)).ker :=
      h ⟨_,rfl⟩ (fun y hy => (mem _ y).mpr fun j hj =>
        (mem _ y).mp hy j (Finset.mem_insert_of_mem hj))
    exact (mem _ x).mp (le hx) i (Finset.mem_insert_self ..)
  obtain ⟨g,hg⟩ := (f s).exists_leftInverse_of_injective hz
  refine ⟨s, fun i => g (Pi.single i 1), fun x => ?_⟩
  simp only [← map_smul, ← map_sum]
  refine (congrArg g ?_).trans (LinearMap.congr_fun hg x)
  funext j
  change _ = ev j x
  simp [Pi.single_apply]

namespace AG.Line

variable {k : Type} [Field k] {X : Space k} {L M : Line X}

private def ε (L : Line X) (p : X (LR.self k)) : L.sects →ₗ[k] k :=
  (Fn.eval p).toLinearMap.comp (L.sects.restrictScalars k).subtype

private lemma ε_inj (hX : X.Dense Set.univ) {s t : L.sects}
    (h : ∀ p, ε L p s = ε L p t) : s = t :=
  Subtype.ext (hX.sect_ext s.property t.property h)

private lemma ε_mul (s : L.sects) (t : M.sects) (p : X (LR.self k)) :
    ε (L+M) p (L.Γmul M s t) = ε L p s * ε M p t := rfl

private def slice (f : X ⟶ X) (h : L.pull f = M) : L.sects →ₗ[k] M.sects where
  toFun s := ⟨f.comap s.val, h ▸ L.comap_mem f s.property⟩
  map_add' _ _ := Subtype.ext (map_add f.comap _ _)
  map_smul' _ _ := Subtype.ext (map_smul f.comap _ _)

private lemma ε_slice (f : X ⟶ X) (h : L.pull f = M) (s : L.sects) (p) :
    ε M p (slice f h s) = ε L (f p) s := rfl

private lemma kunneth_aux (hX : X.Dense Set.univ) (L M : Line X)
    [FiniteDimensional k L.sects]
    (f g : X (LR.self k) → (X ⟶ X))
    (fg : ∀ x y, f y x = g x y) (same : ∀ x, f x x = x)
    (hf : ∀ y, (L + M).pull (f y) = L)
    (hg : ∀ x, (L + M).pull (g x) = M)
    (left : ∀ x y (s : L.sects), ε L (g x y) s = ε L x s)
    (right : ∀ x y (t : M.sects), ε M (g x y) t = ε M y t) :
    Function.Bijective (TensorProduct.lift (L.Γmul M)) := by
  obtain ⟨S,u,hu⟩ := interpolate (ε L)
    (fun s hs => ε_inj hX (fun p => by rw [hs, map_zero]))
  let inv (z : (L+M).sects) : L.sects ⊗[k] M.sects :=
    ∑ i : S, u i ⊗ₜ slice (g i) (hg i) z
  constructor
  · refine Function.LeftInverse.injective (g := inv) ?_
    intro v
    induction v using TensorProduct.inductionWithZero with
    | zero => simp [inv]
    | add x y hx hy =>
        refine Eq.trans ?_ (congrArg₂ (· + ·) hx hy)
        simp only [inv, map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
    | tmul s t =>
        have e (x) : slice (g x) (hg x) (L.Γmul M s t) = ε L x s • t := by
          refine ε_inj hX (fun y => ?_)
          rw [ε_slice, ε_mul, left, right, map_smul, smul_eq_mul]
        simp only [inv, TensorProduct.lift.tmul, e]
        simp only [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, hu]
  · intro z
    refine ⟨inv z, ε_inj hX fun y => ?_⟩
    have h := congrArg (ε L y) (hu (slice (f y) (hf y) z))
    simp only [map_sum, map_smul, ε_slice, same, fg, smul_eq_mul] at h
    simp only [inv, map_sum, TensorProduct.lift.tmul, ε_mul, ε_slice]
    refine Eq.trans ?_ h
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

open scoped Pointwise in

lemma sects_mul_of_kunneth (h : Function.Surjective (TensorProduct.lift (L.Γmul M))) :
    (L+M).sects.restrictScalars k =
      (L.sects.restrictScalars k) * (M.sects.restrictScalars k) := by
  refine le_antisymm ?_ (Submodule.mul_le.mpr (fun _ hs _ ht => mul_mem hs ht))
  have mem (v) : (TensorProduct.lift (L.Γmul M) v).val ∈
      L.sects.restrictScalars k * M.sects.restrictScalars k := by
    induction v using TensorProduct.inductionWithZero with
    | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
    | add _ _ hs ht =>
        rw [map_add]
        exact add_mem hs ht
    | tmul s t =>
        rw [TensorProduct.lift.tmul, Γmul_val]
        exact Submodule.mul_mem_mul s.property t.property
  intro x hx
  obtain ⟨v,hv⟩ := h ⟨x,hx⟩
  have := mem v
  rw [hv] at this
  exact this

end AG.Line

namespace Curve

variable (E : Curve) {ι : Type} (I : OptI KB) (c : ι → Color)



open scoped Classical in

private def keep (S : Set ι) (x : (E.powX KB c) (LR.self KB)) : (E.powX KB c) ⟶ (E.powX KB c) :=
  Hom.pi fun i => if i ∈ S then E.axis KB c i
    else (((E.powX KB c)).toPt ≫ ofValue x) ≫ E.axis KB c i

variable (S : Set ι) (x y : E.powX KB c (LR.self KB))

open scoped Classical in

private lemma keep_axis (i : ι) :
    E.keep c S x ≫ E.axis KB c i = if i ∈ S then E.axis KB c i
      else (((E.powX KB c)).toPt ≫ ofValue x) ≫ E.axis KB c i := rfl

open scoped Classical in

private lemma keep_apply (i : ι) :
    E.keep c S x y i = if i ∈ S then y i else x i := by
  change (E.keep c S x ≫ E.axis KB c i) y = _
  rw [keep_axis]
  split
  · rfl
  · change value (ofValue x) i = _
    rw [value_ofValue]

variable {A B : HMat ι} {s t : Finset ι}

private lemma pull_keep (h : A.On s) (hs : ∀ i ∈ s, i ∈ S) :
    (E.width I c A).pull (E.keep c S x) = E.width I c A := by
  refine (E.width_pull_eq I c h (y := 𝟙 (E.powX KB c)) ?_).trans (Line.pull_id _)
  intro i hi
  rw [E.keep_axis, ite_eq_left (hs i hi), Category.id_comp]

private lemma pull_keep_zero (h : A.On s) (hs : ∀ i ∈ s, i ∉ S) :
    (E.width I c A).pull (E.keep c S x) = 0 := by
  rw [E.width_pull_eq I c h (y := ((E.powX KB c)).toPt ≫ ofValue x)]
  · rw [Line.pull_comp, width_point, Line.pull_zero]
  · intro i hi
    rw [E.keep_axis, ite_eq_right (hs i hi)]

variable [WidthRank]

theorem kunneth_width (hA : A.On s) (hB : B.On t) (hd : Disjoint s t) :
    Function.Bijective (TensorProduct.lift ((E.width I c A).Γmul (E.width I c B))) := by
  classical
  have := WidthRank.finite E I c A
  apply Line.kunneth_aux (E.dense_powX_kb c) _ _ (E.keep c s)
    (E.keep c (s : Set ι)ᶜ)
  · intro x y
    funext i
    by_cases h : i ∈ s <;> simp [keep_apply, h]
  · intro x
    funext i
    simp [keep_apply]
  · intro y
    rw [Line.pull_add, E.pull_keep I c _ y hA (fun _ hi => hi),
      E.pull_keep_zero I c _ y hB, add_zero]
    exact fun _ ht hs => Finset.disjoint_left.mp hd hs ht
  · intro x
    have h : ∀ i ∈ t, i ∈ (s : Set ι)ᶜ :=
      fun _ ht hs => Finset.disjoint_left.mp hd hs ht
    rw [Line.pull_add, E.pull_keep I c _ x hB h, E.pull_keep_zero I c _ x hA, zero_add]
    exact fun _ hs hn => hn hs
  · intro x y z
    exact E.width_sect_apply I c hA z.property (fun i hi => by simp [keep_apply, hi])
  · intro x y z
    apply E.width_sect_apply I c hB z.property
    intro i hi
    rw [keep_apply, ite_eq_left]
    exact fun hs => Finset.disjoint_left.mp hd hs hi

open scoped Pointwise in

theorem sects_mul_width (hA : A.On s) (hB : B.On t) (hd : Disjoint s t) :
    (E.width I c A + E.width I c B).sects.restrictScalars KB =
      (E.width I c A).sects.restrictScalars KB * (E.width I c B).sects.restrictScalars KB :=
  Line.sects_mul_of_kunneth (E.kunneth_width I c hA hB hd).2

end Curve

end Conjectures.Bsd.SeedEcTower

end

end

end
