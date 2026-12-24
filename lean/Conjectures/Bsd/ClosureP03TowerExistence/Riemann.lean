import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.Widths
import Conjectures.Bsd.ClosureP03TowerExistence.TowerAlgebra

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from EC/RR/API.lean -/

section

section

namespace Conjectures.Bsd.SeedEcTower.Curve

open AG Module

inductive RRCase {ι : Type} [Finite ι] (W : HMat ι) : ℕ → Prop
  | pos (hp : W.PosDef) : RRCase W 0
  | neg (hn : (-W).PosDef) : RRCase W (Nat.card ι)
  | surface (h2 : Nat.card ι = 2) (hn : W.complexDet < 0) : RRCase W 1

class RR : Prop where
  projective (E : Curve) (A : Type) [CommRing A] [E.Smooth A]
    {ι : Type} [Finite ι] (c : ι → Color) :
    (E.powX A c).Projective

  rings {E : Curve} {A : Type} [CommRing A] [E.Smooth A]
    {ι : Type} [Finite ι] {c : ι → Color} {I : OptI A}
    {L : Line (E.powX A c)} {W : HMat ι} (h : E.HasWidth I c L W)
    {q : ℕ} (hc : RRCase W q) :
    L.Concentrated q ∧ L.GoodBaseChange

  fields {E : Curve} {F : Type} [Field F] [E.Smooth F]
    {ι : Type} [Finite ι] {c : ι → Color} {I : OptI F}
    {L : Line (E.powX F c)} {W : HMat ι} (h : E.HasWidth I c L W)
    {q : ℕ} (hc : RRCase W q) :
    (finrank F (L.H q) : ℝ) = W.det ∧ finrank F L.sects = finrank F (L.H 0)

namespace HasWidth

variable [RR] {E : Curve} {ι : Type} [Finite ι] {c : ι → Color} {W : HMat ι}

section

variable {A : Type} [CommRing A] [E.Smooth A] {I : OptI A} {L : Line (E.powX A c)}

variable (h : E.HasWidth I c L W)

include h

lemma concentrated_case {q} (hc : RRCase W q) : L.Concentrated q := (RR.rings h hc).1

lemma good_case {q} (hc : RRCase W q) : L.GoodBaseChange := (RR.rings h hc).2

lemma acyclic (hp : W.PosDef) : L.Acyclic := h.concentrated_case (.pos hp)

lemma goodBaseChange (hp : W.PosDef) : L.GoodBaseChange := h.good_case (.pos hp)

end

variable {F : Type} [Field F] [E.Smooth F] {I : OptI F} {L : Line (E.powX F c)}

variable (h : E.HasWidth I c L W)

include h

lemma finrank_case {q} (hc : RRCase W q) :
    (finrank F (L.H q) : ℝ) = W.det := (RR.fields h hc).1

lemma finrank_sects (hp : W.PosDef) :
    (finrank F L.sects : ℝ) = W.det := by
  obtain ⟨a,b⟩ := RR.fields h (.pos hp)
  rwa [b]

lemma finite_sects_field (hp : W.PosDef) : Module.Finite F L.sects := by
  have hp' : 0 < (finrank F L.sects : ℝ) :=
    (h.finrank_sects hp).symm ▸ hp.det_pos
  exact Module.finite_of_finrank_pos (Nat.cast_pos.mp hp')

end HasWidth

end Conjectures.Bsd.SeedEcTower.Curve

end

end


/- Adapted from EC/RR/Double.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.RRAux

open CategoryTheory AG AG.Space

variable {ι : Type} [Fintype ι]

variable {E : Curve} {F : Type} [Field F] {c : ι → Color}

lemma pic_pt (L : Line (pt F)) : L.pic = 0 := by
  obtain ⟨s,hs⟩ := (Universal.pt F).ff.line L
  exact Line.pic_eq_zero.mpr ⟨s, hs.mem, hs.unit⟩

private lemma pic_const {Y Z : Space F} (b : pt F ⟶ Z) (L : Line Z) :
    (Y.toPt ≫ b).pic L.pic = 0 := by
  rw [comp_pic, ← Line.pic_pull L b, pic_pt, map_zero]

variable [E.Smooth F]

def DoubleModel (L : Line (E.powX F c)) (d : ι → ℤ) : Prop :=
  ∃ t : ∀ j, pt F ⟶ (coord E c j).X F,
    (L.pull (2 • 𝟙 _)).pic =
      ∑ j, (d j • (E.axisLine F c j).pic +
            ((coord E c j).poincare (E.axis F c j) (toPt _ ≫ t j)).pic)

def index (d : ι → ℤ) : ℕ :=
  ∑ j, if d j < 0 then 1 else 0

private def factor (d : ℤ) (b : pt F ⟶ E.X F) : Line (E.X F) :=
  d • E.theta F + E.poincare (𝟙 _) (toPt _ ≫ b)

private lemma hasDiv (d : ℤ) (b : pt F ⟶ E.X F) :
    (factor d b).HasDiv d ((E.points F).symm (-b)) := by
  rw [factor, Line.HasDiv, (E.points F).apply_symm_apply, neg_neg,
    map_add, map_zsmul, E.pic_poincare, id_pic, pic_const,
    Space.translate, sub_smul, one_smul, add_zero, ← add_sub_assoc]
  rw [add_sub_right_comm]

variable {L : Line (E.powX F c)} {d : ι → ℤ}

variable {t : ∀ j, pt F ⟶ (coord E c j).X F}

private def term (d : ι → ℤ) (j : ι) (b : pt F ⟶ (coord E c j).X F) :=
  d j • (E.axisLine F c j).pic +
    ((coord E c j).poincare (E.axis F c j) (toPt _ ≫ b)).pic

private def extLine (d : ι → ℤ) (t : ∀ j, pt F ⟶ (coord E c j).X F) :
    Line (E.powX F c) :=
  ∑ j, (factor (d j) (t j)).pull (E.axis F c j)

private lemma extLine_pic : (extLine d t).pic = ∑ j, term d j (t j) := by
  rw [extLine, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [factor, Line.pull_add, Line.pull_zsmul, Curve.pull_poincare,
    map_add, map_zsmul, term]
  rfl

section Twist

variable [CubeLaw]

omit [Fintype ι] in

private lemma pic_wall (j : ι) (b : pt F ⟶ (coord E c j).X F) :
    ((wall E c j b).pull (2 • 𝟙 _)).pic =
      ((wall E c j 0).pull (2 • 𝟙 _)).pic -
        ((coord E c j).poincare (E.axis F c j) (toPt _ ≫ (2 • b))).pic := by
  have e : (2 • 𝟙 _) ≫ E.axis F c j = 2 • E.axis F c j :=
    Hom.ext _ _ fun x => pi_nsmul_apply 2 x j
  rw [wall_zero, wall, Curve.axisLine, ← Line.pull_comp, Hom.comp_sub,
    ← Line.pull_comp, e]
  have e' : (2 • 𝟙 (E.powX F c)) ≫ toPt _ ≫ b = toPt _ ≫ b := rfl
  rw [e', Line.pic_pull, Line.pic_pull, Curve.pic_theta_sub, pic_const, add_zero,
    Curve.pic_poincare_nsmul_left, Hom.comp_nsmul, Curve.pic_poincare_nsmul_right]

omit [Fintype ι] in

private lemma term_twist (j : ι) (a b : pt F ⟶ (coord E c j).X F) :
    term d j (a-b) =
      term d j a - ((coord E c j).poincare (E.axis F c j) (toPt _ ≫ b)).pic := by
  rw [term, term, Hom.comp_sub, Curve.pic_poincare_sub_right, add_sub_assoc]

private lemma twist_model
    (h : (L.pull (2 • 𝟙 _)).pic = ∑ i, term d i (t i))
    (j : ι) (b : pt F ⟶ (coord E c j).X F) :
    ∃ t', t' j = t j - 2 • b ∧
      ((L - wall E c j 0 + wall E c j b).pull (2 • 𝟙 _)).pic =
        (extLine d t').pic := by
  classical
  let t' := Function.update t j (t j - 2 • b)
  have ht : t' j = t j - 2 • b := Function.update_self ..
  have s : (∑ i ∈ Finset.univ.erase j, term d i (t' i)) =
      ∑ i ∈ Finset.univ.erase j, term d i (t i) :=
    Finset.sum_congr rfl fun i hi =>
      congrArg (term d i) (Function.update_of_ne (Finset.mem_erase.mp hi).1 ..)
  refine ⟨t', ht, ?_⟩
  rw [Line.pull_add, Line.pull_sub, map_add, map_sub, pic_wall j b,
    ← add_sub_assoc, sub_add_cancel, h, extLine_pic,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  rw [ht, term_twist, s, add_sub_assoc]

end Twist

variable [EllInput] [IsAlgClosed F]

private lemma good_twist (a : pt F ⟶ E.X F) :
    ∃ b, a - (2:ℕ) • b ≠ 0 := by
  by_cases h : a = 0
  · obtain ⟨b,hb⟩ := EllInput.nonzero_double E F
    exact ⟨b, by rw [h, zero_sub, neg_ne_zero]; exact hb⟩
  · exact ⟨0, by rw [smul_zero, sub_zero]; exact h⟩

variable [Coh]

private lemma descend {q : ℕ} {M : Line (E.powX F c)}
    (h : (L.pull (2 • 𝟙 _)).pic = M.pic) (hM : Subsingleton (M.H q)) :
    Subsingleton (L.H q) := by
  have := power_projective E F c
  exact subsingleton_double _ (Coh.of_pic h hM)

variable [UnaryRR]

lemma DoubleModel.concentrated (h : DoubleModel L d) (hd : ∀ j, d j ≠ 0) :
    L.Concentrated (index d) := by
  obtain ⟨t,ht⟩ := h
  have hp : (L.pull (2 • 𝟙 _)).pic = (extLine d t).pic := ht.trans extLine_pic.symm
  have hm : (extLine d t).Concentrated (index d) := by
    letI : ∀ i, ((coord E c i).X F).Projective := fun i => EllInput.projective _ _
    refine Coh.outerProduct_concentrated (fun j => factor (d j) (t j)) (fun j => if d j < 0 then 1 else 0) ?_
    intro j
    split
    · exact (hasDiv ..).concentrated_one ‹_›
    · exact (hasDiv ..).acyclic (lt_of_le_of_ne (le_of_not_gt ‹_›) (hd j).symm)
  intro i hi
  exact descend hp (hm i hi)

lemma DoubleModel.twist [CubeLaw] (h : DoubleModel L d)
    (j : ι) (h0 : d j = 0) :
    ∃ b, (L - wall E c j 0 + wall E c j b).Vanishes := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨b,hb⟩ := good_twist (t j)
  obtain ⟨t',hj,hp⟩ := twist_model ht j b
  have hm : (extLine d t').Vanishes := by
    letI : ∀ i, ((coord E c i).X F).Projective := fun i => EllInput.projective _ _
    refine Coh.outerProduct_vanishes (fun i => factor (d i) (t' i)) j
      ((hasDiv ..).vanishes h0 ?_)
    simpa only [Ne, AddEquiv.map_eq_zero_iff, neg_eq_zero, hj] using hb
  exact ⟨b, fun i => descend hp (hm i)⟩

end Conjectures.Bsd.SeedEcTower.RRAux

end

end


/- Adapted from EC/RR/WidthInput.lean -/

section

section

namespace Conjectures.Bsd.SeedEcTower.RRAux

open CategoryTheory AG AG.Space

structure WidthFacts (E : Curve) {F : Type} [Field F] [E.Smooth F]
    (I : OptI F) {ι : Type} [Fintype ι] (c : ι → Color) : Prop where
  integral {L W} : E.HasWidth I c L W → W.Integral I.isSome c

  linear {L W} (h : E.HasWidth I c L W) {B : QMat ι ι}
    (hB : B.Integral I.isSome c c) :
    E.HasWidth I c (L.pull (E.lin I c c B)) (W.pull B)

  comp {B C : QMat ι ι} (hB : B.Integral I.isSome c c) (hC : C.Integral I.isSome c c)
    (n : ℕ) (he : B * C = n • 1) :
    E.lin I c c C ≫ E.lin I c c B = n • 𝟙 _

  width_wall (j : ι) (b : pt F ⟶ (coord E c j).X F) :
    E.HasWidth I c (wall E c j b) (QMat.unitRow j).sq

  insert {L W} (h : E.HasWidth I c L W)
    (j : ι) (b : pt F ⟶ (coord E c j).X F) :
    E.HasWidth I (tailColor c j) (L.pull (insertAxis E c j b))
      (W.select (Subtype.val : {i // i ≠ j} → ι))

  model {L W} (h : E.HasWidth I c L W) (hW : W.Diagonal) :
    ∃ d, (∀ j, (d j : ℝ) = 4 * W.diagonal j) ∧ DoubleModel L d

class WidthInput : Prop where
  get (E : Curve) {F : Type} [Field F] [E.Smooth F]
    (I : OptI F) {ι : Type} [Fintype ι] (c : ι → Color) : WidthFacts E I c

  base {E : Curve} {A : Type} [CommRing A] [E.Smooth A]
    {I : OptI A} {ι : Type} {c : ι → Color} {L W} (h : E.HasWidth I c L W)
    {F : Type} [Field F] [E.Smooth F] (φ : A →+* F) :
    E.HasWidth (I.map φ) c (L.base φ) W

class DiagInput : Prop where
  safe {ι : Type} [Finite ι] {c : ι → Color} {g : Prop} {W : HMat ι}
    (h : W.Integral g c) {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) :
    ∃ (B C : QMat ι ι) (n : ℕ), ¬ p ∣ n ∧ B.Integral g c c ∧ C.Integral g c c ∧
      B * C = n • 1 ∧ (W.pull B).Diagonal

end Conjectures.Bsd.SeedEcTower.RRAux

end

end


/- Adapted from EC/RR/Characteristic.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.RRAux

open CategoryTheory AG AG.Space QMat

variable {E : Curve} {F : Type} [Field F] [E.Smooth F] {I : OptI F}

private def Good (E : Curve) [E.Smooth F] (I : OptI F)
    {ι : Type} [Finite ι] (c : ι → Color) (W : HMat ι) : Prop :=
  ∀ (L : Line (E.powX F c)), E.HasWidth I c L W → L.euler = W.complexDet

section

variable {ι : Type} [Fintype ι] {c : ι → Color} {L : Line (E.powX F c)} {W : HMat ι}

variable [WidthInput]

private lemma width_sub (j : ι) (b : pt F ⟶ (coord E c j).X F)
    (h : E.HasWidth I c L (W + (unitRow j).sq)) :
    E.HasWidth I c (L - wall E c j b) W := by
  have hz := h.add (((WidthInput.get E I c).width_wall j b).neg)
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, add_sub_cancel_right] at hz
  exact hz

variable [Coh] [EllInput]

variable (ih : ∀ (j : ι) (V : HMat {i // i ≠ j}), Good E I (tailColor c j) V)

include ih

private lemma euler_step (j : ι) (b : pt F ⟶ (coord E c j).X F)
    (h : E.HasWidth I c L (W + (unitRow j).sq)) :
    L.euler = (W + (unitRow j).sq).complexDet ↔
      (L - wall E c j b).euler = W.complexDet := by
  rw [euler_axis L j b, ih j _ _ ((WidthInput.get E I c).insert h j b),
    complexDet_step, add_left_inj]

private lemma step (j : ι) :
    Good E I c W ↔ Good E I c (W + (unitRow j).sq) := by
  constructor
  · intro h L hL
    exact (euler_step ih j 0 hL).mpr (h _ (width_sub j 0 hL))
  · intro h L hL
    have h' := hL.add ((WidthInput.get E I c).width_wall j 0)
    simpa only [add_sub_cancel_right] using (euler_step ih j 0 h').mp (h _ h')

private lemma euler_twist (j : ι) (b : pt F ⟶ (coord E c j).X F)
    (h : E.HasWidth I c L W) :
    L.euler = (L - wall E c j 0 + wall E c j b).euler := by
  have w := WidthInput.get E I c
  have h' := (h.add (w.width_wall j 0).neg).add (w.width_wall j b)
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, sub_add_cancel] at h'
  rw [euler_axis L j 0, euler_axis (L - _ + _) j b, add_sub_cancel_right,
    ih j _ _ (w.insert h j 0), ih j _ _ (w.insert h' j b)]

private lemma good_zero [IsAlgClosed F] [UnaryRR] [CubeLaw] [Nonempty ι] :
    Good E I c 0 := by
  intro L h
  let j : ι := Classical.ofNonempty
  obtain ⟨d,hd,hm⟩ := (WidthInput.get E I c).model h .zero
  have hj : d j = 0 := by
    have hx := hd j
    have hz : (0 : HMat ι).diagonal j = 0 := rfl
    simp [hz] at hx
    exact hx
  obtain ⟨b,hb⟩ := hm.twist j hj
  rw [complexDet_zero, euler_twist ih j b h]
  exact euler_zero _ _ hb

omit ih

private lemma move {B : QMat ι ι} (hB : B.Integral I.isSome c c)
    (he : B * B = 1) (h : Good E I c (W.pull B)) :
    Good E I c W := by
  intro L hL
  have w := WidthInput.get E I c
  have hi := w.comp hB hB 1 (by rwa [one_smul])
  rw [one_smul] at hi
  let e : E.powX F c ≅ E.powX F c := ⟨_,_,hi,hi⟩
  have := power_projective E F c
  have h' : (L.pull e.hom).euler = (W.pull B).complexDet :=
    h _ (w.linear hL hB)
  rw [Coh.euler_iso L e, h', complexDet_move _ hB he]

omit [WidthInput] in

private lemma good_empty [IsEmpty ι] : Good E I c W := by
  intro L _
  have := power_projective E F c
  let e : pt F ≅ E.powX F c := (piEmptyIso _).symm
  rw [Coh.euler_iso L e, Coh.euler_pt, complexDet_empty]

include ih

private lemma dimension_step [IsAlgClosed F] [UnaryRR] [CubeLaw] :
    Good E I c W := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact good_empty
  intro L hL
  have h := integral_induction (Good E I c) (good_zero ih) (fun _ _ => step ih)
    (fun _ _ _ => move) W ((WidthInput.get E I c).integral hL)
  exact h L hL

end

variable [Coh] [EllInput] [WidthInput] [UnaryRR] [CubeLaw] [IsAlgClosed F]

private lemma good_all (n : ℕ) : ∀ {ι : Type} [Finite ι], Nat.card ι = n →
    ∀ (c : ι → Color) (W : HMat ι), Good E I c W := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι _ hn c W
    classical
    let := Fintype.ofFinite ι
    refine dimension_step fun j V => ih _ ?_ rfl _ V
    rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_lt (x := j) (not_not.mpr rfl)

theorem euler_eq {ι : Type} [Finite ι] {c : ι → Color} {L W}
    (h : E.HasWidth I c L W) :
    L.euler = W.complexDet :=
  good_all _ rfl _ _ _ h

end Conjectures.Bsd.SeedEcTower.RRAux

end

end


/- Adapted from EC/RR/Concentration.lean -/

section

namespace Conjectures.Bsd.SeedEcTower.RRAux

open CategoryTheory AG AG.Space

variable {F : Type} [Field F]

private lemma good_prime (h : (2:F) ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ∀ n : ℕ, ¬ p ∣ n → (n:F) ≠ 0 := by
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp|hp
  · refine ⟨_, hp, fun hz => h ?_, fun n => mt (ringChar.spec F n).mp⟩
    simpa using (ringChar.spec F 2).mpr (hz ▸ dvd_rfl)
  · refine ⟨3, by decide, by decide, fun n hn hz => hn ?_⟩
    exact dvd_trans (hp.symm ▸ dvd_zero _) ((ringChar.spec F _).mp hz)

variable {ι : Type}

private lemma isUnit_safe [Finite ι] {B C : QMat ι ι}
    {n : ℕ} (he : B * C = n • 1) (hn : n ≠ 0) : IsUnit B := by
  apply QMat.isUnit_of_mul_eq_one (B := (n : ℝ)⁻¹ • C)
  rw [QMat.mul_smul, he, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀]
  exact_mod_cast hn

private lemma diagonal_ne [Finite ι] {V : HMat ι}
    (hv : V.Diagonal) (hu : IsUnit V.mat) (j : ι) :
    V.diagonal j ≠ 0 := by
  rw [hv.eq_diag, HMat.mat_diag] at hu
  have hz := QMat.isUnit_diag.mp hu j
  exact fun h => hz (by rw [h]; rfl)

private lemma index_le [Fintype ι] (d : ι → ℤ) : index d ≤ Nat.card ι := by
  calc
    index d ≤ ∑ _j : ι, (1 : ℕ) :=
      Finset.sum_le_sum fun j _ => by split <;> decide
    _ = Nat.card ι := by simp [Nat.card_eq_fintype_card]

private lemma index_pos [Fintype ι] {V : HMat ι} {d : ι → ℤ}
    (hd : ∀ j, (d j : ℝ) = 4 * V.diagonal j) (h : V.PosDef) :
    index d = 0 := by
  refine Finset.sum_eq_zero fun j _ => ite_eq_right ?_
  have hj : 0 < (d j : ℝ) := (hd j).symm ▸ mul_pos (by norm_num) (h.diagonal_pos j)
  exact not_lt_of_gt (by exact_mod_cast hj)

private lemma index_neg [Fintype ι] {V : HMat ι} {d : ι → ℤ}
    (hd : ∀ j, (d j : ℝ) = 4 * V.diagonal j) (h : (-V).PosDef) :
    index d = Nat.card ι := by
  have hz (j : ι) : d j < 0 := by
    rw [← Int.cast_lt_zero (R := ℝ), hd]
    exact mul_neg_of_pos_of_neg (by norm_num) (by simpa using h.diagonal_pos j)
  simp [index,hz,Nat.card_eq_fintype_card]

variable [EllInput] [Coh] [WidthInput] [DiagInput] [UnaryRR]

variable [Finite ι] {E : Curve} [E.Smooth F] [IsAlgClosed F]

variable {I : OptI F} {c : ι → Color} {L : Line (E.powX F c)} {W : HMat ι}

private lemma concentration (h : E.HasWidth I c L W) (hu : IsUnit W.mat) :
    ∃ q, q ≤ Nat.card ι ∧ L.Concentrated q ∧
      (W.PosDef → q = 0) ∧ ((-W).PosDef → q = Nat.card ι) := by
  let := Fintype.ofFinite ι
  have w := WidthInput.get E I c
  obtain ⟨p,hp,h2,hp'⟩ := good_prime (Conjectures.Bsd.SeedEC.Curve.Smooth.two (E := E) (R := F)).ne_zero
  obtain ⟨B,C,n,hpn,hB,hC,he,hdiag⟩ := DiagInput.safe (w.integral h) hp h2
  have hb := isUnit_safe he (fun hz => hpn (hz ▸ dvd_zero _))
  have hu' : IsUnit (W.pull B).mat := ((QMat.isUnit_adj.mpr hb).mul hu).mul hb
  obtain ⟨d,hd,hm⟩ := w.model (w.linear h hB) hdiag
  have hne (j : ι) : d j ≠ 0 := by
    rw [← Int.cast_ne_zero (α := ℝ), hd]
    exact mul_ne_zero (by norm_num) (diagonal_ne hdiag hu' j)
  refine ⟨_,index_le d, ?_, fun hz => index_pos hd (hz.pull (QMat.isUnit_iff_isFullCol.mp hb)), ?_⟩
  · refine concentrated_pull L (E.lin I c c B) (E.lin I c c C) n
      (by rw [Int.cast_natCast]; exact hp' n hpn)
      (by rw [natCast_zsmul]; exact w.comp hB hC n he)
      (hm.concentrated hne)
  · intro hz
    apply index_neg hd
    rw [← HMat.neg_pull]
    exact hz.pull (QMat.isUnit_iff_isFullCol.mp hb)

variable [CubeLaw]

omit [EllInput] [Coh] [WidthInput] [DiagInput] [UnaryRR] [Finite ι]
  [E.Smooth F] [IsAlgClosed F] [CubeLaw] in

private lemma surface_eq_one (q : ℕ) (hle : q ≤ 2) (hc : L.Concentrated q)
    (he : L.euler < 0) : q = 1 := by
  rw [Line.euler, euler_concentrated _ _ q hc] at he
  have : (-1:ℝ) ^ q < 0 := lt_of_not_ge fun hz =>
    (not_lt_of_ge (mul_nonneg hz (Nat.cast_nonneg _))) he
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
  · norm_num at this
  · rfl
  · norm_num at this

theorem geometric (h : E.HasWidth I c L W) {q : ℕ} (hc : Curve.RRCase W q) :
    L.Concentrated q ∧ (Module.finrank F (L.H q) : ℝ) = W.det := by
  let := Fintype.ofFinite ι
  have hw := (WidthInput.get E I c).integral h
  have ha := HMat.det_eq_abs_complexDet
    (W := W) (hw.mat.coeff.tint.entriesIn Color.tintCoeff_le_qComplex)
  have he := euler_eq h
  have hu : IsUnit W.mat := by
    cases hc with
    | pos hp => exact hp.isUnit
    | neg hn => simpa using hn.isUnit
    | surface _ hn =>
      apply HMat.det_pos.mp
      rw [ha]; exact abs_pos.mpr hn.ne
  obtain ⟨j,hj,hL,hp,hn⟩ := concentration h hu
  have hq : j = q := by
    cases hc with
    | pos hz => exact hp hz
    | neg hz => exact hn hz
    | surface h2 hz => exact surface_eq_one j (h2 ▸ hj) hL (he.trans_lt hz)
  subst q
  refine ⟨hL,?_⟩
  rw [ha, ← he]
  exact (abs_euler_concentrated _ _ j hL).symm

end Conjectures.Bsd.SeedEcTower.RRAux

end


/- Adapted from EC/RR/Provider.lean -/

section

namespace Conjectures.Bsd.SeedEcTower.RRAux

open AG AG.Space

private lemma finrank_ext {F : Type} [Field F] {X : Space F} {L : Line X}
    (h : L.GoodBaseChange) (q : ℕ) (K : Type) [Field K] [Algebra F K] :
    Module.finrank F (L.H q) =
      Module.finrank K ((L.base (algebraMap F K)).H q) := by
  have e := (h.bc (algebraMap F K) q).equiv.finrank_eq
  rw [Module.finrank_baseChange] at e
  exact e

variable [Coh] [EllInput] [WidthInput] [DiagInput] [CubeLaw] [UnaryRR]

private lemma arbitrary {E : Curve} {A : Type} [CommRing A] [E.Smooth A]
    {I : OptI A} {ι : Type} [Finite ι] {c : ι → Color} {L W} (h : E.HasWidth I c L W)
    {q : ℕ} (hc : Curve.RRCase W q) :
    L.Concentrated q ∧ L.GoodBaseChange := by
  have := power_projective E A c
  apply Coh.of_fibers
  intro F _ _ φ
  have := E.smooth_map φ
  exact (geometric (WidthInput.base h φ) hc).1

theorem provide : Curve.RR where
  projective := power_projective
  rings h := arbitrary h
  fields := by
    intro E F _ _ ι _ c I L W h q hc
    have := power_projective E F c
    refine ⟨?_, Coh.finrank_sects L⟩
    have := E.smooth_map (algebraMap F (AlgebraicClosure F))
    rw [finrank_ext (arbitrary h hc).2 q (AlgebraicClosure F)]
    exact (geometric (WidthInput.base h (algebraMap F (AlgebraicClosure F))) hc).2

end Conjectures.Bsd.SeedEcTower.RRAux

end


/- Adapted from EC/Tower/Bridge.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Tower

open CategoryTheory AG AG.Space

variable (T : Tower)

end Conjectures.Bsd.SeedEcTower.Tower

end

end


/- Adapted from EC/Tower/BridgeAPI.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Tower

open AG

variable {T : Tower} {D : ℕ} {W V : HMat ℕ} {s t : T.X.Fn} {a b : T.A}

section

variable [T.CoreBridge]

lemma levelLine_strict (h : (D ^ 2 • W).Standard True color) :
    T.Strict (T.levelLine D W) := ⟨_,T.levelLine_strictWidth h⟩

lemma levelLine_neg (h : (D ^ 2 • W).Standard True color) :
    T.levelLine D (-W) = -T.levelLine D W := by
  have h' : (D ^ 2 • -W).Standard True color := by rw [smul_neg]; exact h.neg
  rw [eq_neg_iff_add_eq_zero, ← T.levelLine_add h' h, neg_add_cancel, T.levelLine_zero]

lemma levelLine_sub (hW : (D ^ 2 • W).Standard True color)
    (hV : (D ^ 2 • V).Standard True color) :
    T.levelLine D (W - V) = T.levelLine D W - T.levelLine D V := by
  rw [sub_eq_add_neg, sub_eq_add_neg, T.levelLine_add hW, T.levelLine_neg hV]
  rw [smul_neg]; exact hV.neg

lemma levelLine_nsmul (h : (D ^ 2 • W).Standard True color) (n : ℕ) :
    T.levelLine D (n • W) = n • T.levelLine D W := by
  induction n with
  | zero => rw [zero_smul, zero_smul, T.levelLine_zero]
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, T.levelLine_add _ h, ih]
    rw [smul_comm]; exact h.nsmul n

lemma one_levelLine (D : ℕ) : 1 ∈ (T.levelLine D 0).sects := by
  rw [T.levelLine_zero]; exact Line.one_mem

lemma mul_levelLine (hW : (D ^ 2 • W).Standard True color)
    (hV : (D ^ 2 • V).Standard True color)
    (hs : s ∈ (T.levelLine D W).sects) (ht : t ∈ (T.levelLine D V).sects) :
    s * t ∈ (T.levelLine D (W + V)).sects := by
  rw [T.levelLine_add hW hV]
  exact Line.mul_mem hs ht

lemma pow_levelLine (hW : (D ^ 2 • W).Standard True color)
    (hs : s ∈ (T.levelLine D W).sects) (n : ℕ) :
    s ^ n ∈ (T.levelLine D (n • W)).sects := by
  rw [T.levelLine_nsmul hW]
  exact Line.pow_mem hs n

lemma ofLevel_mem (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color) (s : T.X.Fn) :
    T.ofLevel D W s ∈ T.level D W :=
  CoreBridge.ofSection_level_mem hD hW s

lemma levelSection_ofLevel (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color)
    (hs : s ∈ (T.levelLine D W).sects) :
    T.levelSection D W (T.ofLevel D W s) = s :=
  CoreBridge.levelSection_ofSection hD hW hs

lemma ofLevel_levelSection (ha : a ∈ T.level D W) :
    T.ofLevel D W (T.levelSection D W a) = a :=
  CoreBridge.ofSection_levelSection ha

lemma ofLevel_one (hD : 0 < D) : T.ofLevel D 0 1 = 1 := by
  rw [ofLevel, T.levelLine_zero, T.ofSection_one hD]

lemma ofLevel_mul (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color)
    (hV : (D ^ 2 • V).Standard True color)
    (hs : s ∈ (T.levelLine D W).sects) (ht : t ∈ (T.levelLine D V).sects) :
    T.ofLevel D (W + V) (s * t) = T.ofLevel D W s * T.ofLevel D V t := by
  rw [ofLevel, T.levelLine_add hW hV]
  exact T.ofSection_mul hD (T.levelLine_strict hW) (T.levelLine_strict hV) hs ht

lemma ofLevel_pow (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color)
    (hs : s ∈ (T.levelLine D W).sects) (n : ℕ) :
    T.ofLevel D (n • W) (s ^ n) = T.ofLevel D W s ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, zero_smul, T.ofLevel_one hD]
  | succ n ih =>
    rw [succ_nsmul, pow_succ, pow_succ, T.ofLevel_mul hD _ hW (T.pow_levelLine hW hs n) hs, ih]
    rw [smul_comm]; exact hW.nsmul n

lemma ofLevel_inj (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color) :
    Set.InjOn (T.ofLevel D W) (T.levelLine D W).sects :=
  T.ofSection_inj hD (T.levelLine_strict hW)

lemma ofLevel_bpf (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color)
    (hV : (D ^ 2 • V).Standard True color)
    (hs : s ∈ (T.levelLine D W).sects) (ht : t ∈ (T.levelLine D V).sects) :
    T.Bpf (T.ofLevel D W s) (T.ofLevel D V t) ↔ AG.Bpf s t :=
  T.ofSection_bpf hD (T.levelLine_strict hW) (T.levelLine_strict hV) hs ht

lemma ofLevel_range (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color) :
    (T.ofLevel D W).range = T.level D W := by
  ext a
  constructor
  · rintro ⟨s,rfl⟩
    exact T.ofLevel_mem hD hW s
  · exact fun ha => ⟨_, T.ofLevel_levelSection ha⟩

lemma levelSection_one (hD : 0 < D) : T.levelSection D 0 1 = 1 := by
  nth_rw 1 [← T.ofLevel_one hD]
  exact T.levelSection_ofLevel hD (by rw [smul_zero]; exact .zero) (T.one_levelLine D)

lemma levelSection_inj : Set.InjOn (T.levelSection D W) (T.level D W) := by
  intro a ha b hb e
  exact (T.ofLevel_levelSection ha).symm.trans
    ((congrArg (T.ofLevel D W) e).trans (T.ofLevel_levelSection hb))

lemma levelSection_eq_zero (ha : a ∈ T.level D W) :
    T.levelSection D W a = 0 ↔ a = 0 := by
  simpa only [map_zero] using (levelSection_inj.eq_iff ha (T.level D W).zero_mem)

lemma ofLevel_eq_iff (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color)
    (hs : s ∈ (T.levelLine D W).sects) (ha : a ∈ T.level D W) :
    T.ofLevel D W s = a ↔ s = T.levelSection D W a := by
  constructor
  · rintro rfl
    exact (T.levelSection_ofLevel hD hW hs).symm
  · rintro rfl
    exact T.ofLevel_levelSection ha

def levelEquiv (T : Tower) [T.CoreBridge] (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color) :
    T.level D W ≃ₗ[KB] (T.levelLine D W).sects where
  toFun a := ⟨T.levelSection D W a, T.levelSection_mem _ _ _⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  invFun s := ⟨T.ofLevel D W s, T.ofLevel_mem hD hW s⟩
  left_inv a := Subtype.ext (T.ofLevel_levelSection a.property)
  right_inv s := Subtype.ext (T.levelSection_ofLevel hD hW s.property)

lemma levelEquiv_apply (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color)
    (a : T.level D W) :
    (T.levelEquiv hD hW a).val = T.levelSection D W a := rfl

lemma levelEquiv_symm_apply (hD : 0 < D) (hW : (D ^ 2 • W).Standard True color)
    (s : (T.levelLine D W).sects) :
    ((T.levelEquiv hD hW).symm s).val = T.ofLevel D W s := rfl

variable [T.Levels]

lemma levelSection_mul (ha : a ∈ T.level D W) (hb : b ∈ T.level D V) :
    T.levelSection D (W + V) (a*b) = T.levelSection D W a * T.levelSection D V b := by
  obtain rfl | ha0 := eq_or_ne a 0
  · simp
  obtain rfl | hb0 := eq_or_ne b 0
  · simp
  obtain ⟨hD,hW⟩ := T.level_standard ha ha0
  obtain ⟨-,hV⟩ := T.level_standard hb hb0
  have hs := T.levelSection_mem D W a
  have ht := T.levelSection_mem D V b
  apply Eq.symm
  apply (T.ofLevel_eq_iff hD (by rw [smul_add]; exact hW.add hV)
    (T.mul_levelLine hW hV hs ht) (T.mul_level ha hb)).mp
  rw [T.ofLevel_mul hD hW hV hs ht, T.ofLevel_levelSection ha, T.ofLevel_levelSection hb]

lemma levelSection_pow (hD : 0 < D) (ha : a ∈ T.level D W) (n : ℕ) :
    T.levelSection D (n • W) (a ^ n) = T.levelSection D W a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, zero_smul, T.levelSection_one hD]
  | succ n ih =>
    rw [succ_nsmul, pow_succ, pow_succ, T.levelSection_mul (T.pow_level hD ha n) ha, ih]

private lemma levelSection_bpf_aux {D'} (e : D' = max D 1)
    (ha : a ∈ T.level D W) :
    ∃ V, (D' ^ 2 • V).Standard True color ∧
      T.levelSection D W a ∈ (T.levelLine D' V).sects ∧
      T.ofLevel D' V (T.levelSection D W a) = a := by
  obtain rfl | ha0 := eq_or_ne a 0
  · exact ⟨0, by rw [smul_zero]; exact .zero, by simp⟩
  obtain ⟨hD,hW⟩ := T.level_standard ha ha0
  rw [e, max_eq_left hD]
  exact ⟨W,hW,T.levelSection_mem D W a,T.ofLevel_levelSection ha⟩

lemma levelSection_bpf (ha : a ∈ T.level D W) (hb : b ∈ T.level D V) :
    AG.Bpf (T.levelSection D W a) (T.levelSection D V b) ↔ T.Bpf a b := by
  obtain ⟨W',hW,hs,es⟩ := levelSection_bpf_aux rfl ha
  obtain ⟨V',hV,ht,et⟩ := levelSection_bpf_aux rfl hb
  rw [← T.ofLevel_bpf (by omega) hW hV hs ht, es, et]

end

variable [T.Bridge]

lemma pull_ofLevel {D' : ℕ} {P B : QMat ℕ ℕ}
    (hD : 0 < D) (hD' : 0 < D') (hW : (D ^ 2 • W).Doubled True color)
    (hB : B.Integral True color color) (e : D' • P = D • B)
    (hs : s ∈ (T.levelLine D W).sects) :
    T.pull P (T.ofLevel D W s) =
      T.ofLevel D' (W.pull P) (T.E.widthPull kbI color color (D ^ 2 • W) B s) := by
  have ha := T.ofLevel_mem hD hW.standard s
  have := T.ofLevel_levelSection (T.pull_level hD' hW hB e ha)
  rwa [T.levelSection_pull hD' hW hB e ha, T.levelSection_ofLevel hD hW.standard hs,
    eq_comm] at this

lemma ofLevel_transition [T.Levels] {n : ℕ} (hD : 0 < D) (hn : 0 < n)
    (hW : (D ^ 2 • W).Standard True color) (hs : s ∈ (T.levelLine D W).sects) :
    T.ofLevel (D*n) W (T.E.widthPullN kbI color (D ^ 2 • W) n s) =
      T.ofLevel D W s := by
  have ha := T.ofLevel_mem hD hW s
  have := T.ofLevel_levelSection (T.level_mono (Nat.mul_pos hD hn) ⟨n,rfl⟩ W ha)
  rwa [T.levelSection_transition hn ha, T.levelSection_ofLevel hD hW hs] at this

lemma ofLevel_sx (i : ℕ) :
    T.ofLevel 1 ((2:ℕ) • HMat.diagId {i})
      ((T.E.axis KB color i).comap ((T.curve i).sx KB)) = T.sx i := by
  rw [← T.levelSection_sx, T.ofLevel_levelSection (T.sx_level Nat.one_pos i)]

lemma levelSection_sx_eq (hD : 0 < D) (i : ℕ) :
    T.levelSection D ((2:ℕ) • HMat.diagId {i}) (T.sx i) =
      T.E.widthPullN kbI color ((2:ℕ) • HMat.diagId {i}) D
        ((T.E.axis KB color i).comap ((T.curve i).sx KB)) := by
  simpa only [one_mul, one_pow, one_smul, T.levelSection_sx] using
    T.levelSection_transition hD (T.sx_level Nat.one_pos i)

lemma ofLevel_sy (i : ℕ) :
    T.ofLevel 1 ((3:ℕ) • HMat.diagId {i})
      ((T.E.axis KB color i).comap ((T.curve i).sy KB)) = T.sy i := by
  rw [← T.levelSection_sy, T.ofLevel_levelSection (T.sy_level Nat.one_pos i)]

lemma levelSection_sy_eq (hD : 0 < D) (i : ℕ) :
    T.levelSection D ((3:ℕ) • HMat.diagId {i}) (T.sy i) =
      T.E.widthPullN kbI color ((3:ℕ) • HMat.diagId {i}) D
        ((T.E.axis KB color i).comap ((T.curve i).sy KB)) := by
  simpa only [one_mul, one_pow, one_smul, T.levelSection_sy] using
    T.levelSection_transition hD (T.sy_level Nat.one_pos i)

lemma ofLevel_sz (i : ℕ) :
    T.ofLevel 1 (.diagId {i})
      ((T.E.axis KB color i).comap ((T.curve i).sz KB)) = T.sz i := by
  rw [← T.levelSection_sz, T.ofLevel_levelSection (T.sz_level Nat.one_pos i)]

lemma levelSection_sz_eq (hD : 0 < D) (i : ℕ) :
    T.levelSection D (.diagId {i}) (T.sz i) =
      T.E.widthPullN kbI color (.diagId {i}) D
        ((T.E.axis KB color i).comap ((T.curve i).sz KB)) := by
  simpa only [one_mul, one_pow, one_smul, T.levelSection_sz] using
    T.levelSection_transition hD (T.sz_level Nat.one_pos i)

end Conjectures.Bsd.SeedEcTower.Tower

end

end
