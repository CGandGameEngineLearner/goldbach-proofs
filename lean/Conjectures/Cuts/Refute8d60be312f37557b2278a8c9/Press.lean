import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Alphabet
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Pairing

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- C02.Print.Tiles -/
noncomputable section FromC02PrintTiles

section
noncomputable section

namespace Conjectures.Bsd.BookModel.Print.Table
open Stamp Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T Conjectures.Bsd.SeedC03.HeckeWeil.G PP Filter Layout
open scoped Classical

variable {I : Type 1} (K : Type) [Field K] [CharZero K] {S : Setup K I}
    {A B C E : Rows I}

def castMat (f : Mat A B) : RowsMat K A B :=
  fun i => (f i).map (Rat.castHom K)

theorem cast_apply (f : Mat A B) (i b a) : castMat K f i b a = (f i b a : K) := rfl

theorem cast_id : castMat K (Mat.id (A := A)) = fun _ => 1 := by
  ext
  simp [cast_apply, Matrix.one_apply, apply_ite Rat.cast]

theorem cast_comp (f : Mat B C) (g : Mat A B) :
    castMat K ((Mat.comp f g)) = fun i => castMat K f i * castMat K g i := by
  ext
  simp [cast_apply, Matrix.mul_apply]

theorem cast_prod (f : Mat A C) (g : Mat B E) :
    castMat K ((Mat.prod f g)) = (castMat K f).prod (castMat K g) := by
  ext
  simp [cast_apply, Mat.prod_apply, RowsMat.prod]

theorem cast_add (f g : Mat A B) : castMat K (f + g) = castMat K f + castMat K g := by
  ext
  simp [cast_apply]

theorem cast_zero : castMat K (0 : Mat A B) = 0 := by ext; simp [cast_apply]

theorem cast_smul (f : Mat A B) (q : ℚ) :
    castMat K (q • f) = fun i => (q : K) • castMat K f i := by
  ext
  simp [cast_apply]

theorem cast_send (f : ∀ i, A i → B i) :
    castMat K (.send f) = sendMat K f := by
  ext
  simp [cast_apply, Mat.send_apply, sendMat, apply_ite Rat.cast]

theorem cast_gate (g : A.Gate B) :
    castMat K (.gate g) = gateMat K g :=
  cast_send ..

variable {K}

theorem cast_small (S : Setup K I) (f : Mat A B) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ i in S.u, ∀ b a, (S.C i).scalar (castMat K f i b a) ≤ ↑c := by
  obtain ⟨n, hn, h⟩ := f.bounded
  filter_upwards [S.rat ((n : ℚ)⁻¹) c hc] with i hi b a
  obtain ⟨z, hz⟩ := (h i b a).out
  have eq : f i b a = (n : ℚ)⁻¹ * (z : ℚ) := by rw [hz, inv_mul_cancel_left₀ (by positivity)]
  rw [cast_apply, eq, Rat.cast_mul, Rat.cast_intCast, Tariff.scalar_mul]
  have hz' : (S.C i).scalar (z : K) ≤ 0 :=
    (S.C i).scalar_nonpos.mpr (((S.C i).ultra (S.na i)).apply_intCast_le_one (by simp) (map_one _) (by simp))
  exact (add_le_add hi hz').trans_eq (add_zero _)

variable (T : Table S)

def act (f : Mat A B) (x : T.X A) : T.X B := T.push (castMat K f) x

lemma act_id (x : T.X A) : T.act .id x = x := by rw [act, cast_id, T.push_id]

lemma act_comp (f : Mat B C) (g : Mat A B) (x : T.X A) :
    T.act ((Mat.comp f g)) x = T.act f (T.act g x) := by rw [act, cast_comp, T.push_comp]; rfl

lemma act_add (f g : Mat A B) (x : T.X A) :
    T.act (f+g) x ≤ T.act f x ⊔ T.act g x := by rw [act, cast_add]; exact T.push_add ..

lemma act_zero (x : T.X A) (y : T.X B) : T.act 0 x ≤ y := by
  rw [act, cast_zero]; exact T.push_zero ..

lemma act_scalar (q : ℚ) (x : T.X A) : T.act (q • Mat.id) x ≤ x := by
  rw [act, cast_smul, cast_id]
  exact T.push_rat ..

lemma act_o (f : Mat A B) : T.act f (T.X A).o ≤ (T.X B).o :=
  T.push_o (cast_small S f)

lemma act_prod (f : Mat A C) (g : Mat B E) (x : T.X A) (y : T.X B) :
    T.act ((Mat.prod f g)) (T.prod x y) = T.prod (T.act f x) (T.act g y) := by
  rw [act, cast_prod, ← T.prod_push]
  rfl

lemma act_gate (g : A.Gate B) (x : T.X A) : T.act (.gate g) x = T.perm g x := by
  rw [act, cast_gate, T.push_gate]

lemma perm_act (g : A.Gate B) (h : C.Gate E) (m : Mat A C) (n : Mat B E)
    (e : ∀ i c a, m i c a = n i (h i c) (g i a)) (x : T.X A) :
    T.perm h (T.act m x) = T.act n (T.perm g x) :=
  T.perm_push g h _ _ (fun i c a => congrArg Rat.cast (e i c a)) x

abbrev left (τ : Type) : Tile I τ where
  plate A _ := T.X A
  push := T.act
  rel _ x := x
  ten := T.prod
  push_id := T.act_id
  push_comp := T.act_comp
  push_lift _ := T.push_lift _
  push_sup _ := T.push_sup _
  push_add := T.act_add
  push_scalar := T.act_scalar
  push_zero := T.act_zero
  push_o f _ := T.act_o f
  rel_id _ := rfl
  rel_trans _ _ _ := rfl
  rel_lift _ _ _ := rfl
  rel_sup _ _ _ := rfl
  rel_o _ _ _ _ := rfl
  rel_push _ _ _ := rfl
  unit x := (T.act_gate ..).trans (T.prod_runit x)
  swap x y := (T.act_gate ..).trans (T.prod_swap x y)
  assoc x y z := (T.act_gate ..).trans (T.prod_assoc x y z)
  lift_ten := T.lift_prod
  ten_lift := T.prod_lift
  sup_ten := T.sup_prod
  ten_sup := T.prod_sup
  ten_o _ _ _ _ := T.prod_o
  push_ten := T.act_prod
  rel_ten _ _ _ _ := rfl

variable {τ : Type} (D : Decor τ) {L M N : Layout τ}

abbrev Y (A : Rows I) (L : Layout τ) := T.X (D.rows A L)

def aug (g : A.Gate B) (r : Hom L M) : (D.rows A L).Gate (D.rows B M) :=
  g.prod (fun _ => r.relabel _)

def actY (f : Mat A B) (x : T.Y D A L) : T.Y D B L :=
  T.act ((Mat.prod f Mat.id)) x

def rel (r : Hom L M) (x : T.Y D A L) : T.Y D A M :=
  T.perm (aug D (.refl _) r) x

def ten (x : T.Y D A L) (y : T.Y D B M) : T.Y D (A.prod B) ((Layout.append L M)) :=
  T.perm (zip D A B L M) (T.prod x y)

variable {D}

lemma actY_gate (g : A.Gate B) (x : T.Y D A L) :
    T.actY D (.gate g) x = T.perm (aug D g (.refl L)) x := by
  rw [← T.act_gate, aug, Mat.gate_prod]
  rfl

lemma rel_gate (g : A.Gate B) (r : Hom L M) (x : T.Y D A L) :
    T.rel D r (T.actY D (.gate g) x) = T.perm (aug D g r) x := by
  rw [rel, T.actY_gate, ← T.perm_trans]
  rfl

lemma actY_comp (f : Mat B C) (g : Mat A B) (x : T.Y D A L) :
    T.actY D ((Mat.comp f g)) x = T.actY D f (T.actY D g x) := by
  simp only [actY, ← T.act_comp, Mat.prod_comp_prod, Mat.id_comp]

lemma smul_prod (q : ℚ) (f : Mat A C) (g : Mat B E) :
    (Mat.prod (q • f) g) = q • ((Mat.prod f g)) := by
  apply Mat.ext
  intro i
  ext b a
  simp [Mat.prod_apply, mul_assoc]

lemma actY_scalar (q : ℚ) (x : T.Y D A L) : T.actY D (q • Mat.id) x ≤ x := by
  rw [actY, smul_prod, Mat.id_prod_id]
  exact T.act_scalar ..

lemma rel_trans (r : Hom L M) (s : Hom M N) (x : T.Y D A L) :
    T.rel D (r.trans s) x = T.rel D s (T.rel D r x) := by
  unfold rel aug
  rw [← T.perm_trans, Hom.relabel_trans]
  rfl

lemma rel_actY (r : Hom L M) (f : Mat A B) (x : T.Y D A L) :
    T.rel D r (T.actY D f x) = T.actY D f (T.rel D r x) := by
  apply T.perm_act
  rintro i ⟨b,j⟩ ⟨a,k⟩
  simp [Mat.prod_apply, Matrix.one_apply, aug, Rows.Gate.prod, Rows.Gate.refl]

lemma ten_rel {L' M'} (r : Hom L L') (s : Hom M M')
    (x : T.Y D A L) (y : T.Y D B M) :
    T.rel D (r.append s) (T.ten D x y) = T.ten D (T.rel D r x) (T.rel D s y) := by
  unfold rel ten
  rw [T.prod_perm, ← T.perm_trans, ← T.perm_trans]
  congr 1
  funext i
  apply Equiv.ext
  rintro ⟨⟨a,j⟩,⟨b,k⟩⟩
  exact Prod.ext rfl (Hom.relabel_append ..)

lemma actY_ten (f : Mat A C) (g : Mat B E) (x : T.Y D A L) (y : T.Y D B M) :
    T.actY D ((Mat.prod f g)) (T.ten D x y) = T.ten D (T.actY D f x) (T.actY D g y) := by
  symm
  unfold ten actY
  rw [← T.act_prod]
  apply T.perm_act
  rintro i ⟨⟨c,t⟩,⟨d,u⟩⟩ ⟨⟨a,v⟩,⟨b,w⟩⟩
  simp [Mat.prod_apply, Matrix.one_apply, zip, ite_and]
  split_ifs <;> rfl

lemma ten_swap (x : T.Y D A L) (y : T.Y D B M) :
    T.rel D (.swap L M) (T.actY D (.gate (.swap A B)) (T.ten D x y)) = T.ten D y x := by
  rw [T.rel_gate, ten, ten, ← T.prod_swap, ← T.perm_trans, ← T.perm_trans]
  congr 1
  funext i
  apply Equiv.ext
  rintro ⟨⟨a,j⟩,⟨b,k⟩⟩
  exact Prod.ext rfl (Hom.relabel_swap ..)

lemma prod_perm_left (g : A.Gate C) (x : T.X A) (y : T.X B) :
    T.prod (T.perm g x) y = T.perm (g.prod (.refl B)) (T.prod x y) := by
  rw [← T.prod_perm, T.perm_refl]

lemma prod_perm_right (g : B.Gate E) (x : T.X A) (y : T.X B) :
    T.prod x (T.perm g y) = T.perm ((Rows.Gate.refl A).prod g) (T.prod x y) := by
  rw [← T.prod_perm, T.perm_refl]

lemma ten_assoc (x : T.Y D A L) (y : T.Y D B M) (z : T.Y D C N) :
    T.rel D (.assoc L M N) (T.actY D (.gate (.assoc A B C))
      (T.ten D (T.ten D x y) z)) = T.ten D x (T.ten D y z) := by
  rw [T.rel_gate]
  unfold ten
  rw [T.prod_perm_left, T.prod_perm_right, ← T.prod_assoc]
  simp only [← T.perm_trans]
  congr 1
  funext i
  apply Equiv.ext
  rintro ⟨⟨⟨a,j⟩,⟨b,k⟩⟩,⟨c,l⟩⟩
  exact Prod.ext rfl (Hom.relabel_assoc ..)

lemma ten_unit (x : T.Y D A L) :
    T.rel D (.right L) (T.actY D (.gate (.runit A))
      (T.ten D x (T.Y D (.unit I) empty).o)) = x := by
  let g : (Rows.unit I).Gate (D.rows (.unit I) empty) :=
    fun _ => (Equiv.prodUnique Unit (D.Let empty)).symm
  rw [T.rel_gate, ten, ← T.perm_o g, T.prod_perm_right, ← T.perm_trans, ← T.perm_trans]
  exact T.prod_runit x

variable (D)

abbrev right : Tile I τ where
  plate := T.Y D
  push := T.actY D
  rel := T.rel D
  ten := T.ten D
  push_id x := by rw [actY, Mat.id_prod_id, T.act_id]
  push_comp := T.actY_comp
  push_lift _ := T.push_lift _
  push_sup _ := T.push_sup _
  push_add f g x := by rw [actY, Mat.add_prod]; exact T.act_add ..
  push_scalar := T.actY_scalar
  push_zero x y := by rw [actY, Mat.zero_prod]; exact T.act_zero ..
  push_o _ _ := T.act_o _
  rel_id x := T.perm_refl x
  rel_trans := T.rel_trans
  rel_lift _ := T.perm_lift _
  rel_sup _ := T.perm_sup _
  rel_o _ _ _ _ := T.perm_o _
  rel_push := T.rel_actY
  unit := T.ten_unit
  swap := T.ten_swap
  assoc := T.ten_assoc
  lift_ten x y t := by rw [ten, T.lift_prod, T.perm_lift]; rfl
  ten_lift x y t := by rw [ten, T.prod_lift, T.perm_lift]; rfl
  sup_ten x x' y := by rw [ten, T.sup_prod, T.perm_sup]; rfl
  ten_sup x y y' := by rw [ten, T.prod_sup, T.perm_sup]; rfl
  ten_o _ _ _ _ := by rw [ten, T.prod_o, T.perm_o]
  push_ten := T.actY_ten
  rel_ten := T.ten_rel

variable (P : Slots)

lemma stk_act (x : P → T.X A) :
    T.stk P x = Finset.univ.sup' Finset.univ_nonempty
      (fun j => T.act (.slot P j) (x j)) := by
  simp only [act, Mat.slot, cast_send, T.stk_eq, slotMat]

lemma left_stack (L : Layout τ) (x : P → T.X A) :
    (T.left τ).stack P (L := L) x = T.stk P x :=
  (T.stk_act P x).symm

lemma mix_act (g : P.GLQ) (x : T.X (copies P A)) :
    T.mix P g x = T.act (.mix P g) x := by
  rw [act, Mat.mix, cast_prod, cast_id, T.mix_eq]
  rfl

lemma left_mix (L : Layout τ) (g : P.GLQ) (x : T.X (copies P A)) :
    (T.left τ).mix P g (L := L) x = T.mix P g x :=
  (T.mix_act P g x).symm

lemma perm_act_out (h : C.Gate E) (m : Mat A C) (n : Mat A E)
    (e : ∀ i c a, m i c a = n i (h i c) a) (x : T.X A) :
    T.perm h (T.act m x) = T.act n x := by
  rw [T.perm_act (.refl A) h m n e, T.perm_refl]

lemma right_stack (x : P → T.Y D A L) :
    (T.right D).stack P x = T.perm (shuffle D P A L) (T.stk P x) := by
  symm
  rw [T.stk_act, T.perm_sup', Tile.stack]
  refine Finset.sup'_congr _ rfl (fun j _ => T.perm_act_out _ _ ((Mat.prod (Mat.slot P j) Mat.id)) ?_ _)
  rintro i ⟨k,b,t⟩ ⟨a,u⟩
  simp [Mat.slot, Mat.prod_apply, Mat.send_apply, Matrix.one_apply, shuffle, ite_and]
  split_ifs <;> simp_all

lemma right_mix (g : P.GLQ) (x : T.Y D (copies P A) L) :
    (T.right D).mix P g x =
      T.perm (shuffle D P A L) (T.mix P g (T.perm (shuffle D P A L).symm x)) := by
  symm
  refine (congrArg _ (T.mix_act P g _)).trans
    ((T.perm_act (shuffle D P A L) _ _ ((Mat.prod (Mat.mix P g) Mat.id)) ?_ _).trans ?_)
  · rintro i ⟨k,b,t⟩ ⟨j,a,u⟩
    simp [Mat.mix, Mat.prod_apply, Matrix.one_apply, shuffle, ite_and]
    split_ifs <;> simp_all
  · rw [T.perm_cancel']
    rfl

end Conjectures.Bsd.BookModel.Print.Table

end
end
end FromC02PrintTiles

/- C02.Ruler -/
noncomputable section FromC02Ruler

noncomputable section
namespace Conjectures.Bsd.BookModel.Money
open Filter Topology
open scoped ENNReal

variable {I : Type*} {U : Ultrafilter I} {J r : ℝ}
variable {x y : WithBot (Money U)}

open Real (exp)

def ruler (J : ℝ) (x : WithBot (Money U)) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ (_ : ↑(cast U r) ≤ x), ENNReal.ofReal (exp (r/J))

theorem ruler_mono (J : ℝ) : Monotone (ruler (U := U) J) :=
  fun _ _ h => iSup_mono fun _ => iSup_mono' fun k => ⟨k.trans h, le_rfl⟩

theorem ruler_bot (J : ℝ) : ruler J (⊥ : WithBot (Money U)) = 0 := by
  simp [ruler]

theorem ruler_cast (hJ : 0 < J) (r : ℝ) :
    ruler (U := U) J (↑(cast U r)) = ENNReal.ofReal (exp (r/J)) := by
  apply le_antisymm
  · refine iSup_le fun _ => iSup_le fun h => ?_
    exact ENNReal.ofReal_le_ofReal <| Real.exp_le_exp.mpr <|
      div_le_div_of_nonneg_right (cast_le.mp (WithBot.coe_le_coe.mp h)) hJ.le
  · exact le_iSup₂_of_le r le_rfl le_rfl

theorem ruler_zero (hJ : 0 < J) : ruler J (0 : WithBot (Money U)) = 1 := by
  simpa using ruler_cast (U := U) hJ 0

private theorem strict (hJ : 0 < J) : StrictMono (fun a => ENNReal.ofReal (exp (a/J))) :=
  fun _ _ h => (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_pos _).le).mpr
    (Real.exp_lt_exp.mpr ((div_lt_div_iff_of_pos_right hJ).mpr h))

theorem ruler_le (hJ : 0 < J) :
    ruler J x ≤ ENNReal.ofReal (exp (r/J)) ↔ x ≤ ↑(cast U r) := by
  rw [← ruler_cast (U := U) hJ]
  refine ⟨fun h => ?_, fun h => ruler_mono _ h⟩
  cases x with
  | bot => exact bot_le
  | coe x =>
    by_contra! k
    obtain ⟨e, he, hk⟩ := exists_cast_pos_lt (sub_pos.mpr (WithBot.coe_lt_coe.mp k))
    have h' : ↑(cast U (r + e)) ≤ (x : WithBot (Money U)) := by
      rw [WithBot.coe_le_coe, map_add]
      exact (lt_sub_iff_add_lt'.mp hk).le
    have w := (ruler_mono J h').trans h
    rw [ruler_cast hJ, ruler_cast hJ] at w
    exact (strict hJ (lt_add_of_pos_right r he)).not_ge w

theorem le_ruler (hJ : 0 < J) :
    ENNReal.ofReal (exp (r/J)) ≤ ruler J x ↔ ↑(cast U r) ≤ x := by
  refine ⟨fun h => ?_, fun h => (ruler_cast hJ _).ge.trans (ruler_mono J h)⟩
  cases x with
  | bot => rw [ruler_bot] at h; exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _) |>.not_ge h).elim
  | coe x =>
    by_contra! k
    obtain ⟨e, he, hk⟩ := exists_cast_pos_lt (sub_pos.mpr (WithBot.coe_lt_coe.mp k))
    have h' : (x : WithBot (Money U)) ≤ ↑(cast U (r - e)) := by
      rw [WithBot.coe_le_coe, map_sub, le_sub_iff_add_le]
      exact (lt_sub_iff_add_lt'.mp hk).le
    exact (strict hJ (sub_lt_self r he)).not_ge (h.trans ((ruler_le hJ).mpr h'))

theorem ruler_eq (hJ : 0 < J) :
    ruler J x = ENNReal.ofReal (exp (r/J)) ↔ x = ↑(cast U r) := by
  rw [le_antisymm_iff, ruler_le hJ, le_ruler hJ, ← le_antisymm_iff]

private theorem express (hJ : 0 < J) {a : ℝ≥0∞} (ha : a ≠ 0) (hb : a ≠ ∞) :
    ∃ r, a = ENNReal.ofReal (exp (r/J)) := by
  refine ⟨Real.log a.toReal * J, ?_⟩
  rw [mul_div_cancel_right₀ _ hJ.ne', Real.exp_log (ENNReal.toReal_pos ha hb), ENNReal.ofReal_toReal hb]

theorem exists_cast_of_ruler (hJ : 0 < J) (ha : ruler J x ≠ 0) (hb : ruler J x ≠ ∞) :
    ∃ r, x = ↑(cast U r) := by
  obtain ⟨_, he⟩ := express hJ ha hb
  exact ⟨_, (ruler_eq hJ).mp he⟩

theorem ruler_mk (hJ : 0 < J) (U : Ultrafilter I) (f : I → ℝ) :
    Tendsto (fun i => ENNReal.ofReal (exp (f i / J))) U (𝓝 (ruler (U := U) J ↑(mk U f))) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨b, hab, hb⟩ := exists_between ha
    obtain ⟨r, rfl⟩ := express hJ (pos_of_gt hab).ne' (ne_top_of_lt hb)
    rw [← not_le, ruler_le hJ, WithBot.coe_le_coe, not_le, ← mk_const] at hb
    exact (eventually_mk_lt hb).mono fun _ hi => hab.trans (strict hJ hi)
  · intro a ha
    obtain ⟨b, hb, hba⟩ := exists_between ha
    obtain ⟨r, rfl⟩ := express hJ (pos_of_gt hb).ne' (ne_top_of_lt hba)
    rw [← not_le, le_ruler hJ, WithBot.coe_le_coe, not_le, ← mk_const] at hb
    exact (eventually_mk_lt hb).mono fun _ hi => (strict hJ hi).trans hba

theorem ruler_bill (hJ : 0 < J) (U : Ultrafilter I) (p : I → WithBot ℝ) :
    Tendsto (fun i => ENNReal.ofReal (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot J⁻¹ (p i)))) U
      (𝓝 (ruler J (bill U p))) := by
  rcases cases_bill U p with ⟨h,e⟩|⟨f,h,e⟩
  · rw [e, ruler_bot]
    exact tendsto_const_nhds.congr' (h.mono fun _ hi => by simp [hi])
  rw [e]
  exact (ruler_mk hJ U f).congr' (h.mono fun _ hi => by
    simp only [hi, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_coe, div_eq_inv_mul])

theorem ruler_add (hJ : 0 < J) (hx : ruler J x ≠ 0 ∨ ruler J y ≠ ∞)
    (hy : ruler J y ≠ 0 ∨ ruler J x ≠ ∞) :
    ruler J (x + y) = ruler J x * ruler J y := by
  obtain ⟨p,rfl⟩ := bill_surj U x
  obtain ⟨q,rfl⟩ := bill_surj U y
  rw [← bill_add]
  refine tendsto_nhds_unique (ruler_bill hJ U _) ?_
  simp only [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_add, ENNReal.ofReal_mul (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg _)]
  exact ENNReal.Tendsto.mul (ruler_bill hJ U p) hx (ruler_bill hJ U q) hy

theorem ruler_add_cast (hJ : 0 < J) (x : WithBot (Money U)) (r : ℝ) :
    ruler (U := U) J (x + ↑(cast U r)) = ruler J x * ENNReal.ofReal (exp (r/J)) := by
  rw [ruler_add hJ, ruler_cast hJ]
  · right
    rw [ruler_cast hJ]
    exact ENNReal.ofReal_ne_top
  · left
    rw [ruler_cast hJ]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

theorem ruler_pow (hJ : 0 < J) (x : WithBot (Money U)) :
    ruler J x ^ J = ruler 1 x := by
  cases x with
  | bot => rw [ruler_bot, ruler_bot, ENNReal.zero_rpow_of_pos hJ]
  | coe x =>
    obtain ⟨f,rfl⟩ := mk_surj U x
    refine tendsto_nhds_unique ((ruler_mk hJ U f).ennrpow_const J) ?_
    exact (ruler_mk one_pos U f).congr fun _ => by
      rw [div_one, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
        div_mul_cancel₀ _ hJ.ne']

theorem ruler_lse {A : Type*} [Fintype A] (hJ : 0 < J) (p : A → WithBot (Money U)) :
    ruler J (lse J p) = ∑ a, ruler J (p a) := by
  obtain ⟨q,rfl⟩ := joint_bill p
  rw [lse_bill hJ.le]
  refine tendsto_nhds_unique (ruler_bill hJ U _) ?_
  simp only [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_soft hJ.ne', ENNReal.ofReal_sum_of_nonneg (fun _ _ => ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg _)]
  exact tendsto_finsetSum _ fun _ _ => ruler_bill hJ U _

end Conjectures.Bsd.BookModel.Money

end
end FromC02Ruler

/- C02.Print.Test -/
noncomputable section FromC02PrintTest

section
noncomputable section

namespace Conjectures.Bsd.BookModel.Print
open Filter Stamp Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

variable {I : Type 1} {τ K : Type} [Field K] [CharZero K] {S : Setup K I}

def simpleQ (s : Spec S) (D : Decor τ) (A : Rows I) (J : ℝ)
    (x y : ∀ i, Gen K (A i)) : WithBot (Money s.u) :=
  Money.bill s.u (fun t =>
    Gen.pin t.2 ((x t.1).move (· - J • D.dir)) (y t.1)) + ↑(-s.rowPrice J A)

variable [Nonempty I] {D : Decor τ} {s : Spec S}

structure Printer.Tested (F : Printer S D) (r : Ribbon s D) : Prop where
  Q {A L J} (hJ : 0 < J) {x y} (hx : Near S.u x) (hy : Near S.u y) :
    (F.desk A L).Q (F.deck A x) (F.deck _ y) J = Money.ruler J ((r.hand J).q J x y)
  bare {A J} (hJ : 0 < J) {x y} (hx : Near S.u x) (hy : Near S.u y) :
    (F.bare A).Q (F.deck A x) (F.deck A y) J = Money.ruler J (simpleQ s D A J x y)

end Conjectures.Bsd.BookModel.Print

end
end
end FromC02PrintTest

/- C02.Print.Goal -/
noncomputable section FromC02PrintGoal

section

namespace Conjectures.Bsd.BookModel.Print
open Stamp

class Printer.Works {I : Type 1} [Nonempty I] {K τ : Type} [Field K] [CharZero K]
    {S : Setup K I} {D : Decor τ} (F : Printer S D) : Prop
    extends F.Ink, F.Core where
  windows : Mark.LooseWindow F.W
  fuse : Mark.FuseMix F.W

class Goal : Prop where
  realize {I : Type 1} [Nonempty I] {K τ : Type} [Field K] [CharZero K]
      {S : Setup K I} {D : Decor τ} {s : Spec S} (r : Ribbon s D) :
    ∃ F : Printer S D, F.Works ∧ F.Tested r

end Conjectures.Bsd.BookModel.Print

end
end FromC02PrintGoal

/- C02.Print.Press -/
noncomputable section FromC02PrintPress

noncomputable section
namespace Conjectures.Bsd.BookModel.Print.Table
open Conjectures.Bsd.SeedC03.HeckeWeil.G Layout Stamp Moment PP Filter Mark
open ErhDzBsd.NumberTheory.Transcendence.Tensor (Plane)
open scoped Topology

variable {I : Type 1} [Nonempty I] {τ K : Type} [Field K] [CharZero K]
    {S : Setup K I} {s : Spec S} (D : Decor τ) (T : Table S)

section

abbrev Bond := Glue (T.left τ) (T.right D)

def pad {A} (L : Layout τ) (x : T.X A) : T.Y D A L := T.prod x (T.X _).o

def roll (A : Rows I) (v : I → Plane) : T.Y D A empty :=
  T.pad D empty (T.deck A (fun i => record K _ (v i) 0))

end

variable {D} {T}

structure Press (r : Ribbon s D) (G : T.Bond D) : Prop where
  laws : G.Laws
  pad {A} (x y : T.X A) (L) (J) :
    (G.desk A L).Q x (T.pad D L y) J = (G.desk A empty).Q x (T.pad D empty y) J
  Q {A L J} (hJ : 0 < J) {x y} (hx : Near S.u x) (hy : Near S.u y) :
    (G.desk A L).Q (T.deck A x) (T.deck _ y) J = Money.ruler J ((r.hand J).q J x y)
  bare {A J} (hJ : 0 < J) {x y} (hx : Near S.u x) (hy : Near S.u y) :
    (G.desk A empty).Q (T.deck A x) (T.pad D empty (T.deck A y)) J =
      Money.ruler J (simpleQ s D A J x y)
  boost (A) {v : I → Plane} (hv : Tendsto v S.u (𝓝 0)) :
    G.rev.env.Boost (T.roll D A v)

variable {G : T.Bond D} {r : Ribbon s D}
variable {W : Web (book I τ)} [Lat W] [AllTight W] [Loose W] [TrivialCenter W]

private abbrev machine (G : T.Bond D) (p : Realizer (T.right D) W) :
    Printer S D where
  X := T.X
  deck := T.deck
  perm := T.perm
  prod := T.prod
  stk := T.stk
  mix := T.mix
  desk := G.desk
  W := W
  pt := @p

section

variable (G) (p : Realizer (T.right D) W) {A B : Rows I} {L M : Layout τ}

private lemma bare_gate (g : A.Gate B) (r : Hom L M) (x : T.X A) :
    (machine G p).perm g x =
      (T.left τ).rel r ((T.left τ).push (.gate g) x) :=
  (T.act_gate ..).symm

private lemma gate (g : A.Gate B) (r : Hom L M) (x : T.Y D A L) :
    (machine G p).permY g r x =
      (T.right D).rel r ((T.right D).push (.gate g) x) :=
  (T.rel_gate ..).symm

private lemma plain_gate (g : A.Gate B) (x : T.Y D A L) :
    (machine G p).permY g (.refl L) x =
      (T.right D).push (.gate g) x :=
  (T.actY_gate ..).symm

private lemma stack (P : Slots) (x : P → T.Y D A L) :
    (machine G p).stkY P x = (T.right D).stack P x :=
  (T.right_stack ..).symm

private lemma mixer (P : Slots) (g : P.GLQ) (x : T.Y D (copies P A) L) :
    (machine G p).mixY P g x = (T.right D).mix P g x :=
  (T.right_mix ..).symm

end

theorem Press.realize [Glue.API] (h : Press r G) :
    ∃ F : Printer S D, F.Works ∧ F.Tested r := by
  have a := Glue.API.full h.laws
  have b := Glue.API.full a.rev
  have := b.env
  obtain ⟨W, lat, tight, loose, p, w, center, moments, cube⟩ := b.realize
  have ink : (machine G p).Ink :=
    ⟨T.repr, T.deck_le_iff, T.deck_wire, T.deck_shift, T.deck_concat,
     T.deck_perm, T.deck_prod, T.deck_stack, T.deck_mix⟩
  have core : (machine G p).Core := {
    deskLaws := a.desk
    Q_pad := h.pad
    moments := moments
    cubeLimit := cube
    len_pt := w.length
    call_pt := w.gap
    pt_mono := w.mono
    pt_o := w.origin
    pt_shift := w.lift
    pt_perm g e _ hy := by rw [gate]; exact w.gate g e hy
    pt_prod := w.ten
    pt_stk P _ _ y hy := by rw [stack]; exact w.stack P y hy
    pt_mix P g _ _ _ hy := by rw [mixer]; exact w.mix P g hy
    hot_perm g e _ hy := by
      rw [gate]
      exact PP.Env.Laws.gen_rel (E := G.rev.env) e (PP.Env.Laws.gen_iso (.gate g) hy)
    hot_prod hy hz := PP.Env.Laws.gen_ten (E := G.rev.env) hy hz
    hot_stk P _ _ y hy := by rw [stack]; exact w.gen_stack P y hy
    hot_mix P g _ _ _ hy := by rw [mixer]; exact w.gen_mix P g hy
    align_perm g e _ _ z := by
      rw [gate, bare_gate _ _ _ e]
      exact a.align_rel e (a.align_gate g z)
    align_prod := a.align_ten
    align_stk P _ _ x y z := by
      rw [stack]
      simpa only [T.left_stack] using a.align_stack P x y z
  }
  have test : (machine G p).Tested r := ⟨h.Q, h.bare⟩
  exact ⟨machine G p, ⟨w.window, w.fuseMix⟩, test⟩

end Conjectures.Bsd.BookModel.Print.Table

end
end FromC02PrintPress

/- C02.Print.Factory -/
noncomputable section FromC02PrintFactory

noncomputable section
namespace Conjectures.Bsd.BookModel.Print
open Stamp Moment

class Factory : Prop where
  press {I : Type 1} [Nonempty I] {K τ : Type} [Field K] [CharZero K]
      {S : Setup K I} {D : Decor τ} {s : Spec S} (r : Ribbon s D) (T : Table S) :
    ∃ G : T.Bond D, Table.Press r G

theorem printers [Factory] [Glue.API] : Goal where
  realize {I} _ _ _ _ _ S _ _ r := by
    obtain ⟨T⟩ := table_exists S
    obtain ⟨_, h⟩ := Factory.press r T
    exact h.realize

end Conjectures.Bsd.BookModel.Print

end
end FromC02PrintFactory
