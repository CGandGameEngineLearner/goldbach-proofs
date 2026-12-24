import Conjectures.Goldbach.DswStepGammaProgression.Horizontal
import Conjectures.Goldbach.DswStepGammaProgression.RowPresentation

/- A small perturbation of a parametrized presentation. -/
open Finset Filter GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical Topology
noncomputable section
namespace GpFruit.Raw.Canonical

open Rank.Lift
open Silent.Tate (Coeffs mulVar shift_basis steps)
variable {p : ℕ} [Fact p.Prime] {E K J Y : Type} [Fintype J]
variable {C : Parametric p E K J Y} {Z : J → Op p Y}

abbrev aug (C : Parametric p E K J Y) := Rank.Tate.extend C.aug
abbrev bd (C : Parametric p E K J Y) := Rank.Tate.extend C.bd
abbrev back (C : Parametric p E K J Y) := Rank.Tate.extend C.split.back
abbrev varPt (p : ℕ) [Fact p.Prime] (e : E) (v : J →₀ ℕ) := Silent.Tate.basis p e v

lemma tilt_aug (C : Parametric p E K J Y) : Tilt C.source C.target 0 (aug C) :=
  Tilt.lower C.filtered_aug.lower

lemma tilt_back (C : Parametric p E K J Y) : Tilt C.target C.source 0 (back C) :=
  Tilt.lower C.split.back_low.lower

lemma norm_aug (C : Parametric p E K J Y) (e : E) (v : J →₀ ℕ) :
    ‖aug C (varPt p e v)‖ ≤ 1 := by
  simpa only [varPt,Silent.Tate.basis_norm,mul_one] using
    ((aug C).le_opNorm (varPt p e v)).trans (mul_le_of_le_one_left
      (norm_nonneg _) (Rank.Tate.norm_extend C.aug))

lemma source_add (C : Parametric p E K J Y) (e : E) (v : J →₀ ℕ) (j : J) :
    C.source (e,v+Finsupp.single j 1) = C.source (e,v)+1 := by
  rw [C.degrees]
  simp [Rank.Tate.wordWeight,Finsupp.degree_single,Nat.add_assoc]

structure Fields (C : Parametric p E K J Y) (Z : J → Op p Y) : Prop where
  commute : ∀ j k, Commute (Z j) (Z k)
  tilt : ∀ j, Tilt C.target C.target 1 (Z j)
  live : ∀ j x, Live C (Z j x)
  near : ∀ j x, Live C x → ‖x‖ ≤ 1 → ‖Z j x - C.col j x‖ ≤ rate p

structure Seeds (C : Parametric p E K J Y) where
  value : E → Space p Y
  live : ∀ e, Live C (value e)
  paid : ∀ e y, ‖value e y‖ ≤ rate p ^ (C.target y - C.source (e,0))
  near : ∀ e, ‖value e - aug C (varPt p e 0)‖ ≤ rate p

def initialSeeds (C : Parametric p E K J Y) : Seeds C where
  value e := aug C (varPt p e 0)
  live _ := live_image C _
  paid e y := tilt_aug C (e,0) y
  near e := by rw [sub_self,norm_zero]; exact (rate_pos p).le

namespace Fields
variable (s : Fields C Z) (r : Seeds C)

def stack (Z : J → Op p Y) (v : J →₀ ℕ) (x : Space p Y) : List J → Space p Y
  | [] => x
  | j::js => (Z j ^ v j) (stack Z v x js)

include s in
lemma stack_inc (v : J →₀ ℕ) (x : Space p Y) (j : J) (u : List J) (hu : u.Nodup) :
    stack Z (v+Finsupp.single j 1) x u =
      if j ∈ u then Z j (stack Z v x u) else stack Z v x u := by
  induction u with
  | nil => simp [stack]
  | cons i u ih =>
    rw [List.nodup_cons] at hu
    rw [stack,ih hu.2,stack]
    simp only [List.mem_cons]
    by_cases hij : i = j
    · subst i
      simp only [Finsupp.add_apply,Finsupp.single_eq_same,ite_eq_right hu.1,ite_true,true_or,
        pow_succ',ContinuousLinearMap.mul_apply]
    have he : (v+Finsupp.single j 1 : J →₀ ℕ) i = v i := by simp [Finsupp.single_eq_of_ne hij]
    simp only [he,or_iff_right (Ne.symm hij)]
    split
    · exact DFunLike.congr_fun ((s.commute i j).pow_left (v i)).eq _
    rfl

def point (Z : J → Op p Y) (r : Seeds C) (e : E) (v : J →₀ ℕ) :=
  stack Z v (r.value e) univ.toList

lemma point_zero (Z : J → Op p Y) (r : Seeds C) (e : E) : point Z r e 0 = r.value e := by
  unfold point
  induction (univ : Finset J).toList with
  | nil => rfl
  | cons i u ih => simp only [stack,Finsupp.zero_apply,pow_zero,one_apply_eq_self,ih]

include s in
lemma point_inc (e : E) (v : J →₀ ℕ) (j : J) :
    point Z r e (v+Finsupp.single j 1) = Z j (point Z r e v) := by
  unfold point
  rw [s.stack_inc _ _ _ _ (nodup_toList _),ite_eq_left (by simp)]

include s in
lemma point_live (e : E) (v : J →₀ ℕ) : Live C (point Z r e v) := by
  induction v using steps with
  | hz => rw [point_zero]; exact r.live e
  | hs v j _ => rw [s.point_inc];exact s.live _ _

include s in
lemma point_pay (e : E) (v : J →₀ ℕ) (y : Y) :
    ‖point Z r e v y‖ ≤ rate p ^ (C.target y - C.source (e,v)) := by
  induction v using steps generalizing y with
  | hz => rw [point_zero]; exact r.paid _ _
  | hs v j ih =>
    rw [s.point_inc,source_add]
    apply Rank.Tate.output_bound _ _ _ (pow_nonneg (rate_pos p).le _)
    intro z
    refine (mul_le_mul (ih z) (s.tilt j z y) (norm_nonneg _) (pow_nonneg (rate_pos p).le _)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by omega)

include s in
lemma point_norm (e : E) (v : J →₀ ℕ) : ‖point Z r e v‖ ≤ 1 := by
  apply (WeightedC0.norm_le_iff zero_le_one).mpr
  intro y
  simp only [PosReal.one_val,mul_one]
  exact (s.point_pay r e v y).trans (pow_le_one₀ (rate_pos p).le (rate_lt_one p).le)


include s in
lemma point_near (e : E) (v : J →₀ ℕ) :
    ‖point Z r e v - aug C (varPt p e v)‖ ≤ rate p := by
  induction v using steps with
  | hz => rw [point_zero]; exact r.near e
  | hs v j ih =>
    have he : aug C (varPt p e (v+Finsupp.single j 1)) = C.col j (aug C (varPt p e v)) := by
      unfold varPt
      rw [← shift_basis]
      exact C.aug_var _ _
    rw [s.point_inc,he,← sub_add_sub_cancel _ (Z j (aug C (varPt p e v)))]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ?_ (s.near j _ (live_image C _) (norm_aug C e v)))
    rw [← map_sub]
    exact ((Z j).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (s.tilt j).norm).trans ih)

def read : Hom p (E × (J →₀ ℕ)) Y :=
  WeightedC0.mkCLM (fun i => point Z r i.1 i.2) 1 zero_le_one
    (fun i => by simpa only [PosReal.one_val,mul_one] using s.point_norm r i.1 i.2)

lemma read_pt (e : E) (v : J →₀ ℕ) : s.read r (varPt p e v) = point Z r e v :=
  mk_points _ _ _ _

lemma read_zero (e : E) : s.read r (varPt p e 0) = r.value e := by rw [read_pt,point_zero]

lemma read_mul (j : J) (x : Coeffs p E J) :
    s.read r (mulVar j x) = Z j (s.read r x) := by
  have he : (s.read r).comp (mulVar j) = (Z j).comp (s.read r) := by
    apply Silent.Tate.ext_basis
    intro e v
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,mulVar,shift_basis]
    change s.read r (varPt p e _) = Z j (s.read r (varPt p e v))
    rw [read_pt,read_pt,s.point_inc]
  exact DFunLike.congr_fun he x

lemma read_tilt : Tilt C.source C.target 0 (s.read r) := by
  rintro ⟨e,v⟩ y
  change ‖s.read r (varPt p e v) y‖ ≤ _
  rw [s.read_pt]
  exact s.point_pay r e v y

lemma read_near : Near (s.read r) (aug C) := by
  apply op_bound_basis _ (rate_pos p).le
  rintro ⟨e,v⟩
  change ‖s.read r (varPt p e v) - aug C (varPt p e v)‖ ≤ _
  rw [read_pt]
  exact s.point_near r e v

lemma read_live (x : Coeffs p E J) : Live C (s.read r x) := by
  intro y hy
  apply norm_le_zero_iff.mp
  apply Rank.Tate.output_bound _ _ _ le_rfl
  rintro ⟨e,v⟩
  have he : s.read r (varPt p e v) y = 0 := by
    rw [read_pt]; exact s.point_live r e v y hy
  change _ * ‖s.read r (varPt p e v) y‖ ≤ _
  rw [he,norm_zero,mul_zero]

def Resolves : Prop := ∀ k, s.read r (bd C (varPt p k 0)) = 0

lemma kernel (hr : s.Resolves r) (x : Coeffs p K J) : s.read r (bd C x) = 0 := by
  have he : (s.read r).comp (bd C) = 0 := by
    apply Silent.Tate.ext_basis
    intro k v
    change s.read r (bd C (varPt p k v)) = 0
    induction v using steps with
    | hz => exact hr k
    | hs v j ih =>
      have hv : bd C (varPt p k (v+Finsupp.single j 1)) = mulVar j (bd C (varPt p k v)) := by
        unfold varPt
        rw [← shift_basis]
        exact C.bd_var _ _
      rw [hv,read_mul,ih,map_zero]
  exact DFunLike.congr_fun he x

def calibrate : Op p Y := 1 + (s.read r - aug C).comp (back C)

lemma cal_tilt : Tilt C.target C.target 0 (s.calibrate r) :=
  (Tilt.one _ _).add (((s.read_tilt r).sub (tilt_aug C)).after (tilt_back C))

lemma cal_near : Near (s.calibrate r) 1 := by
  rw [Near,calibrate,add_sub_cancel_left]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (tilt_back C).norm).trans (s.read_near r))

lemma cal_iff (x : Space p Y) : Live C (s.calibrate r x) ↔ Live C x := by
  have he (y : Y) (hy : ¬C.valid y) : s.calibrate r x y = x y := by
    rw [calibrate,ContinuousLinearMap.add_apply,one_apply_eq_self,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sub_apply,WeightedC0.add_apply,WeightedC0.sub_apply,s.read_live r _ y hy,
      show aug C (back C x) y = 0 from live_image C _ _ hy,sub_zero,add_zero]
  exact ⟨fun h y hy => (he y hy).symm.trans (h y hy),fun h y hy => (he y hy).trans (h y hy)⟩

lemma cal_aug (hr : s.Resolves r) (x : Coeffs p E J) :
    s.calibrate r (aug C x) = s.read r x := by
  have hh : bd C (Rank.Tate.extend C.split.retract x) + back C (aug C x) = x :=
    DFunLike.congr_fun C.completed_sum x
  have he := congrArg (s.read r) hh
  rw [map_add,kernel s r hr,zero_add] at he
  have ha : aug C (back C (aug C x)) = aug C x := DFunLike.congr_fun C.completed_fixed x
  rw [calibrate,ContinuousLinearMap.add_apply,one_apply_eq_self,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sub_apply,ha,he]
  abel

lemma cal_col (hr : s.Resolves r) (j : J) (x : Space p Y) (hx : Live C x) :
    s.calibrate r (C.col j x) = Z j (s.calibrate r x) := by
  have he : aug C (back C x) = x := live_fixed C x hx
  have hv : C.col j (aug C (back C x)) = aug C (mulVar j (back C x)) := (C.aug_var _ _).symm
  rw [← he,hv,cal_aug s r hr,cal_aug s r hr,read_mul]

end Fields


structure Calibration (g : Y → ℕ) (P : Y → Prop) (W Z : J → Op p Y) where
  f : Op p Y
  u : Op p Y
  fu : f*u = 1
  uf : u*f = 1
  tf : Tilt g g 0 f
  tu : Tilt g g 0 u
  near : Near f 1
  legal : ∀ x, Cut.Live P (f x) ↔ Cut.Live P x
  col : ∀ j x, Cut.Live P x → f (W j x) = Z j (f x)

lemma Fields.solution (s : Fields C Z) (r : Seeds C) (hr : s.Resolves r) :
    Nonempty (Calibration C.target C.valid C.col Z) := by
  obtain ⟨u,hu,h₁,h₂⟩ := (s.cal_tilt r).inverse (s.cal_near r)
  exact ⟨⟨s.calibrate r,u,h₁,h₂,s.cal_tilt r,hu,s.cal_near r,s.cal_iff r,s.cal_col r hr⟩⟩

namespace Calibration

variable {g : Y → ℕ} {P : Y → Prop} {W : J → Op p Y}
variable (T : Calibration g P W Z)

lemma fu_apply (x : Space p Y) : T.f (T.u x) = x := by
  rw [← ContinuousLinearMap.mul_apply,T.fu,one_apply_eq_self]

lemma uf_apply (x : Space p Y) : T.u (T.f x) = x := by
  rw [← ContinuousLinearMap.mul_apply,T.uf,one_apply_eq_self]

lemma live {x : Space p Y} (hx : Cut.Live P x) : Cut.Live P (T.f x) := (T.legal _).mpr hx

lemma live_u {x : Space p Y} (hx : Cut.Live P x) : Cut.Live P (T.u x) :=
  (T.legal _).mp (by rwa [fu_apply])

lemma reverse (j : J) {x : Space p Y} (hx : Cut.Live P x) :
    T.u (Z j x) = W j (T.u x) := by
  have he := T.col j (T.u x) (T.live_u hx)
  rw [fu_apply] at he
  rw [← he,uf_apply]

lemma near_u : Near T.u 1 := by
  have he : T.u - 1 = -(T.f-1)*T.u := by rw [neg_mul,sub_mul,T.fu,one_mul,neg_sub]
  rw [Near,he,neg_mul,norm_neg]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) T.tu.norm).trans T.near)

end Calibration

namespace Switch
open Fiber.Row
open Rank.Line (usable indexWeight Nodes)
open Float (rawSpace quotient Chart)
variable {B : Type} [Fintype B] [DecidableEq B]
variable {c : Coeff B (Bar p)} {F : Rank.Chart.Frame B (padicValSubring p)}
variable (S : Switch c) (C : Chart F c)

abbrev Coord (t : ℕ) :=
  Calibration indexWeight (usable t) (fun j => Rank.Tate.extend (Rank.Line.column F.a 1 j))
    (S.column C t)

def fields {t : ℕ} (P : Parametric p E K (Option B) (Rank.Line.Index B))
    (ht : P.target = indexWeight) (hv : P.valid = usable t)
    (hc : ∀ j, P.col j = Rank.Tate.extend (Rank.Line.column F.a 1 j)) :
    Fields P (S.column C t) where
  commute := S.column_comm C t
  tilt j := by rw [ht];exact S.column_tilt C t j
  live j x := by unfold Live;rw [hv]; exact S.column_live C t j x
  near j x hx hn := by
    unfold Live at hx
    rw [hv] at hx
    rw [hc]
    exact S.column_apply_near C j hx hn

lemma coord_free (hn : Nodes F.a) (V : Finset B) (t : ℕ) (hb : 1 ≤ Fintype.card B)
    (ht : t ≤ Fintype.card B+1) (hp : 1 ≤ t) (he : V.card = t-1) :
    Nonempty (S.Coord C t) := by
  let P := positive F.a hn V t hb ht hp he
  let s := S.fields C (t:=t) P rfl rfl (fun _ => rfl)
  exact s.solution (initialSeeds P) (fun k => k.elim)

def zeroFields (hn : Nodes F.a) (hb : 1 ≤ Fintype.card B) :
    Fields (zeroLayer F.a hn hb) (S.column C 0) :=
  S.fields C _ rfl rfl (fun _ => rfl)

lemma coord_zero (hn : Nodes F.a) (hb : 1 ≤ Fintype.card B)
    (r : Seeds (zeroLayer F.a hn hb)) (hr : (∑ j, S.column C 0 j (r.value j)) = 0) :
    Nonempty (S.Coord C 0) := by
  let s := S.zeroFields C hn hb
  refine s.solution r ?_
  intro k
  cases k
  have he : bd (zeroLayer F.a hn hb) (varPt p () 0) =
      ∑ j : Option B, mulVar j (varPt p j 0) := by
    change Rank.Tate.extend (Rank.Line.diagonal B (padicValSubring p))
      (Rank.Tate.basis p ((),0)) = _
    rw [Rank.Tate.extend_basis]
    change Rank.Tate.includeFinite (Rank.Line.diagonal B (padicValSubring p)
      (Rank.Tate.unitVec _ ((),0))) = _
    rw [Rank.Line.diagonal_unit,Cut.include_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [varPt,mulVar,shift_basis]
    exact Rank.Tate.include_single _
  rw [he,map_sum]
  simpa only [s.read_mul,s.read_zero] using hr
end Switch
end GpFruit.Raw.Canonical

