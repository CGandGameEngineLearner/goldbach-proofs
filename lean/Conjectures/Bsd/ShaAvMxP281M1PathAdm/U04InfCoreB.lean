import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U04InfCoreA

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvCoarseShiftLaw.PVX

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.PV
open Conjectures.Bsd.ShaAvCoarseShiftLaw

lemma var_mem (X : PV) (i : X.ι) : X.var i ∈ X.forms 1 := PVX.var_mem X i
lemma pow_mem {X : PV} {d : ℕ} {f : X.pts → ℂ} (hf : f ∈ X.forms d) (n : ℕ) :
    f ^ n ∈ X.forms (d * n) := PVX.pow_mem X hf n
lemma mul_mem {X : PV} {d e : ℕ} {f g : X.pts → ℂ} (hf : f ∈ X.forms d) (hg : g ∈ X.forms e) :
    f * g ∈ X.forms (d + e) := PVX.mul_mem X hf hg
lemma forms_zero (X : PV) : X.forms 0 = 1 := PVX.forms_zero X
lemma forms_mul (X : PV) (d e : ℕ) : X.forms d * X.forms e = X.forms (d + e) := PVX.forms_mul X d e
lemma regAt_div {X : PV} {x : X.pts} {d : ℕ} {f g : X.pts → ℂ}
    (hf : f ∈ X.forms d) (hg : g ∈ X.forms d) (hx : g x ≠ 0) :
    X.RegAt x (f / g) := PVX.regAt_div X hf hg hx
lemma regAt_aff (X : PV) {x : X.pts} {i : X.ι} (hi : X.coord x i ≠ 0) (j : X.ι) :
    X.RegAt x (fun y => X.coord y j / X.coord y i) :=
  PVX.regAt_div X (PVX.var_mem X j) (PVX.var_mem X i) hi
lemma RegAt.const {X : PV} {x : X.pts} (c : ℂ) : X.RegAt x (fun _ => c) := PVX.regAt_const X c
lemma RegAt.add {X : PV} {x : X.pts} {f g : X.pts → ℂ} (h : X.RegAt x f) (k : X.RegAt x g) :
    X.RegAt x (f + g) := PVX.regAt_add X h k
lemma RegAt.mul {X : PV} {x : X.pts} {f g : X.pts → ℂ} (h : X.RegAt x f) (k : X.RegAt x g) :
    X.RegAt x (f * g) := PVX.regAt_mul X h k
lemma RegAt.neg {X : PV} {x : X.pts} {f : X.pts → ℂ} (h : X.RegAt x f) :
    X.RegAt x (-f) := PVX.regAt_neg X h
lemma RegAt.pow {X : PV} {x : X.pts} {f : X.pts → ℂ} (h : X.RegAt x f) (n : ℕ) :
    X.RegAt x (f ^ n) := PVX.regAt_pow X h n
lemma RegAt.inv {X : PV} {x : X.pts} {f : X.pts → ℂ} (h : X.RegAt x f) (hx : f x ≠ 0) :
    X.RegAt x f⁻¹ := PVX.regAt_inv X h hx
lemma RegAt.congr {X : PV} {x : X.pts} {f g : X.pts → ℂ} (h : X.RegAt x f)
    (k : f =ᶠ[PVX.pnhds X x] g) : X.RegAt x g := PVX.regAt_congr X h k
lemma RegAt.sum {X : PV} {x : X.pts} {ι : Type*} (s : Finset ι) {f : ι → X.pts → ℂ}
    (h : ∀ i ∈ s, X.RegAt x (f i)) : X.RegAt x (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (PVX.regAt_zero X (x := x))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact PVX.regAt_add X (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
lemma Reg.id (X : PV) : X.Reg X id := PVX.reg_id X
lemma Reg.fst (X Y : PV) : (X.prod Y).Reg X Prod.fst := PVX.reg_fst X Y
lemma Reg.snd (X Y : PV) : (X.prod Y).Reg Y Prod.snd := PVX.reg_snd X Y
lemma Reg.const (X Y : PV) (y : Y.pts) : X.Reg Y (fun _ => y) := PVX.reg_const X Y y
lemma Reg.comp {X Y Z : PV} {φ : X.pts → Y.pts} {ψ : Y.pts → Z.pts}
    (h : Y.Reg Z ψ) (k : X.Reg Y φ) : X.Reg Z (ψ ∘ φ) := PVX.reg_comp h k
lemma Reg.pair {X Y Z : PV} {φ : Z.pts → X.pts} {ψ : Z.pts → Y.pts}
    (h : Z.Reg X φ) (k : Z.Reg Y ψ) : Z.Reg (X.prod Y) (fun z => (φ z, ψ z)) := PVX.reg_pair h k
noncomputable abbrev aff (X : PV) (x : X.pts) (i j : X.ι) : ℂ := PVX.aff X x i j
lemma coord_lead (X : PV) (x : X.pts) : X.coord x (X.lead x) = 1 := by
  have h := X.normalized x
  change X.coord x (Classical.choose h) = 1
  exact (Classical.choose_spec h).1
lemma ev_apply (X : PV) (P : MvPolynomial X.ι ℂ) (x : X.pts) :
    X.ev P x = P.eval (X.coord x) := rfl
lemma eventually_ne_zero {X : PV} {d : ℕ} {f : X.pts → ℂ} (hf : f ∈ X.forms d)
    {x : X.pts} (hx : f x ≠ 0) : ∀ᶠ y in PVX.pnhds X x, f y ≠ 0 :=
  PVX.eventually_ne_zero X hf hx
lemma RegAt.eventually {X : PV} {x : X.pts} {f : X.pts → ℂ} (h : X.RegAt x f) :
    ∀ᶠ y in PVX.pnhds X x, X.RegAt y f := PVX.regAt_eventually X h
lemma RegAt.eventually_ne {X : PV} {x : X.pts} {f : X.pts → ℂ} (h : X.RegAt x f) (hx : f x ≠ 0) :
    ∀ᶠ y in PVX.pnhds X x, f y ≠ 0 := PVX.regAt_eventually_ne X h hx
lemma RegAt.comp {X Y : PV} {φ : X.pts → Y.pts} {x : X.pts} {f : Y.pts → ℂ}
    (h : Y.RegAt (φ x) f) (k : X.Reg Y φ) : X.RegAt x (f ∘ φ) := PVX.regAt_comp h k
lemma RegAt.of_fraction {X : PV} {x : X.pts} {d : ℕ} {a b : X.pts → ℂ}
    (ha : a ∈ X.forms d) (hb : b ∈ X.forms d) (hx : b x ≠ 0) :
    X.RegAt x (a / b) := PVX.regAt_div X ha hb hx
lemma RegAt.div {X : PV} {x : X.pts} {f g : X.pts → ℂ} (h : X.RegAt x f) (k : X.RegAt x g)
    (hx : g x ≠ 0) : X.RegAt x (f / g) := PVX.regAt_div' X h k hx
lemma Reg.tendsto {X Y : PV} {φ : X.pts → Y.pts} (h : X.Reg Y φ) (x : X.pts) :
    Filter.Tendsto φ (PVX.pnhds X x) (PVX.pnhds Y (φ x)) := PVX.reg_tendsto h x
lemma prod_lead (X Y : PV) (x : X.pts) (y : Y.pts) :
    (X.prod Y).lead (x, y) = toLex (X.lead x, Y.lead y) := by
  have h := (X.prod Y).normalized (x, y)
  have h1 := X.normalized x
  have h2 := Y.normalized y
  change Classical.choose h = toLex (Classical.choose h1, Classical.choose h2)
  have hval : (X.prod Y).coord (x, y) (toLex (Classical.choose h1, Classical.choose h2)) = 1 := by
    change X.coord x (Classical.choose h1) * Y.coord y (Classical.choose h2) = 1
    rw [(Classical.choose_spec h1).1, (Classical.choose_spec h2).1, mul_one]
  have hlt : ∀ k < toLex (Classical.choose h1, Classical.choose h2),
      (X.prod Y).coord (x, y) k = 0 := by
    intro k hk
    obtain ⟨⟨a, b⟩, rfl⟩ := (toLex (α := X.ι × Y.ι)).surjective k
    change X.coord x a * Y.coord y b = 0
    rcases (Prod.Lex.lt_iff.mp hk) with ha | ⟨rfl, hb⟩
    · rw [(Classical.choose_spec h1).2 a ha, zero_mul]
    · rw [(Classical.choose_spec h2).2 b hb, mul_zero]
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1' | h2'
  · exact one_ne_zero ((Classical.choose_spec h).1.symm.trans (hlt _ h1'))
  · exact one_ne_zero (hval.symm.trans ((Classical.choose_spec h).2 _ h2'))
lemma aff_def (X : PV) (x : X.pts) (i j : X.ι) : PV.aff X x i j = X.coord x j / X.coord x i := rfl
end Conjectures.Bsd.ShaAvCoarseV1.SAV.PV

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Inf/Eval.lean -/
/-!
# Evaluation on infinitesimal points: local API

Evaluation depends only on the germ and is compatible with regular arithmetic operations.
One can compute evaluation in any affine chart meeting the infinitesimal point, reducing to
plain polynomial evaluation in affine coordinates. Conversely one can construct the point
by giving its affine coordinates in that chart.

-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.PV

open MvPolynomial hiding X eval
open Filter

namespace Inf

lemma aeval_homogeneous_smul {ι R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {P : MvPolynomial ι R} {d : ℕ} (h : P.IsHomogeneous d) (c : S) (u : ι → S) :
    aeval (c • u) P = c ^ d * aeval u P := by
  have e := (h.map (algebraMap R S)).eval_smul c u
  rw [MvPolynomial.eval_map, MvPolynomial.eval_map] at e
  exact e

variable {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  (p : X.Inf R) {f g : X → ℂ}

lemma eval_neg (hf : X.RegAt p.base f) : p.eval (-f) = -p.eval f :=
  eq_neg_of_add_eq_zero_left (by rw [← p.eval_add hf.neg hf, neg_add_cancel, eval_zero])

lemma eval_sub (hf : X.RegAt p.base f) (hg : X.RegAt p.base g) :
    p.eval (f - g) = p.eval f - p.eval g := by
  rw [sub_eq_add_neg, p.eval_add hf hg.neg, p.eval_neg hg, sub_eq_add_neg]

lemma eval_eq_zero (he : ∀ᶠ x in PVX.pnhds X p.base, f x = 0) : p.eval f = 0 := by
  obtain ⟨d,g,hg,hx,hy⟩ := (PVX.mem_pnhds X).mp he
  obtain ⟨Q,hq,rfl⟩ := (PVX.mem_forms X).mp hg
  rw [p.eval_eq (isHomogeneous_zero ..) hq hx, map_zero, zero_mul]
  rw [map_zero]
  funext x
  by_cases h : X.ev Q x = 0
  · simp [h]
  · have hy' : f x = 0 := hy h
    simp [hy']

lemma eval_congr (he : f =ᶠ[PVX.pnhds X p.base] g) : p.eval f = p.eval g := by
  by_cases hf : X.RegAt p.base f
  · rw [← sub_eq_zero, ← p.eval_sub hf (hf.congr he)]
    exact p.eval_eq_zero (he.mono fun x hx => sub_eq_zero.mpr hx)
  · have hg : ¬X.RegAt p.base g := fun hg => hf (hg.congr he.symm)
    letI := X.top
    rw [p.eval_of_not_regAt hf, p.eval_of_not_regAt hg, he.eq_of_nhds]

lemma eval_inv (hf : X.RegAt p.base f) (hx : f p.base ≠ 0) :
    p.eval (f⁻¹) = Ring.inverse (p.eval f) := by
  apply (p.unit_eval.mpr hx).mul_left_cancel
  rw [Ring.mul_inverse_cancel _ (p.unit_eval.mpr hx),
    ← p.eval_mul hf (hf.inv hx), ← p.eval_one]
  exact p.eval_congr ((hf.eventually_ne hx).mono fun x h => mul_inv_cancel₀ h)

lemma eval_div (hf : X.RegAt p.base f) (hg : X.RegAt p.base g) (hx : g p.base ≠ 0) :
    p.eval (f / g) = p.eval f * Ring.inverse (p.eval g) := by
  rw [div_eq_mul_inv, p.eval_mul hf (hg.inv hx), p.eval_inv hg hx]

lemma eval_pow (hf : X.RegAt p.base f) (n : ℕ) :
    p.eval (f ^ n) = p.eval f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, p.eval_mul (hf.pow n) hf, ih, pow_succ]

lemma eval_smul (c : ℂ) (hf : X.RegAt p.base f) :
    p.eval (c • f) = c • p.eval f := by
  change p.eval ((fun _ => c) * f) = _
  rw [p.eval_mul (.const c) hf, eval_const, Algebra.smul_def]

lemma eval_sum {ι : Type*} (s : Finset ι) {f : ι → X → ℂ}
    (hf : ∀ i ∈ s, X.RegAt p.base (f i)) :
    p.eval (∑ i ∈ s, f i) = ∑ i ∈ s, p.eval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h : ∀ j ∈ s, X.RegAt p.base (f j) :=
      fun j hj => hf _ (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      p.eval_add (hf i (Finset.mem_insert_self ..)) (RegAt.sum _ h), ih h]

lemma regAt_eval_poly {ι : Type*} {x : X} {f : X → ι → ℂ}
    (hf : ∀ i, X.RegAt x (fun x => f x i)) (P : MvPolynomial ι ℂ) :
    X.RegAt x (fun x => P.eval (f x)) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact .const _
  | add P Q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X P i hp => simp only [map_mul, eval_X]; exact hp.mul (hf _)

lemma eval_poly {ι : Type*} {f : X → ι → ℂ}
    (hf : ∀ i, X.RegAt p.base (fun x => f x i)) (P : MvPolynomial ι ℂ) :
    p.eval (fun x => P.eval (f x)) =
      aeval (fun i => p.eval (fun x => f x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hp hq =>
    simp only [map_add]
    rw [p.eval_add_apply (regAt_eval_poly hf _) (regAt_eval_poly hf _), hp, hq]
  | mul_X P i hp =>
    simp only [map_mul, eval_X, aeval_X]
    rw [p.eval_mul_apply (regAt_eval_poly hf _) (hf _), hp]

@[simp] lemma res_aff (i j : X.ι) : Aug.res (p.aff i j) = PVX.aff X p.base i j := by
  simp [aff, PVX.aff, div_eq_mul_inv, Inf.reduce]

lemma aff_mul_coord {i : X.ι} (hi : X.coord p.base i ≠ 0) (j : X.ι) :
    p.aff i j * p.coord i = p.coord j :=
  Ring.inverse_mul_cancel_right _ _ (p.unit_coord hi)

lemma aff_self {i : X.ι} (hi : X.coord p.base i ≠ 0) : p.aff i i = 1 :=
  Ring.mul_inverse_cancel _ (p.unit_coord hi)

lemma eval_aff {i : X.ι} (hi : X.coord p.base i ≠ 0) (j : X.ι) :
    p.eval (fun x => PVX.aff X x i j) = p.aff i j := by
  change p.eval (X.var j / X.var i) = _
  rw [p.eval_ratio (X.var_mem _) (X.var_mem _) hi, p.form_var, p.form_var]
  rfl

lemma eval_poly_aff {i : X.ι} (hi : X.coord p.base i ≠ 0) (P : MvPolynomial X.ι ℂ) :
    p.eval (fun x => P.eval (PVX.aff X x i)) = aeval (p.aff i) P := by
  rw [p.eval_poly (f := fun x => PVX.aff X x i) (fun j => X.regAt_aff hi j)]
  rw [show (fun j => p.eval (fun x => PVX.aff X x i j)) = p.aff i from
    funext (p.eval_aff hi)]

lemma aeval_aff {P : MvPolynomial X.ι ℂ} {d : ℕ}
    (hp : P.IsHomogeneous d) (i : X.ι) :
    aeval (p.aff i) P = Ring.inverse (p.coord i)^d * aeval p.coord P := by
  rw [show p.aff i = Ring.inverse (p.coord i) • p.coord from
    funext fun _ => mul_comm _ _, aeval_homogeneous_smul hp]

lemma form_ratio {d : ℕ} (hf : f ∈ X.forms d) (hg : g ∈ X.forms d) (hx : g p.base ≠ 0) :
    p.eval (f / g) * p.form d g = p.form d f := by
  rw [p.eval_ratio hf hg hx, Ring.inverse_mul_cancel_right _ _ (p.unit_form.mpr hx)]

lemma form_congr (d : ℕ) (he : f =ᶠ[PVX.pnhds X p.base] g) :
    p.form d f = p.form d g :=
  p.eval_congr (he.mono fun _ hx => congrArg (· / _) hx)

lemma form_local {i : X.ι} (hi : X.coord p.base i ≠ 0) {d : ℕ}
    (hf : X.RegAt p.base (fun x => f x / X.coord x i ^ d)) :
    p.eval (fun x => f x / X.coord x i ^ d) * p.coord i ^ d = p.form d f := by
  let l := X.lead p.base
  have hl : X.coord p.base l ≠ 0 := by simp [l]
  have he : p.eval (fun x => PVX.aff X x l i) = p.coord i :=
    (p.eval_aff hl i).trans (p.aff_lead i)
  have haff : X.RegAt p.base (fun x => PVX.aff X x l i) := PV.regAt_aff X hl i
  rw [← he, ← p.eval_pow haff, ← p.eval_mul hf (PV.RegAt.pow haff d)]
  apply p.eval_congr
  refine (X.eventually_ne_zero (X.var_mem i) hi).mono fun x hx => ?_
  change f x / X.coord x i ^ d * PVX.aff X x l i ^ d = _
  rw [PVX.aff, div_pow, ← mul_div_assoc, div_mul_cancel₀ _ (pow_ne_zero d hx)]

lemma regAt_form_div {x : X} {d : ℕ} (hf : f ∈ X.forms d) {i : X.ι}
    (hi : X.coord x i ≠ 0) : X.RegAt x (fun y => f y / X.coord y i ^ d) := by
  have hg : X.var i ^ d ∈ X.forms d := by
    simpa using X.pow_mem (X.var_mem i) d
  exact X.regAt_div hf hg (pow_ne_zero _ hi)

lemma form_coord {d : ℕ} (hf : f ∈ X.forms d) {i : X.ι}
    (hi : X.coord p.base i ≠ 0) :
    p.eval (fun x => f x / X.coord x i ^ d) * p.coord i ^ d = p.form d f :=
  p.form_local hi (regAt_form_div hf hi)

lemma coord_via_aff {i : X.ι} (hi : X.coord p.base i ≠ 0) (j : X.ι) :
    p.coord j = p.aff i j * Ring.inverse (p.aff i (X.lead p.base)) := by
  change _ = _ * Ring.inverse (p.coord (X.lead p.base) * Ring.inverse (p.coord i))
  rw [p.norm, one_mul, Ring.inverse_inverse (p.unit_coord hi),
    p.aff_mul_coord hi]

lemma ext_aff {q : X.Inf R} (hb : p.base = q.base) {i : X.ι}
    (hi : X.coord p.base i ≠ 0) (he : p.aff i = q.aff i) : p = q :=
  ext fun j => by
    rw [p.coord_via_aff hi, q.coord_via_aff (hb ▸ hi), he, hb]

end Inf

/-- Construct an infinitesimal point using any chart meeting `x`. -/
lemma exists_inf_aff (X : PV) {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
    (x : X) {i : X.ι} (hi : X.coord x i ≠ 0) (z : X.ι → R)
    (zi : z i = 1) (red : ∀ j, Aug.res (z j) = PVX.aff X x i j)
    (vanish : ∀ {d : ℕ} {P : MvPolynomial X.ι ℂ}, P.IsHomogeneous d →
      (∀ y, P.eval (X.coord y) = 0) → aeval z P = 0) :
    ∃ p : X.Inf R, p.base = x ∧ p.aff i = z := by
  have hz : Aug.res (z (X.lead x)) = (X.coord x i)⁻¹ := by
    rw [red, PVX.aff, X.coord_lead, one_div]
  have hu : IsUnit (z (X.lead x)) := Aug.unit (by simpa only [hz] using inv_ne_zero hi)
  let p : X.Inf R :=
    { base := x
      coord := Ring.inverse (z (X.lead x)) • z
      reduce := by
        intro j
        rw [Pi.smul_apply, smul_eq_mul, map_mul, Aug.res_inverse, hz, inv_inv, red, PVX.aff, mul_div_cancel₀ _ hi]
      norm := Ring.inverse_mul_cancel _ hu
      vanish := fun hp h => by rw [Inf.aeval_homogeneous_smul hp, vanish hp h, mul_zero] }
  refine ⟨p,rfl,funext fun j => ?_⟩
  apply (p.unit_coord hi).mul_right_cancel
  rw [p.aff_mul_coord hi j]
  change _ * z j = z j * (_ * z i)
  rw [zi, mul_one, mul_comm]

end Conjectures.Bsd.ShaAvCoarseV1.SAV.PV
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Inf/Push.lean -/
/-!
# Functoriality of infinitesimal points
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf

open MvPolynomial hiding X eval

variable {X : PV} {R S : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing S] [Algebra ℂ S] [Aug S] (p : X.Inf R)
variable {Y Z : PV} {φ : X → Y} {ψ : Y → Z}

private lemma eval_poly_aff_eq {P : MvPolynomial X.ι ℂ} {d : ℕ}
    (hp : P.IsHomogeneous d) (x : X) (i : X.ι) :
    P.eval (PVX.aff X x i) = (X.coord x i)⁻¹ ^ d * X.ev P x := by
  rw [show PVX.aff X x i = (X.coord x i)⁻¹ • X.coord x from funext fun _ => by
        rw [PVX.aff, div_eq_mul_inv, mul_comm]; rfl,
    hp.eval_smul, X.ev_apply]

/-- Apply a regular map to an infinitesimal point by evaluating affine coordinates. -/
def push (h : X.Reg Y φ) : Y.Inf R where
  base := φ p.base
  coord := fun j => p.eval (fun x => Y.aff (φ x) (Y.lead (φ p.base)) j)
  reduce j := by simp [PV.aff, PVX.aff]
  norm := by
    rw [← p.eval_one]
    apply p.eval_congr
    have he := Y.eventually_ne_zero (x := φ p.base)
      (Y.var_mem (Y.lead (φ p.base))) (by simp [var])
    exact ((h.tendsto p.base).eventually he).mono fun x hx => div_self hx
  vanish := by
    intro d P hp hp0
    rw [← p.eval_poly (f := fun x => Y.aff (φ x) (Y.lead (φ p.base)))
      (fun j => (PV.regAt_aff Y (by simp) j).comp h)]
    apply p.eval_eq_zero
    exact Filter.Eventually.of_forall fun x => by
      rw [eval_poly_aff_eq hp]; exact mul_eq_zero_of_right _ (hp0 (φ x))

@[simp] lemma push_base (h : X.Reg Y φ) : (p.push h).base = φ p.base := rfl

lemma push_coord (h : X.Reg Y φ) (j : Y.ι) :
    (p.push h).coord j = p.eval (fun x => Y.aff (φ x) (Y.lead (φ p.base)) j) := rfl

lemma push_eval (h : X.Reg Y φ) {f : Y → ℂ} (hf : Y.RegAt (φ p.base) f) :
    (p.push h).eval f = p.eval (f ∘ φ) := by
  obtain ⟨d,P,Q,hp,hq,hx,he⟩ := exists_fraction hf
  apply ((p.push h).unit_aeval_coord hx).mul_left_cancel
  rw [(p.push h).mul_eval_eq hf hp hq he]
  let z (x : X) := Y.aff (φ x) (Y.lead (φ p.base))
  have hz : ∀ j, X.RegAt p.base (fun x => z x j) := fun j =>
    (PV.regAt_aff Y (by simp) j).comp h
  rw [show (p.push h).coord = fun j => p.eval (fun x => z x j) by rfl,
    ← p.eval_poly hz, ← p.eval_poly hz,
    ← p.eval_mul (regAt_eval_poly hz _) (hf.comp h)]
  congr 1
  funext x
  rw [Pi.mul_apply, eval_poly_aff_eq hp, eval_poly_aff_eq hq, ← he, mul_assoc]; rfl

lemma push_aff (h : X.Reg Y φ) {i : Y.ι} (hi : Y.coord (φ p.base) i ≠ 0) (j : Y.ι) :
    (p.push h).aff i j = p.eval (fun x => Y.aff (φ x) i j) := by
  rw [← (p.push h).eval_aff hi, push_eval _ _ (show Y.RegAt ((p.push h).base) (fun y => PVX.aff Y y i j) from PV.regAt_aff Y hi j)]; rfl

lemma push_push (h : X.Reg Y φ) (k : Y.Reg Z ψ) :
    (p.push h).push k = p.push (k.comp h) :=
  ext fun j => p.push_eval h ((Z.regAt_aff (by simp) j).comp k)

@[simp] lemma push_id : p.push (.id X) = p :=
  ext fun j => (p.eval_aff (show X.coord p.base (X.lead p.base) ≠ 0 by simp) j).trans
    (p.aff_lead j)

@[simp] lemma push_const (y : Y) : p.push (.const X Y y) = Y.lift y :=
  ext fun j => (p.eval_const _).trans (by simp [PV.aff, PVX.aff])

lemma push_congr {φ' : X → Y} {h : X.Reg Y φ} {h' : X.Reg Y φ'} (e : φ = φ') :
    p.push h = p.push h' := by cases e; rfl

lemma map_push (h : X.Reg Y φ) (f : R →ₐ[ℂ] S) :
    (p.map f).push h = (p.push h).map f :=
  ext fun _ => p.map_eval _ _

@[simp] lemma lift_push (x : X) (h : X.Reg Y φ) :
    (X.lift x : X.Inf R).push h = Y.lift (φ x) := by
  apply Inf.ext
  intro j
  rw [push_coord, lift_eval]
  change algebraMap ℂ R (Y.coord (φ x) j / Y.coord (φ x) (Y.lead (φ x))) = _
  rw [PV.coord_lead, div_one]; rfl

/-- Factor converting evaluation of pulled forms into evaluation on the pushed point. -/
def factor (Y : PV) (φ : X → Y) (d : ℕ) (g : X → ℂ) : R :=
  p.form d (g * (Y.var (Y.lead (φ p.base)) ∘ φ))

@[simp] lemma res_factor (φ : X → Y) (d : ℕ) (g : X → ℂ) :
    Aug.res (p.factor Y φ d g) = g p.base := by simp [factor, var]

/-- Evaluations transform homogeneously for a presenting map. -/
lemma form_pull (h : X.Reg Y φ) {d : ℕ} {g : X → ℂ} (hg : PVX.Presents X Y φ d g)
    {n : ℕ} {f : Y → ℂ} (hf : f ∈ Y.forms n) :
    p.form (d*n) (g ^ n * (f ∘ φ)) =
      p.factor Y φ d g ^ n * (p.push h).form n f := by
  let i := Y.lead (φ p.base)
  let l := X.lead p.base
  have hi : Y.coord (φ p.base) i ≠ 0 := by simp [i]
  have hG := regAt_form_div (hg i) (show X.coord p.base l ≠ 0 by simp [l])
  have hF := regAt_form_div hf hi
  unfold factor form
  rw [push_base, p.push_eval h hF, ← p.eval_pow hG, ← p.eval_mul (hG.pow n) (hF.comp h)]
  apply p.eval_congr
  refine ((h.tendsto p.base).eventually (Y.eventually_ne_zero (Y.var_mem i) hi)).mono ?_
  intro x hx
  change Y.coord (φ x) i ≠ 0 at hx
  change g x ^ n * f (φ x) / X.coord x l ^ (d*n) =
    (g x * Y.coord (φ x) i / X.coord x l ^ d) ^ n *
      (f (φ x) / Y.coord (φ x) i ^ n)
  rw [div_pow, mul_pow, pow_mul, div_mul_eq_mul_div, mul_assoc (g x ^ n),
    mul_div_cancel₀ _ (pow_ne_zero _ hx)]

lemma form_presents (h : X.Reg Y φ) {d : ℕ} {g : X → ℂ} (hg : PVX.Presents X Y φ d g)
    (i : Y.ι) :
    p.form d (g * (Y.var i ∘ φ)) =
      p.factor Y φ d g * (p.push h).coord i := by
  simpa only [pow_one, Nat.mul_one, form_var] using p.form_pull h hg (Y.var_mem i)

end Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Inf/Pair.lean -/
/-!
# Pairing infinitesimal points

We can pair arbitrary infinitesimal points to a point on the Segre product. To see
that all the homogeneous identities hold there, evaluate in one slot at a time.
After the first-slot evaluation, some coefficients may be in the infinitesimal ring.
Expand these coefficients in a complex basis.

-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf

open MvPolynomial hiding X eval

variable {X : PV} {R S : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing S] [Algebra ℂ S] [Aug S] (p : X.Inf R)

/-- Evaluating a relation with coefficients in `R` between complex forms. -/
lemma vanish_sum {σ : Type*} (s : Finset σ) (r : σ → R) {d : ℕ}
    (f : σ → X → ℂ) (hf : ∀ j ∈ s, f j ∈ X.forms d)
    (h : ∀ x, ∑ j ∈ s, f j x • r j = 0) :
    ∑ j ∈ s, p.form d (f j) * r j = 0 := by
  classical
  let b := Module.Free.chooseBasis ℂ R
  let t := s.biUnion fun j => (b.repr (r j)).support
  have hr j (hj : j ∈ s) :
      ∑ i ∈ t, b.coord i (r j) • b i = r j := by
    have ht : (b.repr (r j)).support ⊆ t := fun _ hi => Finset.mem_biUnion.mpr ⟨j,hj,hi⟩
    exact (Finsupp.sum_of_support_subset _ ht (fun i c => c • b i) (by simp)).symm.trans
      (b.linearCombination_repr _)

  calc
    _ = ∑ j ∈ s, ∑ i ∈ t, p.form d (b.coord i (r j) • f j) * b i :=
      Finset.sum_congr rfl fun j hj => calc
        _ = ∑ i ∈ t, p.form d (f j) * (b.coord i (r j) • b i) := by
              rw [← Finset.mul_sum, hr _ hj]
        _ = _ := Finset.sum_congr rfl fun i _ => by
          rw [p.form_smul _ (hf j hj), mul_smul_comm, smul_mul_assoc]
    _ = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : ∑ j ∈ s, b.coord i (r j) • f j = 0 := by
        funext x
        have h' := congrArg (b.coord i) (h x)
        simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
          map_sum, map_smul, map_zero, smul_eq_mul, mul_comm] using h'
      rw [← Finset.sum_mul, ← p.form_sum s (fun j hj =>
        (X.forms d).smul_mem (b.coord i (r j)) (hf j hj)), hi, form_zero, zero_mul]

lemma transfer {σ : Type*} (i : σ → X.ι) (u : σ → R) {d : ℕ}
    {P : MvPolynomial σ ℂ} (hp : P.IsHomogeneous d)
    (h : ∀ x, aeval (fun j => algebraMap ℂ R (X.coord x (i j)) * u j) P = 0) :
    aeval (fun j => p.coord (i j) * u j) P = 0 := by
  let Q (m : σ →₀ ℕ) := rename i (monomial m (P.coeff m))
  have hq m (hm : m ∈ P.support) : (Q m).IsHomogeneous d :=
    (isHomogeneous_monomial _ (by
      rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp hm))).rename_isHomogeneous
  let r (m : σ →₀ ℕ) := m.prod fun j n => u j ^ n
  have he (q : X.Inf R) :
      aeval (fun j => q.coord (i j) * u j) P =
        ∑ m ∈ P.support, q.form d (X.ev (Q m)) * r m := by
    nth_rw 1 [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [q.form_ev (hq m hm)]
    simp [Q, aeval_rename, aeval_monomial, r, mul_pow, Finsupp.prod,
      Finset.prod_mul_distrib, mul_assoc]
  rw [he]
  refine p.vanish_sum _ _ _ (fun m hm => ⟨Q m, hq m hm, rfl⟩) (fun x => ?_)
  simpa only [lift_form, Algebra.smul_def] using (he (X.lift x)).symm.trans (h x)

variable {Y : PV}



/-- Pair of infinitesimal points on the Segre product. -/
def pair (q : Y.Inf R) : (X.prod Y).Inf R where
  base := (p.base, q.base)
  coord i := p.coord (ofLex (α := X.ι × Y.ι) i).1 * q.coord (ofLex (α := X.ι × Y.ι) i).2
  reduce i := by
    obtain ⟨⟨a, b⟩, rfl⟩ := (toLex (α := X.ι × Y.ι)).surjective i
    change Aug.res (p.coord a * q.coord b) = X.coord p.base a * Y.coord q.base b
    rw [map_mul, p.reduce, q.reduce]
  norm := by
    rw [X.prod_lead]
    change p.coord (X.lead p.base) * q.coord (Y.lead q.base) = 1
    simp [Inf.reduce, Inf.norm]
  vanish := by
    intro d P hp h
    refine p.transfer _ _ hp (fun x => ?_)
    simp_rw [mul_comm (algebraMap ℂ R _)]
    refine q.transfer _ _ hp (fun y => ?_)
    simp_rw [mul_comm _ (algebraMap ℂ R (X.coord _ _)), ← map_mul]
    change aeval (fun i => Algebra.ofId ℂ R ((X.prod Y).coord (x,y) i)) P = 0
    rw [← comp_aeval_apply]
    have hh : aeval ((X.prod Y).coord (x,y)) P = 0 := by simpa using h (x,y)
    rw [hh, map_zero]

@[simp] lemma pair_base (q : Y.Inf R) :
    (p.pair q).base = (p.base,q.base) := rfl

lemma pair_coord (q : Y.Inf R) (i : X.ι) (j : Y.ι) :
    (p.pair q).coord (toLex (α := X.ι × Y.ι) (i,j)) = p.coord i * q.coord j := rfl

@[simp] lemma pair_map (q : Y.Inf R) (f : R →ₐ[ℂ] S) :
    (p.pair q).map f = (p.map f).pair (q.map f) :=
  ext fun _ => map_mul f _ _

@[simp] lemma pair_lift (x : X) (y : Y) :
    (X.lift x : X.Inf R).pair (Y.lift y) = (X.prod Y).lift (x,y) :=
  ext fun _ => (map_mul (algebraMap ℂ R) _ _).symm

lemma prod_coord_mul (q : (X.prod Y).Inf R) (i i' : X.ι) (j j' : Y.ι) :
    q.coord (toLex (α := X.ι × Y.ι) (i, j)) * q.coord (toLex (α := X.ι × Y.ι) (i', j')) =
      q.coord (toLex (α := X.ι × Y.ι) (i, j')) * q.coord (toLex (α := X.ι × Y.ι) (i', j)) := by
  let a : (X.prod Y).ι := toLex (α := X.ι × Y.ι) (i, j)
  let b : (X.prod Y).ι := toLex (α := X.ι × Y.ι) (i', j')
  let c : (X.prod Y).ι := toLex (α := X.ι × Y.ι) (i, j')
  let d : (X.prod Y).ι := toLex (α := X.ι × Y.ι) (i', j)
  let P : MvPolynomial (X.prod Y).ι ℂ :=
    MvPolynomial.X a * MvPolynomial.X b - MvPolynomial.X c * MvPolynomial.X d
  have hP : P.IsHomogeneous 2 :=
    ((MvPolynomial.isHomogeneous_X ℂ a).mul (MvPolynomial.isHomogeneous_X ℂ b)).sub
      ((MvPolynomial.isHomogeneous_X ℂ c).mul (MvPolynomial.isHomogeneous_X ℂ d))
  have hEv (z : (X.prod Y).pts) (k : (X.prod Y).ι) :
      MvPolynomial.eval ((X.prod Y).coord z) (MvPolynomial.X k) = (X.prod Y).coord z k := by
    exact @MvPolynomial.eval_X ℂ (X.prod Y).ι _ ((X.prod Y).coord z) k
  have hAev (k : (X.prod Y).ι) :
      MvPolynomial.aeval q.coord (MvPolynomial.X k : MvPolynomial (X.prod Y).ι ℂ) = q.coord k := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_X]
  have hz : ∀ z : (X.prod Y).pts, MvPolynomial.eval ((X.prod Y).coord z) P = 0 := by
    intro z
    simp only [P, map_sub, map_mul, hEv]
    change (X.coord z.1 i * Y.coord z.2 j) * (X.coord z.1 i' * Y.coord z.2 j') -
      (X.coord z.1 i * Y.coord z.2 j') * (X.coord z.1 i' * Y.coord z.2 j) = 0
    ring
  have hv := q.vanish hP hz
  simp only [P, map_sub, map_mul, hAev, sub_eq_zero] at hv
  exact hv

end Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Inf/Product.lean -/
/-!
# Infinitesimal points commute with products
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf

variable {X Y Z : PV} {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  (p : (X.prod Y).Inf R)


def fst : X.Inf R := p.push (PVX.reg_fst X Y)
def snd : Y.Inf R := p.push (PVX.reg_snd X Y)

@[simp] lemma fst_base : p.fst.base = p.base.1 := rfl
@[simp] lemma snd_base : p.snd.base = p.base.2 := rfl

lemma fst_coord (i : X.ι) :
    p.fst.coord i = p.coord (toLex (α := X.ι × Y.ι) (i, Y.lead p.base.2)) := by
  let j := Y.lead p.base.2
  let g := Y.var j ∘ Prod.snd (α := X)
  have he (k : X.ι) :
      g * (X.var k ∘ Prod.fst (β := Y)) = (X.prod Y).var (toLex (α := X.ι × Y.ι) (k,j)) :=
    mul_comm _ _
  have hg : PVX.Presents (X.prod Y) X Prod.fst 1 g := by
    intro k
    have hk : g * (X.var k ∘ Prod.fst) = (X.prod Y).var (toLex (α := X.ι × Y.ι) (k, j)) :=
      funext fun z => mul_comm (Y.coord z.2 j) (X.coord z.1 k)
    erw [hk]; exact PV.var_mem _ _
  have h := p.form_presents (PVX.reg_fst X Y) hg i
  have he1 : g * (X.var i ∘ Prod.fst) = (X.prod Y).var (toLex (α := X.ι × Y.ι) (i, j)) :=
    funext fun z => mul_comm (Y.coord z.2 j) (X.coord z.1 i)
  have he2 : g * (X.var (X.lead p.base.1) ∘ Prod.fst) = (X.prod Y).var (toLex (α := X.ι × Y.ι) (X.lead p.base.1, j)) :=
    funext fun z => mul_comm (Y.coord z.2 j) (X.coord z.1 (X.lead p.base.1))
  erw [he1, form_var, factor, he2, form_var,
    show toLex (α := X.ι × Y.ι) (X.lead p.base.1, j) = (X.prod Y).lead p.base from (PV.prod_lead X Y _ _).symm,
    p.norm, one_mul] at h
  exact h.symm

lemma snd_coord (j : Y.ι) :
    p.snd.coord j = p.coord (toLex (α := X.ι × Y.ι) (X.lead p.base.1, j)) := by
  let i := X.lead p.base.1
  let g := X.var i ∘ Prod.fst (β := Y)
  have he (k : Y.ι) :
      g * (Y.var k ∘ Prod.snd (α := X)) = (X.prod Y).var (toLex (α := X.ι × Y.ι) (i,k)) := rfl
  have hg : PVX.Presents (X.prod Y) Y Prod.snd 1 g := by
    intro k
    have hk : g * (Y.var k ∘ Prod.snd) = (X.prod Y).var (toLex (α := X.ι × Y.ι) (i, k)) := rfl
    erw [hk]; exact PV.var_mem _ _
  have h := p.form_presents (PVX.reg_snd X Y) hg j
  have he1 : g * (Y.var j ∘ Prod.snd) = (X.prod Y).var (toLex (α := X.ι × Y.ι) (i, j)) := rfl
  have he2 : g * (Y.var (Y.lead p.base.2) ∘ Prod.snd) = (X.prod Y).var (toLex (α := X.ι × Y.ι) (i, Y.lead p.base.2)) := rfl
  erw [he1, form_var, factor, he2, form_var,
    show toLex (α := X.ι × Y.ι) (i, Y.lead p.base.2) = (X.prod Y).lead p.base from (PV.prod_lead X Y _ _).symm,
    p.norm, one_mul] at h
  exact h.symm

@[simp] lemma pair_fst (a : X.Inf R) (b : Y.Inf R) : (a.pair b).fst = a :=
  ext fun i => by rw [fst_coord, pair_coord, pair_base, b.norm, mul_one]

@[simp] lemma pair_snd (a : X.Inf R) (b : Y.Inf R) : (a.pair b).snd = b :=
  ext fun j => by rw [snd_coord, pair_coord, pair_base, a.norm, one_mul]

@[simp] lemma fst_pair_snd : p.fst.pair p.snd = p := by
  apply ext
  intro ij
  obtain ⟨⟨i,j⟩,rfl⟩ := (toLex (α := X.ι × Y.ι)).surjective ij
  rw [pair_coord, fst_coord, snd_coord, p.prod_coord_mul,
    show toLex (α := X.ι × Y.ι) (X.lead p.base.1, Y.lead p.base.2) = (X.prod Y).lead p.base from
      (PV.prod_lead X Y _ _).symm, p.norm, mul_one]

lemma ext_prod {p q : (X.prod Y).Inf R} (h : p.fst = q.fst) (k : p.snd = q.snd) :
    p = q := by rw [← p.fst_pair_snd, h,k,q.fst_pair_snd]

lemma push_pair {f : Z → X} {g : Z → Y} (p : Z.Inf R) (h : Z.Reg X f) (k : Z.Reg Y g) :
    p.push (h.pair k) = (p.push h).pair (p.push k) := by
  apply ext_prod
  · rw [pair_fst]
    exact p.push_push (h.pair k) (PVX.reg_fst X Y)
  · rw [pair_snd]
    exact p.push_push (h.pair k) (PVX.reg_snd X Y)

end Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf
end
end

