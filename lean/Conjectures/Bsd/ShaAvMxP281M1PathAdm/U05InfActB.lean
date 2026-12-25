import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U05InfActA

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvCoarseShiftLaw.PVX Conjectures.Bsd.ShaAvCoarseShiftLaw.AVX

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Inf/ActEval.lean -/
/-!
# Transporting evaluation along conjugation
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf

open OAI.NumberTheory.ShaFiniteness
open MvPolynomial hiding X map eval

variable {X : PV} {σ : Type*} {K L : Amb} {g : AutC} {p : X.Arc σ}

variable {f f' : X → ℂ}

private lemma transferFraction (hg : X.Stable g)
    (h : ∀ x, f' (X.act g x) = g (f x)) {x : X}
    {P Q : MvPolynomial X.ι ℂ} (h' : IsFraction X (X.act g x) f' (P,Q)) :
    IsFraction X x f (MvPolynomial.map (g.symm : ℂ →+* ℂ) P,
      MvPolynomial.map (g.symm : ℂ →+* ℂ) Q) := by
  simp only [IsFraction] at h' ⊢
  obtain ⟨⟨d,hp,hq⟩, hx, he⟩ := h'
  refine ⟨⟨d,hp.map _, hq.map _⟩, ?_, ?_⟩
  · simpa only [act_ev hg, ne_eq, map_eq_zero] using hx
  · funext y
    apply g.injective
    rw [Pi.mul_apply, map_mul, ← act_ev hg, ← h, ← act_ev hg]
    exact congrFun he _

private lemma transferFraction_exists (hg : X.Stable g)
    (h : ∀ x, f' (X.act g x) = g (f x)) {x : X}
    (h' : X.RegAt (X.act g x) f') : X.RegAt x f := by
  rw [regAt_iff_exists_fraction] at h' ⊢
  obtain ⟨⟨P,Q⟩, h'⟩ := h'
  exact ⟨_, transferFraction hg h h'⟩

/-- Evaluation commutes with conjugation for regular functions, and in fact
for all functions (by our default convention outside their regular locus). -/
lemma act_eval (p : X.Arc σ) (hg : X.Stable g)
    (h : ∀ x, f' (X.act g x) = g (f x)) :
    (p.act g).eval f' = MvPowerSeries.map (g : ℂ →+* ℂ) (p.eval f) := by
  by_cases h' : X.RegAt (p.act g).base f'
  · obtain ⟨d,P,Q,hp,hq,hx,he⟩ := exists_fraction h'
    rw [(p.act g).eval_eq hp hq hx he, act_aeval p hg, act_aeval p hg]
    rw [act_base p hg] at hx
    have h'' := transferFraction hg h (x := p.base) (P := P) (Q := Q)
      ⟨⟨d,hp,hq⟩, hx, he⟩
    simp only [IsFraction] at h''
    obtain ⟨⟨_,hp',hq'⟩, hx', he'⟩ := h''
    rw [p.eval_eq hp' hq' hx' he', map_mul, map_series_inverse]
  · rw [(p.act g).eval_of_not_regAt h', p.eval_of_not_regAt,
      act_base p hg, map_series_algebraMap, h]
    intro he
    apply h'
    apply transferFraction_exists (f' := f) hg.inv
    · intro x
      apply g.injective
      rw [← h, hg.act_act_inv]
      exact (g.apply_symm_apply _).symm
    · rwa [act_base p hg, hg.act_inv_act]

lemma act_form (p : X.Arc σ) (hg : X.Stable g)
    (h : ∀ x, f' (X.act g x) = g (f x)) (d : ℕ) :
    (p.act g).form d f' = MvPowerSeries.map (g : ℂ →+* ℂ) (p.form d f) := by
  unfold form
  apply act_eval _ hg
  intro x
  rw [act_base p hg, act_lead hg, hg.coord_act, h, map_div₀, map_pow]

lemma Rat.eval (hp : p.Rat K) (h : X.Defined K)
    (hf : ∀ g, Fixes g K → ∀ x, f (X.act g x) = g (f x)) :
    ∀ d, MvPowerSeries.coeff d (p.eval f) ∈ K :=
  coeff_mem_iff_fixed.mpr fun g hg => by
    rw [← act_eval p (h hg) (hf g hg), hp.act hg]

lemma Rat.form (hp : p.Rat K) (h : X.Defined K)
    (hf : ∀ g, Fixes g K → ∀ x, f (X.act g x) = g (f x)) (n : ℕ) :
    ∀ d, MvPowerSeries.coeff d (p.form n f) ∈ K :=
  coeff_mem_iff_fixed.mpr fun g hg => by
    rw [← act_form p (h hg) (hf g hg), hp.act hg]

end Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Inf/ActGroup.lean -/
/-!
# Galois action and rationality for group operations on arcs
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf

open OAI.NumberTheory.ShaFiniteness

variable {σ : Type*} {K : Amb} {g : AutC}

section Product

variable {X Y : PV} {p : X.Arc σ} {q : Y.Arc σ}

lemma push_act (hx : X.Stable g) (hy : Y.Stable g) {φ ψ : X → Y}
    (h : ∀ x, ψ (X.act g x) = Y.act g (φ x))
    (hφ : X.Reg Y φ) (hψ : X.Reg Y ψ) (p : X.Arc σ) :
    (p.push hφ).act g = (p.act g).push hψ := by
  apply act_eq
  intro i
  rw [push_coord, push_coord, act_base p hx, h, hy.lead_act]
  apply act_eval p hx
  intro x
  rw [h]; simp only [PVX.aff, hy.coord_act, map_div₀]

lemma pair_act (hx : X.Stable g) (hy : Y.Stable g) (p : X.Arc σ) (q : Y.Arc σ) :
    (p.pair q).act g = (p.act g).pair (q.act g) := by
  apply act_eq
  intro ij
  obtain ⟨⟨i,j⟩,rfl⟩ := (toLex (α := X.ι × Y.ι)).surjective ij
  rw [pair_coord, pair_coord, act_coord _ hx, act_coord _ hy, map_mul]

lemma Rat.pair (hp : p.Rat K) (hq : q.Rat K) : (p.pair q).Rat K := by
  intro ij
  obtain ⟨⟨i,j⟩,rfl⟩ := (toLex (α := X.ι × Y.ι)).surjective ij
  exact coeff_mem_iff_fixed.mpr fun g hg => by
    rw [pair_coord, map_mul, coeff_mem_iff_fixed.mp (hp i) g hg,
      coeff_mem_iff_fixed.mp (hq j) g hg]

end Product

variable {X : AV}

lemma zero_act (hg : X.Stable g) : (0 : X.Arc σ).act g = 0 := by
  have hz : X.toPV.act g 0 = 0 := by have e := hg.act_add 0 0; rw [add_zero] at e; exact add_left_cancel (e.symm.trans (add_zero _).symm)
  rw [← lift_zero, lift_act hg.toStable, hz]

lemma add_act (hg : X.Stable g) (p q : X.Arc σ) :
    (p + q).act g = p.act g + q.act g := by
  rw [add_eq, add_eq, ← pair_act hg.toStable hg.toStable]
  exact push_act (hg.prod hg.toStable) hg.toStable
    (fun z => (congrArg (fun w : X.pts × X.pts => w.1 + w.2) (hg.act_prod hg.toStable z)).trans (hg.act_add z.1 z.2).symm) _ _ _

/-- Conjugation as an additive map. -/
def arcActAux (hg : X.Stable g) : X.Arc σ →+ X.Arc σ :=
  ⟨⟨fun p => p.act g, zero_act hg⟩, add_act hg⟩

@[simp] lemma arcAct_apply (hg : X.Stable g) (p : X.Arc σ) :
    arcActAux hg p = p.act g := rfl

lemma neg_act (hg : X.Stable g) (p : X.Arc σ) :
    (-p).act g = -(p.act g) := map_neg (arcActAux hg) _

lemma sub_act (hg : X.Stable g) (p q : X.Arc σ) :
    (p - q).act g = p.act g - q.act g := map_sub (arcActAux hg) _ _

lemma nsmul_act (hg : X.Stable g) (n : ℕ) (p : X.Arc σ) :
    (n • p).act g = n • p.act g := map_nsmul (arcActAux hg) n _

lemma zsmul_act (hg : X.Stable g) (n : ℤ) (p : X.Arc σ) :
    (n • p).act g = n • p.act g := map_zsmul (arcActAux hg) n _

lemma rat_zero (h : X.Defined K) : (0 : X.Arc σ).Rat K := rat_lift fun i => Gal.mem_iff_fixed.mpr fun g hg => by
  have hz : X.toPV.act g 0 = 0 := by have e := (h hg).act_add 0 0; rw [add_zero] at e; exact add_left_cancel (e.symm.trans (add_zero _).symm)
  rw [← (h hg).toStable.coord_act, hz]

variable {p q : X.Arc σ}

lemma Rat.add (hp : p.Rat K) (hq : q.Rat K) (h : X.Defined K) : (p + q).Rat K :=
  (rat_iff (fun _ hg => (h hg).toStable)).mpr fun _ hg => by rw [add_act (h hg), hp.act hg, hq.act hg]

lemma Rat.neg (hp : p.Rat K) (h : X.Defined K) : (-p).Rat K :=
  (rat_iff (fun _ hg => (h hg).toStable)).mpr fun _ hg => by rw [neg_act (h hg), hp.act hg]

lemma Rat.sub (hp : p.Rat K) (hq : q.Rat K) (h : X.Defined K) : (p - q).Rat K :=
  (rat_iff (fun _ hg => (h hg).toStable)).mpr fun _ hg => by rw [sub_act (h hg), hp.act hg, hq.act hg]

lemma Rat.nsmul (hp : p.Rat K) (n : ℕ) (h : X.Defined K) : (n • p).Rat K :=
  (rat_iff (fun _ hg => (h hg).toStable)).mpr fun _ hg => by rw [nsmul_act (h hg), hp.act hg]

lemma Rat.zsmul (hp : p.Rat K) (n : ℤ) (h : X.Defined K) : (n • p).Rat K :=
  (rat_iff (fun _ hg => (h hg).toStable)).mpr fun _ hg => by rw [zsmul_act (h hg), hp.act hg]

end Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Inf/Tracks.lean -/
/-!
# Presentations as maps on infinitesimal cones

`Tracks` expresses a commutative square consisting of an input infinitesimal point,
an output infinitesimal point, a factor of automorphy, and a presentation of a
regular map. The calculus of these helps lift identities among scalar factors
to infinitesimal identities.

-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf

variable {X Y Z : PV} {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]

lemma pair_eval_fst (p : X.Inf R) (q : Y.Inf R) {f : X → ℂ} (hf : X.RegAt p.base f) :
    (p.pair q).eval (f ∘ Prod.fst) = p.eval f := by
  rw [← (p.pair q).push_eval (PVX.reg_fst X Y) hf, ← fst, pair_fst]

lemma pair_eval_snd (p : X.Inf R) (q : Y.Inf R) {f : Y → ℂ} (hf : Y.RegAt q.base f) :
    (p.pair q).eval (f ∘ Prod.snd) = q.eval f := by
  rw [← (p.pair q).push_eval (PVX.reg_snd X Y) hf, ← snd, pair_snd]

lemma form_prod (p : X.Inf R) (q : Y.Inf R) {f : X → ℂ} {g : Y → ℂ} {d : ℕ}
    (hf : f ∈ X.forms d) (hg : g ∈ Y.forms d) :
    (p.pair q).form d (fun z => f z.1 * g z.2) = p.form d f * q.form d g := by
  have h := regAt_form_div hf
    (show X.coord p.base (X.lead p.base) ≠ 0 from by simp)
  have k := regAt_form_div hg
    (show Y.coord q.base (Y.lead q.base) ≠ 0 from by simp)
  unfold form
  rw [← pair_eval_fst p q h, ← pair_eval_snd p q k,
    ← (p.pair q).eval_mul (h.comp (PVX.reg_fst X Y)) (k.comp (PVX.reg_snd X Y))]
  congr 1
  funext z
  rw [pair_base, X.prod_lead Y]
  change f z.1 * g z.2 / (_ * _) ^ d = _
  rw [mul_pow]
  exact (div_mul_div_comm _ _ _ _).symm

/-- The projective presentation sends this infinitesimal input to this
infinitesimal output with the indicated scalar factor. -/
structure Tracks (p : X.Inf R) (q : Y.Inf R) (a : R) (φ : X → Y) (d : ℕ)
    (f : X → ℂ) : Prop where
  reg : X.Reg Y φ
  pres : PVX.Presents X Y φ d f
  push : p.push reg = q
  factor : p.factor Y φ d f = a

namespace Tracks

variable {p : X.Inf R} {q : Y.Inf R} {r : Z.Inf R}
  {a b : R} {φ : X → Y} {d e : ℕ} {f : X → ℂ}

lemma eq {q' : Y.Inf R} {φ' : X → Y} {f' : X → ℂ}
    (h : Tracks p q a φ d f) (k : Tracks p q' b φ' e f')
    (maps : ∀ x, φ x = φ' x) (deg : d = e) (fac : ∀ x, f x = f' x) : a = b := by
  rw [← h.factor, ← k.factor, funext maps, deg, funext fac]

lemma form (h : Tracks p q a φ d f) (i : Y.ι) :
    p.form d (f * (Y.var i ∘ φ)) = a * q.coord i := by
  rw [p.form_presents h.reg h.pres, h.factor, h.push]

lemma pull (h : Tracks p q a φ d f) {g : Y → ℂ} (hg : g ∈ Y.forms e) :
    p.form (d*e) (f ^ e * (g ∘ φ)) = a ^ e * q.form e g := by
  rw [p.form_pull h.reg h.pres hg, h.factor, h.push]

lemma id (p : X.Inf R) : Tracks p p 1 id 1 1 :=
  ⟨.id _, fun i => by rw [one_mul]; exact X.var_mem i,
    p.push_id, by simp [Inf.factor, norm]⟩

lemma const (p : X.Inf R) (y : Y) : Tracks p (Y.lift y) 1 (fun _ => y) 0 1 :=
  ⟨.const _ _ _, fun _ => by rw [one_mul]; exact PVX.const_mem X _,
    p.push_const _, by simp [Inf.factor, var, Function.comp_def]⟩

set_option maxHeartbeats 800000 in
lemma comp {ψ : Y → Z} {g : Y → ℂ}
    (k : Tracks q r b ψ e g) (h : Tracks p q a φ d f) :
    Tracks p r (a ^ e * b) (ψ ∘ φ) (d*e) (f ^ e * (g ∘ φ)) := by
  refine ⟨k.reg.comp h.reg, ?_, ?_, ?_⟩
  · intro i
    rw [mul_assoc]
    exact h.pres.pull (k.pres i)
  · rw [← push_push _ h.reg k.reg, h.push, k.push]
  · have e' : q.base = φ p.base := by rw [← h.push]; rfl
    rw [← k.factor, Inf.factor, Inf.factor, mul_assoc, e']
    exact h.pull (g := g * (Z.var (Z.lead (ψ (φ p.base))) ∘ ψ)) (k.pres (Z.lead (ψ (φ p.base))))

lemma pair {ψ : X → Z} {g : X → ℂ}
    (h : Tracks p q a φ d f) (k : Tracks p r b ψ e g) :
    Tracks p (q.pair r) (a * b) (fun x => (φ x, ψ x)) (d+e) (f * g) := by
  refine ⟨h.reg.pair k.reg, ?_, ?_, ?_⟩
  · intro ij
    change f * g * ((Y.var (ofLex ij).1 ∘ φ) * (Z.var (ofLex ij).2 ∘ ψ)) ∈ _
    rw [mul_mul_mul_comm]
    exact X.mul_mem (h.pres _) (k.pres _)
  · rw [push_pair _ h.reg k.reg, h.push, k.push]
  · rw [← h.factor, ← k.factor]; dsimp only [Inf.factor]; rw [prod_lead Y Z]
    change p.form (d+e) (f * g * ((Y.var (Y.lead (φ p.base)) ∘ φ) *
      (Z.var (Z.lead (ψ p.base)) ∘ ψ))) = _
    rw [mul_mul_mul_comm]
    exact p.form_mul (h.pres _) (k.pres _)


private lemma finsupp_to_list {ι : Type} (d : ι →₀ ℕ) :
    ∃ l : List ι, l.length = d.sum (fun _ n => n) ∧
      ∀ u : ι → ℂ, (l.map u).prod = d.prod (fun i n => u i ^ n) := by
  classical
  induction d using Finsupp.induction with
  | zero => exact ⟨[], by simp, fun _ => by simp⟩
  | single_add a b f ha hb ih =>
    obtain ⟨l, hl, hp⟩ := ih
    refine ⟨List.replicate b a ++ l, ?_, fun u => ?_⟩
    · simp [Finsupp.sum_add_index', hl, add_comm]
    · rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, hp u,
        Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      simp [Finsupp.prod_single_index]

private lemma list_prod_form (X Z : PV) : ∀ (l₁ : List X.ι) (l₂ : List Z.ι), l₁.length = l₂.length →
    (fun z : (X.prod Z).pts => (l₁.map (X.coord z.1)).prod * (l₂.map (Z.coord z.2)).prod) ∈
      (X.prod Z).forms l₁.length
  | [], [], _ => by simpa using PVX.const_mem (X.prod Z) 1
  | a :: t₁, b :: t₂, h => by
    have ih := list_prod_form X Z t₁ t₂ (Nat.succ.inj h)
    have hm := PVX.mul_mem (X.prod Z) (PVX.var_mem (X.prod Z) (toLex (a, b))) ih
    have heq : (fun z : (X.prod Z).pts => ((a :: t₁).map (X.coord z.1)).prod * ((b :: t₂).map (Z.coord z.2)).prod) =
        ((X.prod Z).var (toLex (a, b)) * fun z : (X.prod Z).pts => (t₁.map (X.coord z.1)).prod * (t₂.map (Z.coord z.2)).prod) := by
      funext z
      change (X.coord z.1 a * (t₁.map (X.coord z.1)).prod) * (Z.coord z.2 b * (t₂.map (Z.coord z.2)).prod) =
        (X.coord z.1 a * Z.coord z.2 b) * ((t₁.map (X.coord z.1)).prod * (t₂.map (Z.coord z.2)).prod)
      ring
    rw [heq]
    simpa [Nat.add_comm] using hm

lemma pv_prod_mem (X Z : PV) {d : ℕ} {f : X.pts → ℂ} {g : Z.pts → ℂ}
    (hf : f ∈ X.forms d) (hg : g ∈ Z.forms d) :
    (fun z : (X.prod Z).pts => f z.1 * g z.2) ∈ (X.prod Z).forms d := by
  classical
  obtain ⟨P, hP, hPe⟩ := hf
  obtain ⟨Q, hQ, hQe⟩ := hg
  have hm : ∀ a ∈ P.support, ∀ b ∈ Q.support,
      (fun z : (X.prod Z).pts =>
        (P.coeff a * a.prod (fun i n => X.coord z.1 i ^ n)) *
        (Q.coeff b * b.prod (fun j n => Z.coord z.2 j ^ n))) ∈ (X.prod Z).forms d := by
    intro a ha b hb
    have hda : a.sum (fun _ n => n) = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hP (MvPolynomial.mem_support_iff.mp ha)
    have hdb : b.sum (fun _ n => n) = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hQ (MvPolynomial.mem_support_iff.mp hb)
    obtain ⟨l₁, hl₁, hp₁⟩ := finsupp_to_list a
    obtain ⟨l₂, hl₂, hp₂⟩ := finsupp_to_list b
    have hmem := list_prod_form X Z l₁ l₂ (by rw [hl₁, hl₂, hda, hdb])
    rw [hl₁, hda] at hmem
    have hsm := ((X.prod Z).forms d).smul_mem (P.coeff a * Q.coeff b) hmem
    convert hsm using 1
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, hp₁, hp₂]
    ring
  have hsum : (fun z : (X.prod Z).pts => f z.1 * g z.2) =
      ∑ a ∈ P.support, ∑ b ∈ Q.support, (fun z : (X.prod Z).pts =>
        (P.coeff a * a.prod (fun i n => X.coord z.1 i ^ n)) *
        (Q.coeff b * b.prod (fun j n => Z.coord z.2 j ^ n))) := by
    funext z
    rw [← congrFun hPe z.1, ← congrFun hQe z.2]
    change MvPolynomial.eval (X.coord z.1) P * MvPolynomial.eval (Z.coord z.2) Q = _
    rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.sum_apply]; rfl
  rw [hsum]
  exact Submodule.sum_mem _ fun a ha => Submodule.sum_mem _ fun b hb => hm a ha b hb

lemma prod {W : PV} {s : W.Inf R} {ψ : Z → W} {g : Z → ℂ}
    (h : Tracks p q a φ d f) (k : Tracks r s b ψ d g) :
    Tracks (p.pair r) (q.pair s) (a * b) (fun z => (φ z.1, ψ z.2)) d
      (fun z => f z.1 * g z.2) := by
  have hf := h.reg.comp (PVX.reg_fst X Z)
  have hs := k.reg.comp (PVX.reg_snd X Z)
  have he (ij : (Y.prod W).ι) :
      (fun z : (X.prod Z) => f z.1 * g z.2) *
          ((Y.prod W).var ij ∘ fun z => (φ z.1, ψ z.2)) =
        fun z => (f * (Y.var (ofLex ij).1 ∘ φ)) z.1 * (g * (W.var (ofLex ij).2 ∘ ψ)) z.2 :=
    funext fun _ => mul_mul_mul_comm _ _ _ _
  refine ⟨hf.pair hs, ?_, (push_pair _ hf hs).trans ?_, ?_⟩
  · intro ij
    rw [he]
    exact pv_prod_mem X Z (h.pres _) (k.pres _)
  · rw [← push_push _ (PVX.reg_fst X Z) h.reg, ← push_push _ (PVX.reg_snd X Z) k.reg,
      ← fst, ← snd, pair_fst, pair_snd, h.push, k.push]
  · dsimp only [Inf.factor]; rw [prod_lead Y W]
    have hfun : (p.pair r).form d ((fun z : X.pts × Z.pts => f z.1 * g z.2) *
        ((Y.prod W).var (toLex (Y.lead (φ (p.pair r).base.1), W.lead (ψ (p.pair r).base.2))) ∘
          fun z : X.pts × Z.pts => (φ z.1, ψ z.2))) =
        (p.pair r).form d (fun z : X.pts × Z.pts =>
          (f * (Y.var (Y.lead (φ p.base)) ∘ φ)) z.1 * (g * (W.var (W.lead (ψ r.base)) ∘ ψ)) z.2) := by
      congr 1; funext z; change (f z.1 * g z.2) * (Y.coord (φ z.1) (Y.lead (φ (p.pair r).base.1)) * W.coord (ψ z.2) (W.lead (ψ (p.pair r).base.2))) = _
      change (f z.1 * g z.2) * (Y.coord (φ z.1) (Y.lead (φ p.base)) * W.coord (ψ z.2) (W.lead (ψ r.base))) = (f z.1 * Y.coord (φ z.1) (Y.lead (φ p.base))) * (g z.2 * W.coord (ψ z.2) (W.lead (ψ r.base))); ring
    exact hfun.trans ((form_prod p r (h.pres _) (k.pres _)).trans (by rw [← h.factor, ← k.factor]; rfl))

end Tracks
end Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf
end
end

