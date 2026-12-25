import Conjectures.Bsd.ClosureShaAvProjectivizeV1.M03AlgebraAndChart
import Mathlib.Tactic.Abel

noncomputable section

open MvPolynomial hiding X
namespace Conjectures.Bsd.ShaAvProjectivizeV1
open scoped Conjectures.Bsd.ShaAvProjectivizeV1.SAV
open scoped Conjectures.Bsd.ShaAvProjectivizeV1.SAV.PV

/-! ### Verbatim from OAI/NumberTheory/ShaAV/Projectivize/Translated.lean -/

/-!
# Encoding translates of the chart

Apply the moving rational functions construction to the field coordinates
of all the chart functions `cᵢ(x − t)` (with parameter `x`, and variable
`t`). The required regular dependence on `x` follows from the local formulas
and Cramer.
-/

section


namespace SAV.Projectivize.Chart

open Filter Topology

variable {G : Type} [AddCommGroup G] [TopologicalSpace G]

variable (B : Chart G)

/-- Translated coordinate function (with sign). -/
def transCoord (x : G) (i : B.ι) : B.K := B.germ (fun t => B.c (x-t) i)

lemma sp_transCoord {x t : G} (h : x-t ∈ B.U) (i : B.ι) :
    B.Sp t (B.transCoord x i) (B.c (x-t) i) :=
  (B.reg_leftSub h i).sp

namespace Frame

variable {B} (d : Frame B)

/-- One denominator, and numerators for coefficients in the field basis. -/
abbrev J := Option (B.ι × d.I)

def entries (x : G) : d.J → d.F
  | none => 1
  | some (i, k) => d.basis.coord k (B.transCoord x i)

/-- The data represented by a polynomial tuple. -/
def Presents (x : G) (p : d.J → MvPolynomial d.σ ℂ) : Prop :=
  Cross (d.entries x) (d.φ ∘ p)

private noncomputable def rhs (a : G) (p : MvPolynomial (B.ι ⊕ B.ι) ℂ) (y : G) : B.K :=
  aeval (Sum.elim (algebraMap ℂ B.K ∘ B.c (y+a)) B.coord) p

private lemma rhs_sp (a y : G) {t : G} (ht : t ∈ B.U) (p : MvPolynomial (B.ι ⊕ B.ι) ℂ) :
    B.Sp t (rhs a p y) (eval (Sum.elim (B.c (y+a)) (B.c t)) p) := by
  refine .poly ?_ p
  rintro (i | i)
  · exact .const _
  · exact B.sp_coord ht i

private lemma rhs_local {x a : G} (ha : x+a ∈ B.U)
    (p : MvPolynomial (B.ι ⊕ B.ι) ℂ) (k : d.I) (b : B.K) :
    B.LocalRat d.φ x (fun y => d.basis.coord k (rhs a p y * b)) := by
  unfold rhs
  induction p using MvPolynomial.induction_on generalizing b with
  | C c =>
    simp only [aeval_C]
    exact B.localRat_const d.φ d.frac x _
  | add p q hp hq =>
    simp only [map_add, add_mul]
    exact FracAt.add (hp b) (hq b)
  | mul_X p i hp =>
    rcases i with i | i
    · simp only [map_mul, aeval_X, Sum.elim_inl, Function.comp_apply]
      refine (FracAt.mul (B.localRat_reg d.φ (B.reg_translate ha i)) (hp b)).congr ?_
      refine .of_forall fun y => ?_
      simp only [Pi.mul_apply]
      rw [← smul_eq_mul, ← map_smul, Algebra.smul_def,
        ← IsScalarTower.algebraMap_apply, ← mul_assoc]
      rw [mul_comm (algebraMap ℂ B.K _)]
    · simp only [map_mul, aeval_X, Sum.elim_inr, mul_assoc]
      exact hp _

private lemma entries_local (x : G) (j : d.J) :
    B.LocalRat d.φ x (fun y => d.entries y j) := by
  rcases j with _ | ⟨i, k⟩
  · exact B.localRat_const d.φ d.frac x 1
  obtain ⟨a, ha⟩ := B.move x
  obtain ⟨z, hz, hz'⟩ := (B.generic_U.and ((B.tendsto_leftSub x).eventually B.generic_U)).exists
  have e (y t : G) : y+a-t + -a = y-t := by abel
  obtain ⟨p, q, hq, he⟩ := B.sub_local (x+a) z (-a) ha hz (by rwa [e]) i
  refine FracAt.field_cramer d.basis (pure_le_nhds x) (d.rhs_local ha (q*q))
    ?_ (d.rhs_local ha (q*p)) (f := fun y => B.transCoord y i) ?_ k
  · exact (rhs_sp a x hz _).ne (by rw [map_mul]; exact mul_ne_zero hq hq)
  · filter_upwards [(B.continuous_translate a).continuousAt (B.isOpen.mem_nhds ha)] with y hy
    apply B.sp_ext
    filter_upwards [B.generic_U, (B.tendsto_leftSub y).eventually B.generic_U] with t ht ht'
    refine ⟨_, (rhs_sp a y ht _).mul (B.sp_transCoord ht' _), ?_⟩
    have he' := he (y+a) hy t ht (by rwa [e])
    rw [e] at he'
    have sp := rhs_sp a y ht (q*p)
    rw [map_mul] at sp ⊢
    by_cases h : eval (Sum.elim (B.c (y+a)) (B.c t)) q = 0
    · rw [h, zero_mul] at sp ⊢
      rw [zero_mul]
      exact sp
    rw [mul_assoc, he' h]
    exact sp

lemma moving : B.Moving d.Presents := by
  refine B.moving_of_localRat d.φ d.inj d.entries (fun x => ?_) d.entries_local
  exact Function.ne_iff.mpr ⟨none, one_ne_zero⟩

abbrev Tuple := d.J → MvPolynomial d.σ ℂ

/-- Evaluate the denominator at `t`. -/
def den (t : G) (p : d.Tuple) : ℂ :=
  eval (B.c t ∘ d.coord) (p none)

/-- Evaluate a numerator at `t`. -/
def num (t : G) (i : B.ι) (p : d.Tuple) : ℂ :=
  ∑ k : d.I, eval (B.c t ∘ d.coord) (p (some (i,k))) * ((d.word k).map (B.c t)).prod

private lemma sp_φ {t : G} (ht : t ∈ B.U) (r : MvPolynomial d.σ ℂ) :
    B.Sp t (d.φ r : B.K) (eval (B.c t ∘ d.coord) r) := by
  rw [d.eval_field]
  exact .poly (fun _ => B.sp_coord ht _) _

private lemma sp_num {t : G} (ht : t ∈ B.U) (i : B.ι) (p : d.Tuple) :
    B.Sp t (∑ k, d.φ (p (some (i,k))) • d.basis k) (d.num t i p) := by
  have hword (w : List B.ι) : B.Sp t (w.map B.coord).prod (w.map (B.c t)).prod := by
    induction w with
    | nil => exact .one
    | cons i _ ih => simpa using (B.sp_coord ht i).mul ih
  unfold num
  apply Sp.sum
  intro k
  rw [d.basis_eq]
  exact (d.sp_φ ht _).mul (hword _)

variable {d} {x : G} {p : d.Tuple}

lemma Presents.eq (h : d.Presents x p) (j : d.J) :
    d.φ (p j) = d.entries x j * d.φ (p none) :=
  (one_mul _).symm.trans (h none j)

/-- The decoding rule. -/
lemma Presents.recover (h : d.Presents x p) {t : G} (ht : t ∈ B.U)
    (hx : x-t ∈ B.U) (i : B.ι) :
    d.den t p * B.c (x-t) i = d.num t i p := by
  have sp : B.Sp t (d.φ (p none) • B.transCoord x i) _ :=
    (d.sp_φ ht _).mul (B.sp_transCoord hx i)
  have eq : d.φ (p none) • B.transCoord x i =
      ∑ k, d.φ (p (some (i,k))) • d.basis k := by
    rw [← d.basis.sum_repr (B.transCoord x i), Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, mul_comm, h.eq (some (i,k))]
    rfl
  rw [eq] at sp
  exact sp.unique (d.sp_num ht i p)

lemma presents_of_recover (h : ∀ t ∈ B.U, x-t ∈ B.U → ∀ i : B.ι,
    d.den t p * B.c (x-t) i = d.num t i p) : d.Presents x p := by
  refine .of_mul (d.φ (p none)) ?_
  rintro (_ | ⟨i, k⟩)
  · exact (one_mul _).symm
  have e : d.φ (p none) • B.transCoord x i =
      ∑ k, d.φ (p (some (i,k))) • d.basis k := by
    apply B.sp_ext
    filter_upwards [B.generic_U, (B.tendsto_leftSub x).eventually B.generic_U] with t ht hx
    refine ⟨_, ?_, d.sp_num ht i p⟩
    rw [← h t ht hx]
    exact (d.sp_φ ht _).mul (B.sp_transCoord hx i)
  classical
  change d.φ (p (some (i,k))) = d.basis.coord k (B.transCoord x i) * d.φ (p none)
  rw [mul_comm, ← smul_eq_mul, ← map_smul, e, map_sum]
  simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma Presents.generic_ne (h : d.Presents x p) (hp : p ≠ 0) :
    ∀ᶠ t in B.generic, d.den t p ≠ 0 := by
  have hne : (d.φ (p none) : B.K) ≠ 0 := by
    intro he
    apply hp
    funext j
    apply d.inj
    rw [h.eq j, show d.φ (p none) = 0 from Subtype.ext he, mul_zero, Pi.zero_apply, map_zero]
  filter_upwards [B.generic_U, B.generic_sp_ne hne] with t ht hs
  obtain ⟨z, hz, hn⟩ := hs
  unfold den
  exact hz.unique (d.sp_φ ht _) ▸ hn

lemma Presents.map (h : d.Presents x p)
    {σ : ℂ ≃+* ℂ} {g : G ≃+ G} (hg : B.Compatible σ g) :
    d.Presents (g x) (fun j => MvPolynomial.map (σ : ℂ →+* ℂ) (p j)) := by
  apply presents_of_recover
  intro t
  obtain ⟨t, rfl⟩ := g.surjective t
  rw [← map_sub, hg.mem, hg.mem]
  intro ht hx i
  have e := congrArg (σ : ℂ →+* ℂ) (h.recover ht hx i)
  simp only [den, num, map_mul, map_sum, map_eval, map_list_prod, List.map_map] at e
  unfold den num
  rw [hg.coord t ht, hg.coord _ hx]
  exact e

end Frame

end SAV.Projectivize.Chart
end

/-! ### Verbatim from OAI/NumberTheory/ShaAV/Projectivize/Construct.lean -/

/-!
# Constructing projective coordinates

Conclude the moving-coefficients argument: the panels yield projective
coordinates; the decoding rule gives injectivity and local inverses.
-/

namespace SAV.Projectivize.Chart

open Filter

variable {G : Type} [AddCommGroup G] [TopologicalSpace G]
variable {B : Chart G} {d : Frame B} {t : Box d.J d.σ} {x : G}
variable {v : t.Index → ℂ}

lemma presents_smul (h : d.Presents x (t.form v)) (c : ℂ) :
    d.Presents x (t.form (c • v)) := by
  intro i j
  simp only [Function.comp_apply, Box.form_smul, map_mul]
  rw [mul_left_comm, mul_left_comm (d.entries x j)]
  exact congrArg _ (h i j)

lemma Shows.presents (h : B.Shows d.Presents t x v) :
    d.Presents x (t.form v) := by
  obtain ⟨a, ha, P, e, hP⟩ := h
  rw [← funext e]
  exact hP x ha

lemma Shows.smul (h : B.Shows d.Presents t x v) (c : ℂ) :
    B.Shows d.Presents t x (c • v) := by
  obtain ⟨a, ha, P, e, hP⟩ := h
  refine ⟨a, ha, fun i => C c * P i, fun i => ?_, fun y hy => ?_⟩
  · rw [map_mul, eval_C, e]
    rfl
  · simp only [map_mul, eval_C]
    exact presents_smul (hP y hy) c

lemma Shows.map {σ : ℂ ≃+* ℂ} {g : G ≃+ G}
    (h : B.Shows d.Presents t x v) (hg : B.Compatible σ g) :
    B.Shows d.Presents t (g x) (σ ∘ v) := by
  obtain ⟨a, ha, P, e, hP⟩ := h
  refine ⟨g a, by rwa [← map_add, hg.mem],
    fun i => MvPolynomial.map (σ : ℂ →+* ℂ) (P i), ?_, ?_⟩
  · intro i
    rw [← map_add, hg.coord _ ha, Function.comp_apply, ← e]
    exact (map_eval (σ : ℂ →+* ℂ) _ (P i)).symm
  intro y
  obtain ⟨y, rfl⟩ := g.surjective y
  rw [← map_add, hg.mem]
  intro hy
  have hv :
      (fun i => eval (B.c (g (y+a))) (MvPolynomial.map (σ : ℂ →+* ℂ) (P i))) =
      (σ : ℂ →+* ℂ) ∘ (fun i => eval (B.c (y+a)) (P i)) := by
    rw [hg.coord _ hy]
    exact funext fun i => (map_eval (σ : ℂ →+* ℂ) _ (P i)).symm
  rw [hv, funext (t.form_map _ _)]
  exact (hP y hy).map hg

lemma Shows.inj {y : G} (hx : B.Shows d.Presents t x v)
    (hy : B.Shows d.Presents t y v) (hn : v ≠ 0) : x = y := by
  obtain ⟨z, hz, hxz, hyz, hd⟩ := (B.generic_U.and
    (((B.tendsto_leftSub x).eventually B.generic_U).and
    (((B.tendsto_leftSub y).eventually B.generic_U).and
    (hx.presents.generic_ne (t.form_ne hn))))).exists
  have : x - z = y - z := B.inj hxz hyz (funext fun i => by
    apply mul_left_cancel₀ hd
    rw [hx.presents.recover hz hxz, hy.presents.recover hz hyz])
  exact sub_left_inj.mp this

lemma expressions (t : Box d.J d.σ) (z : G) (i : B.ι) :
    ∃ p q : MvPolynomial t.Index ℂ, ∀ v : t.Index → ℂ,
      eval v p = d.num z i (t.form v) ∧ eval v q = d.den z (t.form v) := by
  let P (j) : MvPolynomial t.Index ℂ := ∑ n ∈ (t.terms j).attach,
    MvPolynomial.X ⟨j, n⟩ * C (n.val.prod fun i k => (B.c z ∘ d.coord) i ^ k)
  have he (v) (j) : eval v (P j) = eval (B.c z ∘ d.coord) (t.form v j) := by
    simp only [P, Box.form, map_sum, map_mul, eval_X, eval_C, eval_monomial]
  refine ⟨∑ k, P (some (i,k)) * C ((d.word k).map (B.c z)).prod, P none,
    fun v => ⟨?_, he v none⟩⟩
  simp only [map_sum, map_mul, he, eval_C, Frame.num]

lemma GoodBox.normalized [Fintype t.Index] [LinearOrder t.Index]
    (H : B.GoodBox d.Presents t) (x : G) :
    ∃ v, B.Shows d.Presents t x v ∧ PV.Normalized v := by
  obtain ⟨a, ha⟩ := B.move x
  obtain ⟨P, hn, hP⟩ := H.cover x a ha
  obtain ⟨v, c, hv, he⟩ := PV.exists_smul_normalized hn
  have h : B.Shows d.Presents t x (c • v) := ⟨a, ha, P, congrFun he, hP⟩
  have hc : c ≠ 0 := fun hz => hn (by rw [he, hz, zero_smul])
  exact ⟨v, by simpa only [inv_smul_smul₀ hc] using h.smul c⁻¹, hv⟩

theorem coordinates (B : Chart G) : Nonempty (Coordinates B) := by
  obtain ⟨d⟩ := B.frame
  obtain ⟨t, H⟩ := d.moving.goodBox
  letI : Fintype t.Index := Fintype.ofFinite _
  letI : LinearOrder t.Index := IsWellOrder.linearOrder WellOrderingRel
  choose e he hn using H.normalized
  refine ⟨⟨t.Index, e, hn, ?_, ?_, ?_, ?_⟩⟩
  · intro σ g hg x
    refine (hn _).ext ?_ (H.unique (he _) ((he x).map hg))
    obtain ⟨i, hi, hj⟩ := hn x
    exact ⟨i, by simp [hi], fun j h => by simp [hj j h]⟩
  · intro x y hxy
    exact (he x).inj (hxy.symm ▸ he y) (hn x).ne_zero
  · intro x a ha
    obtain ⟨P, hp, hP⟩ := H.cover x a ha
    exact ⟨P, hp, fun y hy => H.unique (he y) ⟨a, hy, P, fun _ => rfl, hP⟩⟩
  · intro x
    obtain ⟨z, hz, hxz, hd⟩ := (B.generic_U.and
      (((B.tendsto_leftSub x).eventually B.generic_U).and
      ((he x).presents.generic_ne (t.form_ne (hn x).ne_zero)))).exists
    refine ⟨-z, by rwa [← sub_eq_add_neg], fun i => ?_⟩
    obtain ⟨p, q, h⟩ := expressions t z i
    refine ⟨p, q, by rwa [(h _).2], fun y hy c => ?_⟩
    rw [← sub_eq_add_neg] at hy ⊢
    rw [(h _).2, (h _).1]
    exact ((he y).smul c).presents.recover hz hy _

end SAV.Projectivize.Chart

/-! ### Verbatim from OAI/NumberTheory/ShaAV/Projectivize/PVBridge.lean -/

/-!
# Criterion for regularity of projective maps

Given a generic filter on the source, we look for projective formulas at
each point that agree with the map there and generically. They will then
satisfy the cross multiplication identities everywhere, and hence they give
regularity.
-/

section

namespace SAV.Projectivize

open Filter

lemma Cross.smul {I : Type} {u v : I → ℂ} (h : Cross u v) (s : ℂ) :
    Cross u (s • v) := by
  intro i j
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, h, mul_left_comm]

lemma Cross.refl {I : Type} (u : I → ℂ) : Cross u u :=
  fun _ _ => mul_comm ..

lemma Cross.exists_smul {I : Type} {u v : I → ℂ} (h : Cross u v) (hu : u ≠ 0) :
    ∃ c : ℂ, v = c • u := by
  obtain ⟨c, e⟩ := h.scale hu
  exact ⟨c, funext fun i => (e i).trans (mul_comm ..)⟩

variable {X Y : PV}

lemma pv_eval {x : X} {I : Type} {c : X → I → ℂ}
    (hc : ∀ i, PV.RegAt X x (fun y => c y i)) (p : MvPolynomial I ℂ) :
    PV.RegAt X x (poly c p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show poly c (C a) = fun _ => a from funext fun _ => eval_C _]
    exact .const _
  | add p q hp hq =>
    rw [map_add]
    exact PV.RegAt.add hp hq
  | mul_X p i hp =>
    rw [map_mul, show poly c (MvPolynomial.X i) = fun y => c y i from funext fun _ => eval_X _]
    exact PV.RegAt.mul hp (hc i)

private lemma common {x : X} {I : Type} {f : I → X → ℂ}
    (hf : ∀ i, PV.RegAt X x (f i)) (s : Finset I) :
    ∃ d, ∃ g ∈ PV.forms X d, g x ≠ 0 ∧ ∀ i ∈ s, g * f i ∈ PV.forms X d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, _, PV.one_mem X, one_ne_zero, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨d, g, hg, hgx, he⟩ := ih
    obtain ⟨e, h, hh, hhx, hhi⟩ := hf i
    refine ⟨_, _, PV.mul_mem X hg hh, mul_ne_zero hgx hhx, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [mul_assoc]
      exact PV.mul_mem X hg hhi
    · rw [mul_right_comm]
      exact PV.mul_mem X (he j hj) hh

/-- Formula correct at the point and in the filter. -/
def Formula (f : X → Y) (x : X) (l : Filter X) : Prop :=
  ∃ (d : ℕ) (p : X → Y.ι → ℂ), (∀ i, (fun y => p y i) ∈ PV.forms X d) ∧
    p x ≠ 0 ∧ Cross (Y.coord (f x)) (p x) ∧
    ∀ᶠ y in l, Cross (Y.coord (f y)) (p y)

variable {f : X → Y} {l : Filter X}

lemma formula_of_frac {x : X} {I : Type} {c : X → I → ℂ}
    (hc : ∀ i, PV.RegAt X x (fun y => c y i))
    {v : X → Y.ι → ℂ} (hne : v x ≠ 0)
    (hv : ∀ᶠ y in pure x ⊔ l, Cross (Y.coord (f y)) (v y))
    (hf : ∀ i, FracAt (poly c) x (pure x ⊔ l) (fun y => v y i)) :
    Formula f x l := by
  obtain ⟨p, q, hq, he⟩ := FracAt.clear hf
  obtain ⟨d, g, -, hgx, hg⟩ := common (fun i => pv_eval hc (p i)) Finset.univ
  let w (y : X) i := g y * poly c (p i) y
  have hw : ∀ᶠ y in pure x ⊔ l, w y = (g y * poly c q y) • v y := by
    filter_upwards [he] with y hy
    exact funext fun i => by
      simp only [w, Pi.smul_apply, smul_eq_mul, mul_assoc, hy i]
  have h : ∀ᶠ y in pure x ⊔ l, Cross (Y.coord (f y)) (w y) := by
    filter_upwards [hv, hw] with y h e
    exact e.symm ▸ h.smul _
  rw [eventually_sup, eventually_pure] at hw h
  refine ⟨d, w, fun i => hg i (Finset.mem_univ i), ?_, h⟩
  rw [hw.1]
  exact smul_ne_zero (mul_ne_zero hgx hq) hne

lemma reg_of_formula [l.NeBot] (hl : ∀ x, l ≤ PV.nhds X x)
    (h : ∀ x, Formula f x l) : PV.Reg X Y f := by
  intro x
  obtain ⟨d, p, hp, hpx, -, hep⟩ := h x
  have all (y : X) : Cross (Y.coord (f y)) (p y) := by
    obtain ⟨e, q, hq, hqy, hy, heq⟩ := h y
    refine hy.trans ?_ hqy
    intro i j
    by_contra hn
    have hm := Submodule.sub_mem _ (PV.mul_mem X (hq i) (hp j)) (PV.mul_mem X (hq j) (hp i))
    have he := (PV.eventually_ne_zero X hm (sub_ne_zero.mpr hn)).filter_mono (hl y)
    obtain ⟨z, hz, hpz, hqz⟩ := (he.and (hep.and heq)).exists
    exact hz (sub_eq_zero.mpr (hqz.symm.trans hpz (PV.Normalized.ne_zero (Y.normalized _)) i j))
  choose g hg using fun y => (all y).exists_smul (PV.Normalized.ne_zero (Y.normalized _))
  refine ⟨d, g, fun e => hpx (by rw [hg, e, zero_smul]), fun i => ?_⟩
  have he : g * (PV.var Y i ∘ f) = fun y => p y i :=
    funext fun y => (congrFun (hg y) i).symm
  rw [he]
  exact hp i

lemma curry_nhds {m : Filter Y} (hl : ∀ x, l ≤ PV.nhds X x) (hm : ∀ y, m ≤ PV.nhds Y y)
    (z : PV.prod X Y) : l.curry m ≤ PV.nhds (PV.prod X Y) z := by
  letI := PV.top (PV.prod X Y)
  intro s hs
  have hs' : ∀ᶠ w in PV.nhds (PV.prod X Y) z, s ∈ PV.nhds (PV.prod X Y) w :=
    eventually_eventually_nhds.mpr hs
  have hr := PV.Reg.tendsto (PV.Reg.pair (PV.Reg.id X) (PV.Reg.const X Y z.2)) z.1
  refine eventually_curry_iff.mpr (hl z.1 ?_)
  refine (hr.eventually hs').mono fun x hx => hm z.2 ?_
  exact PV.Reg.tendsto (PV.Reg.pair (PV.Reg.const Y X x) (PV.Reg.id Y)) z.2 hx

end SAV.Projectivize
end

/-! ### Verbatim from OAI/NumberTheory/ShaAV/Projectivize/Image.lean -/

/-!
# From coordinates to projective variety

The image is cut out by homogeneous equations, by the projection
property. It is irreducible by the chart formulas.
-/

section


namespace SAV.Projectivize.Chart

open Filter Topology

variable {G : Type} [AddCommGroup G] [TopologicalSpace G]

namespace Coordinates

variable {B : Chart G} (T : Coordinates B)

lemma cone (v : T.I → ℂ) (hv : ∀ x, ¬Cross (T.e x) v) :
    ∃ p : MvPolynomial T.I ℂ, eval v p ≠ 0 ∧
      ∀ x u, Cross (T.e x) u → eval u p = 0 := by
  refine B.projection T.I (fun x => Cross (T.e x)) ?_ v hv
  intro a x hx y hy
  obtain ⟨P, hp, hP⟩ := T.panel (x+a) (-a) (by simpa)
  have hc (u) (hu : u ∈ B.U) :
      Cross (T.e (u+a)) (fun i => eval (B.c u) (P i)) := by
    simpa using hP (u+a) (by simpa)
  have hn : ¬Cross (fun i => eval (B.c x) (P i)) y :=
    fun h => hy ((hc x hx).trans h (by simpa using hp))
  unfold Cross at hn
  push Not at hn
  obtain ⟨i, j, hij⟩ := hn
  refine ⟨rename Sum.inl (P i) * MvPolynomial.X (Sum.inr j) - rename Sum.inl (P j) * MvPolynomial.X (Sum.inr i),
    ?_, fun u hu w hw => ?_⟩
  · rw [map_sub, map_mul, map_mul, eval_rename, eval_rename, eval_X, eval_X]
    exact sub_ne_zero.mpr hij
  · rw [map_sub, map_mul, map_mul, eval_rename, eval_rename, eval_X, eval_X]
    exact sub_eq_zero.mpr ((hc u hu).symm.trans hw (T.norm _).ne_zero i j)

lemma cut {v : T.I → ℂ} (hv : PV.Normalized v)
    (h : ∀ d (p : MvPolynomial T.I ℂ), p.IsHomogeneous d →
      (∀ x, eval (T.e x) p = 0) → eval v p = 0) : ∃ x, T.e x = v := by
  by_contra! he
  obtain ⟨p, hp, hz⟩ := T.cone v (fun x hx => he x ((T.norm x).ext hv hx))
  let Y := PV.proj T.I
  let y : Y := ⟨v, hv⟩
  let c (z : Y) := PV.aff Y z (PV.lead Y y)
  obtain ⟨d, g, -, hg, hf⟩ := pv_eval (c := c)
    (PV.regAt_aff Y ((PV.coord_lead Y y).trans_ne one_ne_zero)) p
  obtain ⟨q, hq, eq⟩ := (PV.mem_forms Y).mp hf
  have e (z : Y) : eval (Y.coord z) q = g z * eval (c z) p :=
    (PV.ev_apply Y q z).symm.trans (congrFun eq z)
  have van (x) : eval (T.e x) q = 0 := by
    let z : Y := ⟨T.e x, T.norm x⟩
    change eval (Y.coord z) q = 0
    rw [e, hz x, mul_zero]
    exact .of_mul _ (fun _ => div_eq_mul_inv ..)
  have ec : c y = v := by
    funext i
    unfold c
    rw [PV.aff, PV.coord_lead Y, div_one]
  exact mul_ne_zero hg hp (by rw [← ec, ← e]; exact h d q hq van)

abbrev pv : PV where
  pts := G
  ι := T.I
  fin := T.fin
  ord := T.ord
  coord := T.e
  coord_injective := T.inj
  normalized := T.norm
  cut := T.cut

lemma nhds (x : G) : 𝓝 x ≤ PV.nhds T.pv x := by
  obtain ⟨a, ha⟩ := B.move x
  obtain ⟨P, hn, hc⟩ := T.panel x a ha
  let v y i := eval (B.c (y+a)) (P i)
  intro s hs
  obtain ⟨d, f, hf, hx, hsub⟩ := (PV.mem_nhds T.pv).mp hs
  obtain ⟨p, hp, rfl⟩ := (PV.mem_forms T.pv).mp hf
  rw [PV.ev_apply T.pv] at hx
  have h : B.Reg x (fun y => eval (v y) p) :=
    Reg.eval (fun i => Reg.eval (B.reg_translate ha) (P i)) p
  have hv : eval (v x) p ≠ 0 := by
    obtain ⟨c, e⟩ := (hc x ha).symm.exists_smul hn
    change eval (T.e x) p ≠ 0 at hx
    rw [e, hp.eval_smul] at hx
    exact right_ne_zero_of_mul hx
  filter_upwards [h.eventually_ne hv,
    (B.continuous_translate a).continuousAt (B.isOpen.mem_nhds ha)] with y hy ha
  obtain ⟨c, e : v y = _⟩ := (hc y ha).exists_smul (T.norm y).ne_zero
  rw [e, hp.eval_smul] at hy
  apply hsub
  rw [Function.mem_support, PV.ev_apply T.pv]
  exact right_ne_zero_of_mul hy

lemma continuous : @Continuous G T.pv _ (PV.top T.pv) id :=
  (@continuous_iff_continuousAt G T.pv _ (PV.top T.pv) id).mpr fun x => tendsto_id'.mpr (T.nhds x)

lemma irred : PV.Irred T.pv := by
  exact @Function.Surjective.irreducibleSpace G T.pv _ (PV.top T.pv) id T.continuous
    Function.surjective_id B.irred

lemma generic (x : G) : B.generic ≤ PV.nhds T.pv x :=
  (B.generic_le x).trans (T.nhds x)

end Coordinates

end SAV.Projectivize.Chart
end

/-! ### Verbatim from OAI/NumberTheory/ShaAV/Projectivize/Operations.lean -/

/-!
# Regularity of operations

We give subtraction formulas at each pair of points. Recover suitable
translate-chart coordinates on both inputs, use chart regularity for
the difference, then a panel formula to get the output coordinates.
Besides being correct at the given pair, the formula will be correct
for generic inputs (on the iterated generic filter), since both inputs
and their difference are then in the requisite charts. This suffices
by the regularity criterion.
-/

section

namespace SAV.Projectivize.Chart.Coordinates

open Filter

variable {G : Type} [AddCommGroup G] [TopologicalSpace G]
variable {B : Chart G} (T : Coordinates B)

private def funcs (X : PV) (x : X) (y : X) (i : {f // PV.RegAt X x f}) : ℂ := i.1 y

private lemma recover {X : PV} (x : X) {l : Filter X} {u : X → G}
    (hu : Tendsto u l B.generic) (hr : PV.Reg X T.pv u) :
    ∃ a, (∀ᶠ y in pure x ⊔ l, u y + a ∈ B.U) ∧
      ∀ i, FracAt (poly (funcs X x)) x (pure x ⊔ l) (fun y => B.c (u y + a) i) := by
  obtain ⟨a, ha, h⟩ := T.decode (u x)
  have hm : ∀ᶠ y in pure x ⊔ l, u y + a ∈ B.U :=
    eventually_sup.mpr ⟨ha, hu.eventually ((B.tendsto_translate a).eventually B.generic_U)⟩
  refine ⟨a, hm, fun i => ?_⟩
  obtain ⟨p, q, hq, e⟩ := h i
  let k := PV.lead T.pv (u x)
  have hk : T.pv.coord (u x) k = 1 := PV.coord_lead T.pv _
  let d (y : X) := PV.aff T.pv (u y) k
  have hd (j) : FracAt (poly (funcs X x)) x (pure x ⊔ l) (fun y => d y j) :=
    FracAt.var (c := funcs X x)
      ⟨_, PV.RegAt.comp (PV.regAt_aff T.pv (hk.trans_ne one_ne_zero) j) hr⟩
  apply FracAt.cancel le_sup_left (FracAt.evals hd q)
  · have ex : d x = T.e (u x) := by
      funext j
      unfold d PV.aff
      rw [hk, div_one]
    rwa [ex]
  · apply (FracAt.evals hd p).congr
    filter_upwards [hm] with y hy
    rw [Pi.mul_apply, show d y = (T.pv.coord (u y) k)⁻¹ • T.e (u y) from
      funext fun _ => div_eq_inv_mul ..]
    exact (e _ hy _).symm

private lemma formula {X : PV} (x : X) {l : Filter X} {u v : X → G}
    (ru : PV.Reg X T.pv u) (rv : PV.Reg X T.pv v)
    (hu : Tendsto u l B.generic) (hv : Tendsto v l B.generic)
    (hw : Tendsto (fun y => u y - v y) l B.generic) :
    Formula (Y := T.pv) (fun y => u y - v y) x l := by
  obtain ⟨a, ha, fu⟩ := T.recover x hu ru
  obtain ⟨b, hb, fv⟩ := T.recover x hv rv
  obtain ⟨c, hc⟩ := B.move (u x - v x)
  obtain ⟨P, hp, hP⟩ := T.panel _ _ hc
  have hm : ∀ᶠ y in pure x ⊔ l, u y - v y + c ∈ B.U :=
    eventually_sup.mpr ⟨hc, hw.eventually ((B.tendsto_translate c).eventually B.generic_U)⟩
  have fw := B.sub_frac (le_sup_left (a := pure x)) ha hb hm (b - a + c)
    (by intro y; abel) fu fv
  exact formula_of_frac (c := funcs X x) (fun i => i.2)
    (v := fun y i => eval (B.c (u y - v y + c)) (P i)) hp
    (hm.mono fun _ h => hP _ h) (fun i => FracAt.evals fw (P i))

lemma reg_sub : PV.Reg (PV.prod T.pv T.pv) T.pv (fun z => z.1 - z.2) := by
  have hne : (B.generic.curry B.generic).NeBot := by
    refine ⟨fun h => ?_⟩
    have he : ∀ᶠ _ in B.generic.curry B.generic, False := by rw [h]; simp
    obtain ⟨_, h⟩ := (eventually_curry_iff.mp he).exists
    exact h.exists.choose_spec
  refine @reg_of_formula (PV.prod T.pv T.pv) T.pv (fun z => z.1 - z.2) (B.generic.curry B.generic) hne
    (curry_nhds T.generic T.generic) (fun z =>
      T.formula z (PV.reg_fst T.pv T.pv) (PV.reg_snd T.pv T.pv) ?_ ?_ ?_)
  all_goals refine tendsto_iff_eventually.mpr fun _ h => eventually_curry_iff.mpr ?_
  · exact h.mono fun _ hx => .of_forall fun _ => hx
  · exact .of_forall fun _ => h
  · exact .of_forall fun x => (B.tendsto_leftSub x).eventually h

lemma reg_neg : PV.Reg T.pv T.pv (fun x => -x) := by
  have h := PV.Reg.comp T.reg_sub (PV.Reg.pair (PV.Reg.const T.pv T.pv 0) (PV.Reg.id T.pv))
  have he : ((fun z : G × G => z.1 - z.2) ∘ fun z : G => ((0 : G), z)) = fun x : G => -x :=
    funext fun x => zero_sub x
  exact he ▸ h

lemma reg_add : PV.Reg (PV.prod T.pv T.pv) T.pv (fun z => z.1 + z.2) := by
  have h := PV.Reg.comp T.reg_sub (PV.Reg.pair (PV.reg_fst T.pv T.pv) (PV.Reg.comp T.reg_neg (PV.reg_snd T.pv T.pv)))
  have he : ((fun z : G × G => z.1 - z.2) ∘ fun z : G × G => (z.1, ((fun x : G => -x) ∘ Prod.snd) z)) =
      fun z : G × G => z.1 + z.2 :=
    funext fun z => sub_neg_eq_add z.1 z.2
  exact he ▸ h

end SAV.Projectivize.Chart.Coordinates
end

/-! ### Verbatim from OAI/NumberTheory/ShaAV/Projectivize/Projectivize.lean -/

/-!
# Projectivization

Arbitrary abelian varieties possess classical projective models on complex
points. The coordinates are equivariant with respect to every automorphism
of the complexes over the base.
-/

namespace SAV.Projectivize

variable {k : Type} [Field k] [Algebra k ℂ]

private noncomputable def act (A : AbVar k) (σ : ℂ ≃ₐ[k] ℂ) :
    A.Point ℂ ≃+ A.Point ℂ where
  toFun := A.map σ.toAlgHom
  invFun := A.map σ.symm.toAlgHom
  left_inv x := by
    rw [← Conjectures.Bsd.ShaAvProjectivizeV1.SAV.AbVar.map_comp, AlgEquiv.symm_comp,
      Conjectures.Bsd.ShaAvProjectivizeV1.SAV.AbVar.map_id]
  right_inv x := by
    rw [← Conjectures.Bsd.ShaAvProjectivizeV1.SAV.AbVar.map_comp, AlgEquiv.comp_symm,
      Conjectures.Bsd.ShaAvProjectivizeV1.SAV.AbVar.map_id]
  map_add' := map_add _

theorem hasProjectiveModelProof : HasProjectiveModel where
  exists_model A := by
    intro alg
    obtain ⟨top, B, compat⟩ := ChartBridge.exists_chart A
    obtain ⟨T⟩ := B.coordinates
    let X : AV := {
      toPV := T.pv
      add := A.pointAddCommGroup ℂ
      irred := T.irred
      reg_add := T.reg_add
      reg_neg := T.reg_neg
    }
    exact ⟨X, .refl _, fun σ => T.equivariant (g := act A σ) (compat σ)⟩

end SAV.Projectivize

end Conjectures.Bsd.ShaAvProjectivizeV1
