import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvCoarseShiftLaw.M01WorldSlack
import Conjectures.Bsd.ShaAvCoarseShiftLaw.M02PvLine
import Conjectures.Bsd.ShaAvCoarseShiftLaw.M03aMetricChord
import Conjectures.Bsd.ShaAvApproxP257S1Pads.M07S1Pads
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M03Bertini
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M10PktWorld
import Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan.M04SecRam
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Tr1

/-!
Lower layer of SAV.Trap.Theory port:
- Seed/Ram/{Continuation, Intermediate, IntegralPoly, Gauss}
- Seed/Trap/{Approx, Graph, Frame, Continue}

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257S4SmallTrapAux.TrapMod

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvApproxP257GlueStageTwo
open Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan
open Real Filter

private abbrev PktW := Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PktWorld.exists_between

/-! ## Approximate continuation (Seed/Ram/Continuation) -/

/-- An approximate continuation from the valuation ring of `L ⊔ ur e` over `K ⊔ ur e`. -/
structure Continuation {p : Nat.Primes} (K L : Amb) (e : Pad p) (ε : ℝ) (φ : ℂ → ℂ) : Prop where
  fixes {x : ℂ} (hx : x ∈ K ⊔ ur e) : φ x = x
  norm (x : ℂ) : (World.fin e).v (φ x) = (World.fin e).v x
  residue {x : ℂ} (hx : (World.fin e).v x ≤ 1) : (World.fin e).v (φ x - x) < 1
  compatible : ∃ R : Subring (ℂ × ℂ),
    (∀ x ∈ K ⊔ ur e, (World.fin e).v x ≤ 1 → (x, x) ∈ R) ∧
    (∀ x ∈ L ⊔ ur e, (World.fin e).v x ≤ 1 → (x, φ x) ∈ R) ∧
    ∀ {x y}, (x, y) ∈ R → (World.fin e).v (y - φ x) ≤ ε

namespace Continuation

variable {p : Nat.Primes} {K L : Amb} {e : Pad p} {ε : ℝ} {φ : ℂ → ℂ}

lemma zero (h : Continuation K L e ε φ) : φ 0 = 0 := h.fixes (zero_mem _)
lemma one (h : Continuation K L e ε φ) : φ 1 = 1 := h.fixes (one_mem _)

variable {ι : Type*} {P : MvPolynomial ι ℂ} {z : ι → ℂ}

lemma eval_approx (h : Continuation K L e ε φ)
    (hP : ∀ d, P.coeff d ∈ K ⊔ ur e) (hPn : ∀ d, (World.fin e).v (P.coeff d) ≤ 1)
    (hz : ∀ i, z i ∈ L ⊔ ur e) (hzn : ∀ i, (World.fin e).v (z i) ≤ 1) :
    (World.fin e).v (P.eval (φ ∘ z) - φ (P.eval z)) ≤ ε := by
  obtain ⟨R, hc, hg, hb⟩ := h.compatible
  apply hb
  have he : (P.eval z, P.eval (φ ∘ z)) =
      ∑ d ∈ P.support, (P.coeff d, P.coeff d) * ∏ i ∈ d.support, (z i, φ (z i)) ^ d i := by
    ext <;> simp [MvPolynomial.eval_eq, Prod.fst_sum, Prod.snd_sum, Prod.fst_prod, Prod.snd_prod]
  rw [he]
  exact sum_mem fun d _ => mul_mem (hc _ (hP d) (hPn d))
    (prod_mem fun i _ => pow_mem (hg _ (hz i) (hzn i)) _)

lemma eval_le (h : Continuation K L e ε φ)
    (hP : ∀ d, P.coeff d ∈ K ⊔ ur e) (hPn : ∀ d, (World.fin e).v (P.coeff d) ≤ 1)
    (hz : ∀ i, z i ∈ L ⊔ ur e) (hzn : ∀ i, (World.fin e).v (z i) ≤ 1) :
    (World.fin e).v (P.eval (φ ∘ z)) ≤ max ((World.fin e).v (P.eval z)) ε := by
  rw [← sub_add_cancel (P.eval _) (φ (P.eval z)), max_comm]
  exact (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PktWorld.ultra_add _ _).trans
    (max_le_max (h.eval_approx hP hPn hz hzn) (h.norm _).le)

end Continuation

/-! ## Ultrametric intermediate value and integral polynomials (Seed/Ram/{Intermediate,IntegralPoly}) -/

section RamHelpers

open Polynomial
open Conjectures.Bsd.ShaAvApproxP257S1Pads.OAI.NumberTheory.ShaFiniteness.Ram

variable {p : Nat.Primes}

private lemma norm_between (e : Pad p) {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) :
    ∃ x : ℂ, r < (World.fin e).v x ∧ (World.fin e).v x < s := by
  have hs : 0 < s := hr.trans_lt hrs
  let a := max r (s / 2)
  have ha : 0 < a := lt_max_of_lt_right (half_pos hs)
  have has : a < s := max_lt hrs (half_lt_self hs)
  obtain ⟨x, hx1, hx2⟩ := PktW (.fin e) ha has
  exact ⟨x, (le_max_left r (s / 2)).trans_lt hx1, hx2⟩

private lemma v_triangle (e : Pad p) (a b c : ℂ) :
    (World.fin e).v (a - c) ≤ max ((World.fin e).v (a - b)) ((World.fin e).v (b - c)) := by
  rw [← sub_add_sub_cancel a b c]
  exact Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PktWorld.ultra_add _ _

private lemma v_swap (e : Pad p) (a b : ℂ) :
    (World.fin e).v (a - b) = (World.fin e).v (b - a) :=
  (World.fin e).v.map_sub a b

private lemma norm_eval_le (e : Pad p) (Q : ℂ[X]) {x t : ℂ}
    (h : ∀ z ∈ Q.roots, (World.fin e).v (t - x) ≤ (World.fin e).v (z - x)) :
    (World.fin e).v (Q.eval t) ≤ (World.fin e).v (Q.eval x) := by
  simp only [(IsAlgClosed.splits Q).eval_eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map]
  refine mul_le_mul_of_nonneg_left ?_ ((World.fin e).v.nonneg _)
  refine Multiset.prod_map_le_prod_map₀ _ _ (fun z _ => (World.fin e).v.nonneg _) (fun z hz => ?_)
  exact (v_triangle e t x z).trans (max_le ((h z hz).trans_eq (v_swap e z x)) le_rfl)

private lemma intermediate {e : Pad p} {ι : Type*} [Finite ι] (P : ι → ℂ[X]) {x y : ℂ}
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (hx : ∀ i, (P i).eval x = 0) (hy : ∃ i, s < (World.fin e).v ((P i).eval y)) :
    ∃ t, (World.fin e).v (t - x) < (World.fin e).v (y - x) ∧
      (∀ i, (World.fin e).v ((P i).eval t) ≤ s) ∧ ∃ i, r < (World.fin e).v ((P i).eval t) := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨c, hc, hc'⟩ := norm_between e hr hrs
  let Q i := P i - C c
  let Z := Finset.univ.biUnion (fun i => (Q i).roots.toFinset)
  have hZ z : z ∈ Z ↔ ∃ i, z ∈ (Q i).roots := by simp [Z]
  have hall (t : ℂ) (ht : ∀ z ∈ Z, (World.fin e).v (t - x) ≤ (World.fin e).v (z - x)) (i) :
      (World.fin e).v ((P i).eval t) ≤ s := by
    have h := norm_eval_le e (Q i) (fun z hz => ht z ((hZ z).mpr ⟨i, hz⟩))
    simp only [Q, eval_sub, eval_C, hx, zero_sub, AbsoluteValue.map_neg] at h
    rw [← sub_add_cancel ((P i).eval t) c]
    exact (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PktWorld.ultra_add _ _).trans
      ((max_le h le_rfl).trans hc'.le)
  obtain ⟨i, hi⟩ := hy
  have : ∃ z ∈ Z, (World.fin e).v (z - x) < (World.fin e).v (y - x) := by
    by_contra! h
    exact hi.not_ge (hall y h i)
  obtain ⟨z, hz, hz'⟩ := this
  obtain ⟨t, ht, ht'⟩ := Finset.exists_min_image Z (fun z => (World.fin e).v (z - x)) ⟨z, hz⟩
  obtain ⟨j, hj⟩ := (hZ t).mp ht
  refine ⟨t, (ht' z hz).trans_lt hz', hall t ht', j, ?_⟩
  have h : (P j).eval t = c := by
    simpa [Q, IsRoot, sub_eq_zero] using (mem_roots'.mp hj).2
  rwa [h]

private def ball (e : Pad p) : Subring ℂ :=
  { carrier := {x : ℂ | (World.fin e).v x ≤ 1},
    mul_mem' := fun hx hy => by
      change (World.fin e).v (_ * _) ≤ 1
      rw [map_mul]
      exact (mul_le_of_le_one_left ((World.fin e).v.nonneg _) hx).trans hy,
    one_mem' := by change (World.fin e).v 1 ≤ 1; simp, add_mem' := fun hx hy =>
      (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PktWorld.ultra_add _ _).trans (max_le hx hy),
    zero_mem' := by change (World.fin e).v 0 ≤ 1; simp,
    neg_mem' := fun hx => by
      change (World.fin e).v (-_) ≤ 1
      rwa [(World.fin e).v.map_neg] }

private def intPoly (e : Pad p) : Subring ℂ[X] :=
  liftsRing (ball e).subtype

private lemma mem_intPoly {e : Pad p} {P : ℂ[X]} (h : ∀ i, (World.fin e).v (P.coeff i) ≤ 1) :
    P ∈ intPoly e :=
  (lifts_iff_coeff_lifts _).mpr fun i => ⟨⟨_, h i⟩, rfl⟩

private lemma C_mem_intPoly {e : Pad p} {x : ℂ} (hx : (World.fin e).v x ≤ 1) :
    C x ∈ intPoly e :=
  C'_mem_lifts ⟨⟨_, hx⟩, rfl⟩

private lemma X_mem_intPoly {e : Pad p} : X ∈ intPoly e := X_mem_lifts _

private lemma ball_le {e : Pad p} {a b : ball e} (h : a ∣ b) :
    (World.fin e).v ((ball e).subtype b) ≤ (World.fin e).v ((ball e).subtype a) := by
  obtain ⟨c, rfl⟩ := h
  change (World.fin e).v (a.val * c.val) ≤ (World.fin e).v a.val
  rw [map_mul]
  exact mul_le_of_le_one_right ((World.fin e).v.nonneg _) c.property

private lemma intPoly_lip {e : Pad p} {P : ℂ[X]} (h : P ∈ intPoly e)
    {x y : ℂ} (hx : (World.fin e).v x ≤ 1) (hy : (World.fin e).v y ≤ 1) :
    (World.fin e).v (P.eval x - P.eval y) ≤ (World.fin e).v (x - y) := by
  obtain ⟨Q, rfl⟩ := (mem_lifts _).mp h
  have hb := ball_le (e := e) (sub_dvd_eval_sub ⟨x, hx⟩ ⟨y, hy⟩ Q)
  change (World.fin e).v ((ball e).subtype (Q.eval ⟨x, hx⟩ - Q.eval ⟨y, hy⟩)) ≤
    (World.fin e).v ((ball e).subtype (⟨x, hx⟩ - ⟨y, hy⟩)) at hb
  simpa only [map_sub, ← eval_map_apply, Subring.coe_subtype] using hb

private lemma intPoly_bound_roots {e : Pad p} {P : ℂ[X]} (h : P ∈ intPoly e)
    {x : ℂ} (hx : (World.fin e).v x ≤ 1)
    {ι : Type*} (s : Finset ι) (z : ι → ℂ) (hinj : Function.Injective z)
    (hz : ∀ i, (World.fin e).v (z i) ≤ 1) (hroot : ∀ i ∈ s, P.eval (z i) = 0) :
    (World.fin e).v (P.eval x) ≤ ∏ i ∈ s, (World.fin e).v (x - z i) := by
  obtain ⟨Q, rfl⟩ := (mem_lifts _).mp h
  let w i : ball e := ⟨z i, hz i⟩
  have hwi : Function.Injective w := fun _ _ he => hinj (congrArg Subtype.val he)
  have hd : ∏ i ∈ s, (X - C (w i)) ∣ Q := by
    by_cases hQ : Q = 0
    · rw [hQ]; exact dvd_zero _
    have : s.val.map w ≤ Q.roots := by
      refine (Multiset.le_iff_subset (s.nodup.map hwi)).mpr ?_
      intro u hu
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hu
      refine (mem_roots hQ).mpr (Subtype.ext ?_)
      change (ball e).subtype _ = 0
      rw [← eval_map_apply]
      exact hroot i hi
    have t := (Multiset.prod_X_sub_C_dvd_iff_le_roots hQ _).mpr this
    rw [Multiset.map_map] at t
    exact t
  have hb := ball_le (map_dvd (evalRingHom ⟨x, hx⟩) hd)
  simpa only [coe_evalRingHom, eval_prod, eval_sub, eval_X, eval_C, map_prod, map_sub,
    ← eval_map_apply, Subring.coe_subtype, w] using hb

/-! ## Continuation on a uniformizer disc (Seed/Ram/Gauss) -/

private lemma exists_nat_pow_near {y r : ℝ} (hy : 0 < y) (hy1 : y ≤ 1)
    (hr1 : r < 1) :
    ∃ n : ℕ, r ^ (n + 1) < y ∧ y ≤ r ^ n := by
  classical
  have hex : ∃ k : ℕ, r ^ k < y := exists_pow_lt_of_lt_one hy hr1
  let k := Nat.find hex
  have hk0 : k ≠ 0 := by
    intro h0
    have hlt := Nat.find_spec hex
    change r ^ k < y at hlt
    rw [h0, pow_zero] at hlt
    linarith
  refine ⟨k - 1, ?_, ?_⟩
  · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
    exact Nat.find_spec hex
  · exact le_of_not_gt (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk0) one_pos))

private lemma stable_norm {e : Pad p} {y t : ℂ}
    (ht : (World.fin e).v (t - y) < (World.fin e).v y) :
    (World.fin e).v t = (World.fin e).v y := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  exact Conjectures.Bsd.ShaAvApproxP257S1Pads.OAI.NumberTheory.RankCircuits.cp_norm_eq_of_sub_lt
    (by simpa [World.v, map_sub] using ht)

private lemma expand_norm {L : Amb} [NumberField L] {e : Pad p} {x : ℂ}
    (hx : Uniform L e x)
    {y : ℂ} (hy : y ∈ loc L e) (hyn : (World.fin e).v y ≤ 1) (hy0 : y ≠ 0) :
    ∃ P ∈ intPoly e,
      (∀ b : Orbit L e, P.eval (rep b x) = rep b y) ∧
      ∀ t, (World.fin e).v (t - x) < (World.fin e).v x →
        (World.fin e).v (P.eval t) = (World.fin e).v y := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  have hx0 : 0 < (World.fin e).v x := rad_pos.trans_eq hx.norm.symm
  have hx1 : (World.fin e).v x < 1 := hx.norm.trans_lt rad_lt
  obtain ⟨n, h₁, h₂⟩ := exists_nat_pow_near ((World.fin e).v.pos hy0) hyn hx1
  let u := y / x ^ n
  have hu : u ∈ loc L e := div_mem hy (pow_mem hx.mem n)
  have he : u * x ^ n = y :=
    div_mul_cancel₀ _ (pow_ne_zero n ((World.fin e).v.pos_iff.mp hx0))
  have hv : (World.fin e).v u * (World.fin e).v x ^ n = (World.fin e).v y := by
    rw [← he, map_mul, map_pow]
  have hul : (World.fin e).v x < (World.fin e).v u :=
    (mul_lt_mul_iff_left₀ (pow_pos hx0 n)).mp (by rwa [hv, ← pow_succ'])
  have hun : (World.fin e).v u ≤ 1 :=
    (mul_le_mul_iff_left₀ (pow_pos hx0 n)).mp (by rwa [hv, one_mul])
  obtain ⟨Q, hQ, hb⟩ := hx.expand hu hun
  refine ⟨Q * X ^ n, mul_mem (mem_intPoly hQ) (pow_mem X_mem_intPoly _), fun b => ?_, fun t ht => ?_⟩
  · rw [eval_mul, eval_pow, eval_X, hb, ← map_pow, ← map_mul, he]
  · rw [eval_mul, eval_pow, eval_X, map_mul, map_pow, stable_norm ht, ← hv]
    have h0 := hb 1
    rw [rep_one hx.mem, rep_one hu] at h0
    have h := intPoly_lip (mem_intPoly hQ) ((stable_norm ht).trans_le hx1.le) hx1.le
    rw [h0] at h
    rw [stable_norm (h.trans_lt (ht.trans hul))]

private structure Model {K L : Amb} [NumberField L] {e : Pad p}
    (h : stab L e ≤ stab K e) (x z : ℂ) (P : ℂ[X]) : Prop where
  mem : z ∈ loc L e
  bound : (World.fin e).v z ≤ 1
  integral : P ∈ intPoly e
  eval : ∀ b ∈ fiber h 1, P.eval (rep b x) = rep b z

private lemma one_mem_fiber {K L : Amb} [NumberField L] {e : Pad p}
    (h : stab L e ≤ stab K e) : 1 ∈ fiber h 1 :=
  (mem_fiber h).mpr (restrict_one h)

private lemma rep_fixes {K L : Amb} [NumberField L] {e : Pad p}
    (h : stab L e ≤ stab K e) {b} (hb : b ∈ fiber h 1) :
    Fixes (rep b) K :=
  show b.out ∈ stab K e from mk_eq_one.mp ((mem_fiber h).mp hb)

private lemma Model.eq {K L : Amb} [NumberField L] {e : Pad p}
    {h : stab L e ≤ stab K e} {x z : ℂ} {P : ℂ[X]} (hm : Model h x z P)
    (hx : Uniform L e x) : P.eval x = z := by
  have hh := hm.eval 1 (one_mem_fiber h)
  rwa [rep_one hx.mem, rep_one hm.mem] at hh

private lemma model_C {K L : Amb} [NumberField L] {e : Pad p}
    {h : stab L e ≤ stab K e} {x z : ℂ} (hKL : K ≤ L)
    (hz : z ∈ loc K e) (hn : (World.fin e).v z ≤ 1) : Model h x z (C z) := by
  refine ⟨loc_mono hKL hz, hn, C_mem_intPoly hn, fun b hb => ?_⟩
  rw [eval_C]
  exact (mem_loc.mp hz b.out (rep_fixes h hb)).symm

private def modelGraph {K L : Amb} [NumberField L] {e : Pad p}
    (h : stab L e ≤ stab K e) (x t : ℂ) : Subring (ℂ × ℂ) :=
  { carrier := {z | ∃ P, Model h x z.1 P ∧ P.eval t = z.2},
    zero_mem' := ⟨0, ⟨zero_mem _, by simp, zero_mem _, by simp⟩, by simp⟩,
    one_mem' := ⟨1, ⟨one_mem _, by simp, one_mem _, by simp⟩, by simp⟩, add_mem' := by
      rintro z w ⟨P, hp, hep⟩ ⟨Q, hq, heq⟩
      refine ⟨P + Q, ⟨add_mem hp.mem hq.mem, ?_, add_mem hp.integral hq.integral, ?_⟩,
        by rw [eval_add, hep, heq]; rfl⟩
      · rw [Prod.fst_add]
        exact (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PktWorld.ultra_add _ _).trans
          (max_le hp.bound hq.bound)
      · intro b hb
        rw [eval_add, hp.eval _ hb, hq.eval _ hb, Prod.fst_add, map_add],
    mul_mem' := by
      rintro z w ⟨P, hp, hep⟩ ⟨Q, hq, heq⟩
      refine ⟨P * Q, ⟨mul_mem hp.mem hq.mem, ?_, mul_mem hp.integral hq.integral, ?_⟩,
        by rw [eval_mul, hep, heq]; rfl⟩
      · rw [Prod.fst_mul, map_mul]
        exact (mul_le_of_le_one_left ((World.fin e).v.nonneg _) hp.bound).trans hq.bound
      · intro b hb
        rw [eval_mul, hp.eval _ hb, hq.eval _ hb, Prod.fst_mul, map_mul],
    neg_mem' := by
      rintro z ⟨P, hp, hep⟩
      refine ⟨-P, ⟨neg_mem hp.mem, ?_, neg_mem hp.integral, ?_⟩, by rw [eval_neg, hep]; rfl⟩
      · rw [Prod.fst_neg, (World.fin e).v.map_neg]
        exact hp.bound
      · intro b hb
        rw [eval_neg, hp.eval _ hb, Prod.fst_neg, map_neg] }

private structure Selected {K L : Amb} [NumberField L] {e : Pad p}
    (h : stab L e ≤ stab K e) (x z : ℂ) (P : ℂ[X]) : Prop where
  model : z ∈ loc L e → (World.fin e).v z ≤ 1 → Model h x z P
  fixes : z ∈ loc K e → P = C z
  norm : ∀ t, (World.fin e).v (t - x) < (World.fin e).v x →
    (World.fin e).v (P.eval t) = (World.fin e).v z
  residue : ∀ t, (World.fin e).v (t - x) < (World.fin e).v x →
    (World.fin e).v (P.eval t - z) < 1

private lemma selected {K L : Amb} [NumberField L] {e : Pad p}
    (h : stab L e ≤ stab K e) (hKL : K ≤ L) {x : ℂ} (hx : Uniform L e x) (z : ℂ) :
    ∃ P, Selected h x z P := by
  by_cases hz : z ∈ loc L e ∧ (World.fin e).v z ≤ 1 ∧ z ∉ loc K e
  · obtain ⟨P, hi, he, hn⟩ := expand_norm hx hz.1 hz.2.1
      (by rintro rfl; exact hz.2.2 (zero_mem _))
    have hm : Model h x z P := ⟨hz.1, hz.2.1, hi, fun b _ => he b⟩
    refine ⟨P, fun _ _ => hm, fun hk => (hz.2.2 hk).elim, hn, fun t ht => ?_⟩
    have hx1 : (World.fin e).v x < 1 := hx.norm.trans_lt rad_lt
    rw [← hm.eq hx]
    exact (intPoly_lip hi ((stable_norm ht).trans_le hx1.le) hx1.le).trans_lt (ht.trans hx1)
  refine ⟨C z, fun hm hi => model_C hKL ?_ hi, fun _ => rfl, by simp, by simp⟩
  by_contra hk
  exact hz ⟨hm, hi, hk⟩

private lemma vanishing_bound {K L : Amb} [NumberField K] [NumberField L] {e : Pad p}
    (h : stab L e ≤ stab K e) {x t : ℂ} {P : ℂ[X]} (hx : Uniform L e x)
    (ht : (World.fin e).v (t - x) < (World.fin e).v x)
    (hd : ∀ b ∈ fiber h 1, b ≠ 1 → (World.fin e).v (t - x) ≤ (World.fin e).v (x - rep b x))
    (hi : P ∈ intPoly e) (hp : ∀ b ∈ fiber h 1, P.eval (rep b x) = 0) :
    (World.fin e).v (P.eval t) ≤ exp (localDiff K e - localDiff L e) := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  have hx1 : (World.fin e).v x < 1 := hx.norm.trans_lt rad_lt
  refine (intPoly_bound_roots hi ((stable_norm ht).trans_le hx1.le) _
    (fun b => rep b x) hx.inj (fun b => (rep_norm b hx.mem).trans_le hx1.le) hp).trans ?_
  have hlt : Conjectures.Bsd.ShaAvCoarseV1.localDiff L e =
      Conjectures.Bsd.ShaAvCoarseV1.localDiff K e + ∑ b ∈ fiber h 1, cost b :=
    localDiff_tower h
  rw [hlt, ← sub_sub, sub_self, zero_sub, ← Finset.sum_neg_distrib, exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => (World.fin e).v.nonneg _) (fun b hb => ?_)
  by_cases hb' : b = 1
  · rw [hb', rep_one hx.mem, cost_one, neg_zero, exp_zero]
    exact (ht.trans hx1).le
  rw [hx.cost b, neg_neg, exp_log (hx.sep_pos hb'), ← map_sub]
  change (World.fin e).v (t - rep b x) ≤ (World.fin e).v (x - rep b x)
  exact (v_triangle e t x _).trans (max_le (hd b hb hb') le_rfl)

private lemma continued {K L : Amb} [NumberField K] [NumberField L] {e : Pad p}
    (h : stab L e ≤ stab K e) (hKL : K ≤ L) {x t : ℂ} (hx : Uniform L e x)
    {ε : ℝ} (he : exp (localDiff K e - localDiff L e) ≤ ε)
    {f : ℂ → ℂ[X]} (hf : ∀ z, Selected h x z (f z))
    (ht : (World.fin e).v (t - x) < (World.fin e).v x)
    (hd : ∀ b ∈ fiber h 1, b ≠ 1 → (World.fin e).v (t - x) ≤ (World.fin e).v (x - rep b x)) :
    Continuation K L e ε (fun z => (f z).eval t) where
  fixes {z} hz := by rw [(hf z).fixes hz, eval_C]
  norm z := (hf z).norm t ht
  residue {z} _ := (hf z).residue t ht
  compatible := by
    refine ⟨modelGraph h x t,
      fun z hz hn => ⟨C z, model_C hKL hz hn, eval_C⟩,
      fun z hz hn => ⟨f z, (hf z).model hz hn, rfl⟩, ?_⟩
    intro z y hzy
    change ∃ P, Model h x z P ∧ P.eval t = y at hzy
    obtain ⟨P, hp, rfl⟩ := hzy
    have hm := (hf z).model hp.mem hp.bound
    rw [← eval_sub]
    refine (vanishing_bound h hx ht hd (sub_mem hp.integral hm.integral)
      (fun b hb => ?_)).trans he
    rw [eval_sub, hp.eval b hb, hm.eval b hb, sub_self]

private lemma closest {K L : Amb} [NumberField K] [NumberField L] {e : Pad p}
    (h : stab L e ≤ stab K e) (hd : localDiff K e < localDiff L e) (x : ℂ) :
    ∃ b ∈ fiber h 1, b ≠ 1 ∧ ∀ c ∈ fiber h 1, c ≠ 1 →
      (World.fin e).v (rep b x - x) ≤ (World.fin e).v (x - rep c x) := by
  classical
  have hne : ((fiber h 1).erase 1).Nonempty := by
    have hlt : Conjectures.Bsd.ShaAvCoarseV1.localDiff L e =
        Conjectures.Bsd.ShaAvCoarseV1.localDiff K e + ∑ b ∈ fiber h 1, cost b :=
      localDiff_tower h
    rw [hlt, ← Finset.add_sum_erase _ _ (one_mem_fiber h), cost_one] at hd
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hd
    simp at hd
  obtain ⟨b, hb, hm⟩ := Finset.exists_min_image _
    (fun c => (World.fin e).v (x - rep c x)) hne
  refine ⟨b, (Finset.mem_erase.mp hb).2, (Finset.mem_erase.mp hb).1, fun c hc hc' => ?_⟩
  rw [v_swap]
  exact hm c (Finset.mem_erase.mpr ⟨hc', hc⟩)

/-- Existence of approximate continuation moving a separating tuple by an intermediate amount. -/
theorem exists_continuation {K L : Amb} [NumberField K] [NumberField L]
    {e : Pad p} (hKL : K ≤ L) {r s ε : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (hε : 0 < ε) (hε' : ε ≤ 1)
    (hd : localDiff K e - log ε < localDiff L e)
    {ι : Type*} [Finite ι] {y : ι → ℂ}
    (hy : ∀ i, y i ∈ L ⊔ ur e) (hyn : ∀ i, (World.fin e).v (y i) ≤ 1)
    (hsep : ∀ g ∈ inertia e, Fixes g K →
      (∀ i, (World.fin e).v (g (y i) - y i) ≤ s) → Fixes g L) :
    ∃ φ, Continuation K L e ε φ ∧
      (∀ i, (World.fin e).v (φ (y i) - y i) ≤ s) ∧
      ∃ i, r < (World.fin e).v (φ (y i) - y i) := by
  have h := stab_anti (e := e) hKL
  have he : exp (localDiff K e - localDiff L e) ≤ ε := by
    rw [← le_log_iff_exp_le hε]
    linarith
  obtain ⟨u, hx⟩ := exists_uniform L e
  let x : ℂ := ((u : L) : ℂ)
  change Uniform L e x at hx
  choose f hf using selected h hKL hx
  have hm i := (hf (y i)).model (hy i) (hyn i)
  obtain ⟨b, hb, hb', hmin⟩ := closest h
    (by linarith only [hd, log_nonpos hε.le hε']) x
  let Q i := f (y i) - C (y i)
  have hxQ i : (Q i).eval x = 0 := by rw [eval_sub, (hm i).eq hx, eval_C, sub_self]
  have hbQ : ∃ i, s < (World.fin e).v ((Q i).eval (rep b x)) := by
    by_contra! hn
    have hg : Fixes (rep b) L := by
      refine hsep _ b.out.property (rep_fixes h hb) (fun i => ?_)
      simpa only [Q, eval_sub, eval_C, (hm i).eval b hb] using hn i
    have hg' : b.out ∈ stab L e := hg
    exact hb' ((mk_out b).symm.trans (mk_eq_one.mpr hg'))
  obtain ⟨t, ht, hmove⟩ := intermediate Q hr hrs hxQ hbQ
  have hbx : (World.fin e).v (rep b x - x) ≤ (World.fin e).v x := by
    have h1 := v_triangle e (rep b x) 0 x
    have h2 : (World.fin e).v (rep b x) = (World.fin e).v x := rep_norm b hx.mem
    simpa [h2] using h1
  refine ⟨_, continued h hKL hx he hf (ht.trans_le hbx)
    (fun c hc hc' => ht.le.trans (hmin c hc hc')), ?_⟩
  simpa only [Q, eval_sub, eval_C] using hmove

end RamHelpers

/-! ## Uniform qualitative approximation by zeros (Seed/Trap/Approx) -/

section Approx

open Polynomial

private theorem representatives {K Γ : Type*} [Field K] [IsAlgClosed K]
    [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (F : Subfield K)
    (hF : ∀ x ∈ F, x ≠ 0 → v x = 1) :
    ∃ E : Subfield K, F ≤ E ∧ (∀ x ∈ E, x ≠ 0 → v x = 1) ∧
      ∀ x, v x ≤ 1 → ∃ y ∈ E, v (x - y) < 1 := by
  obtain ⟨E, hFE, hE, hm⟩ := zorn_le_nonempty₀
    {E : Subfield K | ∀ x ∈ E, x ≠ 0 → v x = 1} (by
      intro c hc hc' y hy
      have : Nonempty c := ⟨⟨y, hy⟩⟩
      refine ⟨⨆ i : c, i.val, ?_, fun z hz => le_iSup (fun i : c => i.val) ⟨z, hz⟩⟩
      intro x hx
      obtain ⟨i, hi⟩ := (Subfield.mem_iSup_of_directed hc'.directedOn.directed_val).mp hx
      exact hc i.property x hi) F hF
  change ∀ x ∈ E, x ≠ 0 → v x = 1 at hE
  refine ⟨E, hFE, hE, ?_⟩
  have maximal (L : IntermediateField E K) (h : ∀ x ∈ L, x ≠ 0 → v x = 1) :
      L.toSubfield ≤ E := hm h fun x hx => L.algebraMap_mem ⟨x, hx⟩
  have acl : (algebraicClosure E K).toSubfield ≤ E := by
    apply maximal
    have : v.IsTrivialOn E := ⟨fun a ha => hE _ a.property (by simpa using ha)⟩
    intro x hx hx0
    by_contra he
    exact v.transcendental_of_ne_one E x hx0 he (mem_algebraicClosure_iff.mp hx)
  intro x hx
  by_contra! h
  have hall (p : E[X]) (hp : p ≠ 0) : v (aeval x p) = 1 := by
    let P := p.map (algebraMap E K)
    have hP : P ≠ 0 := by simpa [P]
    rw [← eval_map_algebraMap]
    rw [(IsAlgClosed.splits P).eval_eq_prod_roots, map_mul]
    have lead : v P.leadingCoeff = 1 := by
      refine hE _ ?_ (leadingCoeff_ne_zero.mpr hP)
      rw [show P.leadingCoeff = _ from leadingCoeff_map_of_injective
        (algebraMap E K).injective p]
      exact p.leadingCoeff.property
    rw [lead, one_mul, map_multiset_prod]
    apply Multiset.prod_eq_one
    simp only [Multiset.mem_map]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have haE : a ∈ E := by
      apply acl
      apply mem_algebraicClosure_iff.mpr
      refine ⟨p, hp, ?_⟩
      rw [← eval_map_algebraMap]
      exact (mem_roots hP).mp ha
    apply le_antisymm (v.map_sub_le hx _) (h _ haE)
    by_cases ha0 : a = 0
    · simp [ha0]
    · exact (hE a haE ha0).le
  have adj : (IntermediateField.adjoin E {x}).toSubfield ≤ E := by
    apply maximal
    intro z hz hz0
    rcases (IntermediateField.mem_adjoin_simple_iff E z).mp hz with ⟨p, q, rfl⟩
    have hp : p ≠ 0 := by rintro rfl; simp at hz0
    have hq : q ≠ 0 := by rintro rfl; simp at hz0
    rw [map_div₀, hall p hp, hall q hq, div_one]
  simpa using h x (adj (IntermediateField.mem_adjoin_simple_self E x))

private theorem germClosed {K : Type*} [Field K] [IsAlgClosed K] {ι : Type*} (l : Ultrafilter ι) :
    IsAlgClosed (Germ (l : Filter ι) K) := by
  let q : (ι → K) →+* Germ (l : Filter ι) K := Germ.coeRingHom _
  apply IsAlgClosed.of_exists_root
  intro p hp h
  have hq : Function.Surjective q := fun y => by
    induction y using Germ.inductionOn
    exact ⟨_, rfl⟩
  obtain ⟨P, hP, hd, hm⟩ := lifts_and_degree_eq_and_monic
    ((mem_lifts p).mpr (map_surjective q hq p)) hp
  let e (i : ι) := Pi.evalRingHom (fun _ => K) i
  choose x hx using fun i => IsAlgClosed.exists_root (P.map (e i)) (by
    rw [hm.degree_map, hd]
    exact h.degree_pos.ne')
  have h0 : P.eval x = 0 := by
    funext i
    change e i (P.eval x) = 0
    rw [← eval_map_apply]
    exact hx i
  exact ⟨q x, by rw [← hP, eval_map_apply, h0, map_zero]⟩

private def bounded {K : Type*} [Field K] {ι : Type*} (l : Ultrafilter ι)
    (v : ι → AbsoluteValue K ℝ) (x : Germ (l : Filter ι) K) : Prop :=
  ∃ C : ℝ, 0 < C ∧ Germ.LiftRel (fun y i => v i y ≤ C) x (Germ.ofFun id)

private theorem bounded_def {K : Type*} [Field K] {ι : Type*} (l : Ultrafilter ι)
    (v : ι → AbsoluteValue K ℝ) (x : ι → K) :
    bounded l v x ↔ ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in (l : Filter ι), v i (x i) ≤ C := Iff.rfl

private def boundedRing {K : Type*} [Field K] {ι : Type*} (l : Ultrafilter ι)
    (v : ι → AbsoluteValue K ℝ) : ValuationSubring (Germ (l : Filter ι) K) :=
  { carrier := Set.ofPred (bounded l v),
    mul_mem' := by
      intro x y
      induction x, y using Germ.inductionOn₂ with | _ x y =>
      change bounded l v x → bounded l v y → bounded l v (Germ.ofFun (x * y))
      rw [bounded_def, bounded_def, bounded_def]
      rintro ⟨C, hC, hx⟩ ⟨D, hD, hy⟩
      refine ⟨C * D, mul_pos hC hD, ?_⟩
      filter_upwards [hx, hy] with i hx hy
      exact le_trans (map_mul _ _ _).le (mul_le_mul hx hy ((v i).nonneg _) hC.le), add_mem' := by
      intro x y
      induction x, y using Germ.inductionOn₂ with | _ x y =>
      change bounded l v x → bounded l v y → bounded l v (Germ.ofFun (x + y))
      rw [bounded_def, bounded_def, bounded_def]
      rintro ⟨C, hC, hx⟩ ⟨D, hD, hy⟩
      refine ⟨C + D, add_pos hC hD, ?_⟩
      filter_upwards [hx, hy] with i hx hy
      exact ((v i).add_le _ _).trans (add_le_add hx hy),
    zero_mem' := (bounded_def l v (fun _ => 0)).mpr ⟨1, one_pos, by simp⟩,
    one_mem' := (bounded_def l v (fun _ => 1)).mpr ⟨1, one_pos, by simp⟩,
    neg_mem' := by
      intro x
      induction x using Germ.inductionOn with | _ x =>
      change bounded l v x → bounded l v (Germ.ofFun (-x))
      simp only [bounded_def, Pi.neg_apply, AbsoluteValue.map_neg, imp_self],
    mem_or_inv_mem' := by
      intro x
      induction x using Germ.inductionOn with | _ x =>
      change bounded l v x ∨ bounded l v (Germ.ofFun (x⁻¹))
      rw [bounded_def, bounded_def]
      by_cases h : ∀ᶠ i in (l : Filter ι), v i (x i) ≤ 1
      · exact Or.inl ⟨1, one_pos, h⟩
      refine Or.inr ⟨1, one_pos, ?_⟩
      filter_upwards [Ultrafilter.eventually_not.mpr h] with i hi
      rw [Pi.inv_apply, map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_not_ge hi) }

private theorem small_def {K : Type*} [Field K] {ι : Type*} (l : Ultrafilter ι)
    (v : ι → AbsoluteValue K ℝ) (x : ι → K) :
    (boundedRing l v).valuation (Germ.ofFun x) < 1 ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (l : Filter ι), v i (x i) < ε := by
  by_cases hx : (Germ.ofFun x : Germ (l : Filter ι) K) = 0
  · rw [hx, map_zero]
    refine ⟨fun _ ε hε => ?_, fun _ => zero_lt_one⟩
    have : x =ᶠ[(l : Filter ι)] 0 := Germ.coe_eq.mp hx
    filter_upwards [this] with i hi
    simpa [hi]
  have hn : ∀ᶠ i in (l : Filter ι), x i ≠ 0 :=
    Ultrafilter.eventually_not.mpr fun h => hx (Germ.coe_eq.mpr (show x =ᶠ[_] 0 from h))
  rw [Valuation.val_lt_one_iff _ hx, ← not_le, ValuationSubring.valuation_le_one_iff]
  change ¬ bounded l v (Germ.ofFun (fun i => (x i)⁻¹)) ↔ _
  rw [bounded_def]
  constructor
  · intro h ε hε
    by_contra! h'
    apply h
    refine ⟨ε⁻¹, inv_pos.mpr hε, ?_⟩
    filter_upwards [h'] with i hi
    rw [map_inv₀]
    exact inv_anti₀ hε hi
  · rintro h ⟨ε, hε, hbad⟩
    obtain ⟨i, hi, hsmall, hbig⟩ := (hn.and ((h _ (inv_pos.mpr hε)).and hbad)).exists
    rw [map_inv₀] at hbig
    exact hsmall.not_ge ((inv_le_comm₀ ((v i).pos hi) hε).mp hbig)

private theorem lift_small {K Γ σ L : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [Field L] [IsAlgClosed K]
    (v : Valuation K Γ) (c : L →+* K) (hc : ∀ x, v (c x) ≤ 1)
    (x : σ → K) (hx : ∀ i, v (x i) ≤ 1) :
    ∃ y : σ → K, (∀ i, v (x i - y i) < 1) ∧
      ∀ p : MvPolynomial σ L, v (MvPolynomial.eval₂Hom c x p) < 1 →
        MvPolynomial.eval₂Hom c y p = 0 := by
  obtain ⟨E, hcE, hE, hres⟩ := representatives v c.fieldRange (by
    rintro _ ⟨z, rfl⟩ hz
    refine le_antisymm (hc z) ?_
    by_contra! he
    have := (Valuation.val_lt_one_iff _ hz).mp he
    exact this.not_ge (by simpa using hc z⁻¹))
  choose y hy hxy using fun i => hres (x i) (hx i)
  have key (p : MvPolynomial σ L) :
      MvPolynomial.eval₂Hom c y p ∈ E ∧
      v (MvPolynomial.eval₂Hom c x p - MvPolynomial.eval₂Hom c y p) < 1 := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.eval₂Hom_C]
      exact ⟨hcE ⟨_, rfl⟩, by simp⟩
    | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm]
      exact ⟨E.add_mem hp.1 hq.1, v.map_add_lt hp.2 hq.2⟩
    | mul_X p i hp =>
      rw [map_mul, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      refine ⟨E.mul_mem hp.1 (hy i), ?_⟩
      rw [← sub_add_sub_cancel (MvPolynomial.eval₂Hom c x p * x i)
          (MvPolynomial.eval₂Hom c y p * x i), ← sub_mul, ← mul_sub]
      apply v.map_add_lt
      · rw [map_mul]
        exact (mul_le_of_le_one_right zero_le (hx i)).trans_lt hp.2
      · by_cases he : MvPolynomial.eval₂Hom c y p = 0
        · simp [he]
        rw [map_mul, hE _ hp.1 he, one_mul]
        exact hxy i
  refine ⟨y, hxy, fun p hp => ?_⟩
  have h := v.map_sub_lt hp (key p).2
  rw [sub_sub_cancel] at h
  by_contra he
  exact h.ne (hE _ (key p).1 he)

theorem approx_zero {K : Type*} [Field K] [IsAlgClosed K] {L ι σ τ : Type*}
    [Field L] [Finite σ] [Finite τ]
    (c : L →+* K) (v : ι → AbsoluteValue K ℝ)
    (hc : ∀ a, ∃ C, ∀ i, v i (c a) ≤ C)
    (p : τ → MvPolynomial σ L) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i (x : σ → K), (∀ j, v i (x j) ≤ 1) →
      (∀ k, v i (MvPolynomial.eval₂Hom c x (p k)) < δ) →
      ∃ y : σ → K, (∀ j, v i (x j - y j) < ε) ∧
        ∀ k, MvPolynomial.eval₂Hom c y (p k) = 0 := by
  by_contra! counter
  let I := Set.Ioi (0 : ℝ)
  let l : Ultrafilter I := Ultrafilter.of atBot
  choose i x bx hx bad using fun d : I => counter d d.property
  let w := v ∘ i
  let G := Germ (l : Filter I) K
  have : IsAlgClosed G := germClosed l
  let q : (I → K) →+* G := Germ.coeRingHom _
  let c' := (Pi.constRingHom I K).comp c
  let c'' := q.comp c'
  have ev (z : I → σ → K) (p : MvPolynomial σ L) :
      q (fun d => MvPolynomial.eval₂Hom c (z d) p) =
        MvPolynomial.eval₂Hom c'' (q ∘ Function.swap z) p := by
    have : MvPolynomial.eval₂Hom c' (Function.swap z) p =
        fun d => MvPolynomial.eval₂Hom c (z d) p := by
      funext d
      exact MvPolynomial.map_eval₂Hom c' (Function.swap z) (Pi.evalRingHom (fun _ => K) d) _
    rw [← this]
    exact MvPolynomial.map_eval₂Hom ..
  let val := (boundedRing l w).valuation
  obtain ⟨y, hy, hy'⟩ := lift_small val c'' (by
    intro a
    apply (ValuationSubring.valuation_le_one_iff _ _).mpr
    obtain ⟨C, hC⟩ := hc a
    refine (bounded_def l w (c' a)).mpr ⟨max 1 C, lt_max_of_lt_left one_pos, ?_⟩
    exact Eventually.of_forall fun d => (hC (i d)).trans (le_max_right ..))
    (q ∘ Function.swap x) (by
      intro j
      apply (ValuationSubring.valuation_le_one_iff _ _).mpr
      exact (bounded_def l w (Function.swap x j)).mpr
        ⟨1, one_pos, Eventually.of_forall fun d => bx d j⟩)
  have hq : Function.Surjective q := fun y => by
    induction y using Germ.inductionOn
    exact ⟨_, rfl⟩
  choose z hz using fun j => hq (y j)
  obtain rfl : q ∘ z = y := funext hz
  have near : ∀ᶠ d in (l : Filter I), ∀ j, w d (x d j - z j d) < ε :=
    eventually_all.mpr fun j =>
      (small_def l w (fun d => x d j - z j d)).mp (hy j) ε hε
  have exact_sol : ∀ᶠ d in (l : Filter I), ∀ k,
      MvPolynomial.eval₂Hom c (Function.swap z d) (p k) = 0 := by
    apply eventually_all.mpr
    intro k
    have he : q (fun d => MvPolynomial.eval₂Hom c (Function.swap z d) (p k)) = q 0 := by
      rw [map_zero, ev]
      apply hy'
      rw [← ev]
      apply (small_def l w _).mpr
      intro a ha
      have : ∀ᶠ d in (l : Filter I), (d : I).val ≤ a :=
        (eventually_le_atBot (⟨a, ha⟩ : I)).filter_mono (Ultrafilter.of_le _)
      exact this.mono fun d hd => (hx d k).trans_le hd
    exact Germ.coe_eq.mp he
  obtain ⟨d, hd, hd'⟩ := (near.and exact_sol).exists
  obtain ⟨k, hk⟩ := bad d _ hd
  exact hk (hd' k)

end Approx

/-! ## Addition graph equations (Seed/Trap/Graph) -/

/-- Vector representing a projective point. -/
def Represents (X : PV) (x : X.pts) (u : X.ι → ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ u = c • X.coord x

/-- The addition graph on punctured cones. -/
def Graph (X : AV) (u : Fin 3 → X.ι → ℂ) : Prop :=
  letI := X.add
  ∃ x y : X.pts, Represents X.toPV x (u 0) ∧ Represents X.toPV y (u 1) ∧
    Represents X.toPV (x + y) (u 2)

section GraphEq

open MvPolynomial

private theorem write_poly {F : Amb} {ι κ : Type} (p : MvPolynomial ι ℂ)
    (h : ∀ d, p.coeff d ∈ F) (u : ι → MvPolynomial κ F) :
    ∃ q : MvPolynomial κ F, ∀ z : κ → ℂ,
      aeval z q = p.eval (fun i => aeval z (u i)) := by
  have : p ∈ Set.range (MvPolynomial.map (algebraMap F ℂ)) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨⟨_, h d⟩, rfl⟩
  obtain ⟨p, rfl⟩ := this
  exact ⟨aeval u p, fun z => by rw [comp_aeval_apply, eval_map]; rfl⟩

private theorem cone (X : PV) (z : X.ι → ℂ) (hz : z ≠ 0) :
    (∃ x, Represents X x z) ↔
      (∀ p : Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.equations X, p.val.eval z = 0) := by
  constructor
  · rintro ⟨x, c, -, rfl⟩ p
    obtain ⟨d, hd⟩ :=
      Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.equations_homogeneous p.property
    rw [PVX.eval_smul hd,
        Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.equations_eval p.property, mul_zero]
  · intro h
    have hk : X.I ≤ RingHom.ker (eval z) := by
      rw [← Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.span_equations X]
      exact Ideal.span_le.mpr fun p hp => h ⟨p, hp⟩
    obtain ⟨x, c, rfl⟩ := PVX.cut_smul X hz fun _ p hp hv =>
      hk ((Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.mem_I_homogeneous hp).mpr
        (funext fun x => (PVX.ev_apply X p x).trans (hv x)))
    exact ⟨x, c, by rintro rfl; simp at hz, rfl⟩

private def bi (X : AV) (u v : X.ι → ℂ) (i k : X.ι) : ℂ :=
  (X.addPoly i k).eval (fun a => u (ofLex a).1 * v (ofLex a).2)

private theorem cross (X : AV) [X.Standard] {x y : X.pts} {u v z : X.ι → ℂ}
    (hu : Represents X.toPV x u) (hv : Represents X.toPV y v) (hz : z ≠ 0) :
    letI := X.add
    Represents X.toPV (x + y) z ↔
    ∀ i j k, bi X u v i k * z j - bi X u v j k * z i = 0 := by
  let _ := X.add
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  have hf (i k) :
      bi X (a • X.coord x) (b • X.coord y) i k =
      (a * b) ^ 2 * (X.para x y * X.coord (x + y) i * X.coord (x - y) k) := by
    have eq : (fun p : (X.toPV.prod X.toPV).ι =>
        (a • X.coord x) (ofLex p).1 * (b • X.coord y) (ofLex p).2) =
        (a * b) • (X.toPV.prod X.toPV).coord (x, y) :=
      funext fun _ => mul_mul_mul_comm ..
    rw [bi, eq, PVX.eval_smul (AVX.addPoly_homogeneous X _ _), AVX.addPoly_eval X]
  simp only [hf]
  constructor
  · rintro ⟨c, -, rfl⟩ i j k
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro h
    have e : z = z (X.toPV.lead (x + y)) • X.coord (x + y) := by
      funext j
      have h' := h (X.toPV.lead (x + y)) j (X.toPV.lead (x - y))
      rw [PVX.coord_lead, PVX.coord_lead] at h'
      rw [Pi.smul_apply, smul_eq_mul]
      apply mul_left_cancel₀ (show (a * b) ^ 2 * X.para x y ≠ 0 from
        mul_ne_zero (pow_ne_zero 2 (mul_ne_zero ha hb)) (AVX.para_ne_zero X x y))
      linear_combination h'
    exact ⟨_, fun h0 => hz (e.trans (by rw [h0, zero_smul])), e⟩

private theorem addPoly_coeff_mem {X : AV} [X.Standard] {F : Amb} (h : X.Defined F)
    (i k : X.ι) (d : (X.toPV.prod X.toPV).ι →₀ ℕ) : (X.addPoly i k).coeff d ∈ F := by
  refine Gal.mem_iff_fixed.mpr fun g hg => ?_
  change g.toRingHom _ = _
  rw [← coeff_map, AVX.addPoly_map X (h hg) i k]

theorem graph_equations (X : AV) [X.Standard] {F : Amb} (h : X.Defined F) :
    ∃ (I : Type) (_ : Finite I) (p : I → MvPolynomial (Fin 3 × X.ι) F),
      ∀ u : Fin 3 → X.ι → ℂ, (∀ i, u i ≠ 0) →
        (Graph X u ↔ ∀ i, aeval (Function.uncurry u) (p i) = 0) := by
  let z (s : Fin 3) (i : X.ι) : MvPolynomial (Fin 3 × X.ι) F := MvPolynomial.X (s, i)
  have ez s i (u : Fin 3 → X.ι → ℂ) :
      aeval (Function.uncurry u) (z s i) = u s i := aeval_X ..
  have hpv : X.toPV.Defined F := fun _ hg => (h hg).toStable
  choose eq heq using fun s (p : Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.equations X.toPV) =>
    write_poly _ (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.Defined.coeff_equations hpv p.property) (z s)
  choose addP hadd using fun i k =>
    write_poly _ (addPoly_coeff_mem h i k) (fun p => z 0 (ofLex p).1 * z 1 (ofLex p).2)
  let q (p : X.ι × X.ι × X.ι) :=
    addP p.1 p.2.2 * z 2 p.2.1 - addP p.2.1 p.2.2 * z 2 p.1
  refine ⟨_, inferInstance, Sum.elim (eq 0) (Sum.elim (eq 1) q), fun u hu => ?_⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, heq, q, map_sub,
    map_mul, hadd, ez]
  rw [← cone X.toPV _ (hu 0), ← cone X.toPV _ (hu 1)]
  exact ⟨fun ⟨x, y, hx, hy, hz⟩ => ⟨⟨x, hx⟩, ⟨y, hy⟩, (cross X hx hy (hu 2)).mp hz⟩,
    fun ⟨⟨x, hx⟩, ⟨y, hy⟩, hz⟩ => ⟨x, y, hx, hy, (cross X hx hy (hu 2)).mpr hz⟩⟩

end GraphEq

/-! ## Frames adapted to nonarchimedean absolute values (Seed/Trap/Frame) -/

section Frame

variable (X : PV) (w : World) (x : X.pts)

private def frameIndex : X.ι :=
  (PVX.exists_peak X w x).choose

private lemma framePeak : X.Peak w x (frameIndex X w x) :=
  (PVX.exists_peak X w x).choose_spec

private lemma frameIndex_eq {x y : X.pts} (h : X.Peak w x = X.Peak w y) :
    frameIndex X w x = frameIndex X w y := by
  unfold frameIndex
  congr!

/-- Distinguished primitive representative. -/
def frame : X.ι → ℂ := PVX.aff X x (frameIndex X w x)

lemma frame_sup : w.sup (frame X w x) = 1 :=
  (PVX.peak_iff_sup_aff X w x _).mp (framePeak X w x)

lemma frame_le (i : X.ι) : w.v (frame X w x i) ≤ 1 :=
  PVX.peak_aff_le (framePeak X w x) i

lemma frame_rep : Represents X x (frame X w x) :=
  ⟨_, inv_ne_zero (PVX.peak_ne (framePeak X w x)), PVX.aff_eq_inv_smul X x _⟩

lemma frame_mem {K : Amb} (h : X.Rat K x) (i : X.ι) : frame X w x i ∈ K :=
  div_mem (h _) (h _)

lemma frame_conj {g : AutC} (hg : X.Stable g) :
    Represents X (X.act g x) (g ∘ frame X w x) := by
  obtain ⟨c, hc, he⟩ := frame_rep X w x
  exact ⟨g c, (map_ne_zero g).mpr hc, funext fun i => by
    simp only [he, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, hg.coord_act]⟩

variable [Ultra w.v]

lemma chord_le_frame (y : X.pts) {u : X.ι → ℂ} (hu : Represents X y u) :
    X.chord w x y ≤ w.sup (u - frame X w x) := by
  rw [W.sup_sub_comm, ← mul_one (X.chord ..), ← frame_sup X w x]
  obtain ⟨a, -, ha⟩ := frame_rep X w x
  obtain ⟨b, -, rfl⟩ := hu
  simpa only [ha, W.loss_ultra, one_mul] using PVX.chord_le_sub X w x y a b

private lemma frameIndex_eq_near {x y : X.pts} (h : X.chord w x y < 1) :
    frameIndex X w x = frameIndex X w y :=
  frameIndex_eq X w (funext fun _ => propext
    ⟨fun px => PVX.peak_of_chord_lt_one px h,
     fun py => PVX.peak_of_chord_lt_one py (by rwa [PVX.chord_comm])⟩)

lemma frame_dist (y : X.pts) :
    w.sup (frame X w x - frame X w y) = X.chord w x y := by
  refine le_antisymm ?_
    (by rw [W.sup_sub_comm]; exact chord_le_frame X w x y (frame_rep ..))
  rcases lt_or_ge (X.chord w x y) 1 with h | h
  · rw [frame, frame, ← frameIndex_eq_near X w h]
    exact (PVX.peak_aff_sub_eq (framePeak X w x)
      (PVX.peak_of_chord_lt_one (framePeak X w x) h)).le
  · refine (W.sup_sub_ultra w _ _).trans ?_
    rw [frame_sup, frame_sup, max_self]
    exact h

lemma tri {ι : Type*} [Finite ι] {δ : ℝ} {u v z : ι → ℂ}
    (h : w.sup (u - v) < δ) (k : w.sup (v - z) < δ) : w.sup (u - z) < δ := by
  rw [← sub_add_sub_cancel u v z]
  exact (W.sup_add_ultra w _ _).trans_lt (max_lt h k)

lemma frame_transfer {y : X.pts} {φ : ℂ → ℂ} {r : ℝ} {u : X.ι → ℂ} (hr : r ≤ 1)
    (one : φ 1 = 1) (h : w.sup (φ ∘ frame X w x - frame X w x) < 1)
    (hu : Represents X y u) (ha : w.sup (φ ∘ frame X w x - u) < r) :
    w.sup (φ ∘ frame X w x - frame X w y) < r := by
  have near := (chord_le_frame X w x y hu).trans_lt
    (tri w (by rw [W.sup_sub_comm]; exact ha.trans_le hr) h)
  refine tri w ha ?_
  let i := frameIndex X w y
  have φi : (φ ∘ frame X w x) i = 1 := by
    rw [show i = _ from (frameIndex_eq_near X w near).symm, Function.comp_apply]
    exact (congrArg φ (div_self (PVX.peak_ne (framePeak X w x)))).trans one
  have eq : u - frame X w y = (u i - 1) • frame X w y := by
    rw [sub_smul, one_smul]
    obtain ⟨c, -, rfl⟩ := hu
    rw [Pi.smul_apply, smul_eq_mul, frame, PVX.aff_eq_inv_smul, smul_smul,
      mul_inv_cancel_right₀ (PVX.peak_ne (framePeak X w y))]
  rw [eq, W.sup_smul, frame_sup, mul_one, ← φi]
  rw [W.sup_sub_comm] at ha
  exact (W.le_sup w (u - φ ∘ frame X w x) i).trans_lt ha

end Frame

/-! ## Transfer of polynomial relations (Seed/Trap/Continue) -/

section Continue

open MvPolynomial

/-- All integral relations over F hold up to error ε on a new tuple. -/
def Respects {σ : Type} (F : Amb) (w : World) (ε : ℝ) (z z' : σ → ℂ) : Prop :=
  ∀ p : MvPolynomial σ ℂ, (∀ d, p.coeff d ∈ F) → (∀ d, w.v (p.coeff d) ≤ 1) →
    p.eval z = 0 → w.v (p.eval z') ≤ ε

private theorem Respects.bound {σ : Type} {F : Amb} {w : World} {ε B : ℝ} {z z' : σ → ℂ}
    (h : Respects F w ε z z') (hε : 0 < ε) (hB : 0 < B)
    (p : MvPolynomial σ ℂ) (hp : ∀ d, p.coeff d ∈ F)
    (hb : ∀ d ∈ p.support, w.v (p.coeff d) ≤ B) (hz : p.eval z = 0) :
    w.v (p.eval z') ≤ ε * B := by
  by_cases h0 : p = 0
  · rw [h0, map_zero, map_zero]
    exact (mul_pos hε hB).le
  obtain ⟨m, hm, hmax⟩ := p.support.exists_max_image (fun d => w.v (p.coeff d))
    (support_nonempty.mpr h0)
  have pos : 0 < w.v (p.coeff m) := w.v.pos (mem_support_iff.mp hm)
  have he := h (C (p.coeff m)⁻¹ * p) (by
    intro d
    rw [coeff_C_mul]
    exact F.mul_mem (F.inv_mem (hp m)) (hp d)) (by
      intro d
      rw [coeff_C_mul]
      by_cases hd : p.coeff d = 0
      · simp [hd]
      rw [map_mul, map_inv₀, inv_mul_le_iff₀ pos, mul_one]
      exact hmax d (mem_support_iff.mpr hd)) (by rw [map_mul, hz, mul_zero])
  rw [map_mul, eval_C, map_mul, map_inv₀, inv_mul_le_iff₀ pos, mul_comm] at he
  exact he.trans (mul_le_mul_of_nonneg_left (hb m hm) hε.le)

private theorem continue_system {ι σ : Type} {F : Amb} [NumberField F] [Finite σ] [Finite ι]
    (p : ι → MvPolynomial σ F) (r : ℝ) (hr : 0 < r) :
    ∃ ε, 0 < ε ∧ ∀ w z z', Respects F w ε z z' →
      (∀ j, w.v (z' j) ≤ 1) → (∀ i, aeval z (p i) = 0) →
      ∃ y, (∀ j, w.v (z' j - y j) < r) ∧ ∀ i, aeval y (p i) = 0 := by
  obtain ⟨δ, hδ, approx⟩ := approx_zero (algebraMap F ℂ) World.v (by
    intro x
    obtain ⟨c, hc⟩ := Sl.exists_majorant_v (Tr.le_alg F x.property)
    obtain ⟨B, -, hB⟩ := SecRam.slack_exists_bound c
    exact ⟨B, fun w => (hc w).trans (hB w)⟩) p r hr
  let P i := (p i).map (algebraMap F ℂ)
  have mem i d : (P i).coeff d ∈ F := by
    rw [show (P i).coeff d = _ from coeff_map ..]
    exact ((p i).coeff d).property
  let coeffFn (a : Σ i, (P i).support) := (P a.1).coeff a.2
  obtain ⟨c, hc⟩ := Sl.exists_majorant_v_finite (x := coeffFn)
    (fun a => Tr.le_alg F (mem a.1 a.2))
  obtain ⟨B, hBpos, hB⟩ := SecRam.slack_exists_bound c
  obtain ⟨ε, hε, hsmall⟩ := exists_between (div_pos hδ hBpos)
  refine ⟨ε, hε, fun w z z' h hz' hz => approx w z' hz' (fun i => ?_)⟩
  have ev (u : σ → ℂ) : (P i).eval u = eval₂Hom (algebraMap F ℂ) u (p i) := eval_map ..
  rw [← ev]
  refine (h.bound hε hBpos (P i) (mem i) ?_ ((ev z).trans (hz i))).trans_lt
    ((lt_div_iff₀ hBpos).mp hsmall)
  exact fun d hd => (hc w ⟨i, d, hd⟩).trans (hB w)

/-- Uniform transfer on the addition graph. -/
theorem continue_graph (X : AV) [X.Standard] {F : Amb} [NumberField F] (h : X.Defined F)
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ ε, 0 < ε ∧ ∀ (w : World) [Ultra w.v] (u u' : Fin 3 → X.ι → ℂ),
      Respects F w ε (Function.uncurry u) (Function.uncurry u') →
      (∀ j, w.sup (u j) = 1) → (∀ j, w.sup (u' j) = 1) → Graph X u →
      ∃ t, (∀ j, w.sup (u' j - t j) < r) ∧ (∀ j, w.sup (t j) = 1) ∧ Graph X t := by
  obtain ⟨I, _, p, eqs⟩ := graph_equations X h
  obtain ⟨ε, hε, good⟩ := continue_system p r hr
  refine ⟨ε, hε, fun w _ u u' hrel hu hu' hg => ?_⟩
  obtain ⟨y, hy, hy'⟩ := good w _ _ hrel
    (fun j => (W.le_sup w (u' j.1) j.2).trans (hu' j.1).le)
    ((eqs u (fun j => (W.sup_pos w).mp (by rw [hu]; exact one_pos))).mp hg)
  let t := Function.curry y
  have near j : w.sup (u' j - t j) < r := W.sup_lt w hr fun i => hy (j, i)
  have unit j : w.sup (t j) = 1 := by
    have hlt : w.sup (t j - u' j) < w.sup (u' j) := by
      rw [W.sup_sub_comm, hu' j]
      exact (near j).trans_le hr'
    exact (W.sup_eq_of_sub_lt w hlt).trans (hu' j)
  exact ⟨t, near, unit,
    (eqs t (fun j => (W.sup_pos w).mp (by rw [unit]; exact one_pos))).mpr hy'⟩

end Continue

end Conjectures.Bsd.ShaAvApproxP257S4SmallTrapAux.TrapMod
