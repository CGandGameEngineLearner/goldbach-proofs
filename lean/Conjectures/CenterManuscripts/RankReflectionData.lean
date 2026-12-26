import Mathlib
import Conjectures.Bsd.LfunctionRational
import Conjectures.Bsd.EulerProductRational
import Conjectures.CenterManuscripts.RankDirichletCoefficients

/- SPDX-License-Identifier: Apache-2.0

We determine the level and sign by refuting spurious functional equations
with certified rational enclosures at positive rational arguments.

For finiteness we use a normalized minimal-level vector. At a prime power m
with m^4 dividing its level, the upper and lower translates have a finite
Fourier decomposition. The first Fourier coefficient yields a primitive
m-th root whose Galois constraints imply m divides 24. In particular the
level divides the nineteenth power of the computable support.
-/

/- Formula -/
noncomputable section
namespace EffectiveReflection
def v (N n : ℕ) (t : ℝ) := Real.exp (-(2 * Real.pi / Real.sqrt (N : ℝ)) * (n : ℝ) * t)
def F (N : ℕ) (b : ℕ → ℤ) (t : ℝ) := ∑' n : ℕ, (b (n+1) : ℝ) * v N (n+1) t
def FE (N : ℕ) (w : Bool) (b : ℕ → ℤ) :=
  ∀ t : ℝ, 0 < t → F N b (1/t) = (if w then (1 : ℝ) else -1) * t^2 * F N b t
def Bound (b : ℕ → ℤ) := ∀ n : ℕ, 0 < n → |b n| ≤ (n:ℤ)^2
end EffectiveReflection
end

/- Unique -/
noncomputable section
namespace EffectiveReflection
open Filter Topology

def series (b : ℕ → ℤ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (b (k+1) : ℝ) * Real.exp (-(2 * Real.pi) * (k+1) * x)

theorem norm_bound {b : ℕ → ℤ} (h : Bound b) (k : ℕ) :
    ‖(b (k+1) : ℝ)‖ ≤ (k+1 : ℝ)^2 := by
  rw [Real.norm_eq_abs]
  exact_mod_cast h (k+1) (Nat.succ_pos _)

theorem summable_aux (r : ℝ) (hp : 0 < r) (hr : r < 1) :
    Summable fun k : ℕ => (k+1 : ℝ)^2 * r^k := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 2
    (show ‖r‖ < 1 by simpa [Real.norm_of_nonneg hp.le])
  have t := (summable_nat_add_iff 1).mpr h
  convert t.mul_right r⁻¹ using 1
  ext k
  simp [pow_succ r, mul_assoc, hp.ne']

theorem first_term {b : ℕ → ℤ} (h : Bound b) (h1 : b 1 = 1) :
    Tendsto (fun x => Real.exp (2 * Real.pi * x) * series b x) atTop (𝓝 1) := by
  let f := fun (x : ℝ) (k : ℕ) =>
    (b (k+1) : ℝ) * Real.exp (-(2 * Real.pi * k * x))
  let g := fun (k : ℕ) => if k = 0 then (1 : ℝ) else 0
  have has : (∑' k, g k) = 1 := by
    rw [tsum_eq_single 0]
    · simp [g]
    · intro k hk; simp [g,hk]
  have a : ∀ x : ℝ, Real.exp (2 * Real.pi * x) * series b x = ∑' k, f x k := by
    intro x
    unfold series
    rw [←tsum_mul_left]
    apply tsum_congr
    intro k
    dsimp only [f]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  simp_rw [a]
  rw [← has]
  refine tendsto_tsum_of_dominated_convergence
    (summable_aux _ (Real.exp_pos (-(2 * Real.pi))) (Real.exp_lt_one_iff.mpr (by
      have := Real.pi_pos
      linarith))) ?_ ?_
  · intro k
    by_cases hk : k = 0
    · simp [f,g,hk,h1]
    · have hk' : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      have hlim := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (show 0 < (2 * Real.pi * k) by positivity))
      simpa [f, g, hk, Function.comp_def] using hlim.const_mul (b (k+1):ℝ)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    intro k
    dsimp only [f]
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    refine mul_le_mul (norm_bound h k) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      (sq_nonneg _)
    have hpos : 0 ≤ 2 * Real.pi * (k:ℝ) := by positivity
    nlinarith [mul_nonneg hpos (sub_nonneg.mpr hx)]

theorem fe_scaled {N : ℕ} (hN : 0 < N) {w : Bool} {b : ℕ → ℤ} (h : FE N w b)
    (x : ℝ) (hx : 0 < x) :
    series b (1 / ((N : ℝ) * x)) =
      (if w then (1 : ℝ) else -1) * (N:ℝ) * x^2 * series b x := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hp := Real.sqrt_pos.mpr hN'
  have a : ∀ y, F N b (Real.sqrt N * y) = series b y := by
    intro y
    apply tsum_congr
    intro k
    unfold v
    push_cast
    congr 2
    field_simp
  rw [← a, ← a, show Real.sqrt N * (1 / ((N:ℝ)*x)) = 1 / (Real.sqrt N * x) by
    field_simp
    exact Real.sq_sqrt hN'.le, h _ (by positivity), mul_pow, Real.sq_sqrt hN'.le]
  ring

private theorem decays {b : ℕ → ℤ} (h : Bound b) (h1 : b 1 = 1)
    (r : ℝ) (hr : 1 < r) :
    Tendsto (fun x => Real.exp (2 * Real.pi * x) * series b (r * x))
      atTop (𝓝 0) := by
  have ha := (first_term h h1).comp
    (tendsto_id.const_mul_atTop (show 0 < r by linarith))
  have hb := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (show 0 < (2 * Real.pi * (r-1)) by
      have := Real.pi_pos
      exact mul_pos (by positivity) (by linarith)))
  have hc := hb.mul ha
  rw [zero_mul] at hc
  apply hc.congr
  intro x
  simp only [Function.comp_apply,id_eq, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem compare_scale {b : ℕ → ℤ} (h : Bound b) (h1 : b 1 = 1)
    {N M : ℕ} (hn : 0 < N) (hm : 0 < M) {w z : Bool}
    (hw : FE N w b) (hz : FE M z b) : N ≤ M := by
  by_contra! lt
  have mp : (0:ℝ) < M := by exact_mod_cast hm
  have np : (0:ℝ) < N := by exact_mod_cast hn
  let r := (N:ℝ)/M
  have hr : 1 < r := (one_lt_div mp).mpr (by exact_mod_cast lt)
  let s : ℝ := if w then 1 else -1
  let u : ℝ := if z then 1 else -1
  have a := (first_term h h1).const_mul (s * N)
  have d := (decays h h1 r hr).const_mul (u * M * r^2)
  rw [mul_one] at a
  rw [mul_zero] at d
  have e : s * (N:ℝ) = 0 := by
    refine tendsto_nhds_unique (a.congr' ?_) d
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have t := fe_scaled hm hz (r*x) (mul_pos (by linarith) hx)
    rw [show (M:ℝ) * (r*x) = (N:ℝ) * x by dsimp [r]; field_simp,
      fe_scaled hn hw x hx] at t
    apply mul_left_cancel₀ (pow_ne_zero 2 hx.ne')
    calc
      _ = Real.exp (2 * Real.pi * x) * (s * N * x^2 * series b x) := by ring
      _ = Real.exp (2 * Real.pi * x) * (u * M * (r*x)^2 * series b (r*x)) := by rw [t]
      _ = _ := by ring
  exact mul_ne_zero (by simp [s]; split <;> simp) np.ne' e

theorem unique {b : ℕ → ℤ} (h : Bound b) (h1 : b 1 = 1)
    {N M : ℕ} (hn : 0 < N) (hm : 0 < M) {w z : Bool} (hw : FE N w b) (hz : FE M z b) :
    N = M ∧ w = z := by
  have hnm := le_antisymm (compare_scale h h1 hn hm hw hz) (compare_scale h h1 hm hn hz hw)
  subst M
  have ha := (first_term h h1).eventually (lt_mem_nhds (show (0:ℝ)<1 by norm_num))
  obtain ⟨x,hx,hv⟩ := ((eventually_gt_atTop (0:ℝ)).and ha).exists
  have hnz : series b x ≠ 0 := by
    intro e
    change 0 < Real.exp (2*Real.pi*x)*series b x at hv
    rw [e,mul_zero] at hv
    exact lt_irrefl _ hv
  have e := (fe_scaled hn hw x hx).symm.trans (fe_scaled hn hz x hx)
  have a := mul_right_cancel₀ (show (N:ℝ) ≠ 0 by positivity)
    (mul_right_cancel₀ (pow_ne_zero 2 hx.ne') (mul_right_cancel₀ hnz e))
  refine ⟨rfl, ?_⟩
  cases w <;> cases z <;> norm_num at *
end EffectiveReflection
end

/- Candidate -/
namespace EffectiveReflection
open Encodable Nat.Partrec.Code
variable {α β : Type*} [Primcodable α] [Primcodable β]

theorem stages {P : α → Prop} (h : REPred P) :
    ∃ B : α → ℕ → Prop, PrimrecRel B ∧
      (∀ a k l, k ≤ l → B a k → B a l) ∧ (∀ a, P a ↔ ∃ k, B a k) := by
  obtain ⟨c, hc⟩ := exists_code.mp (Partrec.bind_decode₂_iff.mp h)
  refine ⟨fun a k => (evaln k c (encode a)).isSome = true, ?_, ?_, ?_⟩
  · exact Primrec.eq.comp
      (Primrec.option_isSome.comp
        (primrec_evaln.comp ((Primrec.snd.pair (Primrec.const c)).pair
          (Primrec.encode.comp Primrec.fst)))) (Primrec.const true)
  · intro a k l hkl hk
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
    exact Option.isSome_iff_exists.mpr ⟨v, evaln_mono hkl (x := v) hv⟩
  · intro a
    have hd : (eval c (encode a)).Dom ↔ P a := by
      rw [hc]
      simp [Part.dom_iff_mem, Part.mem_assert_iff]
    rw [← hd, Part.dom_iff_mem]
    constructor
    · rintro ⟨v,hv⟩
      obtain ⟨k,hk⟩ := evaln_complete.mp hv
      exact ⟨k,Option.isSome_iff_exists.mpr ⟨v,hk⟩⟩
    · rintro ⟨k,hk⟩
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hk
      exact ⟨v,evaln_sound hv⟩

omit [Primcodable β] in
private theorem uniform_stage {S : β → ℕ → Prop}
    (mon : ∀ b k l, k ≤ l → S b k → S b l)
    (L : List β) (ev : ∀ b ∈ L, ∃ k, S b k) :
    ∃ k, ∀ b ∈ L, S b k := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a t ih =>
    obtain ⟨k,hk⟩ := ev a (by simp)
    obtain ⟨l,hl⟩ := ih (fun b hb => ev b (by simp [hb]))
    refine ⟨max k l, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|ht
    · exact mon _ _ _ (le_max_left ..) hk
    · exact mon _ _ _ (le_max_right ..) (hl b ht)

private def candidate [Inhabited β] (n : ℕ) : β :=
  (decode (α := β) (Nat.unpair n).1).getD default

private lemma prim_candidate [Inhabited β] : Primrec (candidate (β := β)) :=
  Primrec.option_getD_default.comp (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair))

theorem compPred {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred (fun a => p (f a)) := by
  obtain ⟨inst,h⟩ := hp
  exact ⟨fun a => inst (f a), h.comp hf⟩

theorem select [Inhabited β] (G : α → Prop) (Q : α → β → Prop)
    (C : α → List β) (hc : Computable C)
    (hr : REPred (fun p : α × β => ¬(G p.1 ∧ Q p.1 p.2)))
    (he : ∀ a, G a → ∃ b ∈ C a, Q a b)
    (hu : ∀ a, G a → ∀ b c, Q a b → Q a c → b = c) :
    ∃ f : α → β, Computable f ∧ ∀ a, G a → Q a (f a) := by
  classical
  obtain ⟨B,hB,mon,spec⟩ := stages hr
  let R (b : β) (p : α × ℕ) := b = candidate p.2 ∨ B (p.1,b) (Nat.unpair p.2).2
  let T (a : α) (n : ℕ) := ∀ b ∈ C a, R b (a,n)
  have pr : PrimrecRel R :=
    (Primrec.eq.comp Primrec.fst (prim_candidate.comp (Primrec.snd.comp Primrec.snd))).or
      (hB.comp ((Primrec.fst.comp Primrec.snd).pair Primrec.fst)
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd))))
  have pT : ComputablePred (fun p : α × ℕ => T p.1 p.2) := by
    have h := pr.forall_mem_list
    let D : List β × α × ℕ → Prop := fun p => ∀ b ∈ p.1, R b p.2
    have hD : PrimrecPred D := h
    exact compPred (p := D) (f := fun p : α × ℕ => (C p.1, p)) hD.computablePred
      ((hc.comp Computable.fst).pair Computable.id)
  have ev : ∀ a, ∃ n, T a n := by
    intro a
    obtain ⟨c,s⟩ : ∃ c : β, ∀ b, G a ∧ Q a b → b = c := by
      by_cases h : G a
      · obtain ⟨c,_,hh⟩ := he a h
        exact ⟨c,fun b hb => hu a h b c hb.2 hh⟩
      · exact ⟨default,fun _ hb => (h hb.1).elim⟩
    obtain ⟨k,hk⟩ : ∃ k, ∀ b ∈ C a, b = c ∨ B (a,b) k := by
      apply uniform_stage (fun b i j hij h => h.imp_right (mon (a,b) i j hij))
      intro b _
      by_cases h : b = c
      · exact ⟨0,.inl h⟩
      obtain ⟨i,hi⟩ := (spec (a,b)).mp (fun hb => h (s b hb))
      exact ⟨i,.inr hi⟩
    refine ⟨Nat.pair (encode c) k, ?_⟩
    simpa [T, R, candidate] using hk
  refine ⟨fun a => candidate (Nat.find (ev a)), prim_candidate.to_comp.comp
    (Computable.find (P:=T) pT ev), ?_⟩
  intro a ha
  obtain ⟨c,hc',hv⟩ := he a ha
  have hs := Nat.find_spec (ev a) c hc'
  rcases hs with h | h
  · exact Eq.mp (congrArg (Q a) h) hv
  · exact ((spec (a,c)).mpr ⟨_,h⟩ ⟨ha,hv⟩).elim
end EffectiveReflection

/- Extract -/
namespace EffectiveReflection
variable {α : Type*} [Primcodable α]

def options (n : ℕ) :=
  ((List.range (n+1)).map (fun i => (i,false))) ++
  ((List.range (n+1)).map (fun i => (i,true)))

lemma prim_options : Primrec options := by
  have hp := Primrec.list_range.comp Primrec.succ
  apply Primrec.list_append.comp
  · exact Primrec.list_map hp (Primrec.snd.pair (Primrec.const false)).to₂
  · exact Primrec.list_map hp (Primrec.snd.pair (Primrec.const true)).to₂

lemma options_mem {n i : ℕ} (h : i ≤ n) (w : Bool) : (i,w) ∈ options n := by
  cases w <;> simp [options,h]

theorem extract (G : α → Prop) (b : α → ℕ → ℤ)
    (hcoeff : ∀ a, G a → Bound (b a) ∧ b a 1 = 1)
    (hbad : REPred (fun p : α × ℕ × Bool =>
      ¬ (G p.1 ∧ 0 < p.2.1 ∧ FE p.2.1 p.2.2 (b p.1))))
    {U : α → ℕ} (hu : Computable U)
    (he : ∀ a, G a → ∃ n w, n ≤ U a ∧ 0 < n ∧ FE n w (b a)) :
    ∃ d : α → ℕ × Bool, Computable d ∧ ∀ a, G a →
      0 < (d a).1 ∧ FE (d a).1 (d a).2 (b a) := by
  refine select G (fun a p => 0 < p.1 ∧ FE p.1 p.2 (b a))
    (fun a => options (U a)) (prim_options.to_comp.comp hu) hbad ?_ ?_
  · intro a ha
    obtain ⟨n, w, hn, p, h⟩ := he a ha
    exact ⟨(n,w), options_mem hn w, p, h⟩
  · intro a ha c e hc hq
    obtain ⟨bound,h1⟩ := hcoeff a ha
    obtain ⟨en,ew⟩ := unique bound h1 hc.1 hq.1 hc.2 hq.2
    exact Prod.ext en ew
end EffectiveReflection

/- Rational -/
noncomputable section
namespace EffectiveReflection
open Filter Topology

theorem continuous_series {b : ℕ → ℤ} (h : Bound b) {x : ℝ} (hp : 0 < x) :
    ContinuousAt (series b) x := by
  obtain ⟨d,hd,hdx⟩ := exists_between hp
  let r := Real.exp (-(2 * Real.pi) * d)
  have rp : 0 < r := Real.exp_pos _
  have ro : r < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by
    have := Real.pi_pos
    linarith) hd)
  have c : ContinuousOn (series b) (Set.Ioi d) := by
    unfold series
    refine continuousOn_tsum (f:=fun n : ℕ => fun y : ℝ =>
      (b (n+1) : ℝ) * Real.exp (-(2 * Real.pi) * (n+1) * y))
      (by intro n; fun_prop) (summable_aux r rp ro) ?_
    intro k y hy
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul (norm_bound h k) ?_ (Real.exp_pos _).le (sq_nonneg _)
    dsimp only [r]
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    have hm : (d:ℝ) < y := hy
    have hk : 0 ≤ 2 * Real.pi * (k:ℝ) := by positivity
    have hy' : 0 < y := hd.trans hm
    nlinarith [mul_nonneg hk (sub_nonneg.mpr hm.le),mul_pos Real.pi_pos hy']
  exact c.continuousAt (Ioi_mem_nhds hdx)

def RefRational (N : ℕ) (w : Bool) (b : ℕ → ℤ) :=
  ∀ t : ℚ, 0 < t → series b (1 / ((N:ℝ) * t)) =
    (if w then (1 : ℝ) else -1) * N * (t:ℝ)^2 * series b t

theorem fe_rat {N : ℕ} (hN : 0 < N) {w : Bool} {b : ℕ → ℤ} (h : Bound b) :
    FE N w b ↔ RefRational N w b := by
  constructor
  · exact fun he q hq => fe_scaled hN he q (by exact_mod_cast hq)
  intro eqn
  have np : (0:ℝ) < N := by exact_mod_cast hN
  let s := if w then (1:ℝ) else -1
  have e (x : ℝ) (hx : 0 < x) :
      series b (1 / ((N:ℝ) * x)) = s * N * x^2 * series b x := by
    let r (y : ℝ) := 1/((N:ℝ)*y)
    let g (y : ℝ) := series b (r y) - s * N * y^2 * series b y
    have hr : ContinuousAt r x := by unfold r; fun_prop (disch := positivity)
    have hp : 0 < r x := by unfold r; positivity
    have hc : ContinuousAt g x :=
      ((continuous_series h hp).comp hr).sub
        ((continuousAt_const.mul (continuousAt_id.pow 2)).mul (continuous_series h hx))
    by_contra hn
    have hnz : g x ≠ 0 := sub_ne_zero.mpr hn
    obtain ⟨q,hq,hv⟩ := Rat.denseRange_cast.mem_nhds
      (show {y | 0 < y ∧ g y ≠ 0} ∈ 𝓝 x from (lt_mem_nhds hx).and (hc.eventually_ne hnz))
    exact hv (sub_eq_zero.mpr (eqn q (by exact_mod_cast hq)))
  have hp := Real.sqrt_pos.mpr np
  have a (y : ℝ) : F N b (Real.sqrt N * y) = series b y := by
    apply tsum_congr
    intro k
    unfold v
    push_cast
    congr 2
    field_simp
  intro t ht
  obtain ⟨x,hx,rfl⟩ : ∃ x : ℝ, 0 < x ∧ t = Real.sqrt N * x :=
    ⟨t / Real.sqrt N, by positivity, (mul_div_cancel₀ t hp.ne').symm⟩
  rw [show 1 / (Real.sqrt N * x) = Real.sqrt N * (1 / ((N:ℝ)*x)) by
        symm
        field_simp
        exact Real.sq_sqrt np.le,
      a, a, e x hx, mul_pow, Real.sq_sqrt np.le]
  dsimp only [s]
  ring
end EffectiveReflection
end

/- Test -/
noncomputable section
namespace EffectiveReflection
variable {α : Type*}

def fail (ap : α × ℚ × ℕ → ℚ) (a : α) (N : ℕ) (w : Bool) (t : ℚ) (k : ℕ) : Prop :=
  0 < t ∧ 1 + N*t^2 <
    |((k:ℚ)+1)*(ap (a,1/(N*t),k) - (if w then (1:ℚ) else -1)*N*t^2*ap (a,t,k))|

theorem fail_iff {b : ℕ → ℤ} (h : Bound b)
    (ap : α × ℚ × ℕ → ℚ) (a : α)
    (hs : ∀ t : ℚ, 0 < t → ∀ k : ℕ,
      |(ap (a,t,k) : ℝ) - series b (t : ℝ)| ≤ 1 / ((k:ℝ)+1))
    {N : ℕ} (hN : 0 < N) (w : Bool) :
    (∃ t k, fail ap a N w t k) ↔ ¬ FE N w b := by
  rw [fe_rat hN h]
  let s := if w then (1 : ℝ) else -1
  let z (t : ℚ) := (N:ℝ)*(t:ℝ)^2
  let y (t : ℚ) := series b (1 / ((N:ℝ)*t)) - s * N * (t:ℝ)^2 * series b t
  let d (t : ℚ) (k : ℕ) :=
    ((k:ℝ)+1)*((ap (a,1/(N*t),k) : ℝ) - s*N*(t:ℝ)^2*ap (a,t,k))
  have wt (t : ℚ) : |s * N * (t:ℝ)^2| = z t := by
    have v : |s| = 1 := by cases w <;> simp [s]
    rw [abs_mul,abs_mul,v,one_mul,abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (sq_nonneg _)]
  have bound (t : ℚ) (ht : 0 < t) (k : ℕ) : |d t k - (k+1)*y t| ≤ 1 + z t := by
    have l (u : ℚ) (hu : 0 < u) :
        |((k:ℝ)+1) * ((ap (a,u,k) : ℝ) - series b (u : ℝ))| ≤ 1 := by
      rw [abs_mul,abs_of_pos (show 0 < (k:ℝ)+1 by positivity),mul_comm]
      exact (le_div_iff₀ (by positivity)).mp (hs u hu k)
    have g := l (1/(N*t)) (by positivity)
    rw [Rat.cast_div,Rat.cast_one,Rat.cast_mul,Rat.cast_natCast] at g
    dsimp only [d,y]
    rw [show ∀ A B C D E : ℝ,
        A * (B - C*D) - A * (E - C*series b t) =
        A * (B-E) - C * (A * (D-series b t)) by intros; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul (s * N * (t:ℝ)^2),wt t]
    exact add_le_add g ((mul_le_mul_of_nonneg_left (l t ht) (by unfold z; positivity)).trans_eq
      (mul_one _))
  have step (t : ℚ) (k : ℕ) :
      fail ap a N w t k ↔ 0 < t ∧ 1 + z t < |d t k| := by
    unfold fail
    refine and_congr_right fun _ => ?_
    have eq : ∀ x y : ℚ, x < y ↔ (x:ℝ) < (y:ℝ) := by intros; exact Rat.cast_lt.symm
    rw [eq]
    simp only [z,d,s,Rat.cast_add,Rat.cast_one,Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow,
      Rat.cast_abs,Rat.cast_sub,apply_ite Rat.cast,Rat.cast_neg]
  constructor
  · rintro ⟨t,k,hk⟩ eqn
    obtain ⟨ht,hm⟩ := (step t k).mp hk
    have hy : y t = 0 := sub_eq_zero.mpr (eqn t ht)
    exact (not_lt.mpr (by simpa only [hy,mul_zero,sub_zero] using bound t ht k)) hm
  · intro hn
    unfold RefRational at hn
    push Not at hn
    obtain ⟨t,ht,hne⟩ := hn
    have p : 0 < |y t| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨k,hk⟩ := exists_nat_gt (2 * (1 + z t) / |y t|)
    refine ⟨t,k,(step t k).mpr ⟨ht,?_⟩⟩
    have le := abs_sub (d t k) (d t k - (k+1)*y t)
    rw [sub_sub_cancel, abs_mul, abs_of_pos (show 0 < (k:ℝ)+1 by positivity)] at le
    nlinarith [(div_lt_iff₀ p).mp hk, bound t ht k]
end EffectiveReflection
end

/- Quadrature -/
/- Adapted from Conjectures.CenterManuscripts.RankFiniteQuadrature, Apache-2.0.
   Import FieldSysCommon only once via FieldSystemVerification to allow
   composition with RankDirichletCoefficients. Retain the enclosure lemmas
   for rational arithmetic, exponentials and π. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace RationalMellin
open Computable FieldSysCommon
variable {X Y : Type} [Primcodable X] [Primcodable Y]

lemma findC [Inhabited Y] {p : X → Y → Prop} [DecidableRel p]
    (h : Computable₂ fun x y => decide (p x y)) (he : ∀ x, ∃ y, p x y) :
    ∃ f : X → Y, Computable f ∧ ∀ x, p x (f x) := by
  obtain ⟨f,hf,hs⟩ := FieldSysCommon.search h
  have H (x : X) : ∃ y ∈ f x, p x y := by
    obtain ⟨y,hy,hp⟩ := hs x (by obtain ⟨z,hz⟩ := he x; exact ⟨z,decide_eq_true hz⟩)
    exact ⟨y,hy,of_decide_eq_true hp⟩
  choose u hu hv using H
  exact ⟨u,hf.of_eq_tot hu,hv⟩

lemma intC : Computable (fun z : ℤ => (z:ℚ)) := by
  apply (primrec_mkRatSafe.comp (Primrec.id.pair (Primrec.const 1))).to_comp.of_eq
  intro z
  rw [mkRatSafe_eq_div (by simp)]
  simp

lemma natC : Computable (fun n : ℕ => (n:ℚ)) := by
  exact (intC.comp primrec_int_ofNat.to_comp).of_eq (by intro n; simp)

lemma numC : Computable Rat.num := by
  let p : ℚ → ℤ × ℕ → Prop := fun x u => good u ∧ mkRatSafe u = x
  have ht : PrimrecRel p :=
    (primrec_pos_coprime.comp (primrec_int_natAbs.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).and
      (Primrec.eq.comp (primrec_mkRatSafe.comp Primrec.snd) Primrec.fst)
  classical
  obtain ⟨f,hf,h⟩ := findC (p := p) ht.decide.to_comp
    (fun x => ⟨(x.num,x.den),⟨x.pos,x.reduced⟩,mkRatSafe_rat x⟩)
  apply (fst.comp hf).of_eq
  intro x
  exact (mkRatSafe_num (h x).1).symm.trans (congrArg Rat.num (h x).2)

lemma qneg : Computable (fun q : ℚ => -q) :=
  (qmul.comp (Computable.const (-1)) Computable.id).of_eq (by intro q; simp)

lemma qsub : Computable₂ ((· - ·) : ℚ → ℚ → ℚ) :=
  (qadd.comp fst (qneg.comp snd)).to₂.of_eq (by rintro ⟨a,b⟩; simp [sub_eq_add_neg])

lemma qinv : Computable (fun x : ℚ => x⁻¹) := by
  let p : ℚ → ℚ → Prop := fun x y => if x = 0 then y = 0 else x*y = 1
  have hd : DecidableRel p := fun x y => by unfold p; split <;> infer_instance
  have ht : Computable₂ fun x y => decide (p x y) := by
    apply (Computable.cond (Primrec.eq.decide.to_comp.comp fst (Computable.const 0))
      (Primrec.eq.decide.to_comp.comp snd (Computable.const 0))
      (Primrec.eq.decide.to_comp.comp (qmul.comp fst snd) (Computable.const 1))).to₂.of_eq
    rintro ⟨x,y⟩
    by_cases hx : x = 0 <;> simp [p,hx]
  obtain ⟨f,hf,h⟩ := findC (p := p) ht
    (fun x => ⟨x⁻¹,by unfold p; split <;> simp_all⟩)
  apply hf.of_eq
  intro x
  have hh := h x
  unfold p at hh
  split at hh
  · simp_all
  · exact eq_inv_of_mul_eq_one_right hh

lemma qdiv : Computable₂ ((· / ·) : ℚ → ℚ → ℚ) :=
  (qmul.comp fst (qinv.comp snd)).to₂.of_eq (by rintro ⟨a,b⟩; simp [div_eq_mul_inv])

lemma qle : Computable₂ (fun a b : ℚ => decide (a ≤ b)) := by
  have hp : Primrec (fun z : ℤ => decide (0 ≤ z)) := by
    apply (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2))
      (Primrec.const 0)).of_eq
    intro z
    cases z with
    | ofNat n => simp [int_encode_natCast]
    | negSucc n => simp [int_encode_negSucc, Nat.add_mod]
  apply (hp.to_comp.comp (numC.comp (qsub.comp snd fst))).to₂.of_eq
  rintro ⟨a,b⟩
  simp [Rat.num_nonneg]

lemma qmax : Computable₂ (fun x y : ℚ => max x y) :=
  (Computable.cond (qle.comp fst snd) snd fst).to₂.of_eq
    (by rintro ⟨a,b⟩;rcases le_total a b with h|h
        · simp [h]
        · by_cases he : a = b
          · simp [he]
          · simp [max_eq_left h,not_le.mpr (lt_of_le_of_ne h (Ne.symm he))])

lemma qpow : Computable₂ (fun x : ℚ => fun n : ℕ => x^n) := by
  have h := Computable.nat_rec (α := ℚ × ℕ) (g := fun _ => (1:ℚ)) snd (Computable.const 1)
    (h := fun a (z : ℕ × ℚ) => z.2 * a.1)
    (qmul.comp (snd.comp snd) (fst.comp fst)).to₂
  apply h.to₂.of_eq
  rintro ⟨a,n⟩
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ,ih]

lemma sumC {D : X → ℕ} (hD : Computable D) {f : X × ℕ → ℚ} (hf : Computable f) :
    Computable fun x => ∑ i ∈ Finset.range (D x), f (x,i) := by
  have h := Computable.nat_rec hD (Computable.const (0:ℚ))
    (h := fun x (z : ℕ × ℚ) => z.2 + f (x,z.1))
    (qadd.comp (snd.comp snd) (hf.comp (fst.pair (fst.comp snd)))).to₂
  apply h.of_eq
  intro x
  induction D x with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ,ih]

def Eff (f : X → ℝ) : Prop :=
  ∃ l u : X × ℕ → ℚ, Computable l ∧ Computable u ∧ ∀ x : X,
    (∀ n : ℕ, 0 ≤ (l (x,n):ℝ) ∧ (l (x,n):ℝ) ≤ f x ∧ f x ≤ (u (x,n):ℝ)) ∧
    Tendsto (fun n => (l (x,n):ℝ)) atTop (𝓝 (f x)) ∧
    Tendsto (fun n => (u (x,n):ℝ)) atTop (𝓝 (f x))

namespace Eff
variable {f g : X → ℝ}

lemma nn (h : Eff f) (x : X) : 0 ≤ f x := by
  obtain ⟨l,u,_,_,H⟩ := h
  exact ((H x).1 0).1.trans ((H x).1 0).2.1

lemma comp {y : Y → X} (h : Eff f) (hy : Computable y) : Eff (fun a => f (y a)) := by
  obtain ⟨l,u,cl,cu,H⟩ := h
  exact ⟨_,_,cl.comp ((hy.comp fst).pair snd),cu.comp ((hy.comp fst).pair snd),fun a => H (y a)⟩

lemma rat {v : X → ℚ} (hc : Computable v) (h : ∀ x, 0 ≤ v x) : Eff (fun x => (v x:ℝ)) := by
  exact ⟨_,_,hc.comp fst,hc.comp fst,fun x =>
    ⟨fun _ => ⟨by exact_mod_cast (h x),le_rfl,le_rfl⟩,tendsto_const_nhds,tendsto_const_nhds⟩⟩

lemma nat {v : X → ℕ} (hc : Computable v) : Eff (fun x => (v x:ℝ)) := by
  simpa using rat (natC.comp hc) (by intro x; positivity)

lemma one : Eff (fun _ : X => (1:ℝ)) := by
  simpa using nat (Computable.const (α := X) 1)

lemma add (h : Eff f) (k : Eff g) : Eff (fun x => f x + g x) := by
  obtain ⟨l,u,cl,cu,H⟩ := h
  obtain ⟨r,v,cr,cv,G⟩ := k
  refine ⟨_,_,qadd.comp cl cr, qadd.comp cu cv, fun x => ?_⟩
  simp only [Rat.cast_add]
  refine ⟨fun n => ?_,(H x).2.1.add (G x).2.1,(H x).2.2.add (G x).2.2⟩
  obtain ⟨ha,hb,hc⟩ := (H x).1 n
  obtain ⟨hd,he,hf⟩ := (G x).1 n
  exact ⟨add_nonneg ha hd,add_le_add hb he,add_le_add hc hf⟩

lemma mul (h : Eff f) (k : Eff g) : Eff (fun x => f x * g x) := by
  obtain ⟨l,u,cl,cu,H⟩ := h
  obtain ⟨r,v,cr,cv,G⟩ := k
  refine ⟨_,_,qmul.comp cl cr, qmul.comp cu cv, fun x => ?_⟩
  simp only [Rat.cast_mul]
  refine ⟨fun n => ?_,(H x).2.1.mul (G x).2.1,(H x).2.2.mul (G x).2.2⟩
  obtain ⟨ha,hb,hc⟩ := (H x).1 n
  obtain ⟨hd,he,hf⟩ := (G x).1 n
  exact ⟨mul_nonneg ha hd,mul_le_mul hb he hd (ha.trans hb),
    mul_le_mul hc hf (hd.trans he) (ha.trans (hb.trans hc))⟩

lemma pow {j : X → ℕ} (h : Eff f) (hj : Computable j) : Eff (fun x => f x ^ j x) := by
  obtain ⟨l,u,cl,cu,H⟩ := h
  refine ⟨_,_,qpow.comp cl (hj.comp fst),qpow.comp cu (hj.comp fst),fun x => ?_⟩
  simp only [Rat.cast_pow]
  refine ⟨fun n => ?_,(H x).2.1.pow _,(H x).2.2.pow _⟩
  obtain ⟨ha,hb,hc⟩ := (H x).1 n
  exact ⟨pow_nonneg ha _,pow_le_pow_left₀ ha hb _,pow_le_pow_left₀ (ha.trans hb) hc _⟩

lemma sum {D : X → ℕ} (hD : Computable D) {F : X × ℕ → ℝ} (h : Eff F) :
    Eff (fun x => ∑ i ∈ Finset.range (D x), F (x,i)) := by
  obtain ⟨l,u,cl,cu,H⟩ := h
  have sh : Computable (fun w : (X × ℕ) × ℕ => ((w.1.1,w.2),w.1.2)) :=
    ((fst.comp fst).pair snd).pair (snd.comp fst)
  refine ⟨_,_,sumC (hD.comp fst) (cl.comp sh),sumC (hD.comp fst) (cu.comp sh),fun x => ?_⟩
  simp only [Rat.cast_sum]
  refine ⟨fun n => ?_,tendsto_finsetSum _ (fun i _ => (H (x,i)).2.1),
    tendsto_finsetSum _ (fun i _ => (H (x,i)).2.2)⟩
  exact ⟨Finset.sum_nonneg (fun i _ => ((H (x,i)).1 n).1),
    Finset.sum_le_sum (fun i _ => ((H (x,i)).1 n).2.1),
    Finset.sum_le_sum (fun i _ => ((H (x,i)).1 n).2.2)⟩

/-- The witnesses may encode several precision choices. -/
lemma searchWidth {D : Type} [Primcodable D] [Inhabited D] {lo hi : X × D → ℚ}
    (cl : Computable lo) (cu : Computable hi)
    (gap : ∀ x : X, ∀ e : ℝ, 0 < e → ∃ k, (hi (x,k):ℝ) - (lo (x,k):ℝ) < e)
    {a : X × ℕ → ℚ} (ca : Computable a) (pa : ∀ w, 0 < a w) :
    ∃ s : X × ℕ → D, Computable s ∧ ∀ w,
      (hi (w.1,s w):ℝ) - (lo (w.1,s w):ℝ) ≤ (a w:ℝ) := by
  let test := fun w : X × ℕ => fun k => hi (w.1,k) - lo (w.1,k) ≤ a w
  have cp : Computable₂ (fun w k => decide (test w k)) :=
    (qle.comp (qsub.comp (cu.comp ((fst.comp fst).pair snd)) (cl.comp ((fst.comp fst).pair snd)))
      (ca.comp fst)).to₂
  have he (w : X × ℕ) : ∃ k, test w k := by
    obtain ⟨k,hk⟩ := gap w.1 _ (show 0 < (a w:ℝ) by exact_mod_cast pa w)
    exact ⟨k,by unfold test; exact_mod_cast hk.le⟩
  obtain ⟨s,cs,hs⟩ := findC (p := test) cp he
  exact ⟨s,cs,fun w => by have hw := hs w; unfold test at hw; exact_mod_cast hw⟩

lemma ofGap {D : Type} [Primcodable D] [Inhabited D] {lo hi : X × D → ℚ}
    (cl : Computable lo) (cu : Computable hi)
    (bound : ∀ x k, 0 ≤ (lo (x,k):ℝ) ∧ (lo (x,k):ℝ) ≤ f x ∧ f x ≤ (hi (x,k):ℝ))
    (gap : ∀ x : X, ∀ e : ℝ, 0 < e → ∃ k, (hi (x,k):ℝ) - (lo (x,k):ℝ) < e) :
    Eff f := by
  have ca : Computable (fun w : X × ℕ => (1:ℚ) / (w.2+1)) :=
    qdiv.comp (Computable.const 1) (qadd.comp (natC.comp snd) (Computable.const 1))
  obtain ⟨s,cs,hs⟩ := searchWidth cl cu gap ca (fun w => by positivity)
  have c : Computable (fun w : X × ℕ => (w.1, s w)) := fst.pair cs
  refine ⟨_,_,cl.comp c,cu.comp c,fun x => ⟨fun n => bound x _,?_⟩⟩
  have hw (n : ℕ) : (hi (x,s (x,n)):ℝ) - (lo (x,s (x,n)):ℝ) ≤ 1 / ((n:ℝ)+1) := by
    simpa using hs (x,n)
  have tl : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have tf : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x)) := tendsto_const_nhds
  constructor
  · have t := tf.sub tl
    rw [sub_zero] at t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le t tf ?_ (fun n => (bound x _).2.1)
    intro n
    dsimp
    linarith [(bound x (s (x,n))).2.2,hw n]
  · have t := tf.add tl
    rw [add_zero] at t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tf t (fun n => (bound x _).2.2) ?_
    intro n
    dsimp
    linarith [(bound x (s (x,n))).2.1,hw n]

lemma squeeze {L U : X × ℕ → ℝ} (cL : Eff L) (cU : Eff U)
    (bound : ∀ x k, L (x,k) ≤ f x ∧ f x ≤ U (x,k))
    (gap : ∀ x, Tendsto (fun k => U (x,k) - L (x,k)) atTop (𝓝 0)) :
    Eff f := by
  obtain ⟨l,_,cl,_,H⟩ := cL
  obtain ⟨_,u,_,cu,G⟩ := cU
  have c : Computable (fun w : X × ℕ × ℕ => ((w.1,w.2.1),w.2.2)) :=
    (fst.pair (fst.comp snd)).pair (snd.comp snd)
  apply ofGap (cl.comp c) (cu.comp c)
  · rintro x ⟨k,n⟩
    exact ⟨((H (x,k)).1 n).1,((H (x,k)).1 n).2.1.trans (bound x k).1,
      (bound x k).2.trans ((G (x,k)).1 n).2.2⟩
  · intro x e he
    obtain ⟨k,hk⟩ := ((gap x).eventually_lt_const he).exists
    obtain ⟨n,hn⟩ := (((G (x,k)).2.2.sub (H (x,k)).2.1).eventually_lt_const hk).exists
    exact ⟨(k,n),hn⟩

lemma expQ {q : X → ℚ} (cq : Computable q) (hq : ∀ x, 0 ≤ q x) :
    Eff (fun x => Real.exp (-(q x:ℝ))) := by
  let d (w : X × ℕ) := (↑(w.2+1:ℕ):ℚ)
  let a (w : X × ℕ) := q w.1 / d w
  let l (w : X × ℕ) := (max 0 (1-a w))^(w.2+1)
  let u (w : X × ℕ) := ((1+a w)^(w.2+1))⁻¹
  have cs : Computable (fun w : X × ℕ => w.2+1) := Primrec.succ.to_comp.comp snd
  have ca : Computable a := qdiv.comp (cq.comp fst) (natC.comp cs)
  have cl : Computable l := qpow.comp (qmax.comp (Computable.const 0)
    (qsub.comp (Computable.const 1) ca)) cs
  have cu : Computable u :=
    qinv.comp (qpow.comp (qadd.comp (Computable.const 1) ca) cs)
  refine ⟨l,u,cl,cu,fun x => ?_⟩
  have hx : 0 ≤ (q x:ℝ) := by exact_mod_cast hq x
  refine ⟨fun n => ?_,?_,?_⟩
  · unfold l u a d
    simp only [Rat.cast_pow,Rat.cast_max,Rat.cast_zero,Rat.cast_one,Rat.cast_add,Rat.cast_sub,
      Rat.cast_inv,Rat.cast_div,Rat.cast_natCast]
    have h0 : (0:ℝ) < ↑(n+1:ℕ) := by positivity
    refine ⟨by positivity,?_,?_⟩
    · have h : max 0 (1 - (q x:ℝ) / ↑(n+1:ℕ)) ≤ Real.exp (-(q x:ℝ) / ↑(n+1:ℕ)) :=
        max_le (Real.exp_pos _).le (by rw [sub_eq_add_neg,← neg_div,add_comm]; exact Real.add_one_le_exp _)
      apply (pow_le_pow_left₀ (le_max_left _ _) h (n+1)).trans
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ h0.ne']
    · rw [Real.exp_neg]
      rw [← one_div, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have h := Real.add_one_le_exp ((q x:ℝ) / ↑(n+1:ℕ))
      rw [add_comm] at h
      apply (pow_le_pow_left₀ (by positivity) h (n+1)).trans
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ h0.ne']
  · have t := (Real.tendsto_one_add_div_pow_exp (-(q x:ℝ))).comp (tendsto_add_atTop_nat 1)
    apply t.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (q x:ℝ)] with n hn
    dsimp [l,a,d]
    simp only [Rat.cast_pow,Rat.cast_max,Rat.cast_zero,Rat.cast_one,
      Rat.cast_div,Rat.cast_natCast,Rat.cast_add,Rat.cast_neg,neg_div,sub_eq_add_neg]
    rw [max_eq_right (by rw [← sub_eq_add_neg]; exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by push_cast; linarith)))]
  · have t := (Real.tendsto_one_add_div_pow_exp (q x:ℝ)).comp (tendsto_add_atTop_nat 1)
    change Tendsto _ _ (𝓝 (Real.exp (-(q x:ℝ))))
    rw [Real.exp_neg]
    simpa [u,a,d,Function.comp_def] using t.inv₀ (Real.exp_pos _).ne'

lemma expNeg (h : Eff f) : Eff (fun x => Real.exp (-f x)) := by
  obtain ⟨l,u,cl,cu,H⟩ := h
  have hl (w : X × ℕ) : 0 ≤ l w := by exact_mod_cast ((H w.1).1 w.2).1
  have hu (w : X × ℕ) : 0 ≤ u w := by
    obtain ⟨h1,h2,h3⟩ := (H w.1).1 w.2
    exact_mod_cast h1.trans (h2.trans h3)
  apply squeeze (expQ cu hu) (expQ cl hl)
  · intro x k
    exact ⟨Real.exp_le_exp.mpr (neg_le_neg ((H x).1 k).2.2),
      Real.exp_le_exp.mpr (neg_le_neg ((H x).1 k).2.1)⟩
  · intro x
    simpa only [sub_self] using (H x).2.1.neg.rexp.sub (H x).2.2.neg.rexp

/-- Product of an increasing and a decreasing factor. The difference
of the two rectangle sums is bounded using two telescoping sums. -/
lemma rectangles (f g : ℝ → ℝ)
    (hf : MonotoneOn f (Set.Ici 0)) (hg : AntitoneOn g (Set.Ici 0))
    (pf : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t) (pg : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t)
    (hc : ContinuousOn (fun t => f t * g t) (Set.Ici 0))
    (n : ℕ) (a : ℕ → ℝ) (d b : ℝ) (hd : 0 ≤ d)
    (h₀ : a 0 = 0) (hn : a n = b) (ha : ∀ i, a (i+1) = a i + d) :
    let l := d * ∑ i ∈ Finset.range n, f (a i) * g (a (i+1))
    let u := d * ∑ i ∈ Finset.range n, f (a (i+1)) * g (a i)
    (l ≤ (∫ t in (0:ℝ)..b, f t * g t) ∧ (∫ t in (0:ℝ)..b, f t * g t) ≤ u) ∧
      u-l ≤ d * (2 * f b * g 0) := by
  intro l u
  have am : Monotone a := monotone_nat_of_le_succ (fun i => by rw [ha]; linarith)
  have ap (i) : 0 ≤ a i := h₀.symm.trans_le (am (Nat.zero_le i))
  have ai (i) := am (Nat.le_succ i)
  have it (i : ℕ) : IntervalIntegrable (fun t => f t * g t) volume (a i) (a (i+1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (ai i)]
    exact hc.mono fun t h => (ap i).trans h.1
  have eq := intervalIntegral.sum_integral_adjacent_intervals (n := n) (a := a) (fun i _ => it i)
  rw [h₀,hn] at eq
  constructor
  · rw [← eq]
    unfold l u
    rw [Finset.mul_sum,Finset.mul_sum]
    constructor
    · apply Finset.sum_le_sum
      intro i _
      have h := intervalIntegral.integral_mono_on (ai i)
        (intervalIntegrable_const (c := f (a i) * g (a (i+1)))) (it i) (by
          intro t ht
          have pt : 0 ≤ t := (ap i).trans ht.1
          exact mul_le_mul (hf (ap i) pt ht.1) (hg pt (ap _) ht.2) (pg _ (ap _)) (pf _ pt))
      rw [intervalIntegral.integral_const,smul_eq_mul, show a (i+1)-a i = d by rw [ha];ring] at h
      exact h
    · apply Finset.sum_le_sum
      intro i _
      have h := intervalIntegral.integral_mono_on (ai i) (it i)
        (intervalIntegrable_const (c := f (a (i+1)) * g (a i))) (by
          intro t ht
          have pt : 0 ≤ t := (ap i).trans ht.1
          exact mul_le_mul (hf pt (ap _) ht.2) (hg (ap i) pt ht.1) (pg _ pt) (pf _ (ap _)))
      rw [intervalIntegral.integral_const,smul_eq_mul, show a (i+1)-a i = d by rw [ha];ring] at h
      exact h
  · unfold l u
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    apply mul_le_mul_of_nonneg_left _ hd
    calc
      _ ≤ ∑ i ∈ Finset.range n, (g 0 * (f (a (i+1)) - f (a i)) +
            f b * (g (a i)-g (a (i+1)))) := by
        apply Finset.sum_le_sum
        intro i hi
        have le := am (Finset.mem_range.mp hi).le
        rw [hn] at le
        have hg0 : g (a i) ≤ g 0 := hg (Set.mem_Ici.mpr le_rfl) (ap i) (ap i)
        have hfb : f (a i) ≤ f b := hf (ap i) ((ap i).trans le) le
        have h1 := mul_le_mul_of_nonneg_right hg0 (sub_nonneg.mpr (hf (ap i) (ap _) (ai i)))
        have h2 := mul_le_mul_of_nonneg_right hfb (sub_nonneg.mpr (hg (ap i) (ap _) (ai i)))
        linarith
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_range_sub (fun i => f (a i)),Finset.sum_range_sub' (fun i => g (a i)),hn,h₀]
        have hb : 0 ≤ b := hn ▸ ap n
        linarith [mul_nonneg (pg _ le_rfl) (pf _ le_rfl),mul_nonneg (pf _ hb) (pg _ hb)]

lemma integrate {b : X → ℚ} (cb : Computable b) (hb : ∀ x, 0 ≤ b x)
    {F G : X → ℝ → ℝ}
    (cF : Eff (fun w : X × ℚ => F w.1 (max 0 (w.2:ℝ))))
    (cG : Eff (fun w : X × ℚ => G w.1 (max 0 (w.2:ℝ))))
    (hf : ∀ x, MonotoneOn (F x) (Set.Ici 0)) (hg : ∀ x, AntitoneOn (G x) (Set.Ici 0))
    (pf : ∀ x t, 0 ≤ t → 0 ≤ F x t) (pg : ∀ x t, 0 ≤ t → 0 ≤ G x t)
    (hc : ∀ x, ContinuousOn (fun t => F x t * G x t) (Set.Ici 0)) :
    Eff (fun x => ∫ t in (0:ℝ)..(b x:ℝ), F x t * G x t) := by
  let D := fun w : X × ℕ => w.2+1
  let d := fun w : X × ℕ => b w.1 / (D w:ℚ)
  let a := fun w : X × ℕ => fun i : ℕ => (i:ℚ) * d w
  have cD : Computable D := Primrec.succ.to_comp.comp snd
  have cd : Computable d := qdiv.comp (cb.comp fst) (natC.comp cD)
  have pd (w) : 0 ≤ d w := div_nonneg (hb _) (by positivity)
  have ca {i : (X × ℕ) × ℕ → ℕ} (ci : Computable i) :
      Computable (fun z => (z.1.1,a z.1 (i z))) :=
    (fst.comp fst).pair (qmul.comp (natC.comp ci) (cd.comp fst))
  have atp (i : (X × ℕ) × ℕ → ℕ) (z) :
      max 0 (a z.1 (i z):ℝ) = (a z.1 (i z):ℝ) := by
    apply max_eq_right
    exact_mod_cast mul_nonneg (Nat.cast_nonneg (i z) (α := ℚ)) (pd z.1)
  have ef {i : (X × ℕ) × ℕ → ℕ} (hi : Computable i) :
      Eff (fun z => F z.1.1 (a z.1 (i z):ℝ)) := by
    simpa only [atp i] using cF.comp (ca hi)
  have eg {i : (X × ℕ) × ℕ → ℕ} (hi : Computable i) :
      Eff (fun z => G z.1.1 (a z.1 (i z):ℝ)) := by
    simpa only [atp i] using cG.comp (ca hi)
  have ci : Computable (fun z : (X × ℕ) × ℕ => z.2+1) := Primrec.succ.to_comp.comp snd
  let L := fun w : X × ℕ => (d w:ℝ) * ∑ i ∈ Finset.range (D w),
    F w.1 (a w i:ℝ) * G w.1 (a w (i+1):ℝ)
  let U := fun w : X × ℕ => (d w:ℝ) * ∑ i ∈ Finset.range (D w),
    F w.1 (a w (i+1):ℝ) * G w.1 (a w i:ℝ)
  have cl : Eff L := (rat cd pd).mul (sum cD ((ef snd).mul (eg ci)))
  have cu : Eff U := (rat cd pd).mul (sum cD ((ef ci).mul (eg snd)))
  have bound (x : X) (k : ℕ) :
      (L (x,k) ≤ (∫ t in (0:ℝ)..(b x:ℝ), F x t * G x t) ∧
        (∫ t in (0:ℝ)..(b x:ℝ), F x t * G x t) ≤ U (x,k)) ∧
        U (x,k) - L (x,k) ≤ (d (x,k):ℝ) * (2 * F x (b x:ℝ) * G x 0) := by
    apply rectangles _ _ (hf x) (hg x) (pf x) (pg x) (hc x) (D (x,k))
      (fun i => (a (x,k) i:ℝ)) (d (x,k):ℝ) (b x:ℝ) (by exact_mod_cast pd (x,k))
    · simp [a]
    · simp [a,d,D]; exact mul_div_cancel₀ _ (by positivity)
    · intro i; simp [a,add_mul]
  apply squeeze cl cu (fun x k => (bound x k).1)
  intro x
  have td : Tendsto (fun k => (d (x,k):ℝ)) atTop (𝓝 0) := by
    simpa [d,D,div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b x:ℝ)
  have te := td.mul_const (2 * F x (b x:ℝ) * G x 0)
  rw [zero_mul] at te
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds te
    (fun k => sub_nonneg.mpr ((bound x k).1.1.trans (bound x k).1.2)) (fun k => (bound x k).2)

lemma pi : Eff (fun _ : X => Real.pi) := by
  let r := fun z : X × ℚ => max 0 z.2
  have cr : Computable r := qmax.comp (Computable.const _) snd
  have cg : Eff fun z : X × ℚ => 1 / (1 + (max 0 (z.2:ℝ))^2) := by
    have c : Computable (fun z => (1:ℚ) / (1 + r z^2)) :=
      qdiv.comp (Computable.const 1)
        (qadd.comp (Computable.const 1) (qpow.comp cr (Computable.const 2)))
    simpa [r] using rat c (fun z => by positivity)
  have h := integrate (X := X) (b := fun _ => 1) (Computable.const _) (fun _ => by norm_num)
    (F := fun _ _ => 1) (G := fun _ t => 1 / (1+t^2)) one cg
    (fun _ _ _ _ _ _ => le_rfl) (by
      intro x a ha b hb hab
      exact one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl (pow_le_pow_left₀ ha hab 2)))
    (fun _ _ _ => by norm_num) (fun _ _ _ => by positivity)
    (by
      intro x
      simp only [one_mul]
      exact (continuous_const.div (continuous_const.add (continuous_id.pow 2))
        (fun t => by change 1 + t^2 ≠ (0:ℝ); positivity)).continuousOn)
  have h4 : Eff (fun _ : X => (4:ℝ)) := by simpa using nat (Computable.const (α := X) 4)
  convert h4.mul h using 1
  ext x
  simp only [one_mul,Rat.cast_one,integral_one_div_one_add_sq,Real.arctan_one,Real.arctan_zero]
  ring

end Eff

/-- Signed output. The positive and negative accumulators need not
be small, only the common rational enclosure has to be narrow. -/
lemma approximate {f g : X → ℝ} (hf : Eff f) (hg : Eff g) :
    ∃ Q : X × ℕ → ℚ, Computable Q ∧
      ∀ x s, |(Q (x,s):ℝ) - (f x - g x)| ≤ (1/2:ℝ)^s := by
  obtain ⟨l,u,cl,cu,H⟩ := hf
  obtain ⟨r,v,cr,cv,G⟩ := hg
  let lo := fun z => l z - v z
  let hi := fun z => u z - r z
  have gap (x : X) (e : ℝ) (he : 0 < e) : ∃ k, (hi (x,k):ℝ) - (lo (x,k):ℝ) < e := by
    have t := ((H x).2.2.sub (G x).2.1).sub ((H x).2.1.sub (G x).2.2)
    rw [sub_self] at t
    simpa only [lo,hi,Rat.cast_sub] using (t.eventually_lt_const he).exists
  have ca : Computable (fun z : X × ℕ => (1/2:ℚ)^z.2) := qpow.comp (Computable.const _) snd
  obtain ⟨s,cs,hs⟩ := Eff.searchWidth (lo := lo) (hi := hi)
    (qsub.comp cl cv) (qsub.comp cu cr) gap ca (fun _ => by positivity)
  refine ⟨_,(qsub.comp cl cv).comp (fst.pair cs),fun x k => ?_⟩
  have hw := hs (x,k)
  simp only [lo,hi,Rat.cast_sub,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hw ⊢
  obtain ⟨_,h₁,h₂⟩ := (H x).1 (s (x,k))
  obtain ⟨_,h₃,h₄⟩ := (G x).1 (s (x,k))
  rw [abs_of_nonpos (by linarith)]
  linarith

end RationalMellin
end

/- Detect -/
namespace EffectiveReflection
open FieldSysCommon Computable
variable {α β : Type} [Primcodable α] [Primcodable β]

theorem orPred {P Q : α → Prop} (p : ComputablePred P) (q : ComputablePred Q) :
    ComputablePred (fun x => P x ∨ Q x) := by
  classical
  apply Computable.computablePred
  refine (p.decide.cond (const true) q.decide).of_eq ?_
  intro x; by_cases h : P x <;> simp [h]

theorem andPred {P Q : α → Prop} (p : ComputablePred P) (q : ComputablePred Q) :
    ComputablePred (fun x => P x ∧ Q x) := by
  classical
  apply Computable.computablePred
  refine (p.decide.cond q.decide (const false)).of_eq ?_
  intro x; by_cases h : P x <;> simp [h]

theorem equalPred {f g : α → β} (p : Computable f) (q : Computable g) :
    ComputablePred (fun x => f x = g x) :=
  compPred (p:=fun t : β × β => t.1 = t.2) (PrimrecPred.computablePred Primrec.eq) (p.pair q)

theorem existsRE [Inhabited β] {P : α → β → Prop}
    (h : ComputablePred (fun p : α × β => P p.1 p.2)) :
    REPred (fun a => ∃ b, P a b) := by
  classical
  let d (n : ℕ) := (Encodable.decode (α := β) n).getD default
  have hd : Computable d := (Primrec.option_getD_default.comp Primrec.decode).to_comp
  have c : Computable₂ (fun a n => decide (P a (d n))) :=
    (compPred h (fst.pair (hd.comp snd))).decide
  apply (Partrec.rfind c.partrec₂).dom_re.of_eq
  intro a
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨n,m,_⟩
    exact ⟨d n,of_decide_eq_true (Part.mem_some_iff.mp m).symm⟩
  · rintro ⟨b,hb⟩
    exact ⟨Encodable.encode b,by simp [d,hb],fun {_} _ => Part.some_dom _⟩

open RationalMellin

theorem lessPred {f g : α → ℚ} (hf : Computable f) (hg : Computable g) :
    ComputablePred (fun x => f x < g x) := by
  have h : ComputablePred (fun x => g x ≤ f x) := (qle.comp hg hf).computablePred
  exact h.not.of_eq fun _ => not_le

theorem failC (ap : α × ℚ × ℕ → ℚ) (hc : Computable ap)
    {x : β → α} {n k : β → ℕ} {t : β → ℚ} {w : β → Bool}
    (hx : Computable x) (hn : Computable n) (hw : Computable w)
    (ht : Computable t) (hk : Computable k) :
    ComputablePred (fun p => fail ap (x p) (n p) (w p) (t p) (k p)) := by
  have s : Computable (fun p => if w p then (1:ℚ) else -1) :=
    (hw.cond (const 1) (const (-1))).of_eq fun _ => Bool.cond_eq_ite ..
  have u := qdiv.comp (const 1) (qmul.comp (natC.comp hn) ht)
  have sq := qpow.comp ht (const 2)
  have d := qmul.comp (qadd.comp (natC.comp hk) (const 1))
    (qsub.comp (hc.comp (hx.pair (u.pair hk)))
       (qmul.comp (qmul.comp (qmul.comp s (natC.comp hn)) sq)
         (hc.comp (hx.pair (ht.pair hk)))))
  have m := qadd.comp (const 1) (qmul.comp (natC.comp hn) sq)
  exact andPred (lessPred (const 0) ht)
    ((orPred (lessPred m d) (lessPred m (qneg.comp d))).of_eq (fun _ => lt_abs.symm))

theorem invalidRE (G : α → Prop) (hg : ComputablePred G) (b : α → ℕ → ℤ)
    (hb : ∀ a, G a → Bound (b a))
    (ap : α × ℚ × ℕ → ℚ) (hc : Computable ap)
    (hs : ∀ a, G a → ∀ t : ℚ, 0 < t → ∀ k : ℕ,
      |(ap (a,t,k) : ℝ) - series (b a) (t : ℝ)| ≤ 1 / ((k:ℝ)+1)) :
    REPred (fun p : α × ℕ × Bool =>
      ¬ (G p.1 ∧ 0 < p.2.1 ∧ FE p.2.1 p.2.2 (b p.1))) := by
  let P (p : α × ℕ × Bool) (q : ℚ × ℕ) :=
    ¬G p.1 ∨ p.2.1 = 0 ∨ fail ap p.1 p.2.1 p.2.2 q.1 q.2
  have c : ComputablePred (fun z : (α × ℕ × Bool) × ℚ × ℕ => P z.1 z.2) :=
    orPred (compPred (p:=fun a=>¬G a) hg.not (fst.comp fst))
      (orPred (equalPred (fst.comp (snd.comp fst)) (const 0))
        (failC ap hc (fst.comp fst) (fst.comp (snd.comp fst))
          (snd.comp (snd.comp fst)) (fst.comp snd) (snd.comp snd)))
  refine (existsRE (P := P) c).of_eq ?_
  intro p
  by_cases ha : G p.1
  · by_cases h : p.2.1 = 0
    · simp [P,h]
    · have hN := Nat.pos_of_ne_zero h
      simp only [P,ha,h,hN,not_true_eq_false,false_or,true_and]
      rw [← fail_iff (hb _ ha) ap _ (hs _ ha) hN p.2.2]
      exact ⟨fun ⟨q,s⟩ => ⟨q.1,q.2,s⟩,fun ⟨t,k,s⟩ => ⟨(t,k),s⟩⟩
  · simp [P,ha]

theorem effective (G : α → Prop) (hg : ComputablePred G) (b : α → ℕ → ℤ)
    (hb : ∀ a, G a → Bound (b a) ∧ b a 1 = 1)
    (ap : α × ℚ × ℕ → ℚ) (hc : Computable ap)
    (hs : ∀ a, G a → ∀ t : ℚ, 0 < t → ∀ k : ℕ,
      |(ap (a,t,k) : ℝ) - series (b a) (t : ℝ)| ≤ 1 / ((k:ℝ)+1))
    {U : α → ℕ} (hu : Computable U)
    (he : ∀ a, G a → ∃ n w, n ≤ U a ∧ 0 < n ∧ FE n w (b a)) :
    ∃ d : α → ℕ × Bool, Computable d ∧ ∀ a, G a →
      0 < (d a).1 ∧ FE (d a).1 (d a).2 (b a) :=
  extract G b hb (invalidRE G hg b (fun a ha => (hb a ha).1) ap hc hs) hu he
end EffectiveReflection

/- Analytic -/
/- Based on Goldbach Bsd.LfunctionRational and Bsd.EulerProductRational, and
   openai/math revision 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
   Additions: identify coefficients by analytic uniqueness, pass to positive
   real rays, and bound the prime support of the modular level. -/

namespace EffectiveReflection
noncomputable section
open Filter
open OAI.NumberTheory.RankCircuits.XL.Classic
open OAI.NumberTheory.Transcendence.MixedTate.Modular (fricke)

theorem agree {A : Atlas} {g : ℕ → ℂ}
    (h : (fun x : ℝ => LSeries A.tune x) =ᶠ[atTop] fun x => LSeries g x)
    {n : ℕ} (hn : n ≠ 0) : A.tune n = g n := by
  have hs : LSeriesSummable A.tune 2 := A.tune_summable (by norm_num)
  have ht := hs.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have hg : LSeries.abscissaOfAbsConv g < ⊤ := by
    by_contra! he
    rw [top_le_iff] at he
    have hz : (fun x : ℝ => LSeries A.tune x) =ᶠ[atTop] 0 := by
      rw [LSeries_eq_zero_of_abscissaOfAbsConv_eq_top he] at h
      exact h
    have h1 := (LSeries_eventually_eq_zero_iff'.mp hz).resolve_right ht.ne 1 one_ne_zero
    simp [Atlas.tune] at h1
  exact LSeries.eq_of_LSeries_eventually_eq ht hg h hn

theorem ray_eq {A : Atlas} {g : UpperHalfPlane → ℂ} (hs : Score g A.tune)
    {b : ℕ → ℤ} (hb : ∀ n, n ≠ 0 → A.tune n = (b n : ℂ))
    {N : ℕ} (hn : 0 < N) {x : ℝ} (hx : 0 < x) :
    (F N b x : ℂ) = g (Cadence.ray (Real.sqrt N) x) := by
  let t := 2 * Real.pi / Real.sqrt N * x
  have ht : 0 < t := by unfold t; positivity
  have e : Cadence.ray (2 * Real.pi) t = Cadence.ray (Real.sqrt N) x := by
    unfold Cadence.ray t
    rw [show 2 * Real.pi / Real.sqrt N * x / (2 * Real.pi) = x / Real.sqrt N by field_simp]
  have h := Cadence.score_ray hs ht
  rw [e] at h
  have h' : HasSum (fun n : ℕ => A.tune (n+1) * Real.exp (-((n+1 : ℕ) : ℝ) * t))
      (g (Cadence.ray (Real.sqrt N) x)) := by
    apply (hasSum_nat_add_iff (f := fun n : ℕ => A.tune n * Real.exp (-(n : ℝ) * t)) 1).mpr
    simpa using h
  unfold F
  rw [Complex.ofReal_tsum, ← h'.tsum_eq]
  apply tsum_congr
  intro n
  rw [hb (n+1) (by omega), Complex.ofReal_mul, Complex.ofReal_intCast, v]
  unfold t
  congr 3
  ring

theorem fe_at {A : Atlas} {N : ℕ} (hn : A.StrongAt N)
    {b : ℕ → ℤ} (hb : ∀ n, n ≠ 0 → A.tune n = (b n : ℂ)) : ∃ w, FE N w b := by
  let : NeZero N := ⟨hn.pos.ne'⟩
  obtain ⟨f, hs, he⟩ := hn.cusp
  change Score f A.tune at hs
  obtain ⟨w, hw⟩ : ∃ w : Bool,
      fricke N f = -(if w then (1 : ℂ) else -1) • (f : UpperHalfPlane → ℂ) := by
    rcases he with he | he
    · exact ⟨false, by simpa using he⟩
    · exact ⟨true, by simpa using he⟩
  refine ⟨w, fun t ht => ?_⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow,
      ray_eq hs hb hn.pos ht, ray_eq hs hb hn.pos (one_div_pos.mpr ht),
      Cadence.ray_invert hw t ht, Real.rpow_two, Complex.ofReal_pow, smul_eq_mul]
  cases w <;> simp

end
end EffectiveReflection

namespace EffectiveReflection
open Filter
open OAI.NumberTheory.RankCircuits.XL.Classic
open OAI.NumberTheory.RankCircuits
open WeierstrassCurve

theorem coefficients {E : WeierstrassCurve ℚ} [E.IsElliptic] {A : Atlas}
    (hpoly : ∀ q : Nat.Primes, HW.lp E q = A.poly q) (n : ℕ) (hn : n ≠ 0) :
    A.tune n = (E.LFunction n : ℂ) := by
  apply agree (A := A) (g := fun n => (E.LFunction n : ℂ)) _ hn
  filter_upwards [eventually_gt_atTop (3/2 : ℝ)] with x hx
  have hx' : (3:ℝ)/2 < (x:ℂ).re := hx
  have h := Conjectures.Bsd.EulerProductRational E (x:ℂ) hx'
  change HasProd (fun q : Nat.Primes =>
    ((HW.lp E q).eval₂ (Int.castRingHom ℂ) ((q : ℂ)^(-(x:ℂ))))⁻¹) (E.LSeries x) at h
  simp_rw [hpoly] at h
  exact (A.euler hx').unique h

theorem shape {E : WeierstrassCurve ℚ} [E.IsElliptic] {A : Atlas}
    (hpoly : ∀ q : Nat.Primes, HW.lp E q = A.poly q)
    {N : ℕ} (hn : A.StrongAt N) (p : ℕ) (hp : p.Prime) :
    (p ∣ N ↔ (E.LFunction p)^2 = E.LFunction (p^2)) ∧
    (N.factorization p = 1 ↔ p ∣ N ∧ E.LFunction p ≠ 0) := by
  let q : Nat.Primes := ⟨p,hp⟩
  have hcoeff (m : ℕ) (hm : m ≠ 0) : E.LFunction m = A.coeff m :=
    Int.cast_injective (α := ℂ) (coefficients hpoly m hm).symm
  change (q.val ∣ N ↔ (E.LFunction q.val)^2 = E.LFunction (q.val^2)) ∧
    (N.factorization q.val = 1 ↔ q.val ∣ N ∧ E.LFunction q.val ≠ 0)
  rw [hcoeff q.val hp.ne_zero, hcoeff (q.val^2) (pow_ne_zero 2 hp.ne_zero),
    A.coeff_prime, A.coeff_pp, Atlas.pp, Atlas.pp_one, Atlas.pp_zero,
    mul_one, sq, eq_sub_iff_add_eq, add_eq_left, Atlas.det]
  have hd := hp.dvd_iff_one_le_factorization hn.pos.ne'
  have hg := hn.good q
  by_cases h : A.good q
  · have hz : N.factorization q.val = 0 := hg.mp h
    simp [h, hd, hz, hp.ne_zero, q]
  · have hz : N.factorization q.val ≠ 0 := mt hg.mpr h
    have hd' : q.val ∣ N := hd.mpr (Nat.one_le_iff_ne_zero.mpr hz)
    simp [h, hd', hn.bad q h]

end EffectiveReflection

namespace EffectiveReflection
open WeierstrassCurve
open OAI.NumberTheory.RankCircuits.XL.Classic
open OAI.NumberTheory.RankCircuits

def support (E : WeierstrassCurve ℚ) : ℕ :=
  E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den

theorem support_ne (E : WeierstrassCurve ℚ) [E.IsElliptic] : support E ≠ 0 := by
  have hu : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  simp [support, Rat.den_ne_zero, hu]

lemma int_unit (n : ℤ) (p : Nat.Primes) (hp : ¬ p.val ∣ n.natAbs) : IsUnit (n : PadicInt p.val) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
  intro he
  have h := congrArg PadicInt.residueField he
  rw [map_intCast, map_intCast, map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact hp (by simpa using Int.natAbs_dvd_natAbs.mpr h)

lemma rat_integral (a : ℚ) (p : Nat.Primes) (hp : ¬ p.val ∣ a.den) :
    ∃ r : PadicInt p.val, algebraMap _ (Padic p.val) r = algebraMap ℚ (Padic p.val) a := by
  obtain ⟨u, hu⟩ := int_unit a.den p (by simpa)
  refine ⟨(a.num : PadicInt p.val) * (u⁻¹ : (PadicInt p.val)ˣ), ?_⟩
  apply mul_right_cancel₀ (show (algebraMap (PadicInt p.val) (Padic p.val)) u ≠ 0 from
    (u.isUnit.map _).ne_zero)
  rw [← map_mul, mul_assoc, Units.inv_mul, mul_one, hu, map_intCast, map_intCast,
    Int.cast_natCast, ← map_natCast (algebraMap ℚ (Padic p.val)), ← map_mul,
    Rat.mul_den_eq_num, map_intCast]

lemma good_at (E : WeierstrassCurve ℚ) (p : Nat.Primes) (hp : ¬ p.val ∣ support E) :
    HasGoodReduction (PadicInt p.val) ((E.baseChange (Padic p.val)).minimal (PadicInt p.val)) := by
  simp only [support, p.property.dvd_mul, not_or] at hp
  obtain ⟨⟨⟨⟨⟨hd,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₆⟩ := hp
  let V := E.baseChange (Padic p.val)
  have hv : WeierstrassCurve.IsIntegral (PadicInt p.val) V :=
    isIntegral_of_exists_lift _ (rat_integral _ p h₁) (rat_integral _ p h₂)
      (rat_integral _ p h₃) (rat_integral _ p h₄) (rat_integral _ p h₆)
  let W := integralModel (PadicInt p.val) V
  have e : W.Δ * E.Δ.den = (E.Δ.num : PadicInt p.val) := by
    apply IsFractionRing.injective _ (Padic p.val)
    rw [map_mul, map_natCast, map_intCast]
    unfold W
    rw [integralModel_Δ_eq]
    unfold V baseChange
    rw [map_Δ, ← map_natCast (algebraMap ℚ (Padic p.val)), ← map_mul, Rat.mul_den_eq_num, map_intCast]
  have hw : W.IsElliptic := by
    rw [isElliptic_iff]
    exact isUnit_of_mul_isUnit_left (e.symm ▸ int_unit _ p hd)
  apply HW.VC.good_of_iso W _ ((exists_isMinimal (PadicInt p.val) V).choose)⁻¹
  change _ • ((exists_isMinimal (PadicInt p.val) V).choose • V) = _
  rw [inv_smul_smul]
  exact (baseChange_integralModel_eq _ _).symm

open Polynomial in
lemma support_of_level {E : WeierstrassCurve ℚ} {A : Atlas}
    (hpoly : ∀ q : Nat.Primes, HW.lp E q = A.poly q)
    {N : ℕ} (hn : A.StrongAt N) (p : ℕ) (hp : p.Prime) (hd : p ∣ N) :
    p ∣ support E := by
  by_contra h
  let q : Nat.Primes := ⟨p,hp⟩
  have eq := hpoly q
  rw [HW.lp, localPolynomial, ite_eq_left (good_at E q h), HW.res_card] at eq
  have hc := congrArg (fun f : ℤ[X] => f.coeff 2) eq
  have hng : ¬ A.good q := fun g => (hp.factorization_pos_of_dvd hn.pos.ne' hd).ne'
    ((hn.good q).mp g)
  have quad (a b : ℤ) : (1 - C a * X + C b * X^2).coeff 2 = b := by
    norm_num only [coeff_add,coeff_sub,coeff_C_mul,coeff_one,coeff_X,coeff_X_pow]
    simp
  rw [Atlas.poly, quad, quad, Atlas.det, ite_eq_right hng] at hc
  exact (Nat.cast_ne_zero.mpr hp.ne_zero) hc

end EffectiveReflection

namespace EffectiveReflection
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.Classic

theorem exists_shape (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (N : ℕ) (w : Bool), 0 < N ∧ FE N w (fun n => E.LFunction n) ∧
      (∀ p : ℕ, p.Prime → p ∣ N → p ∣ support E) ∧
      ∀ p : ℕ, p.Prime → (p ∣ N ↔ (E.LFunction p)^2 = E.LFunction (p^2)) ∧
        (N.factorization p = 1 ↔ p ∣ N ∧ E.LFunction p ≠ 0) := by
  obtain ⟨A, ⟨N, hn⟩, hpoly⟩ := LT.modularity E inferInstance
  have h : ∀ q : Nat.Primes, HW.lp E q = A.poly q := hpoly
  obtain ⟨w, hw⟩ := fe_at hn (b := fun n => E.LFunction n) (coefficients h)
  exact ⟨N, w, hn.pos, hw, support_of_level h hn, shape h hn⟩

def NoAdditive (E : WeierstrassCurve ℚ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ support E → E.LFunction p = 0 → E.LFunction (p^2) ≠ 0

theorem semistable_fe (E : WeierstrassCurve ℚ) [E.IsElliptic] (h : NoAdditive E) :
    ∃ (N : ℕ) (w : Bool), 0 < N ∧ FE N w (fun n => E.LFunction n) ∧ N ∣ support E := by
  obtain ⟨N, w, hn, hw, hd, hp⟩ := exists_shape E
  refine ⟨N, w, hn, hw, (Nat.factorization_le_iff_dvd hn.ne' (support_ne _)).mp ?_⟩
  intro p
  by_cases hprim : p.Prime
  · by_cases hN : p ∣ N
    · have hu := hd p hprim hN
      have ht : E.LFunction p ≠ 0 := by
        intro e
        apply h p hprim hu e
        rw [← (hp p hprim).1.mp hN, e]
        simp
      rw [(hp p hprim).2.mpr ⟨hN, ht⟩]
      exact hprim.factorization_pos_of_dvd (support_ne _) hu
    · rw [Nat.factorization_eq_zero_of_not_dvd hN]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hprim]
    exact Nat.zero_le _

theorem exists_fe (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (N : ℕ) (w : Bool), 0 < N ∧ FE N w (fun n => E.LFunction n) := by
  obtain ⟨N,w,hn,hw,_⟩ := exists_shape E
  exact ⟨N,w,hn,hw⟩
end EffectiveReflection

/- SupportComputable -/
/- Rational arithmetic via FieldSysCommon. The numerator-denominator search follows
   Conjectures.CenterManuscripts.RankDirichletCoefficients, Apache-2.0. -/

namespace EffectiveReflection
open RankDirichletAux FieldSysCommon Computable

lemma fraction_computable : Computable (fun q : ℚ => (q.num, q.den)) := by
  have cg : PrimrecPred good :=
    primrec_pos_coprime.comp (primrec_int_natAbs.comp Primrec.fst) Primrec.snd
  have ct : PrimrecRel (fun (q : ℚ) (p : ℤ × ℕ) => mkRatSafe p = q ∧ good p) :=
    (Primrec.eq.comp (primrec_mkRatSafe.comp Primrec.snd) Primrec.fst).and (cg.comp Primrec.snd)
  classical
  obtain ⟨f, hf, he⟩ := search ct.decide.to_comp
  refine hf.of_eq_tot ?_
  intro q
  obtain ⟨p, hp, h⟩ := he q ⟨(q.num, q.den), decide_eq_true ⟨mkRatSafe_rat q, q.pos, q.reduced⟩⟩
  obtain ⟨heq, hgp⟩ := of_decide_eq_true h
  rw [show (q.num, q.den) = p by rw [← heq, mkRatSafe_num hgp, mkRatSafe_den hgp]]
  exact hp

lemma qnegC : Computable (fun q : ℚ => -q) :=
  (qmul.comp (const (-1)) Computable.id).of_eq fun q => neg_one_mul q

lemma qsubC : Computable₂ ((· - ·) : ℚ → ℚ → ℚ) :=
  (qadd.comp fst (qnegC.comp snd)).of_eq fun p => (sub_eq_add_neg p.1 p.2).symm

lemma qpowC (n : ℕ) : Computable (fun q : ℚ => q ^ n) := by
  induction n with
  | zero => exact (const 1).of_eq fun q => (pow_zero q).symm
  | succ n ih => exact (qmul.comp ih Computable.id).of_eq fun q => (pow_succ q n).symm

theorem discriminant_computable : Computable (fun a : Tuple5 => (curveOf a).Δ) := by
  have ca : Computable (fun a : Tuple5 => (curveOf a).a₁) := fst
  have cb : Computable (fun a : Tuple5 => (curveOf a).a₂) := fst.comp snd
  have cc : Computable (fun a : Tuple5 => (curveOf a).a₃) := fst.comp (snd.comp snd)
  have cd : Computable (fun a : Tuple5 => (curveOf a).a₄) := fst.comp (snd.comp (snd.comp snd))
  have ce : Computable (fun a : Tuple5 => (curveOf a).a₆) := snd.comp (snd.comp (snd.comp snd))
  have c2 : Computable (fun a : Tuple5 => (curveOf a).b₂) :=
    qadd.comp ((qpowC 2).comp ca) (qmul.comp (const 4) cb)
  have c4 : Computable (fun a : Tuple5 => (curveOf a).b₄) :=
    qadd.comp (qmul.comp (const 2) cd) (qmul.comp ca cc)
  have c6 : Computable (fun a : Tuple5 => (curveOf a).b₆) :=
    qadd.comp ((qpowC 2).comp cc) (qmul.comp (const 4) ce)
  have c8 : Computable (fun a : Tuple5 => (curveOf a).b₈) :=
    qsubC.comp (qadd.comp (qsubC.comp (qadd.comp (qmul.comp ((qpowC 2).comp ca) ce)
      (qmul.comp (qmul.comp (const 4) cb) ce)) (qmul.comp (qmul.comp ca cc) cd))
      (qmul.comp cb ((qpowC 2).comp cc))) ((qpowC 2).comp cd)
  exact qadd.comp (qsubC.comp (qsubC.comp (qmul.comp (qnegC.comp ((qpowC 2).comp c2)) c8)
    (qmul.comp (const 8) ((qpowC 3).comp c4))) (qmul.comp (const 27) ((qpowC 2).comp c6)))
    (qmul.comp (qmul.comp (qmul.comp (const 9) c2) c4) c6)

theorem support_computable : Computable (fun a : Tuple5 => support (curveOf a)) := by
  have den : Computable Rat.den := snd.comp fraction_computable
  have c := primrec_int_natAbs.to_comp.comp (fst.comp (fraction_computable.comp discriminant_computable))
  have mul := Primrec.nat_mul.to_comp
  exact mul.comp (mul.comp (mul.comp (mul.comp (mul.comp c (den.comp fst))
    (den.comp (fst.comp snd))) (den.comp (fst.comp (snd.comp snd))))
    (den.comp (fst.comp (snd.comp (snd.comp snd))))) (den.comp (snd.comp (snd.comp (snd.comp snd))))

theorem support_eq_zero (a : Tuple5) :
    support (curveOf a) = 0 ↔ (curveOf a).Δ = 0 := by
  simp [support, Rat.den_ne_zero]

theorem elliptic_iff_pos (a : Tuple5) :
    (curveOf a).IsElliptic ↔ 0 < support (curveOf a) := by
  rw [Nat.pos_iff_ne_zero, Ne, support_eq_zero]
  exact ⟨fun he => he.isUnit.ne_zero, fun he => ⟨isUnit_iff_ne_zero.mpr he⟩⟩

theorem singular_computable : Computable (fun a : Tuple5 => decide ((curveOf a).Δ = 0)) :=
  ((Primrec.eq.comp Primrec.id (Primrec.const (0 : ℚ))).decide.to_comp).comp discriminant_computable

end EffectiveReflection

/- SeriesApprox -/
/- A polynomial tail estimate and effective rational approximation to the
   normalized series. The enclosure operations and the splitting of signed
   coefficients use RationalMellin from the registered RankFiniteQuadrature. -/
noncomputable section
namespace EffectiveReflection
open RationalMellin Computable

private def term (b : ℕ → ℤ) (t : ℝ) (n : ℕ) : ℝ :=
  (b (n+1) : ℝ) * Real.exp (-(2 * Real.pi) * (n+1) * t)

private lemma term_bound {b : ℕ → ℤ} (hb : Bound b) {t : ℝ} (ht : 0 < t)
    {n : ℕ} (hn : 0 < n) :
    ‖term b t n‖ ≤ 24 / t^4 / n - 24 / t^4 / (n+1) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : (((n:ℝ)+1)*t)^4 / 24 ≤ Real.exp (2 * Real.pi * (n+1) * t) := by
    have a := Real.pow_div_factorial_le_exp (((n:ℝ)+1)*t) (by positivity) 4
    norm_num [Nat.factorial] at a
    apply a.trans
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
      (show (1:ℝ) ≤ 2 * Real.pi by linarith [Real.pi_gt_three])) ht.le
  unfold term
  rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,neg_mul,neg_mul,Real.exp_neg]
  calc
    _ ≤ ((n:ℝ)+1)^2 * ((((n:ℝ)+1)*t)^4 / 24)⁻¹ :=
      mul_le_mul (norm_bound hb n) (inv_anti₀ (by positivity) h) (by positivity) (by positivity)
    _ ≤ 24 / t^4 / n - 24 / t^4 / (n+1) := by field_simp; nlinarith

private lemma remainder {b : ℕ → ℤ} (hb : Bound b) {t : ℝ} (ht : 0 < t)
    {D : ℕ} (hd : 0 < D) :
    |(∑ n ∈ Finset.range D, term b t n) - series b t| ≤ 24 / t^4 / D := by
  let f := fun n : ℕ => term b t (n+D)
  let g := fun n : ℕ => 24 / t^4 / ((n:ℝ)+D)
  have h (m : ℕ) : ∑ i ∈ Finset.range m, ‖f i‖ ≤ 24 / t^4 / D := by
    calc
      _ ≤ ∑ i ∈ Finset.range m, (g i - g (i+1)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have u := term_bound hb ht (n:=i+D) (by omega)
        simpa only [f,g,Nat.cast_add,Nat.cast_one,add_right_comm (i:ℝ) 1] using u
      _ ≤ _ := by
        rw [Finset.sum_range_sub']
        simpa [g] using sub_le_self (g 0) (show 0 ≤ g m by unfold g; positivity)
  have hs := summable_of_sum_range_le (fun i => norm_nonneg (f i)) h
  have hs' : Summable (term b t) := (summable_nat_add_iff D).mp (summable_norm_iff.mp hs)
  change |(∑ n ∈ Finset.range D, term b t n) - ∑' n, term b t n| ≤ _
  rw [← hs'.sum_add_tsum_nat_add D, sub_add_cancel_left, abs_neg, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_range_le h)

private lemma precision (k : ℕ) : (1/2:ℝ)^(k+1) ≤ 1 / (2*((k:ℝ)+1)) := by
  rw [one_div, inv_pow, pow_succ, mul_comm, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  gcongr
  exact_mod_cast Nat.lt_two_pow_self (n := k)


variable {α : Type} [Primcodable α]

private lemma cutoff :
    ∃ D : α × ℚ × ℕ → ℕ, Computable D ∧ ∀ z, 0 < D z ∧
      (48:ℚ)*(z.2.2+1)/z.2.1^4 ≤ D z := by
  let f := fun z : α × ℚ × ℕ => (48:ℚ)*(z.2.2+1)/z.2.1^4
  have cf : Computable f :=
    qdiv.comp (FieldSysCommon.qmul.comp (Computable.const _)
      (FieldSysCommon.qadd.comp (natC.comp (snd.comp snd)) (Computable.const _)))
      (qpow.comp (fst.comp snd) (Computable.const _))
  obtain ⟨D,cD,hD⟩ := findC (p:=fun z n => f z ≤ (n:ℕ))
    (qle.comp (cf.comp fst) (natC.comp snd))
    (fun z => (exists_nat_gt (f z)).imp fun _ h => h.le)
  refine ⟨_,Primrec.succ.to_comp.comp cD,fun z => ⟨Nat.succ_pos _,(hD z).trans ?_⟩⟩
  exact_mod_cast Nat.le_succ (D z)

private lemma partial_approx (b : α → ℕ → ℤ) (hb : Computable₂ b)
    (D : α × ℚ × ℕ → ℕ) (cD : Computable D) :
    ∃ Q : (α × ℚ × ℕ) × ℕ → ℚ, Computable Q ∧ ∀ z, 0 < z.2.1 → ∀ s : ℕ,
      |(Q (z,s):ℝ) - ∑ i ∈ Finset.range (D z), term (b z.1) z.2.1 i| ≤ (1/2:ℝ)^s := by
  let X := (α × ℚ × ℕ) × ℕ
  have ct : Computable (fun x : X => max 0 x.1.2.1) :=
    qmax.comp (Computable.const 0) (fst.comp (snd.comp fst))
  have ht := Eff.rat ct (fun _ => le_max_left _ _)
  have ci : Computable (fun x : X => x.2+1) := Primrec.succ.to_comp.comp snd
  have e := ((((Eff.one.add Eff.one).mul Eff.pi).mul (Eff.nat ci)).mul ht).expNeg
  have cc : Computable (fun x : X => (b x.1.1 (x.2+1):ℚ)) :=
    intC.comp (hb.comp (fst.comp fst) ci)
  have hp := Eff.rat (qmax.comp (Computable.const 0) cc) (fun _ => le_max_left _ _)
  have hn := Eff.rat (qmax.comp (Computable.const 0) (qneg.comp cc)) (fun _ => le_max_left _ _)
  obtain ⟨Q,cQ,h⟩ := approximate (Eff.sum cD (hp.mul e)) (Eff.sum cD (hn.mul e))
  refine ⟨Q,cQ,fun z hz s => ?_⟩
  have a := h z s
  rw [← Finset.sum_sub_distrib] at a
  convert a using 3
  apply Finset.sum_congr rfl
  intro i _
  simp only [term, ← sub_mul, max_eq_right hz.le, Rat.cast_max, Rat.cast_zero, Rat.cast_neg,
    Rat.cast_intCast, Nat.cast_add, Nat.cast_one, one_add_one_eq_two, neg_mul]
  rcases le_total 0 (b z.1 (i+1):ℝ) with hi|hi
  · rw [max_eq_right hi,max_eq_left (neg_nonpos.mpr hi),sub_zero]
  · rw [max_eq_left hi,max_eq_right (neg_nonneg.mpr hi),zero_sub,neg_neg]

theorem approx_series (G : α → Prop) (b : α → ℕ → ℤ)
    (hb : Computable₂ b) (hB : ∀ a, G a → Bound (b a)) :
    ∃ ap : α × ℚ × ℕ → ℚ, Computable ap ∧ ∀ a, G a → ∀ t : ℚ, 0 < t → ∀ k : ℕ,
      |(ap (a,t,k) : ℝ) - series (b a) (t : ℝ)| ≤ 1 / ((k:ℝ)+1) := by
  obtain ⟨D,cD,hD⟩ := cutoff (α:=α)
  obtain ⟨Q,cQ,hQ⟩ := partial_approx b hb D cD
  refine ⟨_,cQ.comp (Computable.id.pair (Primrec.succ.to_comp.comp (snd.comp snd))),
    fun a ha t ht k => ?_⟩
  let z := (a,t,k)
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hd : 0 < D z := (hD z).1
  have e : 48*((k:ℝ)+1)/(t:ℝ)^4 ≤ D z := by exact_mod_cast (hD z).2
  have e' : 24 / (t:ℝ)^4 / D z ≤ 1 / (2*((k:ℝ)+1)) := by
    rw [div_le_iff₀ (by positivity)] at e
    field_simp
    linarith
  have a₁ := (hQ z ht (k+1)).trans (precision k)
  have a₂ := (remainder (hB a ha) ht' hd).trans e'
  exact (abs_sub_le _ _ _).trans ((add_le_add a₁ a₂).trans (by
    change 1 / (2*((k:ℝ)+1)) + 1 / (2*((k:ℝ)+1)) ≤ 1 / ((k:ℝ)+1)
    field_simp; norm_num))
end EffectiveReflection
end

/- Assemble -/
namespace EffectiveReflection
open RankDirichletAux Computable

def HasBound (P : Tuple5 → Prop) : Prop :=
  ∃ U : Tuple5 → ℕ, Computable U ∧ ∀ a : Tuple5, ∀ [_h : (curveOf a).IsElliptic], P a →
    ∃ n w, n ≤ U a ∧ 0 < n ∧ FE n w (fun m => (curveOf a).LFunction m)

def HasData (P : Tuple5 → Prop) : Prop :=
  ∃ d : Tuple5 → ℕ × Bool, Computable d ∧ ∀ a : Tuple5, ∀ [_h : (curveOf a).IsElliptic], P a →
    0 < (d a).1 ∧ FE (d a).1 (d a).2 (fun m => (curveOf a).LFunction m)

theorem ellipticC : ComputablePred (fun a : Tuple5 => (curveOf a).IsElliptic) := by
  have h : ComputablePred (fun n : ℕ => 0 < n) :=
    (Primrec.nat_lt.comp (Primrec.const 0) Primrec.id).computablePred
  exact (compPred h support_computable).of_eq fun a => (elliptic_iff_pos a).symm

/- The Euler product argument for multiplicativity comes from
   Conjectures.CenterManuscripts.RankDirichletCoefficients, Apache-2.0. -/
theorem first (E : WeierstrassCurve ℚ) [E.IsElliptic] : E.LFunction 1 = 1 := by
  have h : E.LFunction.IsMultiplicative := by
    rw [LocalComparison.formalEuler]
    exact ArithmeticFunction.isMultiplicative_eulerProduct _ fun v =>
      ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _
        (LocalComparison.place v).property.isPrimePow _
        (by simp [LocalComparison.locSer, PowerSeries.constantCoeff_invOfUnit])
  exact h.map_one

theorem criterion (P : Tuple5 → Prop)
    (hP : ComputablePred (fun a => (curveOf a).IsElliptic ∧ P a)) :
    HasData P ↔ HasBound P := by
  constructor
  · rintro ⟨d,cd,hd⟩
    exact ⟨_,fst.comp cd,fun a h hp => ⟨_,_,le_rfl,@hd a h hp⟩⟩
  rintro ⟨U,cU,hU⟩
  obtain ⟨c,hc,hs⟩ := Conjectures.CenterManuscripts.RankDirichletCoefficients
  let b := fun a n => c (a,n)
  let G := fun a => (curveOf a).IsElliptic ∧ P a
  have e (a : Tuple5) [_h : (curveOf a).IsElliptic] :
      b a = fun n => (curveOf a).LFunction n := funext (@hs a _h).1
  have hb (a) (ha : G a) : Bound (b a) ∧ b a 1 = 1 := by
    have h := ha.1
    exact ⟨(@hs a h).2,((@hs a h).1 1).trans (@first (curveOf a) h)⟩
  obtain ⟨ap,cap,hap⟩ := approx_series G b hc (fun a ha => (hb a ha).1)
  have he (a) (ha : G a) : ∃ n w, n ≤ U a ∧ 0 < n ∧ FE n w (b a) := by
    have h := ha.1
    rw [e]
    exact hU a ha.2
  obtain ⟨d,cd,hd⟩ := effective G hP b hb ap cap hap cU he
  refine ⟨d,cd,fun a h hp => ?_⟩
  rw [← e]
  exact hd a ⟨h,hp⟩

theorem target_iff :
    (∃ d : Tuple5 → ℕ × Bool, Computable d ∧ ∀ a : Tuple5, ∀ [_h : (curveOf a).IsElliptic],
      0 < (d a).1 ∧ FE (d a).1 (d a).2 (fun n => (curveOf a).LFunction n)) ↔
    HasBound (fun _ => True) := by
  rw [← criterion (fun _ => True) (ellipticC.of_eq (fun _ => by simp))]
  simp only [HasData,true_implies]

end EffectiveReflection

/- Lead -/
namespace EffectiveReflection
open OAI.NumberTheory.RankCircuits
open XL XL.Classic CongruenceSubgroup
open scoped XL.Assembly

lemma weak_of_strong {A : Atlas} (ha : A.Strong) : A.WeakMod := by
  obtain ⟨N,hN⟩ := ha
  let : NeZero N := ⟨hN.pos.ne'⟩
  obtain ⟨g,hg,_⟩ := hN.cusp
  have h := (OAI.NumberTheory.Transcendence.MixedTate.Modular.gamma_le_gamma1 N).trans
    (Gamma1_in_Gamma0 N)
  obtain ⟨t,ht,hi⟩ := Tone.ofForm h g
  refine ⟨0,N,hN.pos,t.form (hi.mono h),?_⟩
  rw [Tone.coe_form,ht]
  simp only [Atlas.cut, rough_all, ite_true]
  exact hg

theorem exists_lead (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (A : Atlas) (N : ℕ) (f : Music), NeZero N ∧ Music.Lead A N f ∧ A.Pervasive ∧
      Music.note 1 f = 1 ∧ ∀ q : Nat.Primes, HW.lp E q = A.poly q := by
  have : Seed.Might := LT.might
  have : Gal.TW := Seed.auxiliary
  have : EC.Spinnaker := EC.spinnaker
  have : Seed.Octagon := Seed.octagon
  obtain ⟨A,m,hpoly⟩ := Reef.Ledge.matchPoly E
  have hA := EC.pervasive m
  obtain ⟨N,hN,f,hf,ne⟩ := Music.lead (weak_of_strong (EC.strong m))
  have h1 := hf.first ne hA
  refine ⟨A,N,(Music.note 1 f)⁻¹ • f,hN,hf.smul _,hA,?_,hpoly⟩
  rw [map_smul,smul_eq_mul,inv_mul_cancel₀ h1]

end EffectiveReflection

/- Finish -/
namespace EffectiveReflection
open OAI.NumberTheory.RankCircuits XL XL.Classic RankDirichletAux
open scoped XL.Assembly

lemma support_power_computable (k : ℕ) :
    Computable (fun a : Tuple5 => support (curveOf a)^k) := by
  induction k with
  | zero => exact (Computable.const 1).of_eq fun a => (pow_zero _).symm
  | succ k ih =>
    exact (Primrec.nat_mul.to_comp.comp ih support_computable).of_eq fun a => (pow_succ _ _).symm

lemma level_control {N S : ℕ} (hn : 0 < N) (hs : S ≠ 0)
    (hd : ∀ p : ℕ, p.Prime → p ∣ N → p ∣ S)
    (hb : ∀ m : ℕ, m^4 ∣ N → (∃ p k : ℕ, p.Prime ∧ m = p^k) → m ∣ 24) :
    N ∣ S^19 := by
  apply (Nat.factorization_le_iff_dvd hn.ne' (pow_ne_zero 19 hs)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases h : p ∣ N
    · have hS := hp.factorization_pos_of_dvd hs (hd p hp h)
      have hN : N.factorization p < 20 := by
        by_contra! he
        have hdv : (p^5)^4 ∣ N := by
          rw [← pow_mul]
          exact (hp.pow_dvd_iff_le_factorization hn.ne').mpr he
        have hi := Nat.le_of_dvd (by decide : 0 < 24) (hb _ hdv ⟨p,5,hp,rfl⟩)
        have lo : 32 ≤ p^5 := Nat.pow_le_pow_left hp.two_le 5
        omega
      rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd h]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

theorem finish
    (hb : ∀ (A : Atlas) (N : ℕ) [NeZero N] (f : Music), Music.Lead A N f → A.Pervasive →
      Music.note 1 f = 1 → (∀ n, ∃ z : ℤ, Music.note n f = z) →
      ∀ m : ℕ, m^4 ∣ N → (∃ p k : ℕ, Nat.Prime p ∧ m = p^k) → m ∣ 24) :
by
  classical
  exact let A := ℚ × ℚ × ℚ × ℚ × ℚ; let W := fun a : A => (⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩ : WeierstrassCurve ℚ); let v := fun (N n : ℕ) (t : ℝ) => Real.exp (-(2 * Real.pi / Real.sqrt (N : ℝ)) * (n : ℝ) * t); let F := fun (N : ℕ) (b : ℕ → ℤ) (t : ℝ) => ∑' n : ℕ, (b (n+1) : ℝ) * v N (n+1) t; let FE := fun (N : ℕ) (w : Bool) (b : ℕ → ℤ) => ∀ t : ℝ, 0 < t → F N b (1/t) = (if w then (1 : ℝ) else -1) * t^2 * F N b t; ∃ d : A → ℕ × Bool, Computable d ∧ ∀ a : A, ∀ [h : (W a).IsElliptic], 0 < (d a).1 ∧ FE (d a).1 (d a).2 (fun n => (W a).LFunction n) := by
  apply target_iff.mpr
  refine ⟨_,support_power_computable 19,fun a h _ => ?_⟩
  obtain ⟨A,N,f,hN,hf,hA,h1,hpoly⟩ := exists_lead (curveOf a)
  have ne : f ≠ 0 := by intro e; simp [e] at h1
  have hs := hf.strong ne hA
  have hr (n : ℕ) : ∃ z : ℤ, Music.note n f = z := by
    refine ⟨A.coeff n,?_⟩
    rw [hf.melody ne hA,h1,mul_one]
  obtain ⟨w,hw⟩ := fe_at hs (b := fun n => (curveOf a).LFunction n) (coefficients hpoly)
  have hn := level_control hs.pos (support_ne _) (support_of_level hpoly hs) (hb A N f hf hA h1 hr)
  exact ⟨N,w,Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero (support_ne _)) 19) hn,hs.pos,hw⟩

end EffectiveReflection

/- Rays -/
namespace EffectiveReflection
noncomputable section
open OAI.NumberTheory.RankCircuits.XL.Auto

def lowerRay (N m s : ℕ) : GA := irat (QG.lower (-((N/m:ℕ):ℚ) * s))
def upperRay (m s : ℕ) : GA := irat (QG.upper (-((s : ℚ)/m)))

end
end EffectiveReflection

/- Local -/
noncomputable section
namespace EffectiveReflection
open Nat (Primes)
open scoped OAI.NumberTheory.RankCircuits.XL
open OAI.NumberTheory.RankCircuits.XL.Auto
open OAI.NumberTheory.RankCircuits.XL.Classic

variable {N m : ℕ} [NeZero N] [NeZero m]

private lemma lift_dvd (q : Primes) (x : ℤ_[q])
    (hx : residue q (m.factorization q.val) x = 0) : (m:ℤ_[q]) ∣ x := by
  have u := (padic_isUnit_natCast q _).mpr (Nat.not_dvd_ordCompl q.property (NeZero.ne m))
  have h := (residue_eq_zero_iff ..).mp hx
  have d := mul_dvd_mul h (show _ ∣ (1 : ℤ_[q]) from u.dvd)
  rw [mul_one, ← Nat.cast_pow, ← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self] at d
  exact d

omit [NeZero N] in
private lemma bound_matrix (q : Primes) (g : Gq q) (A B C D : ℤ_[q])
    (ha : g.a = A) (hb : g.b = B) (hc : g.c = ↑((N:ℤ_[q])*C)) (hd : g.d = D)
    (ht : ‖(g.det : ℚ_[q])‖ = 1) :
    g ∈ (Level.gamma0 N q).map (kin q) := by
  have hg : g ∈ (kin q).range := (mem_kin_range q g).mpr (by
    rw [ha,hb,hc,hd]
    exact ⟨A.property,B.property,((N:ℤ_[q])*C).property,D.property,ht⟩)
  obtain ⟨k,rfl⟩ := hg
  refine ⟨k,?_,rfl⟩
  change residue q (N.factorization q.val) k.c = 0
  rw [residue_eq_zero_iff]
  rw [show k.c = (N:ℤ_[q])*C from PadicInt.ext hc]
  apply dvd_mul_of_dvd_left
  rw [← Nat.cast_pow]
  exact Nat.cast_dvd_cast (Nat.ordProj_dvd _ _)

private lemma bridge {K : Type} [Field K] {a b c d i j u v m r x y : K}
    (hm : m ≠ 0) (hx : d*u-a*i = m*x) (hy : c-d*j+a*v = m*y) (g : GL2 K)
    (ha : g.a = a) (hb : g.b = b) (hc : g.c = m^3*r*c) (hd : g.d = d) :
    let B := b+x-m*r*i*u*c
    let A := a+m^2*r*u*c
    let D := d-m^2*r*c*i
    let h := GL2.lower (m^3*r*v) * GL2.upper (u/m) * g * GL2.upper (-(i/m)) *
        GL2.lower (-(m^3*r*j))
    h.a = A-B*(m^3*r)*j ∧ h.b = B ∧
    h.c = m^4*r*(y+m*r*c*i*j+m*r*u*c*v-m^2*r*v*B*j) ∧
    h.d = D+m^3*r*v*B := by
  let t := GL2.upper (u/m) * g * GL2.upper (-(i/m))
  have ba : t.a = a+m^2*r*u*c := by
    simp [t,ha,hb,hc,hd]
    field_simp
  have bb : t.b = b+x-m*r*i*u*c := by
    simp [t,ha,hb,hc,hd]
    field_simp
    linear_combination hx
  have bc : t.c = m^3*r*c := by simp [t,hc]
  have bd : t.d = d-m^2*r*c*i := by
    simp [t,hc,hd]
    field_simp
    ring
  dsimp only
  rw [mul_assoc (GL2.lower _) _ g, mul_assoc (GL2.lower _) _ (GL2.upper _)]
  rw [show GL2.upper (u/m) * g * GL2.upper (-(i/m)) = t from rfl]
  simp only [GL2.mul_a,GL2.mul_b,GL2.mul_c,GL2.mul_d,GL2.lower_a,GL2.lower_b,
    GL2.lower_c,GL2.lower_d,ba,bb,bc,bd]
  refine ⟨by ring,by ring,?_,by ring⟩
  linear_combination m^3*r*hy


private lemma local_lift (q : Primes) (k : Kq q) (r i j u v : ℕ)
    (hn : N = m^4*r) (c x y : ℤ_[q]) (hc : k.c = (m:ℤ_[q])^3*r*c)
    (hx : k.d*u-k.a*i = m*x) (hy : c-k.d*j+k.a*v = m*y) :
    GL2.lower ((m:ℚ_[q])^3*r*v) * GL2.upper ((u:ℚ_[q])/m) * kin q k *
      GL2.upper (-((i:ℚ_[q])/m)) * GL2.lower (-((m:ℚ_[q])^3*r*j)) ∈
      (Level.gamma0 N q).map (kin q) := by
  have hx' := congrArg (fun z : ℤ_[q] => (z:ℚ_[q])) hx
  have hy' := congrArg (fun z : ℤ_[q] => (z:ℚ_[q])) hy
  have hc' := congrArg (fun z : ℤ_[q] => (z:ℚ_[q])) hc
  simp only [PadicInt.coe_natCast,PadicInt.coe_add,PadicInt.coe_mul,PadicInt.coe_sub,
    PadicInt.coe_pow] at hx' hy' hc'
  obtain ⟨ha,hb,ht,hd⟩ := bridge (show (m:ℚ_[q]) ≠ 0 by exact_mod_cast NeZero.ne m)
    hx' hy' (kin q k) rfl (show (kin q k).b = (k.b:ℚ_[q]) from rfl) hc' rfl
  let B := k.b+x-m*r*i*u*c
  refine bound_matrix q _ (k.a+m^2*(r:ℤ_[q])*u*c-B*(m^3*(r:ℤ_[q]))*j)
    B (y+m*(r:ℤ_[q])*c*i*j+m*(r:ℤ_[q])*u*c*v-m^2*(r:ℤ_[q])*v*B*j)
    (k.d-m^2*(r:ℤ_[q])*c*i+m^3*(r:ℤ_[q])*v*B) ?_ ?_ ?_ ?_ ?_
  · simpa [B] using ha
  · simpa [B] using hb
  · simpa [B,hn] using ht
  · simpa [B] using hd
  · simp

private lemma ev_upper (q : Primes) (m s : ℕ) :
    evG q (upperRay m s) = GL2.upper (-((s:ℚ_[q])/m)) := by
  apply GL2.ext <;> simp [upperRay]

private lemma ev_lower (q : Primes) (N m s : ℕ) :
    evG q (lowerRay N m s) = GL2.lower (-((N/m:ℕ):ℚ_[q]) * s) := by
  apply GL2.ext <;> simp [lowerRay]

private lemma transport (hm : m^4 ∣ N) {f : Music} (hf : Music.Flagged N f)
    (k : KA) (i j u v : ℕ)
    (hc : ∀ q : Primes, ∃ c : ℤ_[q], (k q).c = ((N/m:ℕ):ℤ_[q])*c ∧
      (m:ℤ_[q]) ∣ c-(k q).d*j+(k q).a*v)
    (hx : ∀ q : Primes, (m:ℤ_[q]) ∣ (k q).d*u-(k q).a*i) :
    ig k • (upperRay m i • lowerRay N m j • f) =
      upperRay m u • lowerRay N m v • f := by
  rw [← mul_smul (upperRay m u), ← inv_smul_eq_iff, ← mul_smul, ← mul_smul, ← mul_smul]
  apply hf.eq
  apply (Level.mem_ga_iff ..).mpr
  intro q
  obtain ⟨c,hc,y,hy⟩ := hc q
  obtain ⟨x,hx⟩ := hx q
  obtain ⟨r,hN⟩ := hm
  have e : N / m = m^3*r := by
    rw [hN, show m^4*r = m*(m^3*r) by ring, Nat.mul_div_cancel_left _ (NeZero.pos m)]
  rw [e,Nat.cast_mul,Nat.cast_pow] at hc
  have ready := local_lift q (k q) r i j u v hN c x y hc hx hy
  simp only [map_mul,map_inv,mul_inv_rev,ev_upper,ev_lower,evG_ig,e,Nat.cast_mul,
    Nat.cast_pow,neg_mul,← GL2.upper_neg,← GL2.lower_neg, neg_neg, mul_assoc]
  simpa only [mul_assoc] using ready


private lemma lift_eq (q : Primes) (k : KA) (i u : ℕ)
    (hx : (KA.res m k).d * u = (KA.res m k).a * i) :
    (m:ℤ_[q]) ∣ (k q).d*u-(k q).a*i := by
  apply lift_dvd
  rw [map_sub,map_mul,map_mul,map_natCast,map_natCast,sub_eq_zero]
  have h := congrArg (ZHat.cut m q) hx
  rw [map_mul,map_mul,map_natCast,map_natCast,KA.res_d,KA.res_a,ZHat.cut_res,ZHat.cut_res] at h
  exact h

lemma diag_action (hm : m^4 ∣ N) {f : Music} (hf : Music.Flagged N f) :
    ∀ k : KA, k ∈ (Level.gamma0 N).ka → ∃ u : (ZMod m)ˣ, ∀ i j : ZMod m,
      ig k • (upperRay m i.val • lowerRay N m j.val • f) =
      upperRay m (i*u.val).val • lowerRay N m (j*(u⁻¹).val).val • f := by
  intro k hk
  have dvd : m ∣ N := (dvd_pow_self _ (by decide : 4 ≠ 0)).trans hm
  let g := KA.res m k
  have h : g.c = 0 := (Level.mem_gamma0 m k).mp
    (Level.ka_mono (Level.gamma0_anti (NeZero.ne N) dvd) hk)
  have hg : IsUnit (g.a * g.d) := by
    simpa [GL2.val_det,h] using g.det.isUnit
  obtain ⟨a,ha⟩ := isUnit_of_mul_isUnit_left hg
  obtain ⟨d,hd⟩ := isUnit_of_mul_isUnit_right hg
  refine ⟨a*d⁻¹,fun i j => transport hm hf k _ _ _ _ ?_ ?_⟩
  · intro q
    have hc := (mem_flag ..).mp ((Level.mem_ka ..).mp hk q)
    obtain ⟨z,hz⟩ := lift_dvd q (k q).c hc
    refine ⟨(m:ℤ_[q])*z,?_,?_⟩
    · rw [hz,← mul_assoc,← Nat.cast_mul,Nat.div_mul_cancel dvd]
    · rw [sub_eq_add_neg,add_assoc,add_comm (-_),← sub_eq_add_neg]
      refine dvd_add (dvd_mul_right _ _) (lift_dvd q _ ?_)
      rw [map_sub,map_mul,map_mul,map_natCast,map_natCast,sub_eq_zero]
      have hj : g.a*((j*((a*d⁻¹)⁻¹).val).val:ZMod m) = g.d*(j.val:ZMod m) := by
        rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,← ha,← hd]
        simp only [mul_inv_rev,inv_inv,Units.val_mul]
        calc
          _ = (a.val * (a⁻¹).val) * (d.val*j) := by ring
          _ = _ := by simp
      have z' := congrArg (ZHat.cut m q) hj
      unfold g at z'
      rw [map_mul,map_mul,map_natCast,map_natCast,KA.res_a,KA.res_d,ZHat.cut_res,ZHat.cut_res] at z'
      exact z'
  · intro q
    apply lift_eq
    change g.d * _ = g.a * _
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,← ha,← hd]
    simp [mul_comm,mul_left_comm]


lemma lower_action (hm : m^4 ∣ N) {f : Music} (hf : Music.Flagged N f) :
    ∀ a i j : ZMod m, lowerRay N m a.val • (upperRay m i.val • lowerRay N m j.val • f) =
      upperRay m i.val • lowerRay N m (j+a).val • f := by
  intro a i j
  let k : KA := fun q => GL2.lower (-((N/m:ℕ):ℤ_[q])*a.val)
  have ek : lowerRay N m a.val = ig k := by
    apply GA.ext
    intro q
    rw [ev_lower,evG_ig]
    change _ = GL2.map (algebraMap ℤ_[q] ℚ_[q]) _
    rw [GL2.map_lower,map_mul,map_neg,map_natCast,map_natCast]
  rw [ek]
  refine transport hm hf k _ _ _ _ ?_ ?_
  · intro q
    refine ⟨-(a.val:ℤ_[q]),by simp [k],?_⟩
    apply lift_dvd
    have h : -(a.val:ZMod m) - j.val + ((j+a).val:ZMod m) = 0 := by
      simp; ring
    have e := congrArg (ZHat.cut m q) h
    simp only [map_add,map_neg,map_sub,map_natCast,map_zero] at e
    simpa only [k,GL2.lower_a,GL2.lower_d,one_mul,map_add,map_neg,map_sub,map_natCast] using e
  · intro q
    simp [k]

lemma upper_action (hm : m^4 ∣ N) {f : Music} (hf : Music.Flagged N f) :
    ∀ a i j : ZMod m, upperRay m a.val • (upperRay m i.val • lowerRay N m j.val • f) =
      upperRay m (i+a).val • lowerRay N m j.val • f := by
  intro a i j
  have eq : upperRay m a.val * upperRay m i.val = upperRay m (i.val+a.val) := by
    apply GA.ext
    intro q
    rw [map_mul,ev_upper,ev_upper,ev_upper,← GL2.upper_add]
    push_cast
    congr 1
    ring
  rw [← mul_smul,eq]
  have h := transport hm hf 1 (i.val+a.val) j.val (i+a).val j.val
  rw [map_one,one_smul] at h
  apply h
  · intro q
    exact ⟨0,by simp,by simp⟩
  · intro q
    apply lift_eq
    simp
end EffectiveReflection
end

/- Note -/
namespace EffectiveReflection
noncomputable section
open OAI.NumberTheory.RankCircuits XL XL.Classic XL.Auto XL.North
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open CongruenceSubgroup ModularForm MatrixGroups UpperHalfPlane SlashAction
open scoped XL.Assembly

def lo (N m s : ℕ) : SG := SG.lower (((N/m:ℕ):ℤ) * ↑s)

lemma lower_eval (f : Music) (N m s : ℕ) :
    ((lowerRay N m s • f) 1).val = (f 1).val ∣[(2:ℤ)] lo N m s := by
  have h : lowerRay N m s = irat ((sgQ (lo N m s))⁻¹) := by
    unfold lowerRay lo
    rw [SG.sgQ_lower]
    congr 1
    apply QG.ext
    rw [QG.lower_m, QG.inv_m, QG.lower_m, ← GL2.lower_neg, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, neg_mul]
  rw [h]
  change (f (1 * _)).val = _
  rw [one_mul, ← mul_one (irat _), Sect.equiv, Tone.val_inv_sgQ]

lemma upper_eval (f : Music) (m s : ℕ) :
    ((upperRay m s • f) 1).val = (f 1).val ∣[(2:ℤ)] Umat ((s:ℚ)/m) := by
  have h : upperRay m s = irat ((QG.upper ((s:ℚ)/m))⁻¹) := by
    unfold upperRay
    congr 1
    apply QG.ext
    simp [← GL2.upper_neg]
  rw [h]
  change (f (1 * _)).val = _
  rw [one_mul, ← mul_one (irat _), Sect.equiv, Tone.val_inv_smul, rational_upper]

lemma lo_conj {N m : ℕ} (hm : m^2 ∣ N) (s : ℕ) (γ : SG) (hg : γ ∈ Gamma1 N) :
    lo N m s * γ * (lo N m s)⁻¹ ∈ Gamma0 N := by
  have hd : N ∣ (N/m)^2 := by
    have hm0 : m ∣ N := dvd_trans (dvd_pow_self m (by decide : 2 ≠ 0)) hm
    have hdiv : m ∣ N/m := by
      by_cases h : m = 0
      · simp [h]
      exact (Nat.dvd_div_iff_mul_dvd hm0).mpr (by simpa only [pow_two] using hm)
    rw [pow_two]
    exact (Nat.mul_div_cancel' hm0).symm.dvd.trans (mul_dvd_mul_right hdiv (N/m))
  have hs : ((↑(N/m):ZMod N))^2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]; exact hd
  obtain ⟨ha,hb,hc⟩ := (Gamma1_mem N γ).mp hg
  rw [Gamma0_mem]
  change (((((lo N m s).val * γ.val) * (lo N m s).val.adjugate) 1 0 : ℤ) : ZMod N) = 0
  simp only [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  change (((((N/m:ℕ):ℤ)*s*γ.val 0 0 + 1*γ.val 1 0)*1 +
    (((N/m:ℕ):ℤ)*s*γ.val 0 1 + 1*γ.val 1 1)*(-(((N/m:ℕ):ℤ)*s)) : ℤ) : ZMod N) = 0
  simp only [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_neg, Int.cast_natCast]
  rw [ha,hb,hc]
  linear_combination - (↑s)^2 * (γ.val 0 1 : ZMod N) * hs

variable {N m : ℕ} [NeZero N] {f : Music}

lemma lower_at (hf : Music.Flagged N f) (hm : m^2 ∣ N) (j : ℕ) :
    ((lowerRay N m j • f) 1).At (Gamma1 N) := by
  intro γ hg
  have h := hf.tone _ (lo_conj hm j γ hg)
  rw [lower_eval, ← SlashAction.slash_mul]
  simpa only [← SlashAction.slash_mul, inv_mul_cancel_right] using
    congrArg (fun b => b ∣[(2:ℤ)] (lo N m j)) h

theorem note_upper_lower (hf : Music.Flagged N f) (hm : m^2 ∣ N) (i j : ℕ) :
    Music.note 1 (upperRay m i • lowerRay N m j • f) =
      Complex.exp (2 * Real.pi * Complex.I / m) ^ i * Music.note 1 (lowerRay N m j • f) := by
  let g := lowerRay N m j • f
  have h : Score ((upperRay m i • g) 1).val
      (fun n => (g 1).notes n * Complex.exp (2*Real.pi*Complex.I*(((i:ℚ)/m):ℚ))^n) := by
    rw [upper_eval]
    exact (Tone.score (lower_at hf hm j)).shift _
  change ((upperRay m i • g) 1).notes 1 = _ * (g 1).notes 1
  simp only [Tone.plays h, pow_one]
  rw [mul_comm, ← Complex.exp_nat_mul]
  push_cast
  congr 2
  ring

end
end EffectiveReflection

/- Faithful -/
namespace EffectiveReflection
noncomputable section
open OAI.NumberTheory.RankCircuits XL XL.Classic XL.Auto
open scoped XL.Assembly

lemma lead_scalar {A : Atlas} {N : ℕ} [NeZero N] {f g : Music}
    (hf : Music.Lead A N f) (hA : A.Pervasive) (h1 : Music.note 1 f = 1)
    (hg : Music.Lead A N g) : ∃ r : ℂ, g = r • f := by
  refine ⟨Music.note 1 g, sub_eq_zero.mp ?_⟩
  by_contra ne
  have h := (hg.sub (hf.smul (Music.note 1 g))).first ne hA
  exact h (by simp [h1])

lemma ray_mirror {N m : ℕ} [NeZero N] [NeZero m] (hd : m ∣ N) (a : ℕ) :
    upperRay m a * irat (Music.mirror N) * lowerRay N m a = irat (Music.mirror N) := by
  have hd' : ((N/m:ℕ):ℚ) * (m:ℚ) = N := by exact_mod_cast Nat.div_mul_cancel hd
  have hm : (m:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne m
  unfold lowerRay upperRay
  rw [← map_mul, ← map_mul]
  apply congrArg irat
  apply QG.ext
  apply GL2.ext <;> simp [Music.mirror]
  field_simp
  linear_combination (a:ℚ) * hd'

lemma faithful_lower {A : Atlas} {N m : ℕ} [NeZero N] [NeZero m] {f : Music}
    (hf : Music.Lead A N f) (hA : A.Pervasive) (h1 : Music.note 1 f = 1)
    (hm : m^2 ∣ N) (a : ZMod m) (ha : lowerRay N m a.val • f = f) : a = 0 := by
  have hd : m ∣ N := (dvd_pow_self m (by decide : 2 ≠ 0)).trans hm
  let F := irat (Music.mirror N) • f
  have hf' : f ≠ 0 := fun e => one_ne_zero (h1.symm.trans (e ▸ map_zero (Music.note 1)))
  have hF : F ≠ 0 := by
    intro h
    apply hf'
    rw [← Music.mirror_twice N f, show irat (Music.mirror N) • f = 0 from h, smul_zero]
  have he : Music.Lead A N F := hf.move _ hf.level.mirror
  have h1' := he.first hF hA
  have hi : upperRay m a.val • F = F := by
    have h := congrArg (fun g : GA => g • f) (ray_mirror hd a.val)
    simp only [mul_smul,ha] at h
    exact h
  have hzero : lowerRay N m 0 = 1 := by
    unfold lowerRay
    rw [Nat.cast_zero, mul_zero, show QG.lower 0 = 1 by apply QG.ext; simp, map_one]
  have h := note_upper_lower he.level hm a.val 0
  rw [hzero, one_smul, hi] at h
  have hdv := ((Complex.isPrimitiveRoot_exp m (NeZero.ne m)).pow_eq_one_iff_dvd a.val).mp
    (mul_right_cancel₀ h1' (h.symm.trans (one_mul _).symm))
  rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_zero_iff]
  exact hdv

end
end EffectiveReflection

/- Central -/
namespace EffectiveReflection
open OAI.NumberTheory.RankCircuits.XL.Auto
open OAI.NumberTheory.RankCircuits.XL.Classic
open scoped OAI.NumberTheory.RankCircuits.XL.Assembly

theorem central {A : Atlas} {N m : ℕ} [NeZero N] [NeZero m] {f : Music}
    (hf : Music.Lead A N f) (hA : A.Pervasive) (h1 : Music.note 1 f = 1)
    (hdiag : ∀ k : KA, k ∈ (Level.gamma0 N).ka → ∃ u : (ZMod m)ˣ, ∀ i j : ZMod m,
      ig k • (upperRay m i.val • lowerRay N m j.val • f) =
        upperRay m (i*u.val).val • lowerRay N m (j*(u⁻¹).val).val • f) :
    ∀ c : ZMod m → ZMod m → ℂ,
      (∀ u : (ZMod m)ˣ, ∀ i j : ZMod m, c (i*u.val) (j*(u⁻¹).val) = c i j) →
      ∃ r : ℂ, (∑ i, ∑ j, c i j • (upperRay m i.val • lowerRay N m j.val • f)) = r • f := by
  intro c hc
  apply lead_scalar hf hA h1
  refine ⟨Fixed.of_eq_ig ?_,?_,hf.min⟩
  · intro k hk
    obtain ⟨u,hu⟩ := hdiag k hk
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv u.mulRight _ _ fun i => ?_
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (u⁻¹).mulRight _ _ fun j => ?_
    change _ = c (i*u.val) (j*(u⁻¹).val) •
      (upperRay m (i*u.val).val • lowerRay N m (j*(u⁻¹).val).val • f)
    rw [hc,smul_comm,hu]
  · apply Finset.sum_induction _ _ (fun _ _ => Music.Riff.add) Music.Riff.zero
    intro i _
    apply Finset.sum_induction _ _ (fun _ _ => Music.Riff.add) Music.Riff.zero
    intro j _
    exact ((hf.riff.move _).move _).smul _
end EffectiveReflection

/- Fourier -/
/- A diagonal scalar action forces a primitive character on the second
   coordinate. Fourier analysis in the first coordinate projects onto all
   unit frequencies and computes the translations on each of them. -/

namespace EffectiveReflection
noncomputable section
open Finset
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {m : ℕ} [NeZero m]
namespace FiniteFourier

def mode (χ : AddChar (ZMod m) ℂ) (v : ZMod m → ZMod m → V) (k j : ZMod m) :=
  ∑ i : ZMod m, χ (i * -k) • v i j

variable {χ : AddChar (ZMod m) ℂ} (hc : χ.IsPrimitive)
  {v : ZMod m → ZMod m → V}
  (hU : ∀ a, ∃ T : V →ₗ[ℂ] V, ∀ i j, T (v i j) = v (i+a) j)
  (hL : ∀ a, ∃ T : V →ₗ[ℂ] V, ∀ i j, T (v i j) = v i (j+a))
  {ℓ : V →ₗ[ℂ] ℂ} (h0 : ℓ (v 0 0) = 1)
  (he : ∀ i j : ZMod m, ℓ (v i j) = χ i * ℓ (v 0 j))
  (hs : ∀ c : ZMod m → ZMod m → ℂ,
    (∀ u : (ZMod m)ˣ, ∀ i j : ZMod m, c (i*u.val) (j*(u⁻¹).val) = c i j) →
    ∃ r : ℂ, (∑ i, ∑ j, c i j • v i j) = r • v 0 0)
  (hf : ∀ a, (∀ i j, v i (j+a) = v i j) → a = 0)

include hc he in
lemma eval_mode (k j : ZMod m) :
    ℓ (mode χ v k j) = if k = 1 then (m : ℂ) * ℓ (v 0 j) else 0 := by
  unfold mode
  rw [map_sum]
  calc
    _ = (∑ i : ZMod m, χ (i * (1-k))) * ℓ (v 0 j) := by
      rw [sum_mul]
      apply Fintype.sum_congr
      intro i
      rw [map_smul,smul_eq_mul,he,← mul_assoc,← AddChar.map_add_eq_mul]
      congr 2
      ring
    _ = _ := by
      rw [AddChar.sum_mulShift _ hc,ZMod.card]
      by_cases h : k = 1
      · simp [h]
      · simp [h,sub_eq_zero,Ne.symm h]

omit [NeZero m] in
lemma diag (u : (ZMod m)ˣ) (i j : ZMod m) :
    i*u.val * -(j*(u⁻¹).val) = i * -j := by
  rw [mul_neg,mul_neg,mul_mul_mul_comm,Units.mul_inv, mul_one]

include hc he h0 hs in
lemma units_sum :
    ∑ k : (ZMod m)ˣ, mode χ v k.val 0 = (m : ℂ) • v 0 0 := by
  let c := fun i j : ZMod m =>
    if j = 0 then ∑ k : (ZMod m)ˣ, χ (i * -k.val) else 0
  have ci (u : (ZMod m)ˣ) (i j : ZMod m) : c (i*u.val) (j*(u⁻¹).val) = c i j := by
    unfold c
    have e : j * (u⁻¹).val = 0 ↔ j = 0 := by
      refine ⟨fun h => ?_,fun h => by rw [h,zero_mul]⟩
      simpa [mul_assoc] using congrArg (fun t => t * u.val) h
    simp only [e]
    split_ifs
    · refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun k => ?_
      change χ (i * u.val * -k.val) = χ (i * -(u*k).val)
      simp only [Units.val_mul,mul_neg,mul_assoc]
    · rfl
  obtain ⟨r,hr⟩ := hs c ci
  have h : ∑ k : (ZMod m)ˣ, mode χ v k.val 0 = r • v 0 0 := by
    simp only [c,ite_smul,zero_smul,Finset.sum_ite_eq',mem_univ,ite_true,sum_smul] at hr
    rw [sum_comm] at hr
    exact hr
  have eq : (m:ℂ) = r := by
    have hh := congrArg ℓ h
    simp only [map_sum,eval_mode hc he, map_smul,smul_eq_mul,h0,mul_one,
      Units.val_eq_one] at hh
    simpa using hh
  exact h.trans (by rw [eq])

include hc he h0 hs in
lemma diag_sum :
    (∑ j, mode χ v j j) = ((m : ℂ) * ℓ (v 0 1)) • v 0 0 := by
  obtain ⟨r,hr⟩ := hs (fun i j => χ (i * -j)) (fun u i j => congrArg χ (diag u i j))
  rw [sum_comm] at hr
  have h : (∑ j, mode χ v j j) = r • v 0 0 := hr
  have eq : (m:ℂ) * ℓ (v 0 1) = r := by
    have hh := congrArg ℓ h
    simp only [map_sum,eval_mode hc he, map_smul,smul_eq_mul,h0,mul_one] at hh
    simpa using hh
  exact h.trans (by rw [eq])

lemma shift_diag (a : ZMod m) (T : V →ₗ[ℂ] V)
    (hT : ∀ i j, T (v i j) = v (i+a) j) (j : ZMod m) :
    T (mode χ v j j) = χ (a*j) • mode χ v j j := by
  unfold mode
  rw [map_sum,smul_sum]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun i => ?_
  rw [map_smul,hT,show Equiv.addRight a i = i+a from rfl,smul_smul,← AddChar.map_add_eq_mul]
  congr 2
  ring

include hc in
lemma invert (g : ZMod m → V) (k : ZMod m) :
    (∑ a : ZMod m, χ (a * -k) • (∑ j : ZMod m, χ (a*j) • g j)) = (m:ℂ) • g k := by
  have inner (j : ZMod m) : ∑ a : ZMod m, χ (a * -k + a*j) =
      if k = j then (m:ℂ) else 0 := by
    simp only [← mul_add, AddChar.sum_mulShift _ hc, neg_add_eq_zero,ZMod.card]
    split <;> simp
  simp only [smul_sum,smul_smul,← AddChar.map_add_eq_mul]
  rw [sum_comm]
  simp only [← sum_smul,inner,ite_smul,zero_smul,sum_ite_eq,mem_univ,ite_true]

include hc hU he h0 hs in
lemma eigen (k : ZMod m) :
    mode χ v k k = ℓ (v 0 1) • mode χ v k 0 := by
  have h (a : ZMod m) :
      (∑ j : ZMod m, χ (a*j) • mode χ v j j) = ((m:ℂ) * ℓ (v 0 1)) • v a 0 := by
    obtain ⟨T,hT⟩ := hU a
    have hh := congrArg T (diag_sum hc h0 he hs)
    simpa only [map_sum,shift_diag a T hT,map_smul,hT,zero_add] using hh
  apply smul_right_injective V (show (m:ℂ) ≠ 0 by exact_mod_cast NeZero.ne m)
  change (m:ℂ) • mode χ v k k = (m:ℂ) • ℓ (v 0 1) • mode χ v k 0
  rw [← invert hc (fun j => mode χ v j j) k]
  simp only [h]
  rw [smul_smul]
  unfold mode
  rw [smul_sum]
  exact Fintype.sum_congr _ _ fun _ => smul_comm _ _ _

include hL in
lemma shift_modes {w : ℂ} (h : ∀ k, mode χ v k k = w • mode χ v k 0)
    (k j : ZMod m) : mode χ v k (j + k) = w • mode χ v k j := by
  obtain ⟨T,hT⟩ := hL j
  have hh := congrArg T (h k)
  simpa only [mode,map_sum,map_smul,hT,zero_add,add_comm k j] using hh

include hL in
lemma power_modes {w : ℂ} (h : ∀ k, mode χ v k k = w • mode χ v k 0)
    (k : ZMod m) (n : ℕ) : mode χ v k ((n:ZMod m)*k) = w^n • mode χ v k 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,shift_modes hL h,ih,pow_succ',smul_smul]

include hc hU hL he h0 hs in
lemma character (n : ℕ) : ℓ (v 0 n) = ℓ (v 0 1)^n := by
  have h := congrArg ℓ (power_modes hL (eigen hc hU h0 he hs) 1 n)
  simp only [mul_one,eval_mode hc he,ite_true,h0,mul_one,map_smul,smul_eq_mul] at h
  rw [mul_comm] at h
  exact mul_right_cancel₀ (show (m:ℂ) ≠ 0 by exact_mod_cast NeZero.ne m) h

include hc hU hL he h0 hs in
lemma period (n : ℕ) (hn : ℓ (v 0 1)^n = 1) : v 0 n = v 0 0 := by
  have hh (k : (ZMod m)ˣ) : mode χ v k.val n = mode χ v k.val 0 := by
    have ht := power_modes hL (eigen hc hU h0 he hs) k.val (n * (k⁻¹).val.val)
    simpa only [Nat.cast_mul,ZMod.natCast_zmod_val,mul_assoc,Units.inv_mul,mul_one,
      pow_mul,hn,one_pow,one_smul] using ht
  have h := units_sum hc h0 he hs
  obtain ⟨T,hT⟩ := hL n
  have hm : ∑ k : (ZMod m)ˣ, mode χ v k.val n = (m:ℂ) • v 0 n := by
    simpa only [mode,map_sum,map_smul,hT,zero_add] using congrArg T h
  apply smul_right_injective V (show (m:ℂ) ≠ 0 by exact_mod_cast NeZero.ne m)
  exact hm.symm.trans ((Fintype.sum_congr _ _ hh).trans h)

include hc hU hL he h0 hs hf in
lemma primitive : IsPrimitiveRoot (ℓ (v 0 1)) m := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_,fun n hn => ?_⟩
  · rw [← character hc hU hL h0 he hs m,ZMod.natCast_self,h0]
  · apply (CharP.cast_eq_zero_iff (ZMod m) m n).mp
    apply hf
    intro i j
    obtain ⟨T,hT⟩ := hU i
    obtain ⟨S,hS⟩ := hL j
    have eq := congrArg S (congrArg T (period hc hU hL h0 he hs n hn))
    simpa only [hT,hS,zero_add,add_comm (n:ZMod m) j] using eq

end FiniteFourier

theorem fourier (v : ZMod m → ZMod m → V)
    (hU : ∀ a, ∃ T : V →ₗ[ℂ] V, ∀ i j, T (v i j) = v (i+a) j)
    (hL : ∀ a, ∃ T : V →ₗ[ℂ] V, ∀ i j, T (v i j) = v i (j+a))
    (ℓ : V →ₗ[ℂ] ℂ) (h0 : ℓ (v 0 0) = 1)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ m)
    (he : ∀ i j : ZMod m, ℓ (v i j) = ζ^i.val * ℓ (v 0 j))
    (hs : ∀ c : ZMod m → ZMod m → ℂ,
      (∀ u : (ZMod m)ˣ, ∀ i j : ZMod m, c (i*u.val) (j*(u⁻¹).val) = c i j) →
      ∃ r : ℂ, (∑ i, ∑ j, c i j • v i j) = r • v 0 0)
    (hf : ∀ a, (∀ i j, v i (j+a) = v i j) → a = 0) :
    ∃ w : ℂ, IsPrimitiveRoot w m ∧ ∀ j : ZMod m, ℓ (v 0 j) = w^j.val := by
  have hc := AddChar.zmodChar_primitive_of_primitive_root m hz
  refine ⟨_,FiniteFourier.primitive hc hU hL h0 he hs hf,fun j => ?_⟩
  simpa only [ZMod.natCast_zmod_val] using FiniteFourier.character hc hU hL h0 he hs j.val
end
end EffectiveReflection

/- Galois -/
namespace EffectiveReflection
noncomputable section
open OAI.NumberTheory.RankCircuits XL XL.Classic XL.Auto XL.North
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open CongruenceSubgroup ModularForm MatrixGroups UpperHalfPlane SlashAction
open scoped XL.Assembly

variable {N m : ℕ} [NeZero N] {f : Music}

lemma lower_matches (m : ℕ) (σ : ℂ ≃+* ℂ) (u : (ZMod N)ˣ) (hu : u = cyc N σ) :
    Matches N σ (lo N m (u : ZMod N).val) (lo N m 1) := by
  rw [Matches, ← hu]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · erw [twist_a]; rfl
  · erw [twist_b]
    change (↑(0:ℤ) : ZMod N) * u.val = ↑(0:ℤ)
    simp
  · erw [twist_c]
    change (↑u⁻¹ : ZMod N) * ↑(((N/m:ℕ):ℤ) * (u : ZMod N).val) = ↑(((N/m:ℕ):ℤ) * ((1:ℕ):ℤ))
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Nat.cast_one, mul_one]
    rw [mul_comm _ (u : ZMod N), Units.inv_mul_cancel_left]
  · erw [twist_d]; rfl

lemma conj_rational (hf : Music.Flagged N f) (hr : ∀ n, ∃ z : ℤ, Music.note n f = z)
    (σ : ℂ ≃+* ℂ) : Conjugates N σ 2 (f 1).val (f 1).val := by
  have hi := hf.sheet.tone
  have h : Weak N 2 (f 1).val := weak_gamma1 ((f 1).form hi)
  apply h.conjugates_self
  have hq := hasExpansion_one (period_of_gamma1 hi) (f 1).tuned.holo (f 1).tuned.bdd.infty
  rw [(hq.expand_one N).eq]
  apply Over.expand
  apply over_coe.mpr
  intro n
  obtain ⟨z,hz⟩ := hr n
  have he : (qExpansion 1 (f 1).val).coeff n = z := (Tone.notes_eq hi n).symm.trans hz
  rw [he]
  exact ⟨(z : ℚ), by simp⟩

lemma lower_note (hf : Music.Flagged N f) (hm : m^2 ∣ N) (j : ℕ) :
    Music.note 1 (lowerRay N m j • f) =
      (expansion N ((f 1).val ∣[(2:ℤ)] (lo N m j))).coeff (N * ((1:ℕ):ℤ)) := by
  let g := lowerRay N m j • f
  have hi := lower_at hf hm j
  have hq := hasExpansion_one (period_of_gamma1 hi) (g 1).tuned.holo (g 1).tuned.bdd.infty
  rw [← lower_eval, hq.expand_coeff, LaurentSeries.coeff_coe_powerSeries]
  exact Tone.notes_eq hi 1

lemma lower_galois (hf : Music.Flagged N f) (hr : ∀ n, ∃ z : ℤ, Music.note n f = z)
    (hm : m^2 ∣ N) {z : ℂ} (hz : IsPrimitiveRoot z m)
    (hl : ∀ s, Music.note 1 (lowerRay N m s • f) = z ^ s)
    (u : (ZMod N)ˣ) : z = z ^ ((u : ZMod N).val ^ 2) := by
  obtain ⟨g, hg⟩ := surjective_cyclHat_res u
  obtain ⟨σ, rfl⟩ := surjective_resC g
  have ha : ∀ x : ℂ, x^N = 1 → σ.toRingEquiv x = x^(u : ZMod N).val := by
    intro x hx
    rw [← hg]
    exact cyclHat_pow_complex σ hx
  have hc := (conj_rational hf hr σ.toRingEquiv).slash
    (lower_matches m _ u (cyc_unique _ _ ha))
  have hd : m ∣ N := (dvd_pow_self m (by decide : 2 ≠ 0)).trans hm
  have hroot := ha z ((hz.pow_eq_one_iff_dvd N).mpr hd)
  have eq : z ^ 1 = σ.toRingEquiv (z ^ (u:ZMod N).val) := by
    rw [← hl, ← hl, lower_note hf hm, lower_note hf hm, ← hc, auto_coeff]
  rw [pow_one, map_pow, hroot, ← pow_mul, ← pow_two] at eq
  exact eq

lemma power_coprime {m : ℕ} (hd : m ∣ N) {z : ℂ} (hz : z^m = 1)
    (h : ∀ u : (ZMod N)ˣ, z = z ^ ((u : ZMod N).val ^ 2))
    (a : ℕ) (ha : Nat.Coprime a m) : z = z^(a^2) := by
  obtain ⟨v,hv⟩ := (ZMod.isUnit_iff_coprime a m).mpr ha
  obtain ⟨u,rfl⟩ := ZMod.unitsMap_surjective hd v
  have he : (u : ZMod N).val ≡ a [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff, ← hv, ZMod.unitsMap_val,
      ← ZMod.castHom_apply (h := hd) (R := ZMod m)]
    have hv' := congrArg (ZMod.castHom hd (ZMod m)) (ZMod.natCast_zmod_val (u:ZMod N))
    rw [map_natCast] at hv'
    exact hv'
  exact (h u).trans (pow_eq_pow_of_modEq (he.pow 2) hz)

theorem galois_bound (hf : Music.Flagged N f) (hr : ∀ n, ∃ z : ℤ, Music.note n f = z)
    (hm : m^2 ∣ N) {z : ℂ} (hz : IsPrimitiveRoot z m)
    (hl : ∀ s, Music.note 1 (lowerRay N m s • f) = z ^ s)
    (hpp : ∃ p k : ℕ, Nat.Prime p ∧ m = p^k) : m ∣ 24 := by
  have hd : m ∣ N := (dvd_pow_self m (by decide : 2 ≠ 0)).trans hm
  have hx := power_coprime hd hz.pow_eq_one (lower_galois hf hr hm hz hl)
  have ne : z ≠ 0 := hz.ne_zero (Nat.pos_of_dvd_of_pos hd (NeZero.pos N)).ne'
  obtain ⟨p,k,hp,rfl⟩ := hpp
  by_cases he : p = 2
  · subst p
    have h := hx 3 (Nat.Coprime.pow_right k (by decide))
    have h8 : z^8 = 1 := by
      apply mul_right_cancel₀ ne
      rw [one_mul, ← pow_succ]
      exact h.symm
    exact ((hz.pow_eq_one_iff_dvd _).mp h8).trans (by decide : 8 ∣ 24)
  · have hc : Nat.Coprime 2 p :=
      (Nat.prime_two.coprime_iff_not_dvd).mpr
        (fun hd => he ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm)
    have h := hx 2 (hc.pow_right k)
    have h3 : z^3 = 1 := by
      apply mul_right_cancel₀ ne
      rw [one_mul, ← pow_succ]
      exact h.symm
    exact ((hz.pow_eq_one_iff_dvd _).mp h3).trans (by decide : 3 ∣ 24)

end
end EffectiveReflection

/- GaloisMod -/
namespace EffectiveReflection
noncomputable section
open OAI.NumberTheory.RankCircuits XL XL.Classic XL.Auto
open CongruenceSubgroup

variable {N m : ℕ} [NeZero N] {f : Music}

lemma lowerRay_periodic (hf : Music.Flagged N f) (hd : m ∣ N) (s : ℕ) :
    lowerRay N m s • f = lowerRay N m (s % m) • f := by
  let γ := SG.lower (-((N:ℤ) * (s/m:ℕ)))
  have hg : γ ∈ Gamma0 N := by
    rw [Gamma0_mem]
    change ((↑(-((N:ℤ) * (s/m:ℕ)) : ℤ)) : ZMod N) = 0
    simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, neg_zero]
  have hg' : irat (sgQ γ) • f = f := by
    rw [irat_sgQ]
    exact hf.eq_ig ((sgK_mem_gamma0 N γ).mpr hg)
  have eq : lowerRay N m s = lowerRay N m (s % m) * irat (sgQ γ) := by
    unfold lowerRay γ
    rw [SG.sgQ_lower, ← map_mul, ← QG.lower_add]
    congr 2
    have e : ((N/m:ℕ):ℚ) * m = N := by exact_mod_cast Nat.div_mul_cancel hd
    have b : ((s % m:ℕ):ℚ) + m * ((s/m:ℕ):ℚ) = s := by exact_mod_cast Nat.mod_add_div s m
    rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    linear_combination ((N/m:ℕ):ℚ) * b - ((s/m:ℕ):ℚ) * e
  rw [eq,mul_smul,hg']

theorem galois_bound_mod (hf : Music.Flagged N f) (hr : ∀ n, ∃ z : ℤ, Music.note n f = z)
    (hm : m^2 ∣ N) {z : ℂ} (hz : IsPrimitiveRoot z m)
    (hl : ∀ j : ZMod m, Music.note 1 (lowerRay N m j.val • f) = z ^ j.val)
    (hpp : ∃ p k : ℕ, Nat.Prime p ∧ m = p^k) : m ∣ 24 := by
  have hd : m ∣ N := (dvd_pow_self m (by decide : 2 ≠ 0)).trans hm
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) hd⟩
  apply galois_bound hf hr hm hz _ hpp
  intro s
  have h := hl (s : ZMod m)
  rw [ZMod.val_natCast] at h
  rw [lowerRay_periodic hf hd, h]
  exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hz.pow_eq_one

end
end EffectiveReflection

/- BoundAux -/
namespace EffectiveReflection
noncomputable section
open OAI.NumberTheory.RankCircuits XL XL.Auto XL.Classic

lemma upper_at_zero (m : ℕ) : upperRay m 0 = 1 := by
  unfold upperRay
  rw [Nat.cast_zero,zero_div,neg_zero,show QG.upper 0 = 1 by apply QG.ext; simp,map_one]

lemma lower_at_zero (N m : ℕ) : lowerRay N m 0 = 1 := by
  unfold lowerRay
  rw [Nat.cast_zero,mul_zero,show QG.lower 0 = 1 by apply QG.ext; simp,map_one]

def translateMusic (g : GA) : Music →ₗ[ℂ] Music where
  toFun f := g • f
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _

theorem bound_aux {A : Atlas} {N m : ℕ} [NeZero N] [NeZero m] {f : Music}
    (hf : Music.Lead A N f) (hA : A.Pervasive) (h1 : Music.note 1 f = 1)
    (hr : ∀ n, ∃ z : ℤ, Music.note n f = z) (hm : m^4 ∣ N)
    (hpp : ∃ p k : ℕ, Nat.Prime p ∧ m = p^k)
    (hdiag : ∀ k : KA, k ∈ (Level.gamma0 N).ka → ∃ u : (ZMod m)ˣ, ∀ i j : ZMod m,
      ig k • (upperRay m i.val • lowerRay N m j.val • f) =
        upperRay m (i*u.val).val • lowerRay N m (j*(u⁻¹).val).val • f)
    (hU : ∀ a i j : ZMod m, upperRay m a.val • (upperRay m i.val • lowerRay N m j.val • f) =
      upperRay m (i+a).val • lowerRay N m j.val • f)
    (hL : ∀ a i j : ZMod m, lowerRay N m a.val • (upperRay m i.val • lowerRay N m j.val • f) =
      upperRay m i.val • lowerRay N m (j+a).val • f) : m ∣ 24 := by
  let v := fun i j : ZMod m => upperRay m i.val • lowerRay N m j.val • f
  have h0 (j : ZMod m) : v 0 j = lowerRay N m j.val • f := by
    simp [v,upper_at_zero]
  have h00 : v 0 0 = f := by rw [h0,ZMod.val_zero,lower_at_zero,one_smul]
  have hm2 : m^2 ∣ N := (pow_dvd_pow m (by decide : 2 ≤ 4)).trans hm
  have hs : ∀ c : ZMod m → ZMod m → ℂ,
      (∀ u : (ZMod m)ˣ, ∀ i j : ZMod m, c (i*u.val) (j*(u⁻¹).val) = c i j) →
      ∃ r : ℂ, (∑ i, ∑ j, c i j • v i j) = r • v 0 0 := by
    rw [h00]
    exact central hf hA h1 hdiag
  have hz := Complex.isPrimitiveRoot_exp m (NeZero.ne m)
  have he (i j : ZMod m) : Music.note 1 (v i j) =
      Complex.exp (2 * Real.pi * Complex.I / m) ^ i.val * Music.note 1 (v 0 j) := by
    rw [h0]
    exact note_upper_lower hf.level hm2 i.val j.val
  have hfree (a : ZMod m) (h : ∀ i j, v i (j+a) = v i j) : a = 0 := by
    apply faithful_lower hf hA h1 hm2
    simpa only [zero_add, h00, h0] using h 0 0
  obtain ⟨w,hw,hw'⟩ := fourier v
    (fun a => ⟨translateMusic (upperRay m a.val),hU a⟩)
    (fun a => ⟨translateMusic (lowerRay N m a.val),hL a⟩)
    (Music.note 1) (h00 ▸ h1) hz he hs hfree
  exact galois_bound_mod hf.level hr hm2 hw (fun j => by rw [← h0,hw']) hpp

end
end EffectiveReflection

theorem Conjectures.CenterManuscripts.RankReflectionData : (by
  classical
  exact let A := ℚ × ℚ × ℚ × ℚ × ℚ; let W := fun a : A => (⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩ : WeierstrassCurve ℚ); let v := fun (N n : ℕ) (t : ℝ) => Real.exp (-(2 * Real.pi / Real.sqrt (N : ℝ)) * (n : ℝ) * t); let F := fun (N : ℕ) (b : ℕ → ℤ) (t : ℝ) => ∑' n : ℕ, (b (n+1) : ℝ) * v N (n+1) t; let FE := fun (N : ℕ) (w : Bool) (b : ℕ → ℤ) => ∀ t : ℝ, 0 < t → F N b (1/t) = (if w then (1 : ℝ) else -1) * t^2 * F N b t; ∃ d : A → ℕ × Bool, Computable d ∧ ∀ a : A, ∀ [h : (W a).IsElliptic], 0 < (d a).1 ∧ FE (d a).1 (d a).2 (fun n => (W a).LFunction n)) := by
  apply EffectiveReflection.finish
  intro A N hN f hf hA h1 hr m hm hpp
  haveI : NeZero m := ⟨fun e => by
    subst m
    simp [NeZero.ne N] at hm⟩
  exact EffectiveReflection.bound_aux hf hA h1 hr hm hpp
    (EffectiveReflection.diag_action hm hf.level)
    (EffectiveReflection.upper_action hm hf.level)
    (EffectiveReflection.lower_action hm hf.level)
