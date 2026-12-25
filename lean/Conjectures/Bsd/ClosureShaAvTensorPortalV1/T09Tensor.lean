import Conjectures.Bsd.ClosureShaAvTensorPortalV1.T01Tensor
import Conjectures.Bsd.ClosureShaAvTensorPortalV1.T06Tensor
import Conjectures.Bsd.ClosureShaAvTensorPortalV1.T07Tensor
import Conjectures.Bsd.ClosureShaAvTensorPortalV1.T08Tensor
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.Basic

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF.Tensor
open Conjectures.Bsd.ShaAvTensorV1.AR Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

open Test

def score (s : Site w B) : ℕ → ℝ :=
  Function.extend code (result s (.refl _)) (fun _ => 0)

lemma score_code (s : Site w B) (x : Test V) :
    score s x.code = x.result s (.refl _) :=
  code_injective.extend_apply ..

lemma score_default (s : Site w B) {n} (hn : n ∉ Set.range (code (V := V))) :
    score s n = 0 :=
  Function.extend_apply' _ _ _ hn

lemma score_transfer {v} {t : Site w B} (f : Transfer ultra v t) (n) :
    Tendsto (fun i => score (v i) n) ultra (𝓝 (score t n)) := by
  by_cases h : n ∈ Set.range (code (V := V))
  · obtain ⟨x, rfl⟩ := h
    simp only [score_code]
    exact result_transfer f _ x
  · simp only [score_default _ h]
    exact tendsto_const_nhds

variable {s : Site w B} {t : Bool → Site w B} {l : s.X} {H : s.L}
variable (f : Comparison s t l H) (e : ℕ ↪ ℕ)

structure Match (x : Test V) : Prop where
  res (i) : x.result (t i) (.refl _) = x.result s e
  trace (i) : len (x.eval (t i) (.refl _)) = len (x.eval s e)
  map (i) : f.g i (x.eval s e) = x.eval (t i) (.refl _)

private lemma match_normal (x : Test V)
    (trace : ∀ (u : Site w B) d, x.result u d = len (x.eval u d))
    (max : ∀ i, x.result (t i) (.refl _) ≤ x.result s e)
    (le : ∀ i, f.g i (x.eval s e) ≤ x.eval (t i) (.refl _)) : Match f e x := by
  simp only [trace] at max
  have h := f.match_len le max
  exact ⟨fun i => by rw [trace, trace, (h i).1], fun i => (h i).1, fun i => (h i).2⟩

variable (down : ∀ i, Before (score (t i)) (score s))
include down

private lemma max_of_match (x : Test V) (ih : ∀ y : Test V, y.code < x.code → Match f e y)
    (i) : x.result (t i) (.refl _) ≤ x.result s e := by
  rw [← x.result_rename s e, ← score_code, ← score_code]
  refine down i x.code fun k hk => ?_
  by_cases h : k ∈ Set.range (code (V := V))
  · obtain ⟨y, rfl⟩ := h
    rw [score_code, score_code, (ih y hk).res, y.result_rename s e]
  · rw [score_default _ h, score_default _ h]

lemma match_test (x : Test V)
    (nn : ∀ q, (atom q).code ≤ x.code → 0 ≤ f.surplus e (question q)) :
    Match f e x := by
  induction x using (measure (code (V := V))).wf.induction with
  | h x ih =>
    have previous (y : Test V) (hy : y.code < x.code) : Match f e y :=
      ih y hy (fun q hq => nn q (hq.trans hy.le))
    clear ih
    have max := max_of_match f e down x previous
    cases x with
    | atom q =>
      simp only [result, eval_atom] at max
      simp only [eval] at max
      have h := f.match_atom max (nn q le_rfl)
      constructor
      · intro i
        simp only [result, eval_atom]
        rw [eval]
        exact (h i).1
      · simp [eval, Site.len_atom]
      · intro i
        rw [eval_atom, eval]
        exact (h i).2
    | zero =>
      apply match_normal f e _ (fun _ _ => rfl) max
      simp [eval, f.zero]
    | lift x a =>
      apply match_normal f e _ (fun _ _ => rfl) max
      intro i
      rw [eval, eval, f.g_shift, (previous x (lt_code_lift x a)).map]
    | stretch x a =>
      apply match_normal f e _ (fun _ _ => rfl) max
      intro i
      rw [eval, eval, f.g_dil, (previous x (lt_code_stretch x a)).map]
    | meet x y =>
      apply match_normal f e _ (fun _ _ => rfl) max
      intro i
      rw [eval, eval, ← (previous x (lt_code_meet₁ x y)).map, ← (previous y (lt_code_meet₂ x y)).map]
      exact (f.mono i).map_inf_le ..
    | join x y =>
      simp only [result, neg_le_neg_iff] at max
      have le (i) : (join x y).eval (t i) (.refl _) ≤ f.g i ((join x y).eval s e) := by
        rw [eval, eval, ← (previous x (lt_code_join₁ x y)).map, ← (previous y (lt_code_join₂ x y)).map]
        exact (f.mono i).le_map_sup ..
      have h := f.match_neg le max
      exact ⟨fun i => congrArg Neg.neg (h i).1, fun i => (h i).1, fun i => (h i).2⟩

lemma energy_bound (q : Query V)
    (nn : ∀ r, (atom r).code < (atom q).code → 0 ≤ f.surplus e (question r)) :
    f.avgEnergy (question q) ≤ size (s.atom (readdr e (question q))) ^ 2 := by
  have max := max_of_match f e down (atom q) (fun y hy =>
    match_test f e down y (fun r hr => nn r (hr.trans_lt hy)))
  simp only [result, eval_atom] at max
  simp only [eval] at max
  exact f.avgEnergy_le max

lemma conditional_test (nn : ∀ q, 0 ≤ f.surplus e (question q)) (x : Test V) :
    pair (indic H) (x.eval s e) = len H * len (x.eval s e) := by
  have h := match_test f e down x (fun q _ => nn q)
  rw [f.conditional, h.map, h.trace]

end Conjectures.Bsd.ShaAvTensorV1.SF.Tensor
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF.Tensor
open Conjectures.Bsd.ShaAvTensorV1.AR Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

open Test

variable {s : Site w B} {t : Bool → Site w B} {e : ℕ ↪ ℕ}

lemma main_surplus {c d : V → Chamber} (good : Good s c)
    (hd : ∀ v, (d v).On (Set.range e)ᶜ)
    {H} {f : Comparison s t (s.atom d) H} (hf : f.Main e d) :
    0 ≤ f.surplus e c := by
  apply le_trans _ (hf.lower c)
  have : pair (s.atom d) (s.atom (readdr e c)) = 0 := (good e d hd).1
  rw [this, neg_zero]

lemma aux_surplus {c : V → Chamber} (good : Good s c)
    {y : s.X} (hy : s.Term (Set.range e)ᶜ y)
    (zero : pair y (s.atom (readdr e c)) = 0)
    {H} {f : Comparison s t (s.aux y) H} (hf : f.Auxiliary e y) :
    0 ≤ f.surplus e c := by
  apply le_trans _ (hf.lower c)
  rw [zero]
  refine sub_nonneg.mpr (good.center e _ (fun g hg => ?_))
  rw [← s.aux_act, hy.fixed hg disjoint_compl_right]

namespace Optimal
variable (opt : Optimal score s)
include opt

private lemma infinitesimal (q : Query V)
    (ih : ∀ r, (atom r).code < (atom q).code → Good s (question r))
    (d : V → Chamber) (hd : ∀ v, (d v).On (Set.range e)ᶜ) :
    pair (s.atom d) (s.atom (readdr e (question q))) ≤ 0 := by
  let y := s.atom d
  let x := s.atom (readdr e (question q))
  have bound (a : ℝ) (ha : 0 < a) : pair y x ≤ a * (size y ^ 2 / 2) := by
    have hy : s.Term (Set.range e)ᶜ (dil a y) := (Site.Term.atom d hd).dil _
    obtain ⟨_, down, f, hf⟩ := opt.auxiliary e _ hy 0
    have E := energy_bound f e down q (by
      intro r h
      refine aux_surplus (ih r h) hy ?_ hf
      have zero : pair y (s.atom (readdr e (question r))) = 0 := (ih r h e d hd).1
      rw [pair_dil_left ha.le, zero, mul_zero])
    apply le_of_mul_le_mul_left _ ha
    rw [← pair_dil_left ha.le]
    apply le_trans (f.auxiliary_estimate hf E)
    apply le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (size_nonneg _) (s.aux_size _) 2)
      (by norm_num))
    rw [size_dil ha.le]
    exact le_of_eq (by ring)
  have lim : Tendsto (fun a => a * (size y ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h.mul_const (size y ^ 2 / 2)
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall bound)

lemma atom_good (q : Query V) : Good s (question q) := by
  induction q using (measure (fun r : Query V => (atom r).code)).wf.induction with
  | h q ih =>
    intro e d hd
    let c := readdr e (question q)
    let x := s.atom c
    let y := s.atom d
    let z := s.price (fun v => cadd (s.meter.eval (c v)) (s.meter.eval (d v)))
    obtain ⟨_, down, f, hf⟩ := opt.main e d hd 0
    have E := energy_bound f e down q (fun r h => main_surplus (ih r h) hd hf)
    have zero : pair y x = 0 := (opt.infinitesimal q ih d hd).antisymm
      (neg_nonpos.mp ((hf.lower _).trans (f.surplus_nonpos E)))
    have energy : size z ^ 2 ≤ size x ^ 2 + size y ^ 2 :=
      (hf.energy _).trans (add_le_add E le_rfl)
    have hc : ∀ v, (c v).On (Set.range e) := fun _ => Chamber.rename_range ..
    have px : size x ^ 2 ≤ pair z x := s.price_inc disjoint_compl_right c d hc hd
    have py : size y ^ 2 ≤ pair z y := by
      rw [show z = s.price (fun v => cadd (s.meter.eval (d v)) (s.meter.eval (c v))) from
        congrArg s.price (funext fun v => cadd_comm ..)]
      exact s.price_inc disjoint_compl_left d c hd hc
    change pair y x = 0 ∧ z = cadd x y
    refine ⟨zero, eq_cadd ?_⟩
    rw [pair_comm x y, pair_comm x z, pair_comm y z]
    linarith only [zero, energy, px, py]

end Optimal
end Conjectures.Bsd.ShaAvTensorV1.SF.Tensor
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF.Tensor
open Conjectures.Bsd.ShaAvTensorV1.AR Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

namespace Optimal

open Set hiding pair_comm

variable {s : Site w B} {A D : Set ℕ}

lemma slice {e : ℕ ↪ ℕ} (l : s.X)
    (twist : ∀ r, ∃ t, (∀ i, Before (score (t i)) (score s)) ∧
      ∃ f : Comparison s t l (cut l r), ∀ q, 0 ≤ f.surplus e (question q))
    {x : s.X} (hx : x ∈ closure (range (Test.eval s e))) :
    pair l x = len l * len x := by
  apply pair_eq_prod s.normalized
  intro r
  obtain ⟨_, down, f, nn⟩ := twist r
  have closed : IsClosed {z : s.X | pair (ind (cut l r)) z = len (cut l r) * len z} :=
    isClosed_eq (continuous_pair_comp continuous_const continuous_id)
      (continuous_const.mul continuous_len)
  exact closure_minimal (range_subset_iff.mpr (conditional_test f e down nn)) closed hx

variable (opt : Optimal score s)
include opt

lemma atom_term (h : Disjoint A D) {x : s.X} (hx : s.Term A x)
    {d : V → Chamber} (hd : ∀ v, (d v).On D) : pair x (s.atom d) = 0 := by
  obtain ⟨_, af, ha, hx'⟩ := hx.finite
  obtain ⟨_, df, hD, hd'⟩ := chamber_finite hd
  obtain ⟨e, he, avoid⟩ := embedding_fix af df (h.mono ha hD)
  have outside := fun v => (hd' v).mono avoid
  have fact := slice (s.atom d) (fun r => by
      obtain ⟨_, down, f, hf⟩ := opt.main e d outside r
      exact ⟨_, down, f, fun q => main_surplus (opt.atom_good q) outside hf⟩)
    (term_approx s he hx')
  rw [pair_comm, fact, s.len_atom, zero_mul]

lemma aux_term (h : Disjoint D A) {x y : s.X} (hy : s.Term D y) (hx : s.Term A x) :
    pair (s.aux y) x = len (s.aux y) * len x := by
  obtain ⟨_, af, ha, hx'⟩ := hx.finite
  obtain ⟨_, df, hd, hy'⟩ := hy.finite
  obtain ⟨e, he, avoid⟩ := embedding_fix af df (h.symm.mono ha hd)
  have outside := hy'.mono avoid
  refine slice (s.aux y) ?_ (term_approx s he hx')
  intro r
  obtain ⟨_, down, f, hf⟩ := opt.auxiliary e y outside r
  exact ⟨_, down, f, fun q => aux_surplus (opt.atom_good q) outside
    (opt.atom_term disjoint_compl_left outside (fun _ => Chamber.rename_range ..)) hf⟩

lemma term_pair (h : Disjoint A D) {x y : s.X} (hx : s.Term A x) (hy : s.Term D y) :
    pair x y = len x * len y := by
  have closed : IsClosed {z | pair z y = len z * len y} :=
    isClosed_eq (continuous_pair_comp continuous_id continuous_const)
      (continuous_len.mul continuous_const)
  apply closed.mem_of_tendsto (s.aux_asymptote x)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hi := inv_nonneg.mpr ht
  rw [pair_dil_left hi, len_dil hi, opt.aux_term h (hx.dil t) hy, mul_assoc]

lemma price_add (h : Disjoint A D) {x y : V → s.X}
    (hx : ∀ v, s.meter.Ch A (x v)) (hy : ∀ v, s.meter.Ch D (y v)) :
    s.price (fun v => cadd (x v) (y v)) = cadd (s.price x) (s.price y) := by
  choose c hc ex using hx
  choose d hd ey using hy
  obtain ⟨_, af, ha, hc'⟩ := chamber_finite hc
  obtain ⟨_, df, hD, hd'⟩ := chamber_finite hd
  obtain ⟨e, he, avoid⟩ := embedding_fix af df (h.mono ha hD)
  obtain ⟨q, lim⟩ := fixed_samples s he c hc'
  rw [← show s.meter.eval ∘ d = y from funext ey, ← show s.meter.eval ∘ c = x from funext ex]
  let Y := s.meter.eval ∘ d
  have pc := s.price_continuous
  have closed : IsClosed {X : V → s.X |
      s.price (fun v => cadd (X v) (Y v)) = cadd (s.price X) (s.price Y)} :=
    isClosed_eq
      (pc.comp (continuous_pi fun v => continuous_cadd_comp (continuous_apply v) continuous_const))
      (continuous_cadd_comp pc continuous_const)
  exact closed.mem_of_tendsto lim (.of_forall fun n =>
    (opt.atom_good (q n) e d (fun v => (hd' v).mono avoid)).2)

end Optimal
end Conjectures.Bsd.ShaAvTensorV1.SF.Tensor
end
end
end

section

section
noncomputable section
namespace Conjectures.Bsd.ShaAvTensorV1.SF

open Conjectures.Bsd.ShaAvTensorV1.AR
open scoped unitInterval

inductive Blend (α : Type*) where
  | leaf (a : α)
  | fork (l r : Blend α) (t : I)

namespace Blend

variable {α X : Type*}

def eval [Cat X] (f : α → X) : Blend α → X
  | .leaf a => f a
  | .fork l r t => chord (eval f l) (eval f r) t

def avg (f : α → ℝ) : Blend α → ℝ
  | .leaf a => f a
  | .fork l r t => (1 - (t : ℝ)) * avg f l + t * avg f r

end Blend
end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF

def scale (q : ℚ) : ℝ := Real.exp q

theorem scale_pos (q : ℚ) : 0 < scale q := Real.exp_pos _

theorem scale_add (p q : ℚ) : scale (p + q) = scale p * scale q := by
  rw [scale, Rat.cast_add, Real.exp_add]
  rfl

end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF

namespace Tensor.Grids
open Filter Topology

def count (n : ℕ) : ℕ := (n+1) * n.factorial
def point (n i : ℕ) : ℚ := -(n:ℚ) - i / (n.factorial : ℚ)

lemma pos (n) : 0 < (count n : ℝ) := by
  have := n.factorial_pos
  unfold count
  positivity

def avg (n : ℕ) : (ℚ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ i ∈ Finset.range (count n), f (point n i)) / count n
  map_add' := by intros; simp [Finset.sum_add_distrib, add_div]
  map_smul' := by intros; simp [← Finset.mul_sum, mul_div_assoc]

lemma avg_apply (n) (f) : avg n f =
    (∑ i ∈ Finset.range (count n), f (point n i)) / count n := rfl

lemma const (n : ℕ) (c : ℝ) : avg n (fun _ => c) = c := by
  simp [avg_apply, (pos n).ne']

lemma mono (n) : Monotone (avg n) := by
  intro f g h
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun _ _ => h _)) (pos n).le

lemma fee {B : Type*} {bill : ℚ → (B → ℝ) → ℝ} (hf : ∀ q, IsFee (bill q))
    (n) : IsFee (fun b => avg n (bill · b)) :=
  (IsFee.sum (fun _ _ => hf _)).div_const (pos n).le

private lemma boundary {f : ℕ → ℝ} {C : ℝ} (hf : ∀ i, |f i| ≤ C) (n k : ℕ) :
    |(∑ i ∈ Finset.range n, f (k+i)) - ∑ i ∈ Finset.range n, f i| ≤ k * (2*C) := by
  have e := (Finset.sum_range_add f k n).symm
  rw [add_comm k n, Finset.sum_range_add] at e
  have bound (g : ℕ → ℕ) : |∑ i ∈ Finset.range k, f (g i)| ≤ k * C := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun i _ => hf _)).trans ?_)
    simp
  obtain ⟨h1,h2⟩ := abs_le.mp (bound (n + ·))
  obtain ⟨h3,h4⟩ := abs_le.mp (bound (fun i => i))
  rw [abs_le]
  constructor <;> linarith

private lemma match_index {p : ℚ} (hp : 0 ≤ p) {n : ℕ} (hn : p.den ≤ n) :
    ∃ k : ℕ, (k : ℚ) = p * n.factorial := by
  obtain ⟨m,hm⟩ := Nat.dvd_factorial p.den_pos hn
  refine ⟨p.num.toNat * m, ?_⟩
  have he : (p.num.toNat : ℚ) = p.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hp)
  rw [hm, Nat.cast_mul, Nat.cast_mul, he, ← p.den_mul_eq_num]
  ring

private lemma tendsto_sub_nonneg {p : ℚ} (hp : 0 ≤ p)
    {f : ℚ → ℝ} {C : ℝ} (hf : ∀ q, |f q| ≤ C) :
    Tendsto (fun n => avg n (fun q => f (q - p)) - avg n f) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun n : ℕ => p * (2*C) / ((n:ℝ)+1)) ?_
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_ge_atTop p.den] with n hn
  obtain ⟨k,hk⟩ := match_index hp hn
  have := n.factorial_pos
  have step (i) : point n i - p = point n (k+i) := by
    rw [point, point, Nat.cast_add, hk]
    field_simp
    ring
  simp only [Real.norm_eq_abs, avg_apply, step, ← sub_div, abs_div, abs_of_pos (pos n)]
  refine (div_le_div_of_nonneg_right (boundary (f := f ∘ point n) (fun i => hf _) _ k)
    (pos n).le).trans ?_
  have hk' : (k:ℝ) = p * (n.factorial:ℝ) := by exact_mod_cast hk
  rw [hk', count]
  push_cast
  apply le_of_eq
  field_simp

lemma tendsto_translate (p : ℚ) {f : ℚ → ℝ} {C : ℝ} (hf : ∀ q, |f q| ≤ C) :
    Tendsto (fun n => avg n (fun q => f (q + p)) - avg n f) atTop (𝓝 0) := by
  rcases le_total p 0 with h|h
  · simpa using tendsto_sub_nonneg (neg_nonneg.mpr h) hf
  · simpa using (tendsto_sub_nonneg h (f := fun q => f (q+p)) (fun q => hf _)).neg

end Tensor.Grids
end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF
namespace Tensor.Grids
open Conjectures.Bsd.ShaAvTensorV1.AR Conjectures.Bsd.ShaAvTensorV1.CAT Filter Topology
open scoped unitInterval

lemma upper {f : ℚ → ℝ} {c : ℝ} (h : ∀ q, f q ≤ c) (n : ℕ) :
    avg n f ≤ c := (mono n h).trans (const n c).le

lemma lower {f : ℚ → ℝ} {c : ℝ} (h : ∀ q, c ≤ f q) (n : ℕ) :
    c ≤ avg n f := (const n c).ge.trans (mono n h)

structure Family (X : Type*) [Cat X] where
  f : ℚ → X
  bdd : ∃ B, ∀ q, size (f q) ≤ B

namespace Family
variable {X : Type*} [Cat X]
variable (a : Family X) (u : Ultrafilter ℕ)

lemma bdd_dist (x : X) : ∃ B, ∀ q, dist (a.f q) x ≤ B := by
  obtain ⟨B,hB⟩ := a.bdd
  exact ⟨B + dist 0 x, fun q => (dist_triangle _ 0 x).trans (add_le_add (hB q) le_rfl)⟩

def cost (x : X) (q : ℚ) : ℝ := dist (a.f q) x ^ 2

def energy (x : X) : ℝ := limUnder (u : Filter ℕ) (fun n => avg n (a.cost x))

lemma avg_cost_nn (x : X) (n) : 0 ≤ avg n (a.cost x) := lower (fun _ => sq_nonneg _) _

lemma tendsto (x : X) :
    Tendsto (fun n => avg n (a.cost x)) ↑u (𝓝 (a.energy u x)) := by
  obtain ⟨B,hB⟩ := a.bdd_dist x
  have mem (n) : avg n (a.cost x) ∈ Set.Icc 0 (B^2) :=
    ⟨a.avg_cost_nn _ _, upper (fun q => pow_le_pow_left₀ dist_nonneg (hB q) _) _⟩
  obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds'
    (u.map (fun n => avg n (a.cost x))) (show Set.Icc 0 (B^2) ∈ _ from
      Eventually.of_forall (f := (u : Filter ℕ)) mem)
  exact tendsto_nhds_limUnder ⟨z,hz⟩

lemma energy_nn (x : X) : 0 ≤ a.energy u x :=
  ge_of_tendsto' (a.tendsto u x) (a.avg_cost_nn x)

lemma quad : Quad Set.univ (a.energy u) := by
  intro x _ y _ t
  refine le_of_tendsto_of_tendsto' (a.tendsto _ _)
    ((((a.tendsto u x).const_mul _).add ((a.tendsto u y).const_mul _)).sub_const _) (fun n => ?_)
  have h : a.cost (chord x y t) ≤ (1 - (t:ℝ)) • a.cost x + (t:ℝ) • a.cost y -
    (fun _ => (1 - (t:ℝ)) * t * dist x y ^ 2) := fun q => cn x y t _
  simpa [const] using mono n h

lemma closed (r : ℝ) : IsClosed {x | a.energy u x ≤ r} := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  obtain ⟨B,hB⟩ := a.bdd_dist z
  have inc : closure {x | a.energy u x ≤ r} ⊆
      {x | a.energy u z ≤ r + 2 * dist x z * B} := by
    refine closure_minimal ?_ (isClosed_le continuous_const (by fun_prop))
    intro x (hx : a.energy u x ≤ r)
    refine le_trans ?_ (add_le_add hx le_rfl)
    refine le_of_tendsto_of_tendsto' (a.tendsto u z) ((a.tendsto u x).add_const _) (fun n => ?_)
    rw [← sub_le_iff_le_add', ← map_sub]
    refine upper (fun q => ?_) _
    change dist (a.f q) z ^ 2 - dist (a.f q) x ^ 2 ≤ _
    nlinarith [hB q, dist_nonneg (x := x) (y := z), dist_triangle (a.f q) x z,
      dist_nonneg (x := a.f q) (y := z), sq_nonneg (dist (a.f q) x - dist (a.f q) z)]
  simpa using inc hz

lemma hasMin : ∃ x ∈ Set.univ, IsMinOn (a.energy u) Set.univ x := by
  refine (a.quad u).exists_min .univ isClosed_univ.isComplete ⟨0,trivial⟩ ?_
    (fun r => isClosed_univ.inter (a.closed u r))
  use 0
  rintro _ ⟨x,_,rfl⟩
  exact a.energy_nn u x

def center : X := (a.hasMin u).choose

lemma minimal (x : X) : a.energy u (a.center u) ≤ a.energy u x :=
  (a.hasMin u).choose_spec.2 (Set.mem_univ x)

lemma unique {x : X} (h : a.energy u x ≤ a.energy u (a.center u)) :
    x = a.center u :=
  (a.quad u).unique .univ trivial (fun _ _ => a.minimal u _) trivial h

lemma reindex {a b : Family X} {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    (p : ℚ) (e : ∀ q, a.f (q + p) = b.f q) :
    a.center u = b.center u := by
  have key (x : X) : b.energy u x = a.energy u x := by
    rw [← sub_eq_zero]
    obtain ⟨B,hB⟩ := a.bdd_dist x
    have h (q) : |a.cost x q| ≤ B ^ 2 := by
      rw [cost, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ dist_nonneg (hB q) _
    have ht := (tendsto_translate p h).mono_left hu
    have e' : (fun q => a.cost x (q+p)) = b.cost x := by funext q; simp only [cost, e]
    rw [e'] at ht
    exact tendsto_nhds_unique ((b.tendsto u x).sub (a.tendsto u x)) ht
  apply b.unique
  rw [key, key]
  exact a.minimal u _

end Family
end Tensor.Grids
end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF
namespace Tensor.Grids
open Conjectures.Bsd.ShaAvTensorV1.AR Conjectures.Bsd.ShaAvTensorV1.CAT Filter Topology
open scoped unitInterval

variable {X : Type*} [Cat X] (u : Ultrafilter ℕ)
namespace Family
variable (a : Family X)

def error (t : Blend ℚ) := dist (a.center u) (t.eval a.f) ^ 2

lemma step (t : Blend ℚ) (s : I) :
    ∃ L : ℕ → ℝ, Tendsto L ↑u
        (𝓝 ((1 - (s:ℝ)) * a.error u t + (s:ℝ)^2 * a.energy u (a.center u))) ∧
      ∀ n, avg n (fun q => a.error u (t.fork (.leaf q) s)) ≤ L n := by
  let x := t.eval a.f
  let z := a.center u
  let rhs := (1 - (s:ℝ)) * a.error u t
  let k := (1 - (s:ℝ)) * s
  have hk : 0 ≤ k := mul_nonneg (sub_nonneg.mpr s.2.2) s.2.1
  refine ⟨fun n => rhs + s * avg n (a.cost z) - k * avg n (a.cost x) +
    k * (a.energy u x - a.energy u z), ?_, ?_⟩
  · have e : rhs + (s:ℝ)^2 * a.energy u z = rhs + s * a.energy u z -
        k * a.energy u x + k * (a.energy u x - a.energy u z) := by unfold k; ring
    rw [e]
    exact ((((a.tendsto _ _).const_mul _).const_add rhs).sub
      ((a.tendsto _ _).const_mul _)).add_const _
  · intro n
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg hk (sub_nonneg.mpr (a.minimal u x)))
    have h : (fun q => a.error u (t.fork (.leaf q) s)) ≤
        (fun _ => rhs) + (s:ℝ) • a.cost z - k • a.cost x := by
      intro q
      have he := cn x (a.f q) s z
      rw [dist_comm z (a.f q), dist_comm x (a.f q)] at he
      exact he
    simpa [const] using mono n h

end Family

private lemma descent {c : Blend ℚ → ℝ} (D R : ℝ)
    (step : ∀ t (s : I), iInf c ≤ (1 - (s:ℝ)) * c t + s * R + (s:ℝ)^2 * D)
    {r : ℝ} (hr : R < r) :
    ∃ t, c t < r := by
  have := Nonempty.intro (Blend.leaf (0 : ℚ))
  obtain ⟨s,hs,hs'⟩ := exists_between
    (show 0 < min 1 ((r - R) / (|D| + 1)) by
      exact lt_min zero_lt_one (div_pos (by linarith) (by positivity)))
  obtain ⟨s1,h⟩ := lt_min_iff.mp hs'
  rw [lt_div_iff₀ (by positivity)] at h
  obtain ⟨t,ht⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (iInf c) (sq_pos_of_pos hs))
  have h' := step t ⟨s,hs.le,s1.le⟩
  change _ ≤ (1 - s) * _ + s * _ + s^2 * _ at h'
  refine ⟨t, lt_of_mul_lt_mul_left ?_ hs.le⟩
  linarith only [ht, h', mul_lt_mul_of_pos_left h hs,
    mul_le_mul_of_nonneg_left (le_abs_self D) (sq_nonneg s)]

private lemma cap {g : ℚ → ℝ} (hg : ∀ q, g q ≤ 1) (t : Blend ℚ) : t.avg g ≤ 1 := by
  induction t with
  | leaf => exact hg _
  | fork l r s hl hr =>
    rw [Blend.avg]
    nlinarith [s.2.1, s.2.2]

def loss (S : Finset (Family X)) (g : ℚ → ℝ) (k : ℝ) (t : Blend ℚ) :=
  (∑ a ∈ S, a.error u t) + k * (1 - t.avg g)

variable {u} {g : ℚ → ℝ}

private lemma small_loss (hg : ∀ q, g q ≤ 1)
    (high : ∀ᶠ n in (u : Filter ℕ), 19/21 ≤ avg n g)
    (S : Finset (Family X)) {k : ℝ} (hk : 0 < k) :
    ∃ t, loss u S g k t < k/10 := by
  let c := loss u S g k
  let D := ∑ a ∈ S, a.energy u (a.center u)
  have bd : BddBelow (Set.range c) := by
    use 0
    rintro _ ⟨t,rfl⟩
    exact add_nonneg (Finset.sum_nonneg (fun a _ => sq_nonneg _))
      (mul_nonneg hk.le (sub_nonneg.mpr (cap hg t)))
  refine descent (c := c) D (k * (2/21)) (fun t s => ?_) (by linarith)
  choose L Lt Lb using (fun a : Family X => a.step u t s)
  let B := k * ((1 - (s:ℝ)) * (1 - t.avg g) + s * (2/21))
  have tend : Tendsto (fun n => (∑ a ∈ S, L a n) + B) (u : Filter ℕ)
      (𝓝 ((1 - (s:ℝ)) * c t + s * (k * (2/21)) + (s:ℝ)^2 * D)) := by
    convert (tendsto_finsetSum S (fun a _ => Lt a)).add_const B using 2
    simp only [B, c, loss, D, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  refine ge_of_tendsto tend ?_
  filter_upwards [high] with n hn
  refine (lower (fun q => ciInf_le bd (t.fork (.leaf q) s)) n).trans ?_
  have e : (fun q => c (t.fork (.leaf q) s)) =
      (∑ a ∈ S, fun q => a.error u (t.fork (.leaf q) s)) +
        k • ((fun _ => 1 - (1 - (s:ℝ)) * t.avg g) - (s:ℝ) • g) := by
    ext q
    simp only [c, loss, Blend.avg, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul]
    ring
  rw [e, map_add, map_sum, map_smul, map_sub, map_smul, const]
  refine add_le_add (Finset.sum_le_sum (fun a _ => Lb a n))
    (mul_le_mul_of_nonneg_left ?_ hk.le)
  rw [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hn s.2.1]

private lemma finite_approx (hg : ∀ q, g q ≤ 1)
    (high : ∀ᶠ n in (u : Filter ℕ), 19/21 ≤ avg n g)
    (S : Finset (Family X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Blend ℚ, 9/10 ≤ t.avg g ∧ ∀ a ∈ S, dist (t.eval a.f) (a.center u) < ε := by
  have h := sq_pos_of_pos hε
  obtain ⟨t,ht⟩ := small_loss hg high S h
  unfold loss at ht
  have nn (a : Family X) : 0 ≤ a.error u t := sq_nonneg _
  refine ⟨t, le_of_mul_le_mul_right ?_ h, fun a ha => ?_⟩
  · linarith [Finset.sum_nonneg (s := S) (fun a _ => nn a)]
  · rw [dist_comm]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    change a.error u t < _
    linarith [Finset.single_le_sum (fun a _ => nn a) ha,
      mul_nonneg h.le (sub_nonneg.mpr (cap hg t))]

theorem blend_filter (X : Type*) [Cat X] (hg : ∀ q, g q ≤ 1)
    (high : ∀ᶠ n in (u : Filter ℕ), 19/21 ≤ avg n g) :
    ∃ F : Filter (Blend ℚ), F.NeBot ∧ (∀ᶠ t in F, 9/10 ≤ t.avg g) ∧
      ∀ a : Family X, Tendsto (fun t => t.eval a.f) F (𝓝 (a.center u)) := by
  classical
  have := Nonempty.intro (Blend.leaf (0 : ℚ))
  choose! b hb hb' using
    (fun i : Finset (Family X) × ℝ => finite_approx hg high i.1 (ε := i.2))
  let F := (atTop : Filter (Finset (Family X))) ×ˢ (𝓝[>] (0 : ℝ))
  have pos : ∀ᶠ i in F, 0 < i.2 := tendsto_snd.eventually self_mem_nhdsWithin
  refine ⟨F.map b, inferInstance, eventually_map.mpr (pos.mono hb), fun a => ?_⟩
  refine Metric.tendsto_nhds.mpr (fun ε hε => eventually_map.mpr ?_)
  filter_upwards [pos, tendsto_snd.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)),
    tendsto_fst.eventually (eventually_ge_atTop {a})] with i hi hi' ha
  exact (hb' i hi a (ha (Finset.mem_singleton_self a))).trans hi'

end Tensor.Grids
end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF
open Conjectures.Bsd.ShaAvTensorV1.AR Ops

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

structure TensorModel (s : Site w B) where
  block : BlockSystem s.L
  
  phi : (V → s.X) → s.X
  law : PriceLaw w s.meter phi
  dilate (x : V → s.X) (r : ℝ) : phi (fun v => dil r (x v)) = dil r (phi x)
  
  ch_on {A x} : s.meter.Ch A x → block.On A x
  price_on {A} {x : V → s.X} : (∀ v, s.meter.Ch A (x v)) → block.On A (s.price x)
  phi_on {A} {x : V → s.X} : (∀ v, s.meter.Ch A (x v)) → block.On A (phi x)
  price_add {A D : Set ℕ} (h : Disjoint A D) {x y : V → s.X}
      (hx : ∀ v, s.meter.Ch A (x v)) (hy : ∀ v, s.meter.Ch D (y v)) :
    s.price (fun v => cadd (x v) (y v)) = cadd (s.price x) (s.price y)
  phi_add {A D : Set ℕ} (h : Disjoint A D) {x y : V → s.X}
      (hx : ∀ v, s.meter.Ch A (x v)) (hy : ∀ v, s.meter.Ch D (y v)) :
    phi (fun v => cadd (x v) (y v)) = cadd (phi x) (phi y)
  
  tensor : s.meter.Tensor

def Ops.Site.leaf (s : Site w B) (x : V → s.X) (q : ℚ) : s.X :=
  dil (scale q)⁻¹ (s.price (fun v => dil (scale q) (x v)))

def TensorModel.Approx {s : Site w B} (T : TensorModel s) (bill : ℚ → (B → ℝ) → ℝ) : Prop :=
  ∀ (x : V → s.X) (ε : ℝ), 0 < ε → ∃ t : Blend ℚ,
    dist (t.eval (s.leaf x)) (T.phi x) ≤ ε ∧
    9 / 10 ≤ t.avg (fun q => if bill q s.budget ≤ 21 then 1 else 0)

universe u

class Tensorization : Prop where
  tensorize [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ} {M : Type u}
      {s : M → Site w B} (space : Space s) (bill : ℚ → (B → ℝ) → ℝ)
      (fee : ∀ q, IsFee (bill q))
      (init : ∃ m : M, ∀ q, bill q (s m).budget ≤ 1) :
    ∃ m : M, ∃ T : TensorModel (s m), T.Approx bill

end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF

namespace Tensor
open Conjectures.Bsd.ShaAvTensorV1.AR Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

structure Pre (s : Site w B) where
  block : BlockSystem s.L
  ch_on {A x} : s.meter.Ch A x → block.On A x
  price_on {A} {x : V → s.X} : (∀ v, s.meter.Ch A (x v)) → block.On A (s.price x)
  price_add {A D : Set ℕ} (h : Disjoint A D) {x y : V → s.X}
      (hx : ∀ v, s.meter.Ch A (x v)) (hy : ∀ v, s.meter.Ch D (y v)) :
    s.price (fun v => cadd (x v) (y v)) = cadd (s.price x) (s.price y)
  tensor : s.meter.Tensor

def Selection {M : Type*} (s : M → Site w B) : Prop :=
  ∀ g : ℕ → (B → ℝ) → ℝ, (∀ n, IsFee (g n)) →
    (∃ m : M, ∀ n, g n (s m).budget ≤ 1) →
    ∃ m : M, Nonempty (Pre (s m)) ∧ ∃ᶠ n in atTop, g n (s m).budget ≤ 2

end Tensor
end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF

namespace Tensor
open Conjectures.Bsd.ShaAvTensorV1.AR Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
open Conjectures.Bsd.ShaAvTensorV1.CAT

namespace Pre
variable {s : Site w B} (P : Pre s)

structure Compatible (p : (V → s.X) → s.X) : Prop extends PriceLaw w s.meter p where
  on_block {A} {x : V → s.X} : (∀ v, s.meter.Ch A (x v)) → P.block.On A (p x)
  add {A D : Set ℕ} (h : Disjoint A D) {x y : V → s.X}
      (hx : ∀ v, s.meter.Ch A (x v)) (hy : ∀ v, s.meter.Ch D (y v)) :
    p (fun v => cadd (x v) (y v)) = cadd (p x) (p y)

lemma compatible_leaf (q : ℚ) : P.Compatible (fun x => s.leaf x q) := by
  have h := scale_pos q
  have i := inv_pos.mpr h
  unfold Site.leaf
  refine { zero := ?_, lip := ?_, mono := ?_, cash := ?_, trace := ?_,
           act := ?_, diag := ?_, on_block := ?_, add := ?_ }
  · simp [← Pi.zero_def, s.law.zero, dil_zero]
  · intro x y
    rw [dist_dil i.le]
    refine (mul_le_mul_of_nonneg_left (s.law.lip _ _) i.le).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => by rw [dist_dil h.le]; apply le_of_eq; field_simp
  · exact fun _ _ xy => dil_mono _ (s.law.mono (fun v => dil_mono _ (xy v)))
  · intro x r
    simp only [dil_shift h.le]
    rw [s.law.cash, dil_shift i.le, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by field_simp
  · intro x
    rw [len_dil i.le, s.law.trace, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [len_dil h.le]; field_simp
  · intro x g
    simp only [Meter.act, ← gateAct_dil]
    rw [s.law.act, gateAct_dil]
  · intro z
    obtain ⟨y,_,ey⟩ := (s.meter.ch_eval z.on_univ).dil (scale q)
    dsimp only
    rw [← ey, s.law.diag, ey, inv_dil_dil h]
  · intro A x hx
    exact (P.price_on (fun v => (hx v).dil _)).dil _
  · intro A D dis x y hx hy
    simp only [dil_cadd]
    rw [P.price_add dis (fun v => (hx v).dil _) (fun v => (hy v).dil _), dil_cadd]

variable {P} {p : (V → s.X) → s.X}

lemma Compatible.chord (hp : P.Compatible p)
    {q} (hq : P.Compatible q) (t : unitInterval) :
    P.Compatible (fun x => chord (p x) (q x) t) where
  zero := by rw [hp.zero, hq.zero, chord_same]
  lip x y := by
    refine (dist_chord_le ..).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (hp.lip x y) (sub_nonneg.mpr t.2.2),
      mul_le_mul_of_nonneg_left (hq.lip x y) t.2.1]
  mono _ _ h := chord_mono (hp.mono h) (hq.mono h) _
  cash x r := by rw [hp.cash, hq.cash, shift_chord]
  trace x := by rw [len_chord, hp.trace, hq.trace]; ring
  act x g := by rw [hp.act, hq.act]; exact (gateAct_chord ..).symm
  diag z := by rw [hp.diag, hq.diag, chord_same]
  on_block h := (hp.on_block h).chord (hq.on_block h) t
  add h _ _ hx hy := by
    rw [hp.add h hx hy, hq.add h hx hy]
    exact P.block.chord_add h (hp.on_block hx) (hp.on_block hy) (hq.on_block hx) (hq.on_block hy) t

lemma compatible_blend (P : Pre s) (t : Blend ℚ) :
    P.Compatible (fun x => t.eval (s.leaf x)) := by
  induction t with
  | leaf q => exact P.compatible_leaf q
  | fork _ _ t hl hr => exact hl.chord hr t

lemma compatible_limit {ι : Type*} {f : Filter ι} [f.NeBot]
    {q : ι → (V → s.X) → s.X} (hq : ∀ i, P.Compatible (q i))
    (lim : ∀ x, Tendsto (q · x) f (𝓝 (p x))) :
    P.Compatible p where
  zero := tendsto_nhds_unique_of_eventuallyEq (lim 0) tendsto_const_nhds
    (.of_forall fun i => (hq i).zero)
  lip x y := le_of_tendsto' ((lim x).dist (lim y)) (fun i => (hq i).lip x y)
  mono _ _ h := le_of_tendsto_of_tendsto' (lim _) (lim _) (fun i => (hq i).mono h)
  cash x r := tendsto_nhds_unique_of_eventuallyEq (lim _) (tendsto_shift (lim x) tendsto_const_nhds)
    (.of_forall fun i => (hq i).cash x r)
  trace x := tendsto_nhds_unique_of_eventuallyEq (tendsto_len (lim x)) tendsto_const_nhds
    (.of_forall fun i => (hq i).trace x)
  act x g := tendsto_nhds_unique_of_eventuallyEq (lim _)
    (((isometry_gateAct _ g).continuous.tendsto _).comp (lim x)) (.of_forall fun i => (hq i).act x g)
  diag z := tendsto_nhds_unique_of_eventuallyEq (lim _) tendsto_const_nhds
    (.of_forall fun i => (hq i).diag z)
  on_block h := (P.block.on_closed _).mem_of_tendsto (lim _) (.of_forall fun i => (hq i).on_block h)
  add h x y hx hy := tendsto_nhds_unique_of_eventuallyEq (lim _) (tendsto_cadd (lim x) (lim y))
    (.of_forall fun i => (hq i).add h hx hy)

end Pre
end Tensor
end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF

namespace Tensor
open Conjectures.Bsd.ShaAvTensorV1.AR Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

namespace Pre

open Grids

variable {s : Site w B} (P : Pre s)

def family (P : Pre s) (x : V → s.X) : Family s.X where
  f := s.leaf x
  bdd := by
    refine ⟨∑ v, w v * dist (x v) 0, fun q => ?_⟩
    have h := (P.compatible_leaf q).lip x 0
    rw [(P.compatible_leaf q).zero] at h
    exact h

variable (u : Ultrafilter ℕ)

def mean (x : V → s.X) : s.X := (P.family x).center u

lemma compatible : P.Compatible (P.mean u) := by
  obtain ⟨F,_,_,h⟩ := blend_filter s.X (u := u) (g := fun _ => 1)
    (fun _ => le_rfl) (.of_forall fun n => by rw [Grids.const]; norm_num)
  exact compatible_limit P.compatible_blend (fun x => h (P.family x))

variable {u}

private lemma scaled (hu : (u : Filter ℕ) ≤ atTop) (p : ℚ) (x : V → s.X) :
    P.mean u (fun v => dil (scale p) (x v)) = dil (scale p) (P.mean u x) := by
  let a := P.family x
  let b : Family s.X := ⟨fun q => a.f (q + p), by
    obtain ⟨R,hR⟩ := a.bdd; exact ⟨R, fun _ => hR _⟩⟩
  let c := P.family (fun v => dil (scale p) (x v))
  change c.center u = dil (scale p) (a.center u)
  rw [Family.reindex (b := b) (a := a) hu p (fun _ => rfl)]
  obtain ⟨F,hF,_,h⟩ := blend_filter s.X (u := u) (g := fun _ => 1)
    (fun _ => le_rfl) (.of_forall fun n => by rw [Grids.const]; norm_num)
  refine tendsto_nhds_unique_of_eventuallyEq (h c)
    (tendsto_dil tendsto_const_nhds (h b)) (.of_forall fun t => ?_)
  induction t with
  | fork _ _ _ hl hr => simp only [Blend.eval, hl, hr, dil_chord]
  | leaf q =>
      change s.leaf _ q = dil (scale p) (s.leaf x (q + p))
      have hp := scale_pos p
      have hq := scale_pos q
      simp only [Site.leaf, dil_dil hq.le hp.le,
        dil_dil hp.le (inv_nonneg.mpr (scale_pos _).le)]
      rw [scale_add, show scale p * (scale q * scale p)⁻¹ = (scale q)⁻¹ by field_simp]

lemma dilate (hu : (u : Filter ℕ) ≤ atTop) (x : V → s.X) (r : ℝ) :
    P.mean u (fun v => dil r (x v)) = dil r (P.mean u x) := by
  rcases le_or_gt r 0 with hr|hr
  · simp only [dil_nonpos hr]
    exact (P.compatible u).zero
  rw [← Real.exp_log hr]
  generalize Real.log r = z
  refine Rat.denseRange_cast.induction_on z ?_ (fun q => P.scaled hu q x)
  have := (P.compatible u).cont
  exact isClosed_eq
    (this.comp (continuous_pi fun v => continuous_dil_comp Real.continuous_exp continuous_const))
    (continuous_dil_comp Real.continuous_exp continuous_const)

def model (hu : (u : Filter ℕ) ≤ atTop) : TensorModel s where
  block := P.block
  phi := P.mean u
  law := (P.compatible u).toPriceLaw
  dilate := P.dilate hu
  ch_on := P.ch_on
  price_on := P.price_on
  phi_on := (P.compatible u).on_block
  price_add := P.price_add
  phi_add := (P.compatible u).add
  tensor := P.tensor

lemma approx (hu : (u : Filter ℕ) ≤ atTop)
    (bill : ℚ → (B → ℝ) → ℝ) (fee : ∀ q, IsFee (bill q))
    (low : ∀ᶠ n in (u : Filter ℕ), avg n (bill · s.budget) ≤ 2) :
    (P.model hu).Approx bill := by
  let g (q : ℚ) := if bill q s.budget ≤ 21 then (1 : ℝ) else 0
  have hg (q) : g q ≤ 1 := by unfold g; split <;> norm_num
  have high : ∀ᶠ n in (u : Filter ℕ), 19/21 ≤ avg n g := by
    filter_upwards [low] with n hn
    have pt : (fun _ => (21 : ℝ)) ≤ (21 : ℝ) • g + (bill · s.budget) := by
      intro q
      change 21 ≤ 21 * g q + bill q s.budget
      unfold g
      split <;> linarith [(fee q).nonneg s.budget_nonneg]
    have h := Grids.mono n pt
    rw [Grids.const, map_add, map_smul, smul_eq_mul] at h
    linarith
  obtain ⟨F,hF,hg',lim⟩ := blend_filter s.X hg high
  intro x ε hε
  obtain ⟨t,ht,ht'⟩ := ((Metric.tendsto_nhds.mp (lim (P.family x)) ε hε).and hg').exists
  exact ⟨t,ht.le,ht'⟩

end Pre

theorem Selection.tensorize {M : Type*} {s : M → Site w B} (select : Selection s)
    (bill : ℚ → (B → ℝ) → ℝ)
    (fee : ∀ q, IsFee (bill q))
    (init : ∃ m : M, ∀ q, bill q (s m).budget ≤ 1) :
    ∃ m : M, ∃ T : TensorModel (s m), T.Approx bill := by
  obtain ⟨i,hi⟩ := init
  let g (n : ℕ) (b : B → ℝ) := Grids.avg n (bill · b)
  obtain ⟨m,⟨P⟩,hm⟩ := select g (Grids.fee fee) ⟨i, Grids.upper hi⟩
  let f := atTop ⊓ 𝓟 {n | g n (s m).budget ≤ 2}
  have : f.NeBot := frequently_iff_neBot.mp hm
  have h := Ultrafilter.of_le f
  exact ⟨m, _, P.approx (h.trans inf_le_left) bill fee
    (le_principal_iff.mp (h.trans inf_le_right))⟩

end Tensor
end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF.Tensor
open Conjectures.Bsd.ShaAvTensorV1.AR Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

namespace Optimal

variable (s : Site w B)

def field (A : Set ℕ) := closure {x | s.Term A x}

def lattice (A : Set ℕ) : CompleteSublattice (Obj s.X) := by
  refine Conjectures.Bsd.ShaAvTensorV1.CS.ofClosed {c | ind c ∈ field s A} ?_ ?_ ?_ ?_
    (isClosed_closure.preimage continuous_ind)
  · rw [Set.mem_ofPred, ind_bot]
    exact subset_closure (show s.Term A 0 from .zero)
  · rw [Set.mem_ofPred, ind_top]
    exact subset_closure (show s.Term A _ from .shift .zero _)
  · intro c d hc hd
    rw [Set.mem_ofPred, ind_sup]
    exact map_mem_closure₂ continuous_sup hc hd (fun _ h _ k => Site.Term.sup h k)
  · intro c d hc hd
    rw [Set.mem_ofPred, ind_inf]
    exact map_mem_closure₂ continuous_inf hc hd (fun _ h _ k => Site.Term.inf h k)

variable {s} {A D : Set ℕ}

lemma lives {x} (hx : s.Term A x) : Lives (lattice s A) x :=
  fun t => isClosed_closure.mem_of_tendsto (tendsto_clip_cut x t) (.of_forall fun _ =>
    subset_closure (show s.Term A _ from
      (((hx.dil _).shift _).inf (.shift .zero _)).sup (.shift .zero _)))

lemma chamber {x} (hx : s.meter.Ch A x) : Lives (lattice s A) x := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [← s.law.diag]
  exact lives (.atom (fun _ => z) (fun _ => hz))

variable (opt : Optimal score s)
include opt

lemma field_pair (h : Disjoint A D) {x y}
    (hx : x ∈ field s A) (hy : y ∈ field s D) :
    pair x y = len x * len y := by
  have extend (z : s.X) (hz : s.Term A z) : pair z y = len z * len y := by
    have cl : IsClosed {w | pair z w = len z * len w} :=
      isClosed_eq (continuous_pair_comp continuous_const continuous_id)
        (continuous_const.mul continuous_len)
    exact closure_minimal (fun _ hw => opt.term_pair h hz hw) cl hy
  have cl : IsClosed {z | pair z y = len z * len y} :=
    isClosed_eq (continuous_pair_comp continuous_id continuous_const)
      (continuous_len.mul continuous_const)
  exact closure_minimal (fun _ => extend _) cl hx

def block (opt : Optimal score s) : BlockSystem (Obj s.X) where
  total_eq := s.total_one
  lattice := lattice s
  mono _ _ le _ hx := closure_mono (fun _ h => Site.Term.mono h le) hx
  indep h _ _ hx hy := by
    rw [← pair_ind, ← len_ind, ← len_ind]
    exact opt.field_pair h hx hy

def pre (opt : Optimal score s) : Pre s where
  block := opt.block
  ch_on := chamber
  price_on {_} {x} hx := by
    choose c hc eq using hx
    rw [← show s.meter.eval ∘ c = x from funext eq]
    exact lives (.atom c hc)
  price_add := opt.price_add
  tensor := by
    intro A D h x x' y y' hx hx' hy hy'
    exact opt.block.dist_sq_add h
      (chamber (s.meter.ch_eval hx)) (chamber (s.meter.ch_eval hy))
      (chamber (s.meter.ch_eval hx')) (chamber (s.meter.ch_eval hy')) (by simp [Meter.len_eval])

end Optimal

lemma select {M : Type*} {s : M → Site w B} (space : Space s) : Selection s := by
  intro g fee init
  obtain ⟨m, opt, often⟩ := exists_optimal space fee init score (fun f => score_transfer f)
  exact ⟨m, ⟨opt.pre⟩, often⟩

end Conjectures.Bsd.ShaAvTensorV1.SF.Tensor
end
end
end

section

section
noncomputable section

namespace Conjectures.Bsd.ShaAvTensorV1.SF

instance tensorization : Tensorization where
  tensorize space := (Tensor.select space).tensorize

end Conjectures.Bsd.ShaAvTensorV1.SF
end
end
end
