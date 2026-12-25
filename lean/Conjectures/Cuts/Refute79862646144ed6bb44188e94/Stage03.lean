import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage02
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Analysis.InnerProductSpace.PiL2
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage01

section ArchiveWalkCounts
section PartBellman

noncomputable section
open Finset
namespace PeresOne
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem insert_test (e : E) (q f : Mass E) :
    ∑ S, prefixEdge e q S * f S = ∑ T, q T * f (insert e T) := by
  simp only [prefixEdge,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

namespace Network
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (G : Network I V) (b : V → ℝ) (f : Mass V)

def gain (x : V) (A : Masks I V) :=
  ∑ S, G.green b x S * f (G.graph.root (A ∪ S))

def branch (x : V) (A : Masks I V) (i : I) :=
  G.c i * ((if G.u i = x then G.gain b f (G.v i) (insert (Sum.inl i) A) else 0) +
    (if G.v i = x then G.gain b f (G.u i) (insert (Sum.inl i) A) else 0))

theorem gain_nonneg {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j)
    (hf : ∀ S, 0 ≤ f S) (x : V) (A : Masks I V) : 0 ≤ G.gain b f x A :=
  sum_nonneg fun S _ => mul_nonneg (G.paths_le_green b h hb 0 x S) (hf _)

theorem branch_nonneg {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j)
    (hf : ∀ S, 0 ≤ f S) (x : V) (A : Masks I V) (i : I) : 0 ≤ G.branch b f x A i :=
  mul_nonneg (G.nonneg i) (add_nonneg
    (ite_nonneg (G.gain_nonneg b f h hb hf _ _) le_rfl)
    (ite_nonneg (G.gain_nonneg b f h hb hf _ _) le_rfl))

theorem branch_sum (x : V) (A : Masks I V) (i : I) :
    (∑ S, G.c i * ((if G.u i = x then prefixEdge (Sum.inl i) (G.green b (G.v i)) S else 0)
      + (if G.v i = x then prefixEdge (Sum.inl i) (G.green b (G.u i)) S else 0)) *
          f (G.graph.root (A ∪ S))) = G.branch b f x A i := by
  have he (a v : V) :
      ∑ S, (if a = x then prefixEdge (Sum.inl i) (G.green b v) S else 0) *
        f (G.graph.root (A ∪ S)) =
        if a = x then G.gain b f v (insert (Sum.inl i) A) else 0 := by
    by_cases ha : a = x
    · simp only [ha,ite_true]
      rw [insert_test _ _ (fun S => f (G.graph.root (A ∪ S)))]
      simp only [gain,union_insert,insert_union]
    · simp [ha]
  simp only [mul_assoc,add_mul,←mul_sum,sum_add_distrib,he,branch]

theorem bellman {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j)
    (x : V) (A : Masks I V) :
    G.gain b f x A =
      b x * f (G.graph.root (insert (Sum.inr x) A)) + ∑ i, G.branch b f x A i := by
  unfold gain
  conv_lhs => rw [G.green_eq b h hb]
  simp only [advance,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,
    union_singleton]
  congr 1
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => G.branch_sum b f x A i

theorem rate_test :
    ∑ S, G.rates b S * f (G.graph.root S) =
      (∑ x, b x * G.gain b f x {Sum.inr x}) / 2 := by
  unfold rates closePaths
  simp only [div_mul_eq_mul_div,sum_mul,←sum_div]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have he := insert_test (Sum.inr x) (G.green b x) (fun S => f (G.graph.root S))
  rw [gain,mul_sum]
  simp only [singleton_union]
  simp_rw [mul_assoc,mul_left_comm (b x)]
  simp only [←mul_assoc]
  simp_rw [mul_comm _ (b x),mul_assoc,←mul_sum]
  rw [he]

omit [Fintype I] [DecidableEq I] [DecidableEq V] in
theorem root_start (x : V) : x ∈ G.graph.root {Sum.inr x} := by
  rw [Edges.mem_root]
  intro R hR hf
  exact (hf _ (mem_singleton_self (Sum.inr x))).mpr hR

omit [Fintype I] in
theorem root_step {x y : V} {A : Masks I V} (hx : x ∈ G.graph.root A)
    {i : I} (he : G.Along i x y) :
    y ∈ G.graph.root (insert (Sum.inl i) A) := by
  rw [Edges.mem_root] at hx ⊢
  intro R hR hf
  have hu := hx R hR (fun j hj => hf j (mem_insert_of_mem hj))
  have ht : R (some (G.u i)) ↔ R (some (G.v i)) := hf _ (mem_insert_self _ _)
  rcases he with he|he
  · rw [he.1,he.2] at ht
    exact ht.mp hu
  · rw [he.1,he.2] at ht
    exact ht.mpr hu

end Network
end PeresOne
end
end PartBellman

section PartDirections

noncomputable section
open Finset
namespace PeresOne.Network
variable {I V D : Type*} [Fintype D] (G : Network I V)

structure Driver (D : Type*) [Fintype D] where
  c : ℝ
  nonneg : 0 ≤ c
  sub : (Fintype.card D : ℝ) * c ≤ 1
  go : V → D → V
  live : V → D → Bool
  edge : V → D → I
  unique : ∀ x d e, live x d → live x e → edge x d = edge x e → d = e
  joins : ∀ x d, live x d → G.Along (edge x d) x (go x d)
  enough : ∀ x d, live x d → c ≤ G.c (edge x d)

variable {G} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (P : G.Driver D) (b : V → ℝ) (f : Mass V)
namespace Driver

theorem one_direction {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j)
    (hf : ∀ S, 0 ≤ f S) (x : V) (A : Masks I V) {d : D} (hd : P.live x d) :
    P.c * G.gain b f (P.go x d) (insert (Sum.inl (P.edge x d)) A) ≤
      G.branch b f x A (P.edge x d) := by
  have nn := G.gain_nonneg b f h hb hf
  refine (mul_le_mul_of_nonneg_right (P.enough x d hd) (nn _ _)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (G.nonneg _)
  rcases P.joins x d hd with hv|hv
  · rw [ite_eq_left hv.1,hv.2]
    exact le_add_of_nonneg_right (ite_nonneg (nn _ _) le_rfl)
  · rw [ite_eq_left hv.2,hv.1]
    exact le_add_of_nonneg_left (ite_nonneg (nn _ _) le_rfl)

theorem step_lower {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j)
    (hf : ∀ S, 0 ≤ f S) (x : V) (A : Masks I V) :
    (∑ d, if P.live x d then
      P.c * G.gain b f (P.go x d) (insert (Sum.inl (P.edge x d)) A) else 0) ≤
      ∑ i, G.branch b f x A i := by
  rw [←sum_filter]
  refine sum_le_sum_of_injOn (P.edge x) ?_ (subset_univ _)
    (fun d hd => P.one_direction b f h hb hf x A (mem_filter.mp hd).2)
    (fun i _ _ => G.branch_nonneg b f h hb hf x A i)
  intro d hd e he
  exact P.unique x d e (mem_filter.mp hd).2 (mem_filter.mp he).2

def collect (x : V) (d : D) (S : Finset V) (k : ℕ) : Finset V :=
  if k = 0 then S else insert (P.go x d) S

def trail : (n : ℕ) → ℕ → V → Finset V → (Fin n → D) → Option (Finset V)
  | 0, _, _, S, _ => some S
  | n+1, k, x, S, w => if P.live x (w 0) then
      trail n (k-1) (P.go x (w 0)) (P.collect x (w 0) S k) (Fin.tail w)
    else none

def applyTest (f : Mass V) : Option (Finset V) → ℝ
  | some S => f S
  | none => 0

def words (n k : ℕ) (x : V) (S : Finset V) :=
  P.c^n * ∑ w : Fin n → D, applyTest f (P.trail n k x S w)

theorem cons_sum (n : ℕ) (F : (Fin (n+1) → D) → ℝ) :
    ∑ w, F w = ∑ d : D, ∑ w : Fin n → D, F (Fin.cons d w) := by
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => D)) F,
    Fintype.sum_prod_type]
  rfl

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem words_zero (k : ℕ) (x : V) (S : Finset V) : P.words f 0 k x S = f S := by
  simp [words,trail,applyTest]

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem words_step (n k : ℕ) (x : V) (S : Finset V) :
    P.words f (n+1) k x S =
      ∑ d, if P.live x d then P.c *
        P.words f n (k-1) (P.go x d) (P.collect x d S k) else 0 := by
  unfold words
  rw [cons_sum,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : P.live x d
  · simp only [trail,Fin.cons_zero,hd,ite_true,Fin.tail_cons,pow_succ',mul_assoc]
  · simp [trail,hd,applyTest]

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem words_no_record (hf : ∀ S, 0 ≤ f S) (n : ℕ) (x : V) (S : Finset V) :
    P.words f n 0 x S ≤ f S := by
  induction n generalizing x with
  | zero => exact (P.words_zero f 0 x S).le
  | succ n ih =>
    rw [words_step]
    refine le_trans (b := ∑ _d : D, P.c * f S) (sum_le_sum fun d _ => ?_) ?_
    · simp only [collect,ite_true,Nat.zero_sub]
      split
      · exact mul_le_mul_of_nonneg_left (ih _) P.nonneg
      · exact mul_nonneg P.nonneg (hf S)
    · rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc]
      exact mul_le_of_le_one_left (hf S) P.sub

end Driver
end PeresOne.Network
end
end PartDirections

section PartLengths

noncomputable section
open Finset
namespace PeresOne.Network.Driver
variable {I V D : Type*} [Fintype D] {G : Network I V}
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (P : G.Driver D) (b : V → ℝ) (f : Mass V)

omit [Fintype I] in
theorem updated_root {x : V} {A : Masks I V} (hx : x ∈ G.graph.root A)
    {S : Finset V} (hS : S ⊆ G.graph.root A) (k : ℕ) {d : D} (hd : P.live x d) :
    P.collect x d S k ⊆ G.graph.root (insert (Sum.inl (P.edge x d)) A) := by
  have hi := hS.trans (G.graph.root_mono (subset_insert (Sum.inl (P.edge x d)) A))
  unfold collect
  split
  · exact hi
  · exact insert_subset (G.root_step hx (P.joins x d hd)) hi

theorem gain_lower {θ a : ℝ} (h : G.Safe θ) (ha : 0 ≤ a)
    (hb : ∀ j, a ≤ b j) (hf : ∀ S, 0 ≤ f S) (hm : Monotone f)
    (n k : ℕ) {x : V} {A : Masks I V} (hx : x ∈ G.graph.root A)
    {S : Finset V} (hS : S ⊆ G.graph.root A) :
    ((n+1-k : ℕ) : ℝ) * a * P.words f n k x S ≤ G.gain b f x A := by
  have hp : ∀ j, 0 ≤ b j := fun j => ha.trans (hb j)
  have hbase {y : V} {B : Masks I V} {R : Finset V} (hs : R ⊆ G.graph.root B) :
      a * f R ≤ b y * f (G.graph.root (insert (Sum.inr y) B)) :=
    mul_le_mul (hb y) (hm (hs.trans (G.graph.root_mono (subset_insert _ _)))) (hf _) (hp y)
  induction n generalizing x k A S with
  | zero =>
    rw [words_zero]
    by_cases hz : k = 0
    · subst k
      rw [G.bellman b f h hp]
      norm_num
      exact le_add_of_le_of_nonneg (hbase hS)
        (sum_nonneg fun i _ => G.branch_nonneg b f h hp hf x A i)
    · rw [show 0+1-k = 0 by omega,Nat.cast_zero,zero_mul,zero_mul]
      exact G.gain_nonneg b f h hp hf x A
  | succ n ih =>
    have hr : ((n+1-(k-1) : ℕ) : ℝ) * a * P.words f (n+1) k x S ≤
        ∑ i, G.branch b f x A i := by
      refine le_trans ?_ (P.step_lower b f h hp hf x A)
      rw [words_step,mul_sum]
      refine sum_le_sum fun d _ => ?_
      by_cases hd : P.live x d
      · rw [ite_eq_left hd,ite_eq_left hd,mul_left_comm]
        exact mul_le_mul_of_nonneg_left (ih _ (G.root_step hx (P.joins x d hd))
          (P.updated_root hx hS _ hd)) P.nonneg
      · simp [hd]
    rw [G.bellman b f h hp]
    cases k with
    | zero =>
      simp only [Nat.sub_zero,Nat.zero_sub,Nat.cast_add,Nat.cast_one] at hr ⊢
      have ht := (mul_le_mul_of_nonneg_left (P.words_no_record f hf (n+1) x S) ha).trans
        (hbase (y := x) hS)
      linarith only [ht,hr]
    | succ k =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact hr.trans (le_add_of_nonneg_left (mul_nonneg (hp _) (hf _)))

def fee (a : ℝ) (n k : ℕ) := a^2 * ((n+1-k : ℕ) : ℝ) / 2

theorem one_rate {θ a : ℝ} (h : G.Safe θ) (ha : 0 ≤ a)
    (hb : ∀ j, a ≤ b j) (hf : ∀ S, 0 ≤ f S) (hm : Monotone f)
    (n k : ℕ) (U : Finset V) :
    fee a n k * ∑ x ∈ U, P.words f n k x {x} ≤ ∑ S, G.rates b S * f (G.graph.root S) := by
  have hp : ∀ j, 0 ≤ b j := fun j => ha.trans (hb j)
  rw [G.rate_test,fee,div_mul_eq_mul_div,mul_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ U) ?_)
  · apply sum_le_sum
    intro x _
    have ht := P.gain_lower b f h ha hb hf hm n k (G.root_start x) (singleton_subset_iff.mpr (G.root_start x))
    exact le_trans (le_of_eq (by ring))
      ((mul_le_mul_of_nonneg_left ht ha).trans (mul_le_mul_of_nonneg_right
        (hb x) (G.gain_nonneg b f h hp hf _ _)))
  · exact fun x _ _ => mul_nonneg (hp x) (G.gain_nonneg b f h hp hf _ _)

end PeresOne.Network.Driver
end
end PartLengths

section PartWordCount

noncomputable section
open Finset
namespace PeresOne.Network.Driver
variable {I V D : Type*} [Fintype D] {G : Network I V} [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V] (P : G.Driver D) (b : V → ℝ) (f : Mass V)

abbrev Input (V D : Type*) (n : ℕ) := V × (Fin n → D)

def choices (U : Finset V) (D : Type*) [Fintype D] (n : ℕ) : Finset (Input V D n) :=
  U ×ˢ univ

def outcome {n : ℕ} (k : ℕ) (w : Input V D n) :=
  P.trail n k w.1 {w.1} w.2

def pricePerWord (a : ℝ) (n k : ℕ) := fee a n k * P.c^n

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem price_nonneg (a : ℝ) (n k : ℕ) : 0 ≤ P.pricePerWord a n k :=
  mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    (by norm_num)) (pow_nonneg P.nonneg _)

theorem single_aggregate {θ a : ℝ} (h : G.Safe θ) (ha : 0 ≤ a)
    (hb : ∀ j, a ≤ b j) (hf : ∀ S, 0 ≤ f S) (hm : Monotone f)
    (n k : ℕ) (U : Finset V) :
    P.pricePerWord a n k * (∑ w ∈ choices U D n, applyTest f (P.outcome k w)) ≤
      ∑ S, G.rates b S * f (G.graph.root S) := by
  rw [pricePerWord,choices,sum_product,mul_assoc,mul_sum]
  exact P.one_rate b f h ha hb hf hm n k U

variable (A : Set (Finset V)) (R : Finset V → Finset V → Prop)

def game (u v : Option (Finset V)) :=
  applyTest (fun S => applyTest (matched A R S) v) u

def win {n : ℕ} (k : ℕ) (ww : Input V D n × Input V D n) :=
  game A R (P.outcome k ww.2) (P.outcome k ww.1)

theorem aggregate_second {θ a : ℝ} (h : G.Safe θ) (ha : 0 ≤ a)
    (hb : ∀ j, a ≤ b j) (n k : ℕ) (U : Finset V) (v : Option (Finset V)) :
    P.pricePerWord a n k * (∑ w ∈ choices U D n, game A R (P.outcome k w) v) ≤
      ∑ T, G.rates b T * game A R (some (G.graph.root T)) v := by
  cases v with
  | none =>
    refine P.single_aggregate b (fun _ => 0) h ha hb (fun _ => le_rfl) ?_ n k U
    exact monotone_const
  | some S =>
    exact P.single_aggregate b (fun T => matched A R T S) h ha hb
      (fun T => by unfold matched; split <;> norm_num)
      (fun _ _ he => matched_mono A R he (Subset.refl S)) n k U

theorem pair_count {θ a : ℝ} (h : G.Safe θ) (ha : 0 ≤ a)
    (hb : ∀ j, a ≤ b j) (n k : ℕ) (U : Finset V) :
    P.pricePerWord a n k ^ 2 *
      (∑ ww ∈ (choices U D n) ×ˢ (choices U D n), P.win A R k ww) ≤
      two (G.rates b) (G.edgeMatch A R) := by
  let g (S : Finset V) := ∑ T, G.rates b T * matched A R (G.graph.root T) S
  have hr := G.rates_nonneg b h fun j => ha.trans (hb j)
  have hn : ∀ S, 0 ≤ g S := fun S => sum_nonneg fun T _ =>
    mul_nonneg (hr T) (by unfold matched; split <;> norm_num)
  have hm : Monotone g := fun S S' he => sum_le_sum fun T _ =>
    mul_le_mul_of_nonneg_left (matched_mono A R (Subset.refl _) he) (hr T)
  refine le_trans ?_ (P.single_aggregate b g h ha hb hn hm n k U)
  rw [sq,mul_assoc,sum_product]
  rw [mul_sum (s := choices U D n) (a := P.pricePerWord a n k)]
  apply mul_le_mul_of_nonneg_left _ (P.price_nonneg _ _ _)
  refine sum_le_sum fun w _ => ?_
  have he : applyTest g (P.outcome k w) =
      ∑ T, G.rates b T * game A R (some (G.graph.root T)) (P.outcome k w) := by
    cases P.outcome k w <;> simp [g,game,applyTest]
  rw [he]
  exact P.aggregate_second b A R h ha hb n k U _

end PeresOne.Network.Driver
end
end PartWordCount
end ArchiveWalkCounts

section ArchiveFieldLaw
section PartField

noncomputable section
open Finset MeasureTheory Filter
open scoped ENNReal
namespace PeresOne.Network
variable {I V J : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    [Fintype J] (G : Network I V) (b : V → ℝ) (W : Windows J V)

def weight0 (x : V → ℝ) := Real.exp (G.energy univ x)

def constant0 := ∫ x, G.weight0 x

theorem constant0_pos {θ : ℝ} (h : G.Safe θ) : 0 < G.constant0 := by
  have he : G.density 0 univ = G.weight0 := by
    ext x
    simp [weight0,density,pair,src]
  unfold constant0
  rw [←he]
  exact G.total_pos 0 h (fun _ => le_rfl)

def centered {θ : ℝ} (h : G.Safe θ) : ProbabilityMeasure (V → ℝ) :=
  ⟨volume.withDensity (fun x => ENNReal.ofReal (G.weight0 x / G.constant0)), by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    have hi : Integrable (fun x => G.weight0 x / G.constant0) volume :=
      (G.energy_integrable h univ).div_const _
    have hn : 0 ≤ᵐ[volume] fun x => G.weight0 x / G.constant0 :=
      Eventually.of_forall (fun x => div_nonneg (Real.exp_pos _).le (G.constant0_pos h).le)
    rw [←ofReal_integral_eq_lintegral_ofReal hi hn, integral_div]
    exact (congrArg ENNReal.ofReal (div_self (G.constant0_pos h).ne')).trans ENNReal.ofReal_one⟩

theorem centered_real {θ : ℝ} (h : G.Safe θ) (A : Set (V → ℝ)) :
    (G.centered h : Measure (V → ℝ)).real A = (∫ x in A, G.weight0 x) / G.constant0 := by
  have hi : Integrable (fun x => G.weight0 x / G.constant0) volume :=
    (G.energy_integrable h univ).div_const _
  rw [measureReal_def,centered]
  change ((volume.withDensity _) _).toReal = _
  rw [withDensity_apply',←integral_div]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => div_nonneg (Real.exp_pos _).le (G.constant0_pos h).le)
    hi.integrableOn.aestronglyMeasurable).symm

def Windows.cell (m : V → ℝ) (S : Finset V) := {x | W.good (x+m) = S}

theorem Windows.cell_meas (m : V → ℝ) (S : Finset V) :
    MeasurableSet (W.cell m S) :=
  (show Measurable (fun x => x + m) by fun_prop) (W.good_meas S)

theorem cell_shift {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j) (S : Finset V) :
    G.windowMass b W S = Real.exp (pair (G.mean b univ) (src (I := I) b univ) / 2) *
      (∫ x in W.cell (G.mean b univ) S, G.weight0 x) := by
  let A := W.cell (G.mean b univ) S
  rw [←integral_indicator (W.cell_meas _ _),←integral_sub_right_eq_self
    (A.indicator G.weight0) (G.mean b univ),← integral_const_mul]
  unfold windowMass
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have he : x - G.mean b univ ∈ A ↔ W.good x = S := by
    simp [A,Windows.cell]
  dsimp only
  by_cases hx : W.good x = S
  · rw [ite_eq_left hx,Set.indicator_of_mem (he.mpr hx)]
    exact G.density_shift b (G.mean_solves b h hb univ) x
  · rw [ite_eq_right hx,Set.indicator_of_notMem (he.not.mpr hx),mul_zero]

theorem field_window {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j) (S : Finset V) :
    (G.centered h : Measure (V → ℝ)).real (W.cell (G.mean b univ) S) =
      G.windowLaw b W S := by
  have he : (∫ x, G.density b univ x) =
      Real.exp (pair (G.mean b univ) (src (I := I) b univ) / 2) * G.constant0 := by
    simp_rw [G.density_shift b (G.mean_solves b h hb univ)]
    rw [integral_const_mul,integral_sub_right_eq_self (fun x => Real.exp (G.energy univ x)) (G.mean b univ)]
    rfl
  rw [G.centered_real h,windowLaw,normalized,G.window_total b W h hb,he,
    G.cell_shift b W h hb,mul_div_mul_left _ _ (Real.exp_pos _).ne']

end PeresOne.Network
end
end PartField

section PartTwins

noncomputable section
open MeasureTheory Finset
namespace PeresOne.Network
variable {I V J : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    [Fintype J] (G : Network I V) (b : V → ℝ) (W : Windows J V)
    (D : Set (Finset V)) (R : Finset V → Finset V → Prop)

abbrev Twin (V : Type*) := (V → ℝ) × (V → ℝ)

def twins {θ : ℝ} (h : G.Safe θ) : ProbabilityMeasure (Twin V) :=
  ⟨(G.centered h : Measure (V → ℝ)).prod (G.centered h : Measure (V → ℝ)), inferInstance⟩

open scoped Classical in
def Windows.couple (m : V → ℝ) (p : Finset V × Finset V) : Set (Twin V) :=
  if matchesPair D R p.2 p.1 then W.cell m p.2 ×ˢ W.cell m p.1 else ∅

theorem Windows.couple_meas (m : V → ℝ) (p : Finset V × Finset V) :
    MeasurableSet (W.couple D R m p) := by
  unfold Windows.couple
  split
  · exact (W.cell_meas m _).prod (W.cell_meas m _)
  · exact MeasurableSet.empty

theorem Windows.mem_couple {m : V → ℝ} {p : Finset V × Finset V} {x : Twin V} :
    x ∈ W.couple D R m p ↔
      matchesPair D R p.2 p.1 ∧ W.good (x.1+m) = p.2 ∧ W.good (x.2+m) = p.1 := by
  unfold Windows.couple
  split
  · next h => simp [Windows.cell,h]
  · next h => simp [h]

theorem Windows.couples_disjoint (m : V → ℝ) :
    (↑(univ : Finset (Finset V × Finset V)) : Set (Finset V × Finset V)).PairwiseDisjoint
      (W.couple D R m) := by
  intro p _ q _ hpq
  apply Set.disjoint_left.mpr
  intro x hp hq
  obtain ⟨_,h₁,h₂⟩ := (W.mem_couple D R).mp hp
  obtain ⟨_,h₃,h₄⟩ := (W.mem_couple D R).mp hq
  exact hpq (Prod.ext (h₂.symm.trans h₄) (h₁.symm.trans h₃))

theorem couple_measure {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j) (p : Finset V × Finset V) :
    (G.twins h : Measure (Twin V)).real (W.couple D R (G.mean b univ) p) =
      G.windowLaw b W p.1 * (G.windowLaw b W p.2 * matched D R p.2 p.1) := by
  classical
  unfold Windows.couple matched
  by_cases hm : matchesPair D R p.2 p.1
  · rw [ite_eq_left hm,ite_eq_left hm]
    change ((G.centered h : Measure (V → ℝ)).prod (G.centered h : Measure (V → ℝ))).real _ = _
    rw [measureReal_prod_prod,G.field_window b W h hb,G.field_window b W h hb,mul_one,mul_comm]
  · rw [ite_eq_right hm,ite_eq_right hm,measureReal_empty,mul_zero,mul_zero]

theorem joint_le {θ : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j) {A : Set (Twin V)}
    (hA : ∀ x : Twin V, matchesPair D R (W.good (x.1+G.mean b univ))
      (W.good (x.2+G.mean b univ)) → x ∈ A) :
    jointly D R (G.windowLaw b W) (G.windowLaw b W) ≤ (G.twins h : Measure (Twin V)).real A := by
  let m := G.mean b univ
  have hs : (⋃ p ∈ (univ : Finset (Finset V × Finset V)), W.couple D R m p) ⊆ A := by
    intro x hx
    obtain ⟨p,_,hp⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨hr,h₁,h₂⟩ := (W.mem_couple D R).mp hp
    exact hA x (by change matchesPair D R (W.good (x.1+m)) (W.good (x.2+m)); rwa [h₁,h₂])
  have hle := measureReal_mono (μ := (G.twins h : Measure (Twin V))) hs
  rw [measureReal_biUnion_finset (W.couples_disjoint D R m)
    (fun p _ => W.couple_meas D R m p),Fintype.sum_prod_type] at hle
  unfold m at hle
  simp_rw [G.couple_measure b W D R h hb] at hle
  simpa only [jointly,mul_sum] using hle

end PeresOne.Network
end
end PartTwins
end ArchiveFieldLaw

section ArchiveUniformComparison
section PartUniform

noncomputable section
open Finset Filter Topology
namespace PeresOne.Network

theorem tail_half (T : Finset ℕ) (N : ℕ) (h : ∀ i ∈ T, N ≤ i) :
    ∑ i ∈ T, (1/2:ℝ)^i ≤ 2 * (1/2:ℝ)^N := by
  let U := T.image (fun n => n - N)
  have hu : U.image (fun j => j + N) = T := by
    ext n
    constructor
    · intro hn
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      simpa only [Nat.sub_add_cancel (h i hi)] using hi
    · intro hn
      exact mem_image.mpr ⟨n-N,mem_image.mpr ⟨n,hn,rfl⟩,Nat.sub_add_cancel (h n hn)⟩
  have hs := hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ) < 1 by norm_num)
  have hb := hs.summable.sum_le_tsum U (fun _ _ => by positivity)
  rw [hs.tsum_eq] at hb
  rw [←hu,sum_image (by intro i _ j _ he; exact Nat.add_right_cancel he)]
  simp only [pow_add,←sum_mul]
  exact mul_le_mul_of_nonneg_right (hb.trans_eq (by norm_num)) (by positivity)

def levelCutoff (c b : ℝ) := Real.sqrt (2*c*Real.log (2*b))

theorem levelCutoff_pos {c b : ℝ} (hc : 0 < c) (hb : 1 ≤ b) : 0 < levelCutoff c b := by
  have he : 0 < Real.log (2*b) := Real.log_pos (by linarith)
  unfold levelCutoff
  positivity

theorem level_exp {c b : ℝ} (hc : 0 < c) (hb : 1 ≤ b) {n : ℕ} (hn : 0 < n) :
    Real.exp (-(levelCutoff c b ^ 2) / (2 * (c / n))) = (1 / (2*b)) ^ n := by
  have hB : 0 < 2*b := by linarith
  have hl : 0 < Real.log (2*b) := Real.log_pos (by linarith)
  rw [levelCutoff,Real.sq_sqrt (by positivity)]
  rw [show -(2*c*Real.log (2*b))/(2*(c/(n:ℝ))) = n * (-Real.log (2*b)) by field_simp,
    Real.exp_nat_mul,Real.exp_neg,Real.exp_log hB,one_div]

variable {J V : Type*} [Fintype J] (W : Windows J V)

structure Windows.Schedule (level : J → ℕ) (N : ℕ) (c b C : ℝ) : Prop where
  start : 0 < N
  positive : 0 < c
  base : 1 ≤ b
  const : 0 ≤ C
  after : ∀ j, N ≤ level j
  count : ∀ n ≥ N, ((univ.filter (fun j => level j = n)).card : ℝ) ≤ C * b^n
  variance : ∀ j, W.r j = c / level j
  threshold : ∀ j, W.a j = levelCutoff c b

variable {W} {level : J → ℕ} {N : ℕ} {c b C : ℝ} (T : W.Schedule level N c b C)

include T in
theorem Windows.Schedule.one_level (n : ℕ) (hn : N ≤ n) :
    (∑ j with level j = n, Real.exp (-(W.a j ^ 2)/(2 * W.r j))) ≤ C * (1/2:ℝ)^n := by
  have he : (∑ j with level j = n, Real.exp (-(W.a j ^ 2)/(2 * W.r j))) =
      ∑ _j ∈ univ.filter (fun j => level j = n), (1/(2*b))^n := by
    refine sum_congr rfl fun j hj => ?_
    rw [T.threshold j,T.variance j,(mem_filter.mp hj).2]
    exact level_exp T.positive T.base (T.start.trans_le hn)
  rw [he,sum_const,nsmul_eq_mul]
  have hb : 0 < b := zero_lt_one.trans_le T.base
  refine (mul_le_mul_of_nonneg_right (T.count n hn)
    (by positivity : 0 ≤ (1/(2*b))^n)).trans_eq ?_
  rw [mul_assoc,←mul_pow,show b * (1/(2*b)) = 1/2 by field_simp]

include T in
theorem Windows.Schedule.loss_bound :
    2 * W.loss ≤ 4 * C * (1/2:ℝ)^N := by
  let L := univ.image level
  have hl : ∀ i ∈ L, N ≤ i := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact T.after j
  have hm : ∀ i ∈ univ, level i ∈ L := fun i hi => mem_image_of_mem level hi
  have ht := sum_le_sum (s := L) (fun i hi => T.one_level i (hl i hi))
  rw [sum_fiberwise_of_maps_to hm,←mul_sum] at ht
  have ha := ht.trans (mul_le_mul_of_nonneg_left (tail_half L N hl) T.const)
  exact (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem choose_onset (C : ℝ) (N₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N ≥ N₀, 0 < N ∧ 4*C*(1/2:ℝ)^N ≤ ε := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num : (1/2:ℝ) < 1)).const_mul (4*C)
  rw [mul_zero] at ht
  obtain ⟨n,hn,hp,hq⟩ := ((eventually_ge_atTop N₀).and
    ((eventually_gt_atTop 0).and (ht.eventually_lt_const hε))).exists
  exact ⟨n,hn,hp,hq.le⟩

end PeresOne.Network
end
end PartUniform

section PartComparisonSquare

noncomputable section
open Finset
namespace PeresOne.Network
variable {I V J : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    [Fintype J] (G : Network I V) (b : V → ℝ) (W : Windows J V)
    (D : Set (Finset V)) (R : Finset V → Finset V → Prop)

def SquareTests (level : J → ℕ) (B : ℝ) : Prop :=
  ∀ S ∈ D, ∀ i ∈ S, ∀ j : J, i ∈ W.sites j →
    ∃ (m : ℕ) (C : G.Chart m (1/5)), C.Spans S ∧ Nonempty (C.Smoothing (W.k j) (level j) B)

variable {level : J → ℕ} {N : ℕ} {θ B base C : ℝ}

theorem capacity_of_square (h : G.Safe θ) (H : G.SquareTests W D level B)
    (T : W.Schedule level N (7680 * B) base C) : G.CapacityTests W D := by
  intro S hS i hi j hj
  obtain ⟨m,F,hf,⟨w⟩⟩ := H S hS i hi j hj
  have hp := T.positive
  rw [T.variance j]
  exact w.pinned h (W.k_nonneg j) (T.start.trans_le (T.after j)) (by linarith only [hp]) hf

theorem comparison_square (h : G.Safe θ) (hb : ∀ i, 0 ≤ b i)
    (H : G.SquareTests W D level B) (T : W.Schedule level N (7680 * B) base C) :
    jointly D R (G.visited b) (G.visited b) ≤
      jointly D R (G.windowLaw b W) (G.windowLaw b W) + 4 * C * (1/2:ℝ)^N :=
  (G.matched_comparison b W D R h hb (G.capacity_of_square W D h H T)).trans
    (add_le_add le_rfl T.loss_bound)

theorem level_count {n : ℕ} {u : ℝ} (hC : 0 ≤ C)
    (hu : u ≤ C * n * (2:ℝ)^(24*n)) : u ≤ C * ((2:ℝ)^25)^n := by
  have hm : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  refine hu.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm hC) (by positivity : 0 ≤ (2:ℝ)^(24*n))).trans_eq ?_)
  rw [mul_assoc,←pow_add,←pow_mul,show n+24*n = 25*n by omega]

end PeresOne.Network
end
end PartComparisonSquare
end ArchiveUniformComparison

section ArchiveMeshLimit
section PartClosedMesh

noncomputable section
open MeasureTheory Finset
namespace PeresOne.Network
variable {X J V : Type*} [Fintype J] (K : Set (Set X)) (q : J → X → Prop)
    (L : ℝ) (near : V → X → Prop)

def Covers (S : Finset V) (A : Set X) := ∀ x ∈ A, ∃ i ∈ S, near i x

def Approx (S T : Finset V) := ∃ A ∈ K, Covers near S A ∧ Covers near T A

def passes (z : Twin J) (j : J) := -L ≤ z.1 j ∧ -L ≤ z.2 j

def MeshEvent : Set (Twin J) := {z | ∃ A ∈ K, ∀ x ∈ A, ∀ j, q j x → passes L z j}

open scoped Classical in
def triggers (A : Set X) := univ.filter fun j => ∃ x ∈ A, q j x

theorem mem_triggers {j : J} {A : Set X} : j ∈ triggers q A ↔ ∃ x ∈ A, q j x := by
  classical
  simp [triggers]

theorem MeshEvent_closed : IsClosed (MeshEvent K q L) := by
  classical
  let F := {p : Finset J | ∃ A ∈ K, triggers q A = p}
  let orthant (p : Finset J) := {z : Twin J | ∀ j ∈ p, passes L z j}
  have h : MeshEvent K q L = ⋃ p : F, orthant p.val := by
    ext z
    constructor
    · rintro ⟨A,hA,h⟩
      apply Set.mem_iUnion.mpr
      refine ⟨⟨triggers q A, A,hA,rfl⟩,?_⟩
      intro j hj
      obtain ⟨x,hx,hq⟩ := (mem_triggers q).mp hj
      exact h x hx j hq
    · intro h
      obtain ⟨⟨p,A,hA,rfl⟩,hp⟩ := Set.mem_iUnion.mp h
      exact ⟨A,hA,fun x hx j hq => hp j ((mem_triggers q).mpr ⟨x,hx,hq⟩)⟩
  rw [h]
  apply isClosed_iUnion_of_finite
  intro p
  unfold orthant passes
  simp_rw [Set.ofPred_forall]
  refine isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  change IsClosed ({z : Twin J | -L ≤ z.1 j} ∩ {z : Twin J | -L ≤ z.2 j})
  exact (isClosed_le continuous_const ((continuous_apply j).comp continuous_fst)).inter
    (isClosed_le continuous_const ((continuous_apply j).comp continuous_snd))

theorem Approx.of_swap {S T : Finset V} :
    Approx K near S T ∨ Approx K near T S → Approx K near S T := by
  rintro (h|⟨A,hA,ht,hs⟩)
  · exact h
  · exact ⟨A,hA,hs,ht⟩

variable [Fintype V] [DecidableEq V] (W : Windows J V)

def Windows.sample (s : ℝ) (x : V → ℝ) : J → ℝ := fun j => pair x (W.k j) / s

def Windows.samples (s : ℝ) (x : Twin V) : Twin J :=
  (W.sample s x.1,W.sample s x.2)

omit [Fintype J] [DecidableEq V] in
theorem Windows.samples_meas (s : ℝ) : Measurable (W.samples s) := by
  unfold Windows.samples Windows.sample pair
  fun_prop

theorem Windows.sample_ge {m : V → ℝ} {s : ℝ} (hs : 0 < s)
    (hm : ∀ j, W.a j + pair m (W.k j) ≤ L*s) {x : V → ℝ}
    {v : V} (hv : v ∈ W.good (x+m)) {j : J} (hj : v ∈ W.sites j) :
    -L ≤ W.sample s x j := by
  have h := (W.mem_good _ _).mp hv j hj
  have he : pair (x+m) (W.k j) = pair x (W.k j) + pair m (W.k j) := by
    simp [pair,add_mul,sum_add_distrib]
  rw [he] at h
  exact (le_div_iff₀ hs).mpr (by linarith only [h,hm j])

theorem mesh_of_matched (D : Set (Finset V))
    {m : V → ℝ} {s : ℝ} (hs : 0 < s) (hm : ∀ j, W.a j + pair m (W.k j) ≤ L*s)
    (hq : ∀ v x j, near v x → q j x → v ∈ W.sites j)
    (z : Twin V) (hz : matchesPair D (Approx K near) (W.good (z.1+m)) (W.good (z.2+m))) :
    W.samples s z ∈ MeshEvent K q L := by
  obtain ⟨S,_,T,_,hs₁,hs₂,hr⟩ := hz
  obtain ⟨A,hA,hS,hT⟩ := Approx.of_swap K near hr
  refine ⟨A,hA,?_⟩
  intro x hx j hj
  obtain ⟨v,hv,hn⟩ := hS x hx
  obtain ⟨u,hu,hm'⟩ := hT x hx
  exact ⟨W.sample_ge L hs hm (hs₁ hv) (hq v x j hn hj),
    W.sample_ge L hs hm (hs₂ hu) (hq u x j hm' hj)⟩

end PeresOne.Network
end
end PartClosedMesh

section PartMeshPush

noncomputable section
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace PeresOne.Network

structure Model (J X : Type*) [Fintype J] where
  V : Type
  I : Type
  [vf : Fintype V]
  [ifin : Fintype I]
  [ve : DecidableEq V]
  [ie : DecidableEq I]
  G : Network I V
  θ : ℝ
  safe : G.Safe θ
  b : V → ℝ
  source : ∀ i, 0 ≤ b i
  W : Windows J V
  D : Set (Finset V)
  near : V → X → Prop
  scale : ℝ
  positive : 0 < scale

instance modelVertices {JJ XX : Type*} [Fintype JJ] (a : Model JJ XX) : Fintype a.V := a.vf
instance modelIndices {JJ XX : Type*} [Fintype JJ] (a : Model JJ XX) : Fintype a.I := a.ifin
instance modelDecideVertices {JJ XX : Type*} [Fintype JJ] (a : Model JJ XX) : DecidableEq a.V := a.ve
instance modelDecideIndices {JJ XX : Type*} [Fintype JJ] (a : Model JJ XX) : DecidableEq a.I := a.ie

namespace Model
variable {X J : Type*} [Fintype J] (M : Model J X)
  (K : Set (Set X)) (q : J → X → Prop) (L : ℝ)

def law : ProbabilityMeasure (Twin J) :=
  (M.G.twins M.safe).map (M.W.samples M.scale)

def walkSuccess :=
  jointly M.D (Approx K M.near) (M.G.visited M.b) (M.G.visited M.b)

structure Fits (N : ℕ) (C : ℝ) : Prop where
  shift : ∀ j, M.W.a j + pair (M.G.mean M.b univ) (M.W.k j) ≤ L*M.scale
  margin : ∀ v x j, M.near v x → q j x → v ∈ M.W.sites j
  square : ∃ (level : J → ℕ) (B base : ℝ), M.G.SquareTests M.W M.D level B ∧
    M.W.Schedule level N (7680 * B) base C

variable {M K q L} {N : ℕ} {C : ℝ}

theorem Fits.compare (h : M.Fits q L N C) (K : Set (Set X)) :
    M.walkSuccess K ≤
      (M.law : Measure (Twin J)).real (MeshEvent K q L) + 4 * C * (1/2:ℝ)^N := by
  obtain ⟨level,B,base,hS,hT⟩ := h.square
  refine (M.G.comparison_square M.b M.W M.D (Approx K M.near) M.safe M.source
    hS hT).trans (add_le_add ?_ le_rfl)
  rw [law,ProbabilityMeasure.toMeasure_map,measureReal_def,
    Measure.map_apply (M.W.samples_meas M.scale) (MeshEvent_closed K q L).measurableSet]
  exact M.G.joint_le M.b M.W M.D (Approx K M.near) M.safe M.source
    (mesh_of_matched K q L M.near M.W M.D M.positive h.shift h.margin)

theorem Fits.failure (h : M.Fits q L N C) (K : Set (Set X)) :
    (M.law : Measure (Twin J)).real (MeshEvent K q L)ᶜ ≤
      1 - M.walkSuccess K + 4 * C * (1/2:ℝ)^N := by
  rw [measureReal_compl (MeshEvent_closed K q L).measurableSet,probReal_univ]
  linarith only [h.compare K]

theorem pass_to_limit {μ : ProbabilityMeasure (Twin J)} {Ms : ℕ → Model J X}
    (hconv : Tendsto (fun i => (Ms i).law) atTop (𝓝 μ))
    {α : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C)
    (hfit : ∀ᶠ i in atTop, (Ms i).Fits q L N C)
    (hwalk : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in atTop, 1 - (Ms i).walkSuccess K ≤ α + ε) :
    (μ : Measure (Twin J)).real (MeshEvent K q L)ᶜ ≤ α + 4*C*(1/2:ℝ)^N := by
  have ho := (MeshEvent_closed K q L).isOpen_compl
  have hu := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv ho
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  have hδ : 0 ≤ α + 4*C*(1/2:ℝ)^N + ε := by positivity
  refine ENNReal.toReal_le_of_le_ofReal hδ (hu.trans ?_)
  refine liminf_le_of_frequently_le ?_
  exact ((hwalk ε hε).and_eventually hfit).mono fun i ⟨hp,hf⟩ =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ).mpr
      ((hf.failure K).trans (by linarith only [hp]))

end Model
end PeresOne.Network
end
end PartMeshPush
end ArchiveMeshLimit

section ArchiveProjections
section PartGaussianLaw

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal
namespace PeresOne.Network

theorem gaussian_of_all_mgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) {v : ℝ} (hv : 0 ≤ v)
    (h : ∀ t, mgf X μ t = Real.exp (v * t^2/2)) :
    μ.map X = gaussianReal 0 ⟨v,hv⟩ := by
  let w : ℝ≥0 := ⟨v,hv⟩
  let γ := gaussianReal 0 w
  have : IsProbabilityMeasure γ := instIsProbabilityMeasureGaussianReal 0 w
  have he : mgf X μ = mgf id γ := by
    change mgf X μ = mgf id (gaussianReal 0 w)
    rw [mgf_id_gaussianReal]
    ext t
    simp only [zero_mul,zero_add]
    exact h t
  have hu : integrableExpSet X μ = Set.univ := by
    rw [integrableExpSet_eq_of_mgf he]
    exact Set.eq_univ_of_forall fun t => integrable_exp_mul_gaussianReal t
  have hmgf : complexMGF X μ = complexMGF id γ := by
    funext z
    exact eqOn_complexMGF_of_mgf he (show z.re ∈ interior (integrableExpSet X μ) by simp [hu])
  exact (Measure.ext_of_complexMGF_eq hX.aemeasurable aemeasurable_id hmgf).trans Measure.map_id

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (G : Network I V)

theorem centered_integral {θ : ℝ} (h : G.Safe θ) (f : (V → ℝ) → ℝ) :
    (∫ x, f x ∂(G.centered h : Measure (V → ℝ))) =
      (∫ x, G.weight0 x * f x) / G.constant0 := by
  let d (x : V → ℝ) := ENNReal.ofReal (G.weight0 x / G.constant0)
  have hd : Measurable d := by unfold d weight0 energy pair; fun_prop
  change (∫ x, f x ∂volume.withDensity d) = _
  rw [integral_withDensity_eq_integral_toReal_smul hd
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f,← integral_div]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only [d, weight0]
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (G.constant0_pos h).le),
    smul_eq_mul,div_mul_eq_mul_div]

theorem tilt_identity {b m : V → ℝ} (hm : G.Solves b univ m) (x : V → ℝ) (t : ℝ) :
    G.weight0 x * Real.exp (t * pair x b) =
      Real.exp (pair m b * t^2/2) * G.weight0 (x - t • m) := by
  have hs : src (I := I) (t • b) univ = t • b := by ext; simp [src]
  have hp : pair (t • m) (t • b) = pair m b * t^2 := by
    unfold pair
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  have hh := G.shift (G.scale_solves hm t) x
  rw [hs,hp,scaled_pair] at hh
  rw [weight0,weight0,←Real.exp_add,←Real.exp_add,hh]

theorem centered_mgf {θ : ℝ} (h : G.Safe θ) {b m : V → ℝ} (hm : G.Solves b univ m)
    (t : ℝ) :
    mgf (fun x => pair x b) (G.centered h : Measure (V → ℝ)) t =
      Real.exp (pair m b * t^2/2) := by
  unfold mgf
  rw [G.centered_integral h]
  simp_rw [G.tilt_identity hm]
  rw [integral_const_mul, integral_sub_right_eq_self (G.weight0) (t • m)]
  exact mul_div_cancel_right₀ _ (G.constant0_pos h).ne'

theorem pair_nn {θ : ℝ} (h : G.Safe θ) {b m : V → ℝ} (hm : G.Solves b univ m) :
    0 ≤ pair m b := by
  rw [←G.energy_at_solution hm]
  exact G.energy_nonneg h _

theorem centered_pair {θ : ℝ} (h : G.Safe θ) {b m : V → ℝ} (hm : G.Solves b univ m) :
    (G.centered h : Measure (V → ℝ)).map (fun x => pair x b) =
      gaussianReal 0 ⟨pair m b, G.pair_nn h hm⟩ :=
  gaussian_of_all_mgf (by unfold pair; fun_prop) (G.pair_nn h hm) (G.centered_mgf h hm)

theorem twins_pair {θ : ℝ} (h : G.Safe θ) {b m d u : V → ℝ}
    (hm : G.Solves b univ m) (hu : G.Solves d univ u) :
    (G.twins h : Measure (Twin V)).map (fun x => pair x.1 b + pair x.2 d) =
      gaussianReal 0 ⟨pair m b + pair u d,add_nonneg (G.pair_nn h hm) (G.pair_nn h hu)⟩ := by
  refine gaussian_of_all_mgf (by unfold pair; fun_prop) _ (fun t => ?_)
  let μ : Measure (V → ℝ) := G.centered h
  change (∫ x : Twin V, Real.exp (t * (pair x.1 b + pair x.2 d)) ∂μ.prod μ) = _
  simp_rw [mul_add,Real.exp_add]
  rw [integral_prod_mul (μ := μ) (ν := μ) (fun x => Real.exp (t * pair x b))
    (fun x => Real.exp (t * pair x d))]
  change mgf (fun x => pair x b) μ t * mgf (fun x => pair x d) μ t = _
  unfold μ
  rw [G.centered_mgf h hm,G.centered_mgf h hu,←Real.exp_add]
  congr 1
  ring

end PeresOne.Network
end
end PartGaussianLaw
end ArchiveProjections

section ArchiveBlockEstimate
section PartLevy

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal
namespace PeresOne.Network
variable {J : Type*} [Fintype J]

abbrev Packed (J : Type*) := EuclideanSpace ℝ (J ⊕ J)
def pack (z : Twin J) : Packed J := WithLp.toLp 2 (Sum.elim z.1 z.2)
def unpack (t : Packed J) : Twin J :=
  (fun j => t.ofLp (Sum.inl j),fun j => t.ofLp (Sum.inr j))

omit [Fintype J] in
theorem pack_continuous : Continuous (pack : Twin J → Packed J) := by
  apply (PiLp.continuous_toLp 2 (fun _ : J ⊕ J => ℝ)).comp
  apply continuous_pi
  intro i
  cases i <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> fun_prop

omit [Fintype J] in
theorem unpack_continuous : Continuous (unpack : Packed J → Twin J) := by
  exact Continuous.prodMk
    (continuous_pi fun j => (continuous_apply (Sum.inl j)).comp
      (PiLp.continuous_ofLp 2 (fun _ : J ⊕ J => ℝ)))
    (continuous_pi fun j => (continuous_apply (Sum.inr j)).comp
      (PiLp.continuous_ofLp 2 (fun _ : J ⊕ J => ℝ)))

def projection (w z : Twin J) := pair z.1 w.1 + pair z.2 w.2

theorem projection_continuous (w : Twin J) : Continuous (projection w) := by
  unfold projection pair
  fun_prop

theorem pack_inner (z : Twin J) (t : Packed J) :
    inner ℝ (pack z) t = projection (unpack t) z := by
  rw [PiLp.inner_apply,Fintype.sum_sum_type]
  simp only [pack,WithLp.ofLp_toLp,Sum.elim_inl,Sum.elim_inr,projection,pair,
    unpack,RCLike.inner_apply,conj_trivial,mul_comm]

def GaussianTwin (μ : ProbabilityMeasure (Twin J)) (v : Twin J → ℝ) : Prop :=
  ∀ w : Twin J, ∃ hv : 0 ≤ v w, (μ : Measure (Twin J)).map (projection w) =
    gaussianReal 0 ⟨v w,hv⟩

theorem unpack_measure (μ : ProbabilityMeasure (Twin J)) :
    (μ.map pack).map unpack = μ := by
  apply Subtype.ext
  change ((μ.map pack).map unpack : Measure (Twin J)) = (μ : Measure (Twin J))
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map unpack_continuous.measurable pack_continuous.measurable,
    show (unpack (J := J)) ∘ pack = id from rfl,Measure.map_id]

theorem GaussianTwin.char {μ : ProbabilityMeasure (Twin J)} {v : Twin J → ℝ}
    (h : GaussianTwin μ v) (t : Packed J) :
    charFun (μ.map pack : Measure (Packed J)) t =
      Complex.exp (-(v (unpack t) : ℂ) / 2) := by
  obtain ⟨hv,he⟩ := h (unpack t)
  rw [ProbabilityMeasure.toMeasure_map,
    charFun_map_eq_charFun_map_inner_one pack_continuous.measurable.aemeasurable]
  simp_rw [pack_inner]
  change charFun ((μ : Measure (Twin J)).map (projection (unpack t))) 1 = _
  rw [he]
  let u : ℝ≥0 := ⟨v (unpack t),hv⟩
  change charFun (gaussianReal 0 u) 1 = _
  rw [charFun_gaussianReal]
  simp only [Complex.ofReal_zero,Complex.ofReal_one,mul_zero,zero_mul,zero_sub,
    one_pow,mul_one,neg_div]
  rfl

theorem gaussian_tendsto {μ : ProbabilityMeasure (Twin J)}
    {μs : ℕ → ProbabilityMeasure (Twin J)} {v : Twin J → ℝ} {vs : ℕ → Twin J → ℝ}
    (h : GaussianTwin μ v) (hs : ∀ n, GaussianTwin (μs n) (vs n))
    (hv : ∀ w, Tendsto (fun n => vs n w) atTop (𝓝 (v w))) :
    Tendsto μs atTop (𝓝 μ) := by
  have ht : Tendsto (fun n => (μs n).map pack) atTop (𝓝 (μ.map pack)) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro t
    simp_rw [h.char,fun n => (hs n).char t]
    exact ((hv (unpack t)).ofReal.neg.div_const (2 : ℂ)).cexp
  have h' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht unpack_continuous
  simpa only [unpack_measure] using h'

end PeresOne.Network
end
end PartLevy

section PartCovariance

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace PeresOne.Network
variable {I V J : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    [Fintype J] (G : Network I V) (W : Windows J V)

def combo (u : J → V → ℝ) (s : ℝ) (w : J → ℝ) (v : V) :=
  ∑ j, (w j / s) * u j v

def quadratic (A : J → J → ℝ) (w : J → ℝ) :=
  ∑ i, ∑ j, w i * w j * A i j

def covariance (s : ℝ) (i j : J) :=
  pair (G.mean (W.k i) univ) (W.k j) / s^2

def twinQuad (A : J → J → ℝ) (w : Twin J) := quadratic A w.1 + quadratic A w.2

theorem step_sum (u : J → V → ℝ) (x : V) :
    G.step univ (fun v => ∑ j, u j v) x = ∑ j, G.step univ (u j) x := by
  unfold step
  rw [sum_comm (s := univ) (t := univ) (f := fun (j : J) (i : I) =>
    G.link univ i * ((if G.u i = x then u j (G.v i) else 0) +
      (if G.v i = x then u j (G.u i) else 0)))]
  refine sum_congr rfl fun i _ => ?_
  rw [←mul_sum,sum_add_distrib]
  by_cases hu : G.u i = x <;> by_cases hv : G.v i = x <;> simp [hu,hv]

theorem solve_sum {k u : J → V → ℝ} (h : ∀ j, G.Solves (k j) univ (u j)) :
    G.Solves (fun v => ∑ j, k j v) univ (fun v => ∑ j, u j v) := by
  intro x
  rw [G.step_sum]
  simp only [src,mem_univ,ite_true,←sum_add_distrib]
  exact sum_congr rfl fun j _ => by simpa [src] using h j x

theorem solve_combo {θ : ℝ} (h : G.Safe θ) (s : ℝ) (w : J → ℝ) :
    G.Solves (combo W.k s w) univ (combo (fun j => G.mean (W.k j) univ) s w) := by
  exact G.solve_sum (k := fun j => (w j / s) • W.k j)
    (u := fun j => (w j / s) • G.mean (W.k j) univ)
    (fun j => G.scale_solves (G.mean_solves _ h (W.k_nonneg j) _) _)

omit [DecidableEq V] in
theorem pair_combo (u : J → V → ℝ) (s : ℝ) (w : J → ℝ) (x : V → ℝ) :
    pair (combo u s w) x = ∑ j, (w j/s) * pair (u j) x := by
  unfold combo pair
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_assoc _ _ _

omit [DecidableEq V] in
theorem pair_swap (x y : V → ℝ) : pair x y = pair y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq V] in
theorem sample_combo (s : ℝ) (w : J → ℝ) (x : V → ℝ) :
    pair (W.sample s x) w = pair x (combo W.k s w) := by
  rw [pair_swap x,pair_combo]
  unfold pair
  refine sum_congr rfl fun j _ => ?_
  rw [Windows.sample,pair_swap x]
  unfold pair
  ring

theorem variance_combo (s : ℝ) (w : J → ℝ) :
    pair (combo (fun j => G.mean (W.k j) univ) s w) (combo W.k s w) =
      quadratic (G.covariance W s) w := by
  rw [pair_combo,quadratic]
  refine sum_congr rfl fun i _ => ?_
  rw [pair_swap (G.mean _ _),pair_combo,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [covariance,pair_swap (W.k j)]
  ring

theorem samples_gaussian {θ : ℝ} (h : G.Safe θ) (s : ℝ) :
    GaussianTwin ((G.twins h).map (W.samples s)) (twinQuad (G.covariance W s)) := by
  intro w
  have hu := G.solve_combo W h s w.1
  have hv := G.solve_combo W h s w.2
  have hh := G.twins_pair h hu hv
  have he : projection w ∘ W.samples s =
      fun x => pair x.1 (combo W.k s w.1) + pair x.2 (combo W.k s w.2) := by
    ext x
    simp only [Function.comp_apply,projection,Windows.samples,sample_combo]
  unfold twinQuad
  rw [←G.variance_combo,←G.variance_combo]
  refine ⟨add_nonneg (G.pair_nn h hu) (G.pair_nn h hv),?_⟩
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_map
    (projection_continuous w).measurable (W.samples_meas s),he]
  exact hh

theorem twinQuad_limit {A : J → J → ℝ} {Aₙ : ℕ → J → J → ℝ}
    (h : ∀ i j, Tendsto (fun n => Aₙ n i j) atTop (𝓝 (A i j))) (w : Twin J) :
    Tendsto (fun n => twinQuad (Aₙ n) w) atTop (𝓝 (twinQuad A w)) := by
  have ht (z : J → ℝ) : Tendsto (fun n => quadratic (Aₙ n) z) atTop (𝓝 (quadratic A z)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (h i j).const_mul _
  exact (ht w.1).add (ht w.2)

namespace Model
variable {X : Type*}

def matrix (M : Model J X) := M.G.covariance M.W M.scale

theorem law_gaussian (M : Model J X) : GaussianTwin M.law (twinQuad M.matrix) :=
  M.G.samples_gaussian M.W M.safe M.scale

theorem law_convergence {Ms : ℕ → Model J X} {μ : ProbabilityMeasure (Twin J)}
    {A : J → J → ℝ} (ht : GaussianTwin μ (twinQuad A))
    (hc : ∀ i j, Tendsto (fun n => (Ms n).matrix i j) atTop (𝓝 (A i j))) :
    Tendsto (fun n => (Ms n).law) atTop (𝓝 μ) :=
  gaussian_tendsto ht (fun n => (Ms n).law_gaussian) (twinQuad_limit hc)

end Model
end PeresOne.Network
end
end PartCovariance

section PartBarrier

noncomputable section
open Finset Filter Topology
namespace PeresOne.Network
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (G : Network I V) (b : V → ℝ)

def Barrier (B : ℝ) : Prop :=
  ∃ u : V → ℝ, (∀ j, 0 ≤ u j) ∧ (∀ j, u j ≤ B) ∧
    ∀ j, b j + G.step univ u j ≤ u j

theorem step_mono {f g : V → ℝ} (hfg : ∀ j, f j ≤ g j) (x : V) :
    G.step univ f x ≤ G.step univ g x := by
  apply sum_le_sum
  intro i _
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (G.link_bounds _ _).1
  · by_cases h : G.u i = x
    · simpa only [h,ite_true] using hfg (G.v i)
    · simp [h]
  · by_cases h : G.v i = x
    · simpa only [h,ite_true] using hfg (G.u i)
    · simp [h]

theorem mean_le_barrier {θ B : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j)
    (hB : G.Barrier b B) (x : V) : G.mean b univ x ≤ B := by
  obtain ⟨u,hu,hub,hstep⟩ := hB
  have hp (n : ℕ) : ∀ y, below (G.paths b n y) univ ≤ u y := by
    induction n with
    | zero => intro y; simpa [paths] using hu y
    | succ n ih =>
      intro y
      rw [paths,advance_below,show src (I := I) b univ y = b y by simp [src]]
      exact (add_le_add le_rfl (G.step_mono ih y)).trans (hstep y)
  have ht : Tendsto (fun n => below (G.paths b n x) univ) atTop
      (𝓝 (G.mean b univ x)) :=
    tendsto_finsetSum _ fun S _ => G.paths_tendsto b h hb x S
  exact (le_of_tendsto ht (Eventually.of_forall fun n => hp n x)).trans (hub x)

theorem intensity_bound {θ B : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j)
    (hB : G.Barrier b B) (h₀ : 0 ≤ B) (ht : (∑ j, b j) ≤ B) :
    ∑ S, G.rates b S ≤ B^2/2 := by
  rw [←below_univ,G.rates_below]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold pair
  simp only [src,mem_univ,ite_true]
  rw [sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht h₀)
  rw [mul_sum]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (G.mean_le_barrier b h hb hB j) (hb j)

theorem shift_bound {θ B : ℝ} (h : G.Safe θ) (hb : ∀ j, 0 ≤ b j)
    (hB : G.Barrier b B) (h₀ : 0 ≤ B) {k : V → ℝ} (hk : ∀ i, 0 ≤ k i)
    (ht : ∑ i, k i ≤ 2) (n : ℕ) :
    pair (G.mean (fun j => Real.sqrt n * b j) univ) k ≤ 2 * Real.sqrt n * B := by
  unfold pair
  simp_rw [G.mean_scale b h hb (Real.sqrt_nonneg _)]
  rw [mul_assoc,mul_comm (2:ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ Real.sqrt n * B))
  rw [mul_sum]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (G.mean_le_barrier b h hb hB j) (Real.sqrt_nonneg _)) (hk j)

end PeresOne.Network
end
end PartBarrier

section PartAssemble

noncomputable section
open MeasureTheory Filter Topology Finset
namespace PeresOne.Network

namespace Model
variable {X J : Type*} [Fintype J] (M : Model J X)

def boost (k : ℕ) : Model J X :=
  { M with b := fun j => Real.sqrt k * M.b j
           source := fun j => mul_nonneg (Real.sqrt_nonneg _) (M.source j) }

def onePair (K : Set (Set X)) :=
  two (M.G.rates M.b) (M.G.edgeMatch M.D (Approx K M.near))

def factor (H p : ℝ) := Real.exp (-(H^2/2))^2 * p

theorem factor_pos {H p : ℝ} (hp : 0 < p) : 0 < factor H p := by
  unfold factor
  positivity

def allowance (B H : ℝ) (k : ℕ) :=
  levelCutoff (7680 * B) (2^25) + 2 * Real.sqrt k * H

theorem allowance_nn {B H : ℝ} (hH : 0 ≤ H) (k : ℕ) : 0 ≤ allowance B H k := by
  unfold allowance levelCutoff
  positivity

structure Setup (q : J → X → Prop) (N : ℕ) (B C H : ℝ) : Prop where
  upper : 0 ≤ H
  barrier : M.G.Barrier M.b H
  size : ∑ v, M.b v ≤ H
  mass : ∀ j, ∑ v, M.W.k j v ≤ 2
  normalization : 1 ≤ M.scale
  margin : ∀ v x j, M.near v x → q j x → v ∈ M.W.sites j
  square : ∃ (level : J → ℕ), M.G.SquareTests M.W M.D level B ∧
    M.W.Schedule level N (7680 * B) (2^25) C

variable {M} {K : Set (Set X)} {q : J → X → Prop}
    {N : ℕ} {B C H p : ℝ}

theorem Setup.fits (s : M.Setup q N B C H) (k : ℕ) :
    (M.boost k).Fits q (allowance B H k) N C := by
  obtain ⟨level,hG,hS⟩ := s.square
  refine ⟨?_,s.margin,⟨level,B,2^25,hG,hS⟩⟩
  intro j
  refine le_trans ?_ (le_mul_of_one_le_right (allowance_nn s.upper k) s.normalization)
  change M.W.a j + pair (M.G.mean (fun v => Real.sqrt k * M.b v) univ) (M.W.k j) ≤ _
  rw [hS.threshold]
  exact add_le_add le_rfl (M.G.shift_bound M.b M.safe M.source s.barrier s.upper
    (M.W.k_nonneg j) (s.mass j) k)

theorem Setup.repeated (s : M.Setup q N B C H) (k : ℕ)
    (hp : p ≤ M.onePair K) (hp1 : factor H p ≤ 1) :
    1 - (M.boost k).walkSuccess K ≤ (1 - factor H p)^k :=
  M.G.repeat_sources M.b M.D (Approx K M.near) M.safe M.source k
    (M.G.rates_nonneg M.b M.safe M.source) (fun _ => le_rfl)
    (M.G.intensity_bound M.b M.safe M.source s.barrier s.upper s.size) hp hp1

theorem finite_block {μ : ProbabilityMeasure (Twin J)} {Ms : ℕ → Model J X}
    {A : J → J → ℝ} (hμ : GaussianTwin μ (twinQuad A))
    (hc : ∀ i j, Tendsto (fun n => (Ms n).matrix i j) atTop (𝓝 (A i j)))
    (hC : 0 ≤ C) (hp1 : factor H p ≤ 1)
    (hfit : ∀ᶠ n in atTop, (Ms n).Setup q N B C H)
    (hw : ∃ᶠ n in atTop, p ≤ (Ms n).onePair K) (k : ℕ) :
    (μ : Measure (Twin J)).real (MeshEvent K q (allowance B H k))ᶜ ≤
      (1 - factor H p)^k + 4*C*(1/2:ℝ)^N := by
  have hconv : Tendsto (fun n => ((Ms n).boost k).law) atTop (𝓝 μ) :=
    law_convergence hμ hc
  refine pass_to_limit (Ms := fun n => (Ms n).boost k) hconv
    (pow_nonneg (sub_nonneg.mpr hp1) _) hC (hfit.mono fun i hi => hi.fits k) ?_
  intro ε hε
  exact (hw.and_eventually hfit).mono fun i ⟨h,hs⟩ =>
    (hs.repeated k h hp1).trans (le_add_of_nonneg_right hε.le)

end Model
end PeresOne.Network
end
end PartAssemble
end ArchiveBlockEstimate

section ArchiveSeed
section PartPush

noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace PeresOne

variable {Ω X : Type*} (S : Finset Ω)

def average (f : Ω → ℝ) := (∑ x ∈ S, f x) / S.card

theorem average_mono {f g : Ω → ℝ} (h : ∀ i ∈ S, f i ≤ g i) :
    average S f ≤ average S g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem average_add (f g : Ω → ℝ) :
    average S (fun x => f x + g x) = average S f + average S g := by
  rw [average,average,average,sum_add_distrib,add_div]

theorem average_nn {f : Ω → ℝ} (h : ∀ i ∈ S, 0 ≤ f i) : 0 ≤ average S f :=
  div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)

open scoped Classical in
def yes (p : Prop) : ℝ := if p then 1 else 0

theorem yes_nonneg (p : Prop) : 0 ≤ yes p := by unfold yes; split <;> norm_num

theorem yes_le_add {p q : Prop} {x : ℝ} (hx : 0 ≤ x) (h : p → ¬q → x = 1) :
    yes p ≤ x + yes q := by
  by_cases hp : p
  · by_cases hq : q
    · simpa [yes,hp,hq] using hx
    · simp [yes,hp,hq,h hp hq]
  · simpa [yes,hp] using add_nonneg hx (yes_nonneg q)

variable [MeasurableSpace X] (hS : S.Nonempty)

def uniformPush (hS : S.Nonempty) (f : Ω → X) : ProbabilityMeasure X :=
  ⟨(S.card : ℝ≥0∞)⁻¹ • (∑ w ∈ S, Measure.dirac (f w)), by
    constructor
    rw [smul_apply,sum_apply,smul_eq_mul]
    simp only [measure_univ,sum_const,nsmul_eq_mul,mul_one]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (card_pos.mpr hS).ne')
      (ENNReal.natCast_ne_top _)⟩

theorem uniformPush_real (f : Ω → X) {A : Set X} (hA : MeasurableSet A) :
    (uniformPush S hS f : Measure X).real A = average S (fun w => yes (f w ∈ A)) := by
  classical
  change (((S.card : ℝ≥0∞)⁻¹ • (∑ w ∈ S, Measure.dirac (f w))) A).toReal = _
  rw [smul_apply,sum_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_sum
      (fun w _ => measure_ne_top (Measure.dirac (f w)) A),average,div_eq_inv_mul]
  apply congrArg ((S.card : ℝ)⁻¹ * ·)
  refine sum_congr rfl fun w _ => ?_
  rw [Measure.dirac_apply' (f w) hA]
  by_cases hw : f w ∈ A <;> simp [yes,hw]

end PeresOne
end
end PartPush

section PartExperiment

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Network
open Observation

namespace Model
variable {J : Type*} [Fintype J] (M : Model J ℂ)

structure Experiment where
  D : Type
  [df : Fintype D]
  driver : M.G.Driver D
  a : ℝ
  price : 0 ≤ a
  affordable : ∀ j, a ≤ M.b j
  U : Finset M.V
  n : ℕ
  k : ℕ
  exists_word : (Driver.choices U D n).Nonempty
  record : ∀ t : ℕ, Driver.Input M.V D n → Fin t → ℂ
  escape : Driver.Input M.V D n → Prop

instance experimentDriver {JJ : Type*} [Fintype JJ] {MM : Model JJ ℂ} (ex : MM.Experiment) : Fintype ex.D := ex.df
variable {M} (E : M.Experiment)

namespace Experiment
abbrev Word := Driver.Input M.V E.D E.n

def paths := Driver.choices E.U E.D E.n

def pairs := E.paths ×ˢ E.paths

theorem nonempty : E.pairs.Nonempty := E.exists_word.product E.exists_word

def pairSample (t : ℕ) (w : E.Word × E.Word) : Duo t := (E.record t w.1,E.record t w.2)

def sampleLaw (t : ℕ) := uniformPush E.pairs E.nonempty (E.pairSample t)

def exits (w : E.Word × E.Word) := E.escape w.1 ∨ E.escape w.2

def cost := average E.pairs (fun w => yes (E.exits w))

def weight := E.driver.pricePerWord E.a E.n E.k * E.paths.card

def wins (K : Set (Set ℂ)) :=
  E.driver.win M.D (Approx K M.near) (n := E.n) E.k

def Valid (K : Set (Set ℂ)) (r : ℝ) (t : ℕ) : Prop :=
  ∀ w ∈ E.paths, ¬E.escape w → ∀ C ∈ K, closeTo r C (E.record t w) →
    ∃ S, E.driver.outcome E.k w = some S ∧ S ∈ M.D ∧ Covers M.near S C

theorem win_nn (K : Set (Set ℂ)) (w : E.Word × E.Word) : 0 ≤ E.wins K w := by
  unfold wins Driver.win Driver.game
  cases E.driver.outcome E.k w.2 <;> cases E.driver.outcome E.k w.1 <;>
    simp only [Driver.applyTest,le_refl]
  unfold matched
  split <;> norm_num

variable {K : Set (Set ℂ)} {r : ℝ} {t : ℕ}

theorem wins_of_cover (he : E.Valid K r t) (w : E.Word × E.Word) (hw : w ∈ E.pairs)
    (hc : E.pairSample t w ∈ openCover K r t) (hn : ¬ E.exits w) : E.wins K w = 1 := by
  obtain ⟨C,hC,h₁,h₂⟩ := hc
  obtain ⟨S,hs,ha,hu⟩ := he _ (mem_product.mp hw).1 (fun h => hn (Or.inl h)) C hC h₁
  obtain ⟨T,ht,hb,hv⟩ := he _ (mem_product.mp hw).2 (fun h => hn (Or.inr h)) C hC h₂
  have hR : matchesPair M.D (Approx K M.near) T S :=
    ⟨T,hb,S,ha,Subset.refl _,Subset.refl _,Or.inl ⟨C,hC,hv,hu⟩⟩
  unfold wins Driver.win Driver.game
  rw [hs,ht,Driver.applyTest,Driver.applyTest,matched,ite_eq_left hR]

theorem empirical (he : E.Valid K r t) (hk : ∀ C ∈ K, IsCompact C) :
    (E.sampleLaw t : Measure (Duo t)).real (openCover K r t) ≤
      average E.pairs (E.wins K) + E.cost := by
  rw [sampleLaw,uniformPush_real _ _ _ (isOpen_openCover hk r t).measurableSet,
    cost,←average_add]
  exact average_mono E.pairs fun w hw => yes_le_add (E.win_nn K w) (E.wins_of_cover he w hw)

theorem domination (K : Set (Set ℂ)) :
    E.weight^2 * average E.pairs (E.wins K) ≤
    two (M.G.rates M.b) (M.G.edgeMatch M.D (Approx K M.near)) := by
  have hp : (E.paths.card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr E.exists_word).ne'
  have h := E.driver.pair_count M.b M.D (Approx K M.near) M.safe E.price E.affordable
    E.n E.k E.U
  refine le_trans (le_of_eq ?_) h
  change (E.driver.pricePerWord E.a E.n E.k * (E.paths.card : ℝ))^2 *
      ((∑ w ∈ E.pairs, E.wins K w) / E.pairs.card) =
    E.driver.pricePerWord E.a E.n E.k ^ 2 * ∑ w ∈ E.pairs, E.wins K w
  have he : E.pairs.card = E.paths.card * E.paths.card := card_product _ _
  rw [he,Nat.cast_mul,mul_pow]
  field_simp

end Experiment
end Model
end PeresOne.Network
end
end PartExperiment

section PartWeight

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Network
open Observation

namespace Model
variable {J : Type*} [Fintype J] {M : Model J ℂ}

namespace Experiment
variable (E : M.Experiment)

theorem weight_eq :
    E.weight = ((E.U.card : ℝ) * E.a) * (((E.n+1-E.k : ℕ) : ℝ) * E.a) / 2 *
      ((Fintype.card E.D : ℝ) * E.driver.c)^E.n := by
  rw [weight,paths,Driver.choices,card_product,card_univ,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,Driver.pricePerWord,Driver.fee,mul_pow]
  ring

theorem survival_pow {δ : ℝ} {n : ℕ} (h : (n : ℝ) * δ^4 ≤ 2) :
    (1/2:ℝ) ≤ (4 * (4+δ^4)⁻¹)^n := by
  have hd : 0 < 4 + δ^4 := by positivity
  have he : 4 * (4+δ^4)⁻¹ = 1 + -(δ^4 / (4+δ^4)) := by field_simp; ring
  rw [he]
  have hn : -2 ≤ -(δ^4 / (4+δ^4)) := by
    rw [le_neg,div_le_iff₀ hd]
    nlinarith [show 0 ≤ δ^4 by positivity]
  refine le_trans ?_ (one_add_mul_le_pow hn n)
  rw [mul_neg, ← mul_div_assoc, ← sub_eq_add_neg, le_sub_comm, div_le_iff₀ hd]
  nlinarith [show 0 ≤ δ^4 by positivity]

theorem weight_lower {u t δ : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hd : Fintype.card E.D = 4) (hδ : E.a = δ^2)
    (hP : E.driver.c = (4+δ^4)⁻¹) (hn : E.n * δ^4 ≤ 2)
    (hU : u ≤ E.U.card * δ^2) (hT : t ≤ ((E.n+1-E.k : ℕ):ℝ) * δ^2) :
    u*t/4 ≤ E.weight := by
  rw [E.weight_eq,hd,hδ,hP]
  norm_num only [Nat.cast_ofNat]
  have h1 := mul_le_mul hU hT ht (hu.trans hU)
  have h2 := mul_le_mul (div_le_div_of_nonneg_right h1 (by norm_num : (0:ℝ) ≤ 2))
    (survival_pow hn) (by norm_num : (0:ℝ) ≤ 1/2) (by positivity)
  convert h2 using 1
  ring

end Experiment

end Model
end PeresOne.Network
end
end PartWeight

section PartSampleBound

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Network
open Observation

namespace Model
variable {J : Type*} [Fintype J] {M : Model J ℂ}

variable {K : Set (Set ℂ)} {r p w : ℝ}

theorem Experiment.seed (E : M.Experiment) {t : ℕ} (he : E.Valid K r t)
    (hk : ∀ C ∈ K, IsCompact C) (hw : w ≤ E.weight) (hw0 : 0 ≤ w) (hp0 : 0 ≤ p)
    (hc : E.cost ≤ p/2) (hm : p ≤ (E.sampleLaw t : Measure (Duo t)).real (openCover K r t)) :
    w^2 * (p/2) ≤ M.onePair K := by
  have h := hm.trans (E.empirical he hk)
  have ha : p/2 ≤ average E.pairs (E.wins K) := by linarith
  exact (mul_le_mul (pow_le_pow_left₀ hw0 hw 2) ha
    (by positivity) (sq_nonneg _)).trans (E.domination K)

variable {T Ω : Type*} [TopologicalSpace T] [MeasurableSpace Ω]
    (d : ℕ → T) (hd : DenseRange d) (f g : Ω → T → ℂ) (P : ProbabilityMeasure Ω)
    {Ms : ℕ → Model J ℂ} (E : ∀ i, (Ms i).Experiment)

include hd in
theorem seed_from_observations
    (hk : ∀ C ∈ K, IsCompact C) (hr : 0 < r)
    (hf : ∀ ω, Continuous (f ω)) (hg : ∀ ω, Continuous (g ω))
    (hm : ∀ n, Measurable (recordings d f g n))
    (hp : p < (P : Measure Ω).real (both f g K)) (hp0 : 0 ≤ p)
    (hq : ∀ t, Tendsto (fun i => (E i).sampleLaw t) atTop (𝓝 (P.map (recordings d f g t))))
    (hv : ∀ t, ∀ᶠ i in atTop, (E i).Valid K r t)
    (hw : ∀ᶠ i in atTop, w ≤ (E i).weight) (hw0 : 0 ≤ w)
    (hc : ∀ᶠ i in atTop, (E i).cost ≤ p/2) :
    ∀ᶠ i in atTop, w^2 * (p/2) ≤ (Ms i).onePair K := by
  obtain ⟨t,ht⟩ := finite_dimensional_lower d hd f g K P
    (fun t i => (E i).sampleLaw t) hk hr hf hg hm hp hp0 hq
  filter_upwards [ht,hv t,hw,hc] with i hi hi' hw' hc'
  exact (E i).seed hi' hk hw' hw0 hp0 hc' hi.le

include hd in
theorem block_of_samples {μ : ProbabilityMeasure (Twin J)} {A : J → J → ℝ}
    {q : J → ℂ → Prop} {N : ℕ} {B C H : ℝ}
    (hμ : GaussianTwin μ (twinQuad A))
    (hmat : ∀ i j, Tendsto (fun n => (Ms n).matrix i j) atTop (𝓝 (A i j)))
    (hC : 0 ≤ C) (hp1 : factor H (w^2 * (p/2)) ≤ 1)
    (hfit : ∀ᶠ n in atTop, (Ms n).Setup q N B C H)
    (hk : ∀ C ∈ K, IsCompact C) (hr : 0 < r)
    (hf : ∀ ω, Continuous (f ω)) (hg : ∀ ω, Continuous (g ω))
    (hm : ∀ n, Measurable (recordings d f g n))
    (hp : p < (P : Measure Ω).real (both f g K)) (hp0 : 0 ≤ p)
    (hq : ∀ t, Tendsto (fun i => (E i).sampleLaw t) atTop (𝓝 (P.map (recordings d f g t))))
    (hv : ∀ t, ∀ᶠ i in atTop, (E i).Valid K r t)
    (hw : ∀ᶠ i in atTop, w ≤ (E i).weight) (hw0 : 0 ≤ w)
    (hc : ∀ᶠ i in atTop, (E i).cost ≤ p/2) (k : ℕ) :
    (μ : Measure (Twin J)).real (MeshEvent K q (allowance B H k))ᶜ ≤
      (1 - factor H (w^2 * (p/2)))^k + 4*C*(1/2:ℝ)^N :=
  finite_block hμ hmat hC hp1 hfit
    (seed_from_observations d hd f g P E hk hr hf hg hm hp hp0 hq hv hw hw0 hc).frequently k

end Model
end PeresOne.Network
end
end PartSampleBound
end ArchiveSeed
