import Conjectures.Bsd.ClosureShaAvInitialBaseV1.M03InitBase

/-!
ClosureShaAvInitialBaseV1 part 4/7 (6 spec modules).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvInitialBaseV1

-- === BEGIN OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions ===
section
/-!
# Restrictions

Pure tensors are closed under local pullback, pointwise multiplication, and
contraction (summing out variables of a product layout). These give a
calculus of restrictions on finite formats.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' X Y Z X' Y' I K K' : Type}
variable {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
variable {T T' : X → K} {U : Y → K} {V : Z → K}

section Monoid
variable [CommMonoid K]

theorem Pure.congr (h : L.Pure T) (e : ∀ x, T x = T' x) : L.Pure T' :=
  funext e ▸ h

theorem pure_const (L : Layout S X) (c : K) : L.Pure (fun _ => c) :=
  ⟨∅, c, fun _ _ => 1, fun _ _ _ _ => rfl, by simp⟩

theorem At.pure {s : S} (h : L.At s T) : L.Pure T := by
  classical
  refine ⟨{s}, 1, fun i x => if i = s then T x else 1, ?_, by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h x y e
  · rfl

theorem Pure.mul (h : L.Pure T) (k : L.Pure T') : L.Pure (fun x => T x * T' x) := by
  classical
  obtain ⟨s,c,f,hf,he⟩ := h
  obtain ⟨t,d,g,hg,he'⟩ := k
  refine ⟨s ∪ t, c * d, fun i x =>
    (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1), ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i x y e, hg i x y e]
  · intro x
    dsimp only
    rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_ite_mem]
    simp

theorem pure_prod {J : Type*} {s : Finset J} {T : J → X → K}
    (h : ∀ i ∈ s, L.Pure (T i)) : L.Pure (fun x => ∏ i ∈ s, T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.pure_const (1 : K)
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Pure.pull {f : Y → X} (h : L.Pure T) (hf : M.Local L f) :
    M.Pure (fun y => T (f y)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s,c, fun i y => g i (f y), fun i => (hg i).pull hf, fun y => e (f y)⟩

theorem Pure.tmul (h : L.Pure T) (k : M.Pure U) :
    (L.prod M).Pure (tmul T U) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))

theorem pure_tpi {A : I → Type} [Fintype I] {D : ∀ i, Layout S (A i)}
    {T : ∀ i, A i → K} (h : ∀ i, (D i).Pure (T i)) : (pi D).Pure (tpi T) :=
  pure_prod (fun i _ => (h i).pull (local_eval D i))

theorem Pure.map (h : L.Pure T) (f : S → S') : (L.map f).Pure T := by
  obtain ⟨s,c,g,hg,e⟩ := h
  rw [funext e]
  exact (pure_const _ c).mul (pure_prod fun i _ => ((hg i).map f).pure)

theorem Pure.hom [CommMonoid K'] {F : Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (h : L.Pure T) (f : F) :
    L.Pure (fun x => f (T x)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s, f c, fun i x => f (g i x), fun i => (hg i).then_apply f,
    fun x => by dsimp only; rw [e, map_mul]; congr 1; induction s using Finset.cons_induction <;> simp [*]⟩

/-- Factor over any finite site set containing the support. -/
theorem Pure.factor (h : L.Pure T) (s : Finset S) (hs : L.supp ⊆ s) :
    ∃ (c : K) (f : S → X → K),
      (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x := by
  classical
  obtain ⟨t,c,f,hf,e⟩ := h
  rcases isEmpty_or_nonempty X with hem | ⟨⟨a⟩⟩
  · exact ⟨c, f, hf, fun x => isEmptyElim x⟩
  let v := t \ (s ∩ t)
  refine ⟨c * ∏ i ∈ v, f i a, fun i x => if i ∈ t then f i x else 1, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    have hv : ∏ i ∈ v, f i a = ∏ i ∈ v, f i x := by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨hi, his⟩ := Finset.mem_sdiff.mp hi
      apply hf i
      exact L.rel_of_notMem (fun hj => his (Finset.mem_inter.mpr ⟨hs hj, hi⟩)) a x
    dsimp only
    rw [e, hv, Finset.prod_ite_mem, mul_assoc,
        Finset.prod_sdiff Finset.inter_subset_right]

theorem Pure.factor_nonempty (h : L.Pure T) (s : Finset S) (hne : s.Nonempty)
    (hs : L.supp ⊆ s) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i ∈ s, f i x := by
  classical
  obtain ⟨c,f,hf,e⟩ := h.factor s hs
  obtain ⟨a,ha⟩ := hne
  refine ⟨fun i x => (if i = a then c else 1) * f i x, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    simp only [e, Finset.prod_mul_distrib]
    simp [ha]

theorem Pure.factor_all [Fintype S] [Nonempty S] (h : L.Pure T) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i, f i x :=
  h.factor_nonempty _ Finset.univ_nonempty (by simp)

end Monoid

/-- Equality tests between indices computed locally are themselves pure. -/
theorem pure_eq [CommMonoidWithZero K] [Finite Y] [DecidableEq Y]
    {f g : X → Y} (hf : L.Local M f) (hg : L.Local M g) :
    L.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := M.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if M.coord i (f x) = M.coord i (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [(M.coord_eq_iff i ..).mpr (hf i e), (M.coord_eq_iff i ..).mpr (hg i e)]
  · intro x
    have he : (∀ i ∈ s, M.coord i (f x) = M.coord i (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply M.separate
        intro i
        by_cases hi : i ∈ M.supp
        · exact (M.coord_eq_iff i ..).mp (h i (by simpa [s]))
        · exact M.rel_of_notMem hi _ _
      · intro h i _
        rw [h]
    simp only [one_mul, Finset.prod_boole, he]

variable [CommSemiring K]

/-- Sum over a finite tensor index factors into sums over leg indices. -/
theorem sum_factor [Fintype X] [Nonempty X] (s : Finset S) (hs : L.supp ⊆ s)
    (f : S → X → K) (hf : ∀ i, L.At i (f i)) :
    ∑ x, ∏ i ∈ s, f i x = ∏ i ∈ s, ∑ᶠ y : L.Leg i, f i y.out := by
  classical
  let (i : S) := Fintype.ofFinite (L.Leg i)
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl), Fintype.prod_sum]
  apply Fintype.sum_equiv (L.legEquivOn s hs)
  intro x
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
  apply Finset.prod_congr rfl
  intro i _
  exact hf i _ _ ((L.coord_eq_iff i ..).mp (L.coord_out i _).symm)

/-- Pure tensors remain pure when we sum out an index. -/
theorem Pure.contract [Fintype Y] {T : X × Y → K} (h : (L.prod M).Pure T) :
    L.Pure (fun x => ∑ y, T (x,y)) := by
  classical
  rcases isEmpty_or_nonempty Y with hem | hn
  · simpa using L.pure_const (0 : K)
  obtain ⟨s,c,f,hf,e⟩ := h
  let s' := s ∪ M.finite_supp.toFinset
  let g (x : X) (i : S) (y : Y) := if i ∈ s then f i (x,y) else (1 : K)
  refine ⟨s', c, fun i x => ∑ᶠ z : M.Leg i, g x i z.out, ?_, ?_⟩
  · intro i x x' he
    apply finsum_congr
    intro z
    simp only [g, hf i (x,z.out) (x',z.out) ⟨he, M.refl ..⟩]
  · intro x
    have hs' : M.supp ⊆ s' := by
      intro i hi
      exact Finset.mem_union_right _ (by simpa)
    have hg : ∀ i, M.At i (g x i) := by
      intro i y y' he
      simp only [g, hf i (x,y) (x,y') ⟨L.refl .., he⟩]
    dsimp only
    rw [← M.sum_factor s' hs' (g x) hg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [g, e, Finset.prod_ite_mem]
    simp [s']

/-! ## Restriction calculus -/

theorem res_kernel [Fintype X] (T : X → K) {f : X × Y → K} (hf : (L.prod M).Pure f) :
    L.Res T M (fun y => ∑ x, T x * f (x,y)) :=
  (L.res_iff M ..).mpr ⟨f, hf, fun _ => rfl⟩

theorem Res.trans [Finite X] [Finite Y] (h : L.Res T M U) (k : M.Res U N V) :
    L.Res T N V := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [res_iff] at h k ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := k
  let a (p : (X × Z) × Y) := (p.1.1, p.2)
  let b (p : (X × Z) × Y) := (p.2, p.1.2)
  have ha : ((L.prod N).prod M).Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hb : ((L.prod N).prod M).Local (M.prod N) b := fun _ _ _ h => ⟨h.2,h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro z
  simp only [e', e, a, b, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- Pull back along a local map, multiply by a pure tensor and sum out
an index. -/
theorem res_pull_contract [Finite X] [Fintype Z] (T : X → K)
    {f : Y × Z → X} {g : Y × Z → K}
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) :
    L.Res T M (fun y => ∑ z, T (f (y,z)) * g (y,z)) := by
  classical
  let := Fintype.ofFinite X
  rw [res_iff]
  let a (p : (X × Y) × Z) := p.1.1
  let b (p : (X × Y) × Z) := (p.1.2, p.2)
  have ha : ((L.prod M).prod N).Local L a := fun _ _ _ h => h.1.1
  have hb : ((L.prod M).prod N).Local (M.prod N) b := fun _ _ _ h => ⟨h.1.2,h.2⟩
  refine ⟨_, ((hg.pull hb).mul (pure_eq ha (hf.comp hb))).contract, ?_⟩
  intro y
  simp only [a, b, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x z => T x * _)]
  simp

theorem res_pull_mul [Finite X] (T : X → K) {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) :
    L.Res T M (fun y => T (f y) * g y) := by
  have h := M.local_fst (subsingle S Unit)
  simpa using res_pull_contract T (hf.comp h) (hg.pull h)

theorem res_pull [Finite X] (T : X → K) {f : Y → X} (hf : M.Local L f) :
    L.Res T M (fun y => T (f y)) := by
  simpa using res_pull_mul T hf (M.pure_const (1 : K))

theorem res_refl [Finite X] (L : Layout S X) (T : X → K) :
    L.Res T L T := res_pull T L.local_id

theorem res_contract [Finite X] [Fintype Y] (L : Layout S X) (M : Layout S Y)
    (T : X × Y → K) :
    (L.prod M).Res T L (fun x => ∑ y, T (x,y)) := by
  simpa using res_pull_contract T (L.prod M).local_id ((L.prod M).pure_const (1 : K))

theorem res_mul [Finite X] (T : X → K) (h : L.Pure T') :
    L.Res T L (fun x => T x * T' x) :=
  res_pull_mul T L.local_id h

theorem Res.map (h : L.Res T M U) (f : S → S') :
    (L.map f).Res T (M.map f) U := by
  obtain ⟨g,hg,e⟩ := h
  exact ⟨g, by rw [← map_prod]; exact hg.map f, e⟩

theorem Res.hom [Finite X] [CommSemiring K'] {F : Type*}
    [FunLike F K K'] [RingHomClass F K K'] (h : L.Res T M U) (f : F) :
    L.Res (fun x => f (T x)) M (fun y => f (U y)) := by
  let := Fintype.ofFinite X
  rw [res_iff] at h ⊢
  obtain ⟨g,hg,e⟩ := h
  exact ⟨_, hg.hom f, fun y => by simp only [e, map_sum, map_mul]⟩

theorem Res.tmul [Finite X] [Finite X']
    {L' : Layout S X'} {M' : Layout S Y'} {T' : X' → K} {U' : Y' → K}
    (h : L.Res T M U) (h' : L'.Res T' M' U') :
    (L.prod L').Res (tmul T T') (M.prod M') (tmul U U') := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  rw [res_iff] at h h' ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := h'
  let D := (L.prod L').prod (M.prod M')
  let a (p : (X × X') × (Y × Y')) := (p.1.1, p.2.1)
  let b (p : (X × X') × (Y × Y')) := (p.1.2, p.2.2)
  have ha : D.Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  have hb : D.Local (L'.prod M') b := fun _ _ _ h => ⟨h.1.2,h.2.2⟩
  refine ⟨_, (hf.pull ha).mul (hg.pull hb), ?_⟩
  intro y
  rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, tmul_apply, a, b]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

theorem res_tpi [Fintype I] {X Y : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {M : ∀ i, Layout S (Y i)}
    {T : ∀ i, X i → K} {U : ∀ i, Y i → K}
    (h : ∀ i, (L i).Res (T i) (M i) (U i)) :
    (pi L).Res (tpi T) (pi M) (tpi U) := by
  classical
  let (i : I) := Fintype.ofFinite (X i)
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  let a (i : I) (p : (∀ j, X j) × (∀ j, Y j)) := (p.1 i, p.2 i)
  have ha (i : I) : ((pi L).prod (pi M)).Local ((L i).prod (M i)) (a i) :=
    fun _ _ _ h => ⟨h.1 i, h.2 i⟩
  refine ⟨fun p => ∏ i, f i (a i p), pure_prod (fun i _ => (hf i).1.pull (ha i)), ?_⟩
  intro y
  simp only [tpi_apply, fun i => (hf i).2, Fintype.prod_sum, Finset.prod_mul_distrib, a]

theorem Res.tpow [Finite X] (h : L.Res T M U) (n : ℕ) :
    (L.pow n).Res (tpow T n) (M.pow n) (tpow U n) :=
  res_tpi (fun _ => h)

theorem Pure.res [Finite X] (h : L.Pure T) (k : L.Res T M U) : M.Pure U := by
  let := Fintype.ofFinite X
  rw [res_iff] at k
  obtain ⟨f,hf,e⟩ := k
  rw [funext e]
  have hs : (M.prod L).Local (L.prod M) Prod.swap := fun _ _ _ h => ⟨h.2,h.1⟩
  exact ((h.pull (M.local_snd L)).mul (hf.pull hs)).contract

/-! ## Multiplexing restrictions -/

/-- Eliminating a shared label. -/
theorem sum_shared_mul [Nonempty I] [Fintype X] [Fintype (I → X)]
    (g : (I → X) → K) :
    ∑ x, Tensor.shared I X K x * g x = ∑ a, g (fun _ => a) := by
  classical
  let i := Classical.arbitrary I
  let f (a : X) (_ : I) := a
  have h (x : I → X) :
      Tensor.shared I X K x * g x = ∑ a, if x = f a then g x else 0 := by
    rw [Finset.sum_eq_single (x i)]
    · have hx : (∀ i j, x i = x j) ↔ x = f (x i) :=
        ⟨fun e => funext (fun _ => e _ _),
          fun e i j => (congrFun e i).trans (congrFun e j).symm⟩
      simp [Tensor.shared, hx]
    · intro b _ hb
      exact ite_eq_right (fun e => hb (congrFun e i).symm)
    · simp
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [f]

/--
If every `U i` is a restriction of the same resource `T`, we can restrict
`T` tensored with a shared control index to the sum.
The control is only needed on the supports of the two layouts.
-/
theorem res_sum_shared [Finite X] [Fintype I] {U : I → Y → K} (s : Finset S)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s) (h : ∀ i, L.Res T M (U i)) :
    (L.prod (shared (fun a : s => (a:S)) I)).Res (tmul T (Tensor.shared s I K)) M
      (fun y => ∑ i, U i y) := by
  classical
  let := Fintype.ofFinite X
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  have hs : (L.prod M).supp ⊆ s :=
    (L.supp_prod M).trans (Set.union_subset hL hM)
  rcases s.eq_empty_or_nonempty with rfl | hne
  · -- The kernels are scalar.
    have hc (i : I) : ∃ c : K, ∀ p, f i p = c := by
      obtain ⟨c,g,_,e⟩ := (hf i).1.factor ∅ hs
      exact ⟨c, by simpa using e⟩
    obtain ⟨c,hc⟩ := Classical.axiomOfChoice hc
    refine ⟨_, pure_const _ (∑ i, c i), ?_⟩
    intro y
    simp [Fintype.sum_prod_type, fun i => (hf i).2, hc, Tensor.shared, Finset.mul_sum]
    rw [Finset.sum_comm]
  · have : Nonempty (↥s) := hne.to_subtype
    obtain ⟨g,hg⟩ := Classical.axiomOfChoice fun i => (hf i).1.factor_nonempty s hne hs
    let k (a : s) (p : (X × (s → I)) × Y) := g (p.1.2 a) a (p.1.1,p.2)
    refine ⟨fun p => ∏ a, k a p, pure_prod (fun a _ => At.pure (s := a.val) ?_), ?_⟩
    · intro p q e
      dsimp only [k]
      rw [e.1.2 a rfl]
      exact (hg _).1 _ _ _ ⟨e.1.1,e.2⟩
    · intro y
      simp only [Fintype.sum_prod_type, tmul_apply, fun i => (hf i).2,
        mul_assoc, ← Finset.mul_sum, sum_shared_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [(hg i).2, Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end
-- === END OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions ===

-- === BEGIN OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Spec ===
section
/-!
# Paper 1, thm:S (two-gate sensor principle)

See the final declaration `SensorPrinciple`.

We also prove a different, single-gate variant (Tensor.Sensor) in the
library. The present statement is to include, specifically, the result as
given in the paper (including its constants). Here and below the word
'include' allows strengthening.

-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo

open OAI.NumberTheory.Transcendence.Arith
open scoped Kronecker

/-! ## Parameters and geometry -/

abbrev lg := Real.logb 2

structure Levels where
  b : ℝ
  h : ℝ
  C : ℝ
  η : ℝ
  k : ℝ
  G : ℝ
  A : ℝ
  J : ℕ

namespace Levels
variable (p : Levels)

def P : ℝ := 10^4 * (p.C + p.b + p.h)^2
def γ : ℝ := p.G / lg p.k
def s : ℝ := (2:ℝ)^(-12 * (p.P+10) * p.G)
def R : ℝ := 10^6 * p.P * p.A / p.η

/-- We allow real scale, b and h. -/
structure Valid : Prop where
  bread : 1 ≤ p.b
  hexchange : 0 ≤ p.h
  dim : 2 ≤ p.C
  gap : 0 < p.η
  gap_le : p.η ≤ 1
  scale : 2 ≤ p.k
  gain : 10^6 * p.P / p.η ≤ p.G
  allowance : 2 ≤ p.A
  cat : 0 < p.J
  slope : p.γ ≤ 1/100

end Levels

def ht (γ : ℝ) := Real.sqrt (γ + γ^2)

inductive Site : Type where
  | chord (i : Bool)
  | rail (i : Bool)
  | hub
  deriving DecidableEq, Fintype

open Site

def point (γ : ℝ) : Site → Plane
  | chord i => !₂[if i then 1 else 0, 0]
  | rail i => !₂[if i then 1 else 0, ht γ]
  | hub => !₂[1/2, ht γ]

abbrev Label := { I : Finset Site // 2 ≤ I.card }
abbrev Leg (I : Label) := { s // s ∈ I.val }

scoped instance (I : Label) : Nonempty (Leg I) :=
  I.val.nonempty_coe_sort.mpr (Finset.card_pos.mp (lt_of_lt_of_le (by decide) I.property))

/-- Half-perimeter of the label, by shapes (at the stated small positive slope).

* At most three sites: maximum half-perimeter of inscribed triangle
  (allow degenerate, including repeated vertices).
* Four or five: a triangle if missing a chord end, trapezoid if missing
  a rail end, rectangle otherwise.
-/
def perimeter (γ : ℝ) (I : Label) : ℝ :=
  if I.val.card ≤ 3 then
    Finset.univ.sup' Finset.univ_nonempty fun t : Leg I × Leg I × Leg I =>
      perim3 (point γ t.1) (point γ t.2.1) (point γ t.2.2)
  else if ∃ i, chord i ∉ I.val then
    (1 + ht γ + Real.sqrt (1 + (ht γ)^2)) / 2
  else if ∃ i, rail i ∉ I.val then
    (2 + ht γ + γ) / 2
  else
    1 + ht γ

/-! ## Copy format -/

/-- One alphabet per set of sites: this just combines all labels there,
using the product basis. The two gates are indexed by `i : Bool` (`false`
left, `true` right). Out/In on memory refer to outer/inner port. -/
structure Shape (p : Levels) where
  N : ℝ
  M : ℝ
  alphabet : Label → ℕ
  alphabet_pos : ∀ I, 0 < alphabet I
  state : Bool → ℕ
  middle : ℕ
  memOut : Bool → ℕ
  memIn : Bool → ℕ

namespace Shape
variable {p : Levels} (s : Shape p)

abbrev Symbol (I : Label) := Fin (s.alphabet I)
abbrev Entry := ∀ I, Leg I → s.Symbol I
abbrev Local (x : Site) := ∀ I : { I : Label // x ∈ I.val }, s.Symbol I.val

def atSite (e : s.Entry) (x : Site) : s.Local x := fun I => e I.val ⟨x, I.property⟩

/-- Entry in product of shared labels. -/
def Y (e : s.Entry) : ℂ := ∏ I, if ∀ i j, e I i = e I j then 1 else 0

def price : ℝ := ∑ I, perimeter p.γ I * lg (s.alphabet I)
def baseline : ℝ := lg s.N + lg s.M + lg p.J

structure Valid (m : ℕ) : Prop where
  N_one : 1 ≤ s.N
  M_one : 1 ≤ s.M
  N_le : s.N ≤ (2:ℝ)^(p.A*m)
  M_le : s.M ≤ p.C * p.k^(p.b+p.h)
  size_le : (Fintype.card s.Entry : ℝ) ≤ (2:ℝ)^(p.A*m)
  state_le (i) : s.state i ≤ s.N
  middle_le : s.middle ≤ s.N
  out_le (i) : s.memOut i ≤ s.M
  in_le (i) : s.memIn i ≤ s.M
  target : s.baseline + (p.b+2*p.h)*p.G - 10*lg p.C ≤ s.price

abbrev State (i) := Fin (s.state i)
abbrev Mid := Fin s.middle
abbrev Out (i) := Fin (s.memOut i)
abbrev In (i) := Fin (s.memIn i)

abbrev Row (i) := s.State i × s.Out i
abbrev Col (i) := s.Mid × s.In i
abbrev StatePair := ∀ i, s.State i
abbrev Memory := ∀ i, s.Out i × s.In i
abbrev Seam := s.StatePair × s.Memory
abbrev Route := s.Seam × (Bool → Fin p.J)

/-- Indices available to the stop besides outeral indices. -/
def Plug : Site → Type
  | chord i => s.State i
  | rail i => s.Out i × Fin p.J
  | hub => ∀ i, s.In i × Fin p.J

def plug (r : s.Route) : ∀ x, s.Plug x
  | chord i => r.1.1 i
  | rail i => ((r.1.2 i).1, r.2 i)
  | hub => fun i => ((r.1.2 i).2, r.2 i)

abbrev Stops (R : Type) := ∀ x, s.Local x → s.Plug x → R
/-- Both gates with outer ports as row. -/
abbrev Gates (R : Type) := ∀ i, Matrix (s.Row i) (s.Col i) R

section
variable {R : Type} [CommSemiring R]

def seam (g : s.Gates R) (z : s.Seam) : R :=
  ∑ k : s.Mid, ∏ i, g i (z.1 i, (z.2 i).1) (k, (z.2 i).2)

def close (v : s.Seam → R) (t : s.Stops R) (e : s.Entry) : R :=
  ∑ r : s.Route, v r.1 * ∏ x : Site, t x (s.atSite e x) (s.plug r x)

def output (g : s.Gates R) (t : s.Stops R) : s.Entry → R :=
  s.close (s.seam g) t

end

/-! ## Cell-sum seam test -/

/-- Cell sizes (ignore zero-sized terms). -/
structure Cell where
  n : ℕ
  r : ℕ
  D : ℕ
  n_pos : 0 < n
  r_pos : 0 < r
  D_pos : 0 < D

abbrev Cell.N (c : Cell) := Bool → Fin c.n
abbrev Cell.U (c : Cell) := Bool → Fin c.r
abbrev Cell.Plan (c : Cell) := (c.N × c.U) × Fin c.D

structure Fill (c : Cell) (R : Type) where
  atEnd (i) : s.State i → Fin c.n → Fin c.r → R
  atMid : c.N → Fin c.D → R
  atHub : s.Memory → c.U → Fin c.D → R

def cell {c : Cell} {R : Type} [CommSemiring R] (f : s.Fill c R) (z : s.Seam) : R :=
  ∑ h : c.Plan, f.atMid h.1.1 h.2 * f.atHub z.2 h.1.2 h.2 *
    ∏ i, f.atEnd i (z.1 i) (h.1.1 i) (h.1.2 i)

structure Cells where
  ν : ℝ
  τ : ℝ
  num : ℕ
  c : Fin num → Cell
  ν_nonneg : 0 ≤ ν
  τ_nonneg : 0 ≤ τ
  gap : ν + 2*τ ≤ p.b + 2*p.h - p.η
  count : num ≤ p.C * p.k^ν
  slant (i) : (c i).r ≤ p.C * p.k^τ
  rise (i) : ht p.γ * lg (c i).D ≤ 1
  volume : ∑ i, ((c i).n : ℝ) * (c i).r ≤ p.C * s.N

def cells (l : s.Cells) {R : Type} [CommSemiring R] (f : ∀ i, s.Fill (l.c i) R)
    (z : s.Seam) : R :=
  ∑ i, s.cell (f i) z

def Terminal {K : Type} [Field K] (g : s.Gates K) : Prop :=
  ∃ l f, s.seam g = s.cells l f

/-! ## Families and height charges -/

structure Family (E : Type) [Field E] where
  Param : Type
  [finite : Finite Param]
  gates : s.Gates (MvPolynomial Param E)

instance instFamilyFinite {p : Levels} {s : Shape p} {E : Type} [Field E] (F : s.Family E) : Finite F.Param := F.finite

namespace Family
variable {s} {E : Type} [Field E] (F : s.Family E)

def specialize {K : Type} [Field K] (σ : E →+* K) (x : F.Param → K) : s.Gates K :=
  fun i => (F.gates i).map (MvPolynomial.eval₂Hom σ x)

def Degree (d : ℕ) : Prop :=
  ∀ i a b, (F.gates i a b).totalDegree ≤ d

def Height (m : ℕ) (H : ℝ) : Prop :=
  ∃ h : Option Nat.Primes → ℝ,
    (∀ v, 0 ≤ h v) ∧ Summable h ∧ (∑' v, h v) ≤ H*m ∧
    ∀ (v : Emb E) i a b,
      if v.base = none then
        ∑ t ∈ (F.gates i a b).support, v.abv ((F.gates i a b).coeff t)
          ≤ (2:ℝ)^(h v.base)
      else ∀ t, v.abv ((F.gates i a b).coeff t) ≤ (2:ℝ)^(h v.base)
end Family

/-! ## Good operation and tree of transfers -/

/-- Gauges from a new family to current coordinates. -/
structure Gauge (K : Type) [Field K] where
  outer (i) : (Matrix (s.State i) (s.State i) K)ˣ
  inner : (Matrix s.Mid s.Mid K)ˣ

def right {K : Type} [Field K] (h : s.Gauge K) : Bool → Matrix s.Mid s.Mid K
  | false => h.inner.val
  | true => h.inner.inv.transpose

def gauge {K : Type} [Field K] (h : s.Gauge K) (g : s.Gates K) : s.Gates K :=
  fun i =>
    ((h.outer i).val ⊗ₖ (1 : Matrix (s.Out i) (s.Out i) K)) * g i *
    (s.right h i ⊗ₖ (1 : Matrix (s.In i) (s.In i) K))

/-- Rank cost at most r. -/
def Cost {K : Type} [Field K] (r : ℝ) (g : s.Gates K) : Prop :=
  ∀ i, (g i).rank ≤ r * (s.N * s.M)

/-- A current copy is the new one plus rank correction plus small error. -/
def Close {K : Type} [NormedField K] (r prec : ℝ) (g g' : s.Gates K) : Prop :=
  ∃ c, s.Cost r c ∧ ∀ i a b, ‖g i a b - (g' i a b + c i a b)‖ ≤ (2:ℝ)^(-prec)

variable {E : Type} [Field E]

/-- Good operation (pad a missing summand by a copy with zero stop). -/
def Good (r : ℝ) (F : s.Family E) : Prop :=
  ∃ (σ : E →+* ℂ)
    (x : Bool → F.Param → ℂ)
    (c : Bool → s.Gates ℂ)
    (t : Bool → s.Stops ℂ),
    (∀ i, s.Cost r (c i)) ∧
    4 * ∑ e, ‖s.Y e - (∑ i, s.output (F.specialize σ (x i) + c i) (t i) e)‖ ^ 2
      ≤ ∑ e, ‖s.Y e‖ ^ 2

/-- Continuation after simultaneous test. `pre` is rank charge so far. -/
def Move {K : Type} [NormedField K] (more : ℝ → s.Family E → Prop)
    (j : ℕ) (pre prec : ℝ) (g : Bool → s.Gates K) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ pre + r ≤ p.s ∧ (
    (∀ i, ∃ g', s.Terminal g' ∧ s.Close r prec (g i) g')
    ∨ ∃ (F' : s.Family E) (σ : E →+* K),
        more (pre + r) F' ∧
        ∀ i, ∃ x h,
          s.Close r (prec * j^2) (g i) (s.gauge h (F'.specialize σ x)))

def threshold (m : ℕ) : ℝ := (2:ℝ)^((m:ℝ)^((3:ℝ)/4))

variable [NumberField E]

/-- One transfer test stage.

We ask only for simultaneous tests on two ordinary integer parameter
tuples. H and d are even allowed to vary with the test. `j` counts the
bridge, if taken (1-based). -/
def Stage (m degree j : ℕ) (more : ℝ → s.Family E → Prop)
    (pre : ℝ) (F : s.Family E) : Prop :=
  F.Degree degree ∧
  ∀ x : Bool → F.Param → ℤ, (∀ i a, |(x i a : ℝ)| ≤ threshold m) →
    ∃ (H d : ℝ) (free : Finset (Place E)),
      1 ≤ H ∧ F.Height m H ∧
      0 < d ∧
      d ≤ ∑ w ∈ free, w.weight ∧
      ∀ w ∈ free, s.Move more j pre (p.R^20 * (1+H) / d * m)
        (fun i => F.specialize (algebraMap E w.Completion) (fun a => (x i a : ℤ)))

def Tree (m degree : ℕ) : ℕ → ℕ → ℝ → s.Family E → Prop
  | 0 => fun _ _ _ => False
  | depth + 1 => fun j => s.Stage m degree j (Tree m degree depth (j+1))

end Shape

/-- The two-gate sensor principle (paper 1, thm:S), allowing the
strengthenings:

* use just pairs of integer parameter tuples for the transfer test;
* no size conditions called 'controlled' are needed;
* places can span different base places and their numbers needn't stay bounded;
* no uniform upper bound for height charges or positive lower bound
  for masses;
* terminal moves allowed at finite places too;
* number field may be arbitrary and vary;
* only lower inequality on target price needed. -/
def SensorPrinciple : Prop :=
  ∀ (p : Levels), p.Valid → ∀ (degree depth : ℕ),
    ∀ᶠ m in Filter.atTop, ∀ (s : Shape p), s.Valid m →
      ∀ (E : Type) [Field E] [NumberField E] (r : ℝ) (F : s.Family E),
        s.Good r F → ¬ s.Tree m degree depth 1 r F

end OAI.NumberTheory.Transcendence.Tensor.SensorTwo
end
end
end
-- === END OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Spec ===

-- === BEGIN OAI.NumberTheory.EllipticRank.Star.Grove ===
section
section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

/-- Finite-support product of stars (countably many axes). -/
abbrev Grove := ℕ →₀ Tripod

/-- A region specified by active axes. -/
def On (U : Set ℕ) (x : Grove) : Prop := ∀ i, i ∉ U → x i = 0

theorem On.mono {U V : Set ℕ} {x : Grove} (h : On U x) (hUV : U ⊆ V) : On V x :=
  fun i hi => h i (mt (@hUV i) hi)

theorem on_support (x : Grove) : On (↑x.support) x :=
  fun _ hi => not_not.mp (mt Finsupp.mem_support_iff.mpr hi)

/-- Squared distance. -/
def sqGap (x y : Grove) : ℝ := ∑ᶠ i, dist (x i) (y i) ^ 2

theorem sqGap_eq {x y : Grove} {s : Finset ℕ} (hx : On ↑s x) (hy : On ↑s y) :
    sqGap x y = ∑ i ∈ s, dist (x i) (y i) ^ 2 := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro i hi
  by_contra hn
  apply hi
  simp [hx i hn, hy i hn]

/-! ## Reindex -/

theorem On.reindex {U : Set ℕ} {x : Grove} (h : On U x) (e : ℕ ↪ ℕ) :
    On (e '' U) (x.embDomain e) := by
  intro i hi
  by_cases g : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := g
    have hj : j ∉ U := fun q => hi ⟨_,q,rfl⟩
    simpa using h j hj
  · exact Finsupp.embDomain_of_notMem_range _ _ _ g

theorem sqGap_reindex (e : ℕ ↪ ℕ) (x y : Grove) :
    sqGap (x.embDomain e) (y.embDomain e) = sqGap x y := by
  let s := x.support ∪ y.support
  have hx : On (↑s) x := (on_support x).mono fun i hi => Finset.mem_union_left _ hi
  have hy : On (↑s) y := (on_support y).mono fun i hi => Finset.mem_union_right _ hi
  have hx' : On (↑(s.map e)) (x.embDomain e) := by simpa using hx.reindex e
  have hy' : On (↑(s.map e)) (y.embDomain e) := by simpa using hy.reindex e
  rw [sqGap_eq hx' hy', sqGap_eq hx hy, Finset.sum_map]; simp

theorem reindex_smul (e : ℕ ↪ ℕ) (t : ℝ) (x : Grove) :
    (t • x).embDomain e = t • x.embDomain e := by
  apply Finsupp.ext
  intro i
  by_cases g : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := g
    simp
  simp [Finsupp.embDomain_of_notMem_range _ _ _ g]

/-! ## Finite charts -/

section
variable {ι : Type} [Fintype ι]

/-- Plant finitely many tripod points on specified axes. -/
def plant (e : ι ↪ ℕ) (f : ι → Tripod) : Grove :=
  (Finsupp.equivFunOnFinite.symm f).embDomain e

@[simp] theorem plant_apply (e : ι ↪ ℕ) (f : ι → Tripod) (i : ι) :
    plant e f (e i) = f i := by simp [plant]

theorem on_plant (e : ι ↪ ℕ) (f : ι → Tripod) :
    On (Set.range e) (plant e f) :=
  fun _ => Finsupp.embDomain_of_notMem_range _ _ _

theorem plant_eq_iff (e : ι ↪ ℕ) (f : ι → Tripod) (x : Grove) :
    plant e f = x ↔ On (Set.range e) x ∧ ∀ i, f i = x (e i) := by
  refine ⟨?_,fun ⟨h,g⟩ => ?_⟩
  · rintro rfl
    exact ⟨on_plant _ _, by simp⟩
  apply Finsupp.ext
  intro i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    rw [plant_apply, g]
  rw [h i hi, on_plant _ _ i hi]

theorem sqGap_plant (e : ι ↪ ℕ) (f g : ι → Tripod) :
    sqGap (plant e f) (plant e g) = ∑ i, dist (f i) (g i) ^ 2 := by
  have h (f) : On ↑(Finset.univ.map e) (plant e f) := by simpa using on_plant e f
  rw [sqGap_eq (h _) (h _), Finset.sum_map]
  simp

/-- Product of chosen line charts. -/
def chart (e : ι ↪ ℕ) (r s : ι → Ray) (x : EuclideanSpace ℝ ι) : Grove :=
  plant e fun i => Hub.line (r i) (s i) (x i)

@[simp] theorem chart_apply (e : ι ↪ ℕ) (r s : ι → Ray) (x : EuclideanSpace ℝ ι) (i : ι) :
    chart e r s x (e i) = Hub.line (r i) (s i) (x i) := plant_apply ..

theorem on_chart (e : ι ↪ ℕ) (r s : ι → Ray) (x : EuclideanSpace ℝ ι) :
    On (Set.range e) (chart e r s x) := on_plant _ _

/-- Any pair lies on such a chart, on chosen axes. -/
theorem pair_chart (e : ι ↪ ℕ) {x y : Grove} (hx : On (Set.range e) x)
    (hy : On (Set.range e) y) :
    ∃ r s : ι → Ray, (∀ i, r i ≠ s i) ∧
      (∃ v, chart e r s v = x) ∧ ∃ w, chart e r s w = y := by
  choose r s h g k using fun i => Hub.pair_line (x (e i)) (y (e i))
  choose v hv using g
  choose w hw using k
  exact ⟨r, s, h, ⟨WithLp.toLp _ v, (plant_eq_iff ..).mpr ⟨hx,hv⟩⟩,
    WithLp.toLp _ w, (plant_eq_iff ..).mpr ⟨hy,hw⟩⟩

end

/-! ## Overlay disjoint axes -/

open scoped Classical

/-- Union, first taking priority on overlapping axes. -/
def overlay (x y : Grove) : Grove :=
  Finsupp.zipWith (fun a b => if a = 0 then b else a) (by simp) x y

theorem overlay_left {x y : Grove} {i : ℕ} (h : y i = 0) : overlay x y i = x i := by
  change (if x i = 0 then y i else x i) = _
  split
  · exact h.trans (by symm; assumption)
  · rfl

theorem overlay_right {x y : Grove} {i : ℕ} (h : x i = 0) : overlay x y i = y i := ite_eq_left h

theorem zero_overlay (x : Grove) : overlay 0 x = x := Finsupp.ext fun _ => overlay_right rfl

theorem overlay_zero (x : Grove) : overlay x 0 = x := Finsupp.ext fun _ => overlay_left rfl

theorem on_overlay {x y : Grove} {U V : Set ℕ} (hx : On U x) (hy : On V y) :
    On (U ∪ V) (overlay x y) := by
  intro i hi
  simp only [Set.mem_union, not_or] at hi
  rw [overlay_left (hy i hi.2), hx i hi.1]

theorem smul_overlay {x y : Grove} {U V : Set ℕ}
    (hx : On U x) (hy : On V y) (h : Disjoint U V) (t : ℝ) :
    t • overlay x y = overlay (t • x) (t • y) := by
  apply Finsupp.ext
  intro i
  rw [Finsupp.smul_apply]
  by_cases hi : i ∈ U
  · have g := hy i (Set.disjoint_left.mp h hi)
    rw [overlay_left g, overlay_left (y := t • y) (i := i) (by simp [g]), Finsupp.smul_apply]
  · have g := hx i hi
    rw [overlay_right g, overlay_right (x := t • x) (i := i) (by simp [g]), Finsupp.smul_apply]

theorem sqGap_overlay {x x' y y' : Grove} {U V : Set ℕ}
    (hx : On U x) (hx' : On U x') (hy : On V y) (hy' : On V y') (h : Disjoint U V) :
    sqGap (overlay x y) (overlay x' y') = sqGap x x' + sqGap y y' := by
  let s := x.support ∪ x'.support ∪ (y.support ∪ y'.support)
  have hx₁ : On ↑s x := (on_support x).mono fun _ g =>
    Finset.mem_union_left _ (Finset.mem_union_left _ g)
  have hx₂ : On ↑s x' := (on_support x').mono fun _ g =>
    Finset.mem_union_left _ (Finset.mem_union_right _ g)
  have hy₁ : On ↑s y := (on_support y).mono fun _ g =>
    Finset.mem_union_right _ (Finset.mem_union_left _ g)
  have hy₂ : On ↑s y' := (on_support y').mono fun _ g =>
    Finset.mem_union_right _ (Finset.mem_union_right _ g)
  have h₁ : On ↑s (overlay x y) := by simpa using on_overlay hx₁ hy₁
  have h₂ : On ↑s (overlay x' y') := by simpa using on_overlay hx₂ hy₂
  rw [sqGap_eq h₁ h₂, sqGap_eq hx₁ hx₂, sqGap_eq hy₁ hy₂, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ U
  · have g := Set.disjoint_left.mp h hi
    rw [overlay_left (hy i g), overlay_left (hy' i g), hy i g, hy' i g]; simp
  · rw [overlay_right (hx i hi), overlay_right (hx' i hi), hx i hi, hx' i hi]; simp

end OAI.NumberTheory.EllipticRank.Star
end
end
end
-- === END OAI.NumberTheory.EllipticRank.Star.Grove ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Spectrum.Test ===
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NumberField Set
open scoped RealInnerProductSpace

variable {S : Scene} {K α : Type} [Field K]

namespace Sensor

/-- Tent profile relative to reference at h. -/
def tent (z : Sensor K α) (h r : ℝ) : ℝ :=
  min ((z.plus - h)*r - z.band.a*z.size)
      ((z.minus - h)*r + z.band.b*z.size)

def lo (z : Sensor K α) (h : ℝ) := z.band.a*z.size / (z.plus - h)

def hi (z : Sensor K α) (h : ℝ) := z.band.b*z.size / (h - z.minus)

end Sensor

namespace Spectrum

namespace Frame

variable (F : Frame S)

/-- Horizontal slab. -/
def slab (b : Band) : Set F.M := {k | k.fst ∈ Ioo b.a b.b}

@[simp] lemma mem_slab (b : Band) (k : F.M) :
    k ∈ F.slab b ↔ k.fst ∈ Ioo b.a b.b := Iff.rfl

@[simp] lemma inner_H (x : F.M) : ⟪F.H, x⟫ = x.fst := by
  simp [WithLp.prod_inner_apply, H, Scene.up]

lemma slab_eq (b : Band) : F.slab b = half (-F.H) (-b.a) ∩ half F.H b.b := by
  ext k; rw [mem_slab, mem_Ioo, mem_inter_iff, mem_half, mem_half,
    inner_neg_left, inner_H, neg_lt_neg_iff]

lemma H_ne_zero : F.H ≠ 0 :=
  fun h => (show (1 : ℝ) ≠ 0 from one_ne_zero) (congr_arg WithLp.fst h)

lemma site_H : F.site F.H = S.core 1 := F.apt.site_xy_zero 1
lemma site_neg_H : F.site (-F.H) = S.core (-1) := by
  convert F.apt.site_xy_zero (-1) using 2
  simp [H, Scene.up, Scene.xy, ← WithLp.toLp_neg]

lemma slab_tandem (G : Frame S) (b : Band) : Tandem true F G (F.slab b) (G.slab b) := by
  have c (F : Frame S) : IsCut univ (-F.H) (-b.a) :=
    ⟨.univ, neg_ne_zero.mpr F.H_ne_zero, fun _ => neg_ne_zero.mpr b.pos.ne'⟩
  have d (F : Frame S) : IsCut (univ ∩ half (-F.H) (-b.a)) F.H b.b :=
    ⟨(c F).left, F.H_ne_zero, fun _ => b.pos'.ne'⟩
  simpa only [slab_eq, univ_inter] using
    ((Tandem.univ (both := true)).cut (c F) (c G) (by rw [site_neg_H, site_neg_H])
      (by intro; rw [neg_neg, neg_neg, site_H, site_H])).cut (d F) (d G)
        (by rw [site_H, site_H]) (by intro; rw [site_neg_H, site_neg_H])

lemma slab_cell (b : Band) : IsCell (F.slab b) :=
  (slab_tandem F F b).cell

/-- A regular cell in a bounded positive horizontal slab. -/
structure Window (U : Set F.M) : Prop where
  cell : IsCell U
  bounded : ∃ b, U ⊆ F.slab b

lemma slab_window (b : Band) : F.Window (F.slab b) :=
  ⟨F.slab_cell b, b, subset_rfl⟩

open Momentum MeasureTheory

def mass (U : Set F.M) := (Λ F.M).real U
def moment (U : Set F.M) := ∫ k in U, k.fst ∂(Λ F.M)

end Frame

variable {L : Type}

/-- A test reads a word at the center requesting a valuation on U. -/
structure ATest (S : Scene) (L : Type) (α : Type) where
  F : Frame S
  U : Set F.M
  window : F.Window U
  center : ℝ
  word : Word S L α
  /-- Target is h + d * r. -/
  h : ℝ
  d : ℝ

/-- Valuation lower bound on U by g(vertical momentum). -/
def Meets
    (N : Word S L α → ℝ) (w : Word S L α) (F : Frame S)
    (U : Set F.M) (g : ℝ → ℝ) : Prop :=
  ∀ (V : Set F.M), V ⊆ U → ∀ (h : IsCell V) (b : ℝ), (∀ k ∈ V, b ≤ g k.fst) →
    N (w.cut F V h) ≤ Real.exp (-b)

namespace ATest

def Held (t : ATest S L α) (c : Config S K α) :=
  t.word.All (c.Holds (S.core t.center))

def shift (a : ℝ) (t : ATest S L α) : ATest S L α :=
  { t with center := t.center + a }

def pull {β : Type} (f : β → α) (t : ATest S L α) : ATest S L β :=
  { t with word := t.word.map f }

/-- Interpolation: all test data fixed except the two depths. -/
inductive Mix (t : ℝ) : Multiset (ATest S L α) → Multiset (ATest S L α) →
    Multiset (ATest S L α) → Prop where
  | refl (x) : Mix t x x x
  | add {x y z x' y' z'} : Mix t x y z → Mix t x' y' z' →
      Mix t (x+x') (y+y') (z+z')
  | test {F U W c w h₀ h₁ d₀ d₁} :
      Mix t {⟨F,U,W,c,w,h₀,d₀⟩} {⟨F,U,W,c,w,h₁,d₁⟩}
        {⟨F,U,W,c,w,(1-t)*h₀+t*h₁,(1-t)*d₀+t*d₁⟩}

end ATest

/-- Valid test context. -/
structure Valid (c : Config S K α) (ts : Multiset (ATest S L α)) : Prop where
  config : c.Valid
  held : ∀ t ∈ ts, t.Held c

end Spectrum
end OAI.NumberTheory.RankCircuits
end
end
end
-- === END OAI.NumberTheory.RankCircuits.Spectrum.Test ===

-- === BEGIN OAI.NumberTheory.RankCircuits.WAction ===
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set
open scoped Pointwise

variable {S : Scene} {p : Nat.Primes}

instance (M : Model S (Cp p)) : WBase M.A where
  one_le := M.unit
  norm_pow x n h := M.power x n (Nat.pos_of_ne_zero h)

lemma Action.pow_support {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (e : Action S K A) (F : Frame S) {U : Set F.M} (h : IsCell U)
    {x} (hx : e.e F U x = x) (n : ℕ) (hn : n ≠ 0) :
    e.e F ((n : ℝ) • U) (x ^ n) = x ^ n := by
  replace hn : 1 ≤ n := Nat.pos_of_ne_zero hn
  induction n, hn using Nat.le_induction with
  | base => simpa using hx
  | succ n hn ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    apply e.mul F (h.smul hn') h (h.smul (by positivity)) _ ih hx
    rw [h.convex.add_smul hn'.le zero_le_one, one_smul]

namespace Model

variable (M : Model S (Cp p))

lemma scale_pos (p : Nat.Primes) (j : ℤ) : 0 < (p.val : ℝ)^j :=
  zpow_pos (by exact_mod_cast p.property.pos) _

private def seqAct : Action S (Cp p) (ℤ → M.A) where
  e F U :=
    { toFun := fun x j => M.act.e F (((p.val : ℝ)^j) • U) (x j)
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  univ F x := by ext j; simp [smul_set_univ₀ (scale_pos p j).ne', M.act.univ]
  empty F x := by ext j; simp [M.act.empty]
  cut F _ _ _ h x := by
    ext j
    have t := scale_pos p j
    simpa [smul_set_inter₀ t.ne', half_smul _ _ t] using M.act.cut F (h.smul t) (x j)
  inter F _ _ h g x := by
    ext j
    have t := scale_pos p j
    simpa [smul_set_inter₀ t.ne'] using M.act.inter F (h.smul t) (g.smul t) (x j)
  one F _ h h₀ := by
    ext j
    have t := scale_pos p j
    apply M.act.one F (h.smul t)
    rwa [zero_mem_smul_set_iff t.ne']
  one_zero F _ h h₀ := by
    ext j
    have t := scale_pos p j
    apply M.act.one_zero F (h.smul t)
    rwa [zero_mem_smul_set_iff t.ne']
  mul F _ _ _ h₁ h₂ h₃ h a b ha hb := by
    ext j
    have t := scale_pos p j
    apply M.act.mul F (h₁.smul t) (h₂.smul t) (h₃.smul t)
      _ (congrFun ha j) (congrFun hb j)
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨x+y,h ⟨_,hx,_,hy,rfl⟩,smul_add _ _ _⟩
  cross h _ ha := by
    ext j
    exact M.act.cross (h.smul (scale_pos p j)) (congrFun ha j)


open W

private lemma delta_support (F : Frame S) {U : Set F.M} (h : IsCell U)
    {x} (hx : M.seqAct.e F U x = x) :
    M.seqAct.e F U (delta p x) = delta p x := by
  rw [delta, map_smul, map_sub, hx]
  congr 2
  ext j
  have t := scale_pos p (j + -1)
  have g := M.act.pow_support F (h.smul t)
    (show M.act.e F _ (x (j + -1)) = _ from congrFun hx (j + -1)) p.val p.property.ne_zero
  have pp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have eq : (p.val : ℝ) * (p.val : ℝ)^(j + -1) = (p.val : ℝ)^j := by
    rw [mul_comm, ← zpow_add_one₀ pp]
    simp
  rw [smul_smul, eq] at g
  exact g

private lemma seq_valid (F : Frame S) {n} {U : Set F.M} (h : IsCell U)
    {x} (hx : W.Valid p n x) : W.Valid p n (M.seqAct.e F U x) := by
  induction n generalizing U x with
  | zero => simp [W.Valid]
  | succ n ih =>
    have old : W.Valid p n x := fun i hi => hx i (Nat.lt_succ_of_lt hi)
    induction h with
    | univ => rwa [M.seqAct.univ]
    | empty =>
      rw [M.seqAct.empty]
      exact (mem_finiteRing p).mp (finiteRing p _).zero_mem
    | @cut U h u b hu hb cutIH =>
      have H : IsCut U u b := ⟨h,hu,hb⟩
      rw [valid_succ]
      refine ⟨fun j => (M.contraction F (H.left.smul (scale_pos p j)) (x j)).trans
        (((valid_succ p).mp hx).1 j), ?_⟩
      let y := M.seqAct.e F (U ∩ half u b) x
      let z := M.seqAct.e F (U ∩ half (-u) (-b)) x
      have hv : W.Valid p n (delta p (y + z)) := by
        rw [show y + z = M.seqAct.e F U x from M.seqAct.cut F H x]
        exact ((valid_succ p).mp cutIH).2
      let R : Subring (ℤ → M.A) := finiteRing p n
      have hy : y ∈ R := (mem_finiteRing p).mpr (ih H.left old)
      have hz : z ∈ R := (mem_finiteRing p).mpr (ih H.flip.left old)
      have v : W.Valid p n (delta p y + delta p z) := by
        rw [← mem_finiteRing]
        rw [← mem_finiteRing, delta_add] at hv
        have c {x y} (h : x - y ∈ R) (h' : y ∈ R) : x ∈ R := by
          simpa using R.add_mem h h'
        exact c hv <| (mem_finiteRing p).mpr <| W.Valid.shift p _ <| (mem_finiteRing p).mp <|
          R.sum_mem fun _ _ => R.mul_mem (R.mul_mem (R.pow_mem hy _) (R.pow_mem hz _))
            (natCast_mem _ _)
      have dy := M.delta_support F H.left (M.seqAct.idempotent F H.left x)
      have dz := M.delta_support F H.flip.left (M.seqAct.idempotent F H.flip.left x)
      have disj : Disjoint (U ∩ half u b) (U ∩ half (-u) (-b)) :=
        disjoint_left.mpr (by simp; exact fun _ _ ht _ => ht.le)
      have g := ih H.left v
      rw [map_add, dy, M.seqAct.disjoint_range F H.left H.flip.left disj dz, add_zero] at g
      exact g

instance instWA : Algebra (Ainf p) (W p M.A) := (scalar M.A).toAlgebra

lemma algebraMap_apply (r : Ainf p) : algebraMap (Ainf p) (W p M.A) r = scalar M.A r := rfl

open Classical in
private def lift (F : Frame S) (U : Set F.M) :
    W p M.A →ₗ[Ainf p] W p M.A :=
  if h : IsCell U then
  { toFun := fun x => W.mk _ fun n => M.seq_valid F h (valid x n)
    map_add' := by intros; apply seq_inj; simp
    map_smul' := by
      intro r x
      apply seq_inj
      simp only [RingHom.id_apply, Algebra.smul_def, M.algebraMap_apply, seq_mk, map_mul]
      ext j
      change M.act.e F _ (seq (scalar M.A r) j * seq x j) = seq (scalar M.A r) j * _
      rw [← ghost_eq,ghost_scalar, ← Algebra.smul_def, ← Algebra.smul_def]
      exact map_smul _ _ _ }
  else 0

private lemma seq_lift (F : Frame S) {U : Set F.M} (h : IsCell U) (x) :
    seq (M.lift F U x) = M.seqAct.e F U (seq x) := by
  simp [lift,h]

/-- Lifted action. -/
def wact : Action S (Ainf p) (W p M.A) where
  e := M.lift
  univ F x := seq_inj (by rw [M.seq_lift F .univ, M.seqAct.univ])
  empty F x := seq_inj (by rw [M.seq_lift F .empty, M.seqAct.empty, map_zero])
  cut F _ _ _ h x := seq_inj (by
    rw [map_add,M.seq_lift F h.left,M.seq_lift F h.flip.left,M.seq_lift F h.cell]
    exact M.seqAct.cut F h _)

  inter F _ _ h g x := seq_inj (by
    rw [M.seq_lift F h,M.seq_lift F g,M.seq_lift F (h.inter g),M.seqAct.inter F h g])
  one F _ h g := seq_inj (by rw [M.seq_lift F h,map_one,M.seqAct.one F h g])
  one_zero F _ h g := seq_inj (by rw [M.seq_lift F h,map_one,map_zero,M.seqAct.one_zero F h g])
  mul F _ _ _ h₁ h₂ h₃ h a b ha hb := seq_inj (by
    rw [M.seq_lift F h₃,map_mul]
    apply M.seqAct.mul F h₁ h₂ h₃ h
    · rw [← M.seq_lift F h₁,ha]
    · rw [← M.seq_lift F h₂,hb])
  cross h _ hx := seq_inj (by
    rw [M.seq_lift _ h.symm.cell]
    apply M.seqAct.cross h
    rw [← M.seq_lift _ h.cell,hx])

lemma ghost_e (F : Frame S) {U : Set F.M} (h : IsCell U) (x : W p M.A) (j : ℤ) :
    ghost j (M.wact.e F U x) = M.act.e F (((p.val : ℝ)^j) • U) (ghost j x) := by
  rw [ghost_eq,ghost_eq]
  exact congrFun (M.seq_lift F h x) j


lemma D_support (F : Frame S) {U : Set F.M} (h : IsCell U)
    {x : W p M.A} (hx : M.wact.e F U x = x) :
    M.wact.e F U (D x) = D x := by
  change M.lift F U x = x at hx
  apply seq_inj
  change seq (M.lift _ _ _) = _
  rw [M.seq_lift F h,seq_D]
  apply M.delta_support F h
  rw [← M.seq_lift F h,hx]

lemma phi_e (F : Frame S) {U : Set F.M} (h : IsCell U) (x : W p M.A) (i : ℤ) :
    phi i (M.wact.e F U x) = M.wact.e F (((p.val : ℝ)^i) • U) (phi i x) := by
  apply W.ext; intro j
  rw [ghost_phi,M.ghost_e F h,M.ghost_e F (h.smul (scale_pos p i)),ghost_phi,
    smul_smul,zpow_add₀ (by exact_mod_cast p.property.ne_zero)]

namespace Symbol

variable {M} {α β : Type} (x : M.Symbol α)

def wval : (α → Ainf p) →ₐ[Ainf p] W p M.A where
  __ := W.eval x.val.toRingHom (fun _ h => x.bound _ zero_le_one h)
  commutes' r := by
    apply W.ext; intro i
    change ghost i (W.eval _ _ _) = _
    rw [ghost_eval,algebraMap_apply,ghost_scalar]
    exact x.val.commutes (ghost i r)

lemma ghost_wval (f) (j : ℤ) :
    ghost j (x.wval f) = x.val (fun a => ghost j (f a)) := by
  simp [wval]

lemma wval_map (f : α → β) (g) :
    (x.map f).wval g = x.wval (g ∘ f) := by
  apply W.ext; intro i
  rw [ghost_wval,ghost_wval,val_map]
  rfl


lemma phi_wval (f) (i : ℤ) :
    phi i (x.wval f) = x.wval (fun a => phi i (f a)) := by
  apply W.ext; intro j
  rw [ghost_phi,ghost_wval,ghost_wval]
  simp

end Symbol
end Model

end OAI.NumberTheory.RankCircuits.Spectrum
end
end
end
-- === END OAI.NumberTheory.RankCircuits.WAction ===

-- === BEGIN OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Frob ===
section
/-!
# Frobenius and prime weights

The `mass` used here is the place sum on the left of (a:placeweight).
We'll directly express its Dirichlet series in terms of *abelian*
characters over a cyclic subextension. In particular there's no
need to choose a representative of a conjugacy class here.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

/-- The place is unramified, and `g` acts as *arithmetic* Frobenius.
Thus to get `h(x)^p ≡ x`, use `g = h⁻¹`. -/
def IsFrob (v : FinPlace K) (g : Gal(K/ℚ)) : Prop :=
  v.e = 1 ∧ ∀ x : 𝓞 K, g • x - x ^ v.resPrime.val ∈ v.asIdeal

/-- The places above `p` with prescribed Frobenius. -/
def frobPlaces (g : Gal(K/ℚ)) (p : Nat.Primes) : Finset (FinPlace K) :=
  (pPlaces K p.val).filter (IsFrob · g)

theorem mem_frobPlaces {g : Gal(K/ℚ)} {p : Nat.Primes} {v : FinPlace K} :
    v ∈ frobPlaces g p ↔ v.resPrime = p ∧ IsFrob v g := by
  rw [frobPlaces, Finset.mem_filter, mem_pPlaces]
  exact and_congr_left fun _ => Nat.Primes.coe_nat_injective.eq_iff

/-- Total place weight with prescribed Frobenius. -/
def mass (g : Gal(K/ℚ)) (p : Nat.Primes) : ℝ :=
  ∑ v ∈ frobPlaces g p, v.place.weight

/-- `mass` times the local weight `d_p log p`. -/
def primeWeight (g : Gal(K/ℚ)) (p : Nat.Primes) : ℝ :=
  mass g p * dLog p

variable (K)

/-- Completely split in `K`. -/
def Splits (p : Nat.Primes) : Prop :=
  ∀ v : FinPlace K, v.resPrime = p → v.deg = 1

/-- Analytic properties of all prime weights over `K`. -/
def FrobAnalytic : Prop :=
  ∀ g : Gal(K/ℚ), ∃ r : ℂ → ℂ, PrimeAnalytic (primeWeight g) r (Module.finrank ℚ K)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end
-- === END OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Frob ===

end Conjectures.Bsd.ShaAvInitialBaseV1
