import Conjectures.TriangleLogSaving.Gc06.Space

open Finset
open scoped BigOperators Classical
noncomputable section
namespace TileC

variable {k : ℕ} {v : V k}

private lemma faceLe (f : Face k → ℝ) (hf : ∀ ε j, f ε ≤ f (flip ε j))
    (a b : Face k) (hn : a none = b none) : f a ≤ f b := by
  suffices ∀ S : Finset (Fin k), ∀ ε : Face k, ε none = b none →
      (∀ j ∉ S, ε (some j) = b (some j)) → f ε ≤ f b from
    this univ a hn (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro ε he h
    have eq : ε = b := by
      funext t
      cases t with
      | none => exact he
      | some j => exact h j (notMem_empty _)
    exact eq ▸ le_rfl
  | @insert i S _ ih =>
    intro ε he h
    by_cases e : ε (some i) = b (some i)
    · apply ih ε he
      intro j hj
      by_cases ji : j = i
      · exact ji.symm ▸ e
      exact h j (by simp [ji,hj])
    refine (hf ε i).trans (ih _ (by simp [flip,he]) ?_)
    intro j hj
    by_cases ji : j = i
    · subst j
      simp only [flip,Function.update_self]
      revert e
      cases ε (some i) <;> cases b (some i) <;> decide
    simpa [flip,ji] using h j (by simp [ji,hj])

private lemma constantTip (h : Dry v) (u : ℤ → ℝ)
    (ev : ∀ t, u (-t) = u t) (hu : ∀ t, u t ≠ 0 → t ∈ allF v.s)
    (nn : ∀ z, 0 ≤ sig v.L v.R u z) (i : Fin 4) (ε : Face k) :
    u (tip v.s i ε) = u (peak v.s i) := by
  let f := fun a : Face k => u (tip v.s i a)
  have step (a : Face k) (j : Fin k) : f a ≤ f (flip a j) := by
    have htip : tip v.s i a ∈ allF v.s :=
      mem_biUnion.mpr ⟨i,mem_univ _,full_iff.mpr ⟨a,rfl⟩⟩
    have key : tip v.s i a ∈ keys v.s v.S :=
      mem_biUnion.mpr ⟨0,mem_insert_self _ _,mem_image.mpr ⟨_,
        mem_insert_of_mem (mem_union_right _ (mem_union_left _ htip)),zero_add _⟩⟩
    have eq := (localize h u (fun x hx => mem_union_right _ (hu x hx))).2 (.inl j) _ key
    have hn := nn (v.t (.inl j) + tip v.s i a)
    rw [eq] at hn
    change 0 ≤ sig (nbs v.s j) {0} u (tip v.s i a) at hn
    rw [(mask h.hs j).2.1 u hu] at hn
    exact sub_nonneg.mp hn
  have eq (a : Face k) (ha : a none = true) : u (tip v.s i a) = u (peak v.s i) :=
    le_antisymm (faceLe f step a (fun _ => true) ha) (faceLe f step _ a ha.symm)
  cases he : ε none with
  | true => exact eq ε he
  | false =>
    have e := eq (fun t => !ε t) (by simp [he])
    rwa [tip_neg,ev] at e

private lemma expandSig (v : V k) (b : Fin 4 → ℝ) (z : ℤ) :
    sig v.L v.R (fun t => ∑ i, b i * ii (full v.s i) t) z =
      ∑ i, b i * v.col i z := by
  simp only [V.col,hot,mark,sig,mul_sub,mul_sum,sum_sub_distrib]
  exact congrArg₂ (· - ·) sum_comm sum_comm

private lemma fullNeg (s : Ix k → ℤ) (i : Fin 4) (t : ℤ) :
    ii (full s i) (-t) = ii (full s i) t := by
  have inv (x : ℤ) (hx : x ∈ full s i) : -x ∈ full s i := by
    obtain ⟨a,rfl⟩ := full_iff.mp hx
    exact full_iff.mpr ⟨_,(tip_neg s i a).symm⟩
  have eq : -t ∈ full s i ↔ t ∈ full s i :=
    ⟨fun ht => by simpa using inv _ ht,inv t⟩
  simp only [ii,eq]

theorem linear {k : ℕ} {v : V k} (h : Dry v)
    (w : ℤ → ℝ) (hw : ∀ z, 0 ≤ w z) :
    (∃ u : ℤ → ℝ, (∀ t, 0 ≤ u t) ∧ (∀ t, u (-t) = u t) ∧
       (∀ t, u t ≠ 0 → t ∈ allF v.s) ∧ ∀ z, w z = sig v.L v.R u z) ↔
    ∃ b : Fin 4 → ℝ, (∀ i, 0 ≤ b i) ∧ ∀ z, w z = ∑ i, b i * v.col i z := by
  constructor
  · rintro ⟨u,hn,ev,hu,eq⟩
    let b := fun i => u (peak v.s i)
    have nn (z : ℤ) : 0 ≤ sig v.L v.R u z := (eq z) ▸ hw z
    have ex : u = fun t => ∑ i, b i * ii (full v.s i) t := by
      funext t
      by_cases ht : t ∈ allF v.s
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
        obtain ⟨ε,e⟩ := full_iff.mp hi
        rw [sum_eq_single_of_mem i (mem_univ _)]
        · rw [ii,ite_eq_left hi,mul_one,e]
          exact constantTip h u ev hu nn i ε
        intro j _ hji
        have hj : t ∉ full v.s j := by
          intro hj
          obtain ⟨a,ea⟩ := full_iff.mp hj
          exact hji (tip_eq h.hs (ea.symm.trans e)).1
        simp [ii,hj]
      have zero : u t = 0 := by_contra fun hne => ht (hu t hne)
      rw [zero]
      symm
      apply sum_eq_zero
      intro i _
      have hi : t ∉ full v.s i := fun hmem => ht (mem_biUnion.mpr ⟨i,mem_univ _,hmem⟩)
      simp [ii,hi]
    refine ⟨b,fun i => hn _,fun z => ?_⟩
    rw [eq z,ex]
    exact expandSig v b z
  rintro ⟨b,hb,eq⟩
  refine ⟨fun t => ∑ i, b i * ii (full v.s i) t,?_,?_,?_,?_⟩
  · intro t
    refine sum_nonneg fun i _ => mul_nonneg (hb i) ?_
    unfold ii
    split <;> norm_num
  · exact fun t => sum_congr rfl fun i _ => congrArg (b i * ·) (fullNeg v.s i t)
  · intro t ht
    by_contra he
    apply ht
    refine sum_eq_zero fun i _ => ?_
    have hi : t ∉ full v.s i := fun hm => he (mem_biUnion.mpr ⟨i,mem_univ _,hm⟩)
    simp [ii,hi]
  · exact fun z => (eq z).trans (expandSig v b z).symm

end TileC
