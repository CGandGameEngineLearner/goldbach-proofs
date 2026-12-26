import Mathlib

/-
Modified from Astra963 (Transfer, Scales, Pools) in Chris Ozols,
Dissociated subsets of arbitrary real sets, DOI 10.5281/zenodo.25137984.
https://github.com/cozuya/erdos-963-dissociated/tree/008501885acae25b3cad14a35a13ad80fba2820b
As recorded in PROVENANCE.md, the mathematical and formal work was
produced by GPT-6.3 Astra under Ozols's direction. Module port by Claude Code.
Apache License 2.0 applies. This adaptation updates imports, namespaces
and the proof environment, retaining only the needed material.
Both alternatives now apply at a prescribed nonzero margin. The
separated case carries this margin through every extension.
License copy in the repository root and at
https://raw.githubusercontent.com/cozuya/erdos-963-dissociated/008501885acae25b3cad14a35a13ad80fba2820b/LICENSE
-/

namespace Gap963.Oz
open Finset

def Narrow (w : ℕ) (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ z ∈ S, (w : ℤ) * |(x : ℤ) - z| ≤ z

def Dyadic (S : Finset ℕ) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≤ 2*y

private theorem short_pair {w x y M : ℕ} (hM : 0 < M) (hx : M ≤ x) (hy : M ≤ y)
    (h : w*(x-M)/M = w*(y-M)/M) :
    (w:ℤ) * |(x:ℤ)-y| ≤ y := by
  have h1 := Nat.div_mul_le_self (w*(x-M)) M
  have h2 := Nat.div_mul_le_self (w*(y-M)) M
  have h3 := Nat.lt_mul_div_succ (w*(x-M)) hM
  have h4 := Nat.lt_mul_div_succ (w*(y-M)) hM
  rw [h] at h1 h3
  rw [mul_add, mul_one, mul_comm M] at h3 h4
  have he : (w:ℤ) * |(x:ℤ)-y| = |((w*(x-M):ℕ):ℤ) - ((w*(y-M):ℕ):ℤ)| := by
    rw [← abs_of_nonneg (Int.natCast_nonneg w), ← abs_mul]
    push_cast [Nat.cast_sub hx, Nat.cast_sub hy]
    ring_nf
  rw [he, abs_le]
  omega

theorem dyadic_slice (S : Finset ℕ) {w n : ℕ} (hpos : ∀ x ∈ S, 0 < x)
    (hs : Dyadic S) (hn : 0 < n) (hc : (w+1)*n ≤ S.card) :
    ∃ T ⊆ S, n ≤ T.card ∧ Narrow w T := by
  have hnS : S.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) hc)
  let M := S.min' hnS
  have hm : M ∈ S := min'_mem S hnS
  have hM := hpos _ hm
  have hm' : ∀ x ∈ S, M ≤ x := fun x hx => min'_le _ x hx
  let f := fun x => w*(x-M)/M
  have hf : ∀ x ∈ S, f x ∈ range (w+1) := by
    intro x hx
    rw [mem_range, Nat.div_lt_iff_lt_mul hM]
    have h := hs _ hx _ hm
    rw [add_mul, one_mul]
    have hh : w*(x-M) ≤ w*M := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨i,_,hi⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (n := n)
    hf (nonempty_range_iff.mpr (by omega)) (by simpa using hc)
  refine ⟨_, filter_subset _ _, hi, ?_⟩
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  exact short_pair hM (hm' _ hx) (hm' _ hy) (hx'.trans hy'.symm)

/-- A packet avoiding every signed collision in a whole window. -/
def Guard (K : ℕ) {I : Type*} [Fintype I] (a : I → ℕ) : Prop :=
  ∀ e : I → ℤ, (∀ i, |e i| ≤ 1) → |∑ i, e i * (a i : ℤ)| ≤ (K : ℤ) → e = 0

private theorem guard_cons {h K : ℕ} {a : Fin h → ℕ} (ha : Guard K a)
    (x : ℕ) (hx : ∀ e : Fin h → ℤ, (∀ i, |e i| ≤ 1) →
      |∑ i, e i * (a i : ℤ)| + K < (x : ℤ)) : Guard K (Fin.cons x a) := by
  intro e he hrel
  rw [Fin.sum_univ_succ] at hrel
  simp only [Fin.cons_zero, Fin.cons_succ] at hrel
  have h₀ : e 0 = 0 := by
    have hh := abs_le.mp (he 0)
    have hv := hx (fun i => e i.succ) (fun i => he _)
    have u := abs_lt.mp (show |∑ i : Fin h, e i.succ * (a i : ℤ)| < (x : ℤ) - K by omega)
    rcases show e 0 = 0 ∨ e 0 = 1 ∨ e 0 = -1 by omega with H|H|H
    · exact H
    · rw [H, one_mul,abs_le] at hrel
      omega
    · rw [H, neg_one_mul,abs_le] at hrel
      omega
  rw [h₀, zero_mul, zero_add] at hrel
  have ht := ha (fun i => e i.succ) (fun i => he _) hrel
  ext i
  cases i using Fin.cases with
  | zero => exact h₀
  | succ i => exact congrFun ht i

theorem ordered_parts (S : Finset ℕ) {a b : ℕ} (hn : a+b ≤ S.card) :
    ∃ T ⊆ S, ∃ U ⊆ S, a ≤ T.card ∧ b ≤ U.card ∧ ∀ x ∈ T, ∀ y ∈ U, x ≤ y := by
  let f := S.orderEmbOfFin rfl
  let u := fun i : Fin a => f ⟨i.val,by omega⟩
  let v := fun i : Fin b => f ⟨a + i.val,by omega⟩
  have hu : Function.Injective u := by
    intro i j he
    exact Fin.ext (congrArg (@Fin.val S.card) (f.injective he))
  have hv : Function.Injective v := by
    intro i j he
    exact Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val S.card) (f.injective he)))
  refine ⟨univ.image u,?_,univ.image v,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact orderEmbOfFin_mem S _ _
  · intro y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact orderEmbOfFin_mem S _ _
  · simp [card_image_of_injective _ hu]
  · simp [card_image_of_injective _ hv]
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    apply f.monotone
    change i.val ≤ a + j.val
    omega

/-- Pools spaced by a factor exceeding two give signed independence. -/
private theorem spaced (S : Finset ℕ) {K h w : ℕ} (hw : 0 < w)
    (hpos : ∀ x ∈ S, K < x) (hn : 2*h*w ≤ S.card)
    (hs : ∀ T ⊆ S, w ≤ T.card → ¬Dyadic T) :
    ∃ T : Fin h → Finset ℕ, (∀ i, T i ⊆ S) ∧ (∀ i, w ≤ (T i).card) ∧
    ∀ a : Fin h → ℕ, (∀ i, a i ∈ T i) →
      Guard K a ∧ (∀ Y : ℕ, K < Y → (∀ x ∈ S, 2*x < Y) →
       ∀ e : Fin h → ℤ, (∀ i, |e i| ≤ 1) → |∑ i, e i * (a i:ℤ)| + K < (Y:ℤ)) := by
  induction h generalizing S with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun a _ =>
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun Y hY _ _ _ => ?_⟩⟩
    simpa using hY
  | succ h ih =>
    have hab : 2*h*w + w + w ≤ S.card := by
      rw [show 2*(h+1)*w = 2*h*w+w+w by ring] at hn
      exact hn
    obtain ⟨A,hA,B,hB,hA',hB',hle⟩ := ordered_parts S hab
    let y := B.min' (card_pos.mp (lt_of_lt_of_le hw hB'))
    have hy : y ∈ B := B.min'_mem _
    have hy' := hpos y (hB hy)
    let A' := A.filter (fun x => 2*x < y)
    have hA'' : A' ⊆ S := (filter_subset _ _).trans hA
    have hsize : 2*h*w ≤ A'.card := by
      have hc := card_filter_add_card_filter_not (s:=A) (fun x => 2*x < y)
      by_contra! hn'
      apply hs _ ((filter_subset (fun x => ¬ 2*x < y) A).trans hA) (by unfold A' at hn'; omega)
      intro x hx z hz
      exact (hle x (mem_filter.mp hx).1 y hy).trans (le_of_not_gt (mem_filter.mp hz).2)
    obtain ⟨T,hT,hsize',hrep⟩ := ih A' (fun x hx => hpos x (hA'' hx)) hsize
      (fun D hD => hs D (hD.trans hA''))
    refine ⟨Fin.cons B T,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hB
      | succ i => simpa using (hT i).trans hA''
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hB'
      | succ i => simpa using hsize' i
    intro a ha
    have h₀ : a 0 ∈ B := by simpa using ha 0
    have h₁ : y ≤ a 0 := min'_le _ _ h₀
    have ht : ∀ i : Fin h, a i.succ ∈ T i := fun i => by simpa using ha i.succ
    obtain ⟨hr,hl⟩ := hrep _ ht
    have htail := hl y hy' (fun x hx => (mem_filter.mp hx).2)
    constructor
    · have he : a = Fin.cons (a 0) (fun i : Fin h => a i.succ) := by
        ext i
        cases i using Fin.cases <;> simp
      rw [he]
      exact guard_cons hr (a 0) (fun e he' =>
        lt_of_lt_of_le (htail e he') (by exact_mod_cast h₁))
    · intro Y hY hYS e he
      have h₂ := hYS _ (hB h₀)
      rw [Fin.sum_univ_succ]
      have hv : |e 0 * (a 0:ℤ)| ≤ (a 0:ℤ) := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        simpa using mul_le_mul_of_nonneg_right (he 0) (Int.natCast_nonneg (a 0))
      have hlt := htail (fun i => e i.succ) (fun i => he _)
      have hx := abs_add_le (e 0 * (a 0:ℤ)) (∑ i : Fin h, e i.succ * (a i.succ : ℤ))
      omega

/-- The dense alternative needs to be narrow only at the upper end. -/
theorem pool_choice (S : Finset ℕ) {K h r M N : ℕ} (hpos : ∀ x ∈ S, K < x)
    (hN : 0 < N) (hc : M + 2*h*((4*r+1)*N) ≤ S.card) :
    (∃ U ⊆ S, ∃ V ⊆ S, M ≤ U.card ∧ N ≤ V.card ∧
      (∀ x ∈ U, ∀ y ∈ V, x ≤ y) ∧ Narrow (4*r) V) ∨
    (∃ T : Fin h → Finset ℕ, (∀ i, T i ⊆ S) ∧ (∀ i, N ≤ (T i).card) ∧
      ∀ a : Fin h → ℕ, (∀ i, a i ∈ T i) → Guard K a) := by
  obtain ⟨U,hU,V,hV,hU',hV',hle⟩ := ordered_parts S hc
  by_cases hz : ∃ D ⊆ V, (4*r+1)*N ≤ D.card ∧ Dyadic D
  · obtain ⟨D,hD,hD',hd⟩ := hz
    obtain ⟨W,hW,hw,hw'⟩ := dyadic_slice D (fun x hx => (Nat.zero_le K).trans_lt (hpos x (hV (hD hx)))) hd hN hD'
    exact Or.inl ⟨U,hU,W,hW.trans (hD.trans hV),hU',hw,
      fun x hx y hy => hle x hx y (hD (hW hy)),hw'⟩
  have hn : ∀ D ⊆ V, (4*r+1)*N ≤ D.card → ¬ Dyadic D :=
    fun D hD hD' hd => hz ⟨D,hD,hD',hd⟩
  obtain ⟨T,hT,hT',ha⟩ := spaced V (by positivity) (fun x hx => hpos x (hV hx)) hV' hn
  exact Or.inr ⟨T,fun i => (hT i).trans hV, fun i =>
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (hT' i), fun a hx => (ha a hx).1⟩

end Gap963.Oz
