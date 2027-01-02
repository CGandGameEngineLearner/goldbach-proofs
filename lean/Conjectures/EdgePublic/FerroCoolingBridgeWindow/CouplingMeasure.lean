import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.BridgeDefs

/-
Measure-theoretic realization of start via weighted Poisson bridge configurations eqLaw,
interval-splitting Poisson superposition (baseLawIoc_split, baseLaw_split3),
and 1st and 2nd Palm/Mecke identities (palm1_baseLaw, palm2_baseLaw).
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal

/-! ### Measurable space on finite lists and bridge configurations -/

scoped instance msList {A : Type} [MeasurableSpace A] : MeasurableSpace (List A) :=
  MeasurableSpace.comap List.equivSigmaTuple inferInstance

section ListMeasurable
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

lemma listSetMeas {s : Set (List A)} :
    MeasurableSet s ↔ ∀ n : ℕ, MeasurableSet {v : Fin n → A | List.ofFn v ∈ s} := by
  constructor
  · rintro ⟨t, ht, rfl⟩ n
    have he (v : Fin n → A) : List.equivSigmaTuple (List.ofFn v) = ⟨n, v⟩ :=
      List.equivSigmaTuple.apply_symm_apply ⟨n, v⟩
    simp only [Set.mem_preimage, he]
    exact MeasurableSpace.measurableSet_iInf.mp ht n
  · intro hs
    refine ⟨{p : Σ n, Fin n → A | List.ofFn p.2 ∈ s}, ?_, ?_⟩
    · exact MeasurableSpace.measurableSet_iInf.mpr hs
    · ext l
      change List.ofFn l.get ∈ s ↔ l ∈ s
      rw [List.ofFn_get]

lemma listMeas (f : List A → B) :
    Measurable f ↔ ∀ n : ℕ, Measurable (fun v : Fin n → A => f (List.ofFn v)) := by
  constructor
  · intro hf n s hs
    exact listSetMeas.mp (hf hs) n
  · intro hf s hs
    exact listSetMeas.mpr fun n => hf n hs

lemma ofFnMeas {n : ℕ} : Measurable (List.ofFn : (Fin n → A) → List A) :=
  (listMeas id).mp measurable_id n

lemma ofFnEmbed {n : ℕ} : MeasurableEmbedding (List.ofFn : (Fin n → A) → List A) := by
  refine ⟨List.ofFn_injective, ofFnMeas, ?_⟩
  intro s hs
  apply listSetMeas.mpr
  intro m
  by_cases h : n = m
  · subst m
    change MeasurableSet (List.ofFn ⁻¹' (List.ofFn '' s))
    rwa [Set.preimage_image_eq _ List.ofFn_injective]
  · have hempty : {v : Fin m → A | List.ofFn v ∈ List.ofFn '' s} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro v ⟨u, _, he⟩
      exact h (by simpa using congrArg List.length he)
    rw [hempty]
    exact MeasurableSet.empty

lemma listProdMeas (f : B × List A → C)
    (h : ∀ n : ℕ, Measurable (fun p : B × (Fin n → A) => f (p.1, List.ofFn p.2))) :
    Measurable f := by
  let e (n : ℕ) := Prod.map (id : B → B) (List.ofFn : (Fin n → A) → List A)
  have he (n : ℕ) : MeasurableEmbedding (e n) :=
    MeasurableEmbedding.id.prodMap ofFnEmbed
  intro s hs
  have hset : f ⁻¹' s = ⋃ n, e n '' (e n ⁻¹' (f ⁻¹' s)) := by
    ext ⟨b, l⟩
    constructor
    · intro hbl
      have hb : e l.length (b, l.get) = (b, l) := by simp [e]
      exact Set.mem_iUnion.mpr ⟨l.length, (b, l.get), Set.mem_preimage.mpr (hb.symm ▸ hbl), hb⟩
    · intro hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      exact Set.image_preimage_subset _ _ hn
  rw [hset]
  exact MeasurableSet.iUnion fun n => (he n).measurableSet_image.mpr (h n hs)

lemma consMeas : Measurable (fun p : A × List A => p.1 :: p.2) := by
  apply listProdMeas
  intro n
  let c (p : A × (Fin n → A)) : Fin (n + 1) → A := Fin.cons p.1 p.2
  have hc : Measurable c := by
    apply Measurable.of_eval
    intro i
    cases i using Fin.cases with
    | zero => simpa only [c, Fin.cons_zero] using (measurable_fst : Measurable (@Prod.fst A (Fin n → A)))
    | succ j => simpa only [c, Fin.cons_succ, Function.comp_def] using
        ((measurable_pi_apply j).comp (measurable_snd : Measurable (@Prod.snd A (Fin n → A))))
  simpa only [Function.comp_def, c, List.ofFn_cons] using ofFnMeas.comp hc

lemma appendMeas : Measurable (fun p : List A × List A => p.1 ++ p.2) := by
  apply listProdMeas
  intro m
  have hswap : Measurable (fun q : (Fin m → A) × List A => q.2 ++ List.ofFn q.1) := by
    apply listProdMeas
    intro n
    let c (q : (Fin m → A) × (Fin n → A)) : Fin (n + m) → A := Fin.append q.2 q.1
    have hc : Measurable c := by
      apply Measurable.of_eval
      intro i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simp only [c, Fin.append_left]
        exact (measurable_pi_apply j).comp measurable_snd
      · intro j
        simp only [c, Fin.append_right]
        exact (measurable_pi_apply j).comp measurable_fst
    have hof : (fun q : (Fin m → A) × (Fin n → A) => List.ofFn q.2 ++ List.ofFn q.1) =
        fun q => List.ofFn (c q) := by
      funext q
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        by_cases h : i < n
        · rw [List.getElem_append_left (by simpa using h), List.getElem_ofFn, List.getElem_ofFn]
          dsimp only [c]
          convert (Fin.append_left q.2 q.1 ⟨i, h⟩).symm
          rfl
        · have hge : n ≤ i := Nat.le_of_not_lt h
          rw [List.getElem_append_right (by simpa using hge), List.getElem_ofFn, List.getElem_ofFn]
          have hlt : i - n < m := by simp at hi2; omega
          have hlen : (List.ofFn q.2).length = n := List.length_ofFn
          dsimp only [c]
          convert (Fin.append_right q.2 q.1 ⟨i - n, hlt⟩).symm using 2
          · ext; simp [hlen]
          · ext; simp [Fin.natAdd]; omega
    rw [hof]
    exact ofFnMeas.comp hc
  exact hswap.comp (measurable_snd.prodMk measurable_fst)

lemma lengthMeas : Measurable (fun w : List A => w.length) := by
  rw [listMeas]
  intro n
  simp only [List.length_ofFn]
  exact measurable_const

lemma eraseMeas (n : ℕ) : Measurable (fun w : List A => w.eraseIdx n) := by
  rw [listMeas]
  intro m
  induction m generalizing n with
  | zero =>
      simp only [List.ofFn_zero]
      exact measurable_const
  | succ m ih =>
      have ht : Measurable (fun v : Fin (m + 1) → A => fun i : Fin m => v i.succ) :=
        Measurable.of_eval fun i => measurable_pi_apply i.succ
      cases n with
      | zero =>
          simp only [List.ofFn_succ, List.eraseIdx_cons_zero]
          exact ofFnMeas.comp ht
      | succ n =>
          simp only [List.ofFn_succ, List.eraseIdx_cons_succ]
          exact consMeas.comp ((measurable_pi_apply 0).prodMk ((ih n).comp ht))

end ListMeasurable

def valid {l : ℕ} (w : Z l) : Prop := (w.map Prod.snd).Nodup

lemma validMeas (l : ℕ) : MeasurableSet {w : Z l | valid w} := by
  apply listSetMeas.mpr
  intro n
  simp only [Set.mem_ofPred_eq, valid, List.map_ofFn, List.nodup_ofFn,
    Function.Injective, Function.comp_apply]
  apply measurableSet_setOfPred.mpr
  apply Measurable.forall
  intro i
  apply Measurable.forall
  intro j
  exact ((measurable_pi_apply i).snd.eq (measurable_pi_apply j).snd).imp measurable_const

lemma orderedMeas (l : ℕ) : Measurable (fun p : (E l × ℝ) × Z l =>
    List.orderedInsert (fun a b => decide (a.2 ≤ b.2)) p.1 p.2) := by
  apply listProdMeas
  intro n
  induction n with
  | zero =>
      simp only [List.ofFn_zero, List.orderedInsert_nil]
      exact consMeas.comp (measurable_fst.prodMk measurable_const)
  | succ n ih =>
      let P := (E l × ℝ) × (Fin (n + 1) → E l × ℝ)
      have hf : Measurable (fun p : P => p.1) := measurable_fst
      have hh : Measurable (fun p : P => p.2 0) := (measurable_pi_apply 0).comp measurable_snd
      have ht : Measurable (fun p : P => fun i : Fin n => p.2 i.succ) :=
        Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp measurable_snd
      have hz : MeasurableSet {p : P | decide (p.1.2 ≤ (p.2 0).2) = true} := by
        simp only [decide_eq_true_eq]
        exact measurableSet_le hf.snd hh.snd
      simp only [List.ofFn_succ, List.orderedInsert_cons]
      apply Measurable.ite hz
      · exact consMeas.comp (hf.prodMk (consMeas.comp (hh.prodMk (ofFnMeas.comp ht))))
      · exact consMeas.comp (hh.prodMk (ih.comp (hf.prodMk ht)))

lemma sortedMeas (l : ℕ) : Measurable (sorted (l := l)) := by
  rw [listMeas]
  intro n
  induction n with
  | zero =>
      simp only [List.ofFn_zero]
      exact measurable_const
  | succ n ih =>
      have ht : Measurable (fun v : Fin (n + 1) → E l × ℝ => fun i : Fin n => v i.succ) :=
        Measurable.of_eval fun i => measurable_pi_apply i.succ
      simp only [sorted, List.ofFn_succ, List.insertionSort_cons]
      exact (orderedMeas l).comp ((measurable_pi_apply 0).prodMk (ih.comp ht))

lemma permAnyMeas {l : ℕ} {α : Type} [MeasurableSpace α] (f : Equiv.Perm (X l) → α) :
    Measurable (fun w : Z l => f (perm l w)) := by
  have hu : Measurable (fun w : Z l =>
      f ((w.map (fun a => Equiv.swap a.1.1 (tip a.1))).reverse.prod)) := by
    rw [listMeas]
    intro n
    let g (e : Fin n → E l) :=
      f (((List.ofFn e).map (fun a => Equiv.swap a.1 (tip a))).reverse.prod)
    have hg : Measurable g := measurable_of_countable _
    have hproj : Measurable (fun v : Fin n → E l × ℝ => fun i => (v i).1) :=
      Measurable.of_eval fun i => (measurable_pi_apply i).fst
    simpa only [Function.comp_def, g, List.map_ofFn] using hg.comp hproj
  exact hu.comp (sortedMeas l)

lemma permPairMeas {l : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {u v : Ω → Z l} (hu : Measurable u) (hv : Measurable v)
    (f : Equiv.Perm (X l) → Equiv.Perm (X l) → ℝ) :
    Measurable (fun ω => f (perm l (u ω)) (perm l (v ω))) := by
  have heq : (fun ω => f (perm l (u ω)) (perm l (v ω))) =
      fun ω => ∑ σ : Equiv.Perm (X l), ∑ τ : Equiv.Perm (X l),
        if perm l (u ω) = σ ∧ perm l (v ω) = τ then f σ τ else 0 := by
    funext ω
    rw [Finset.sum_eq_single (perm l (u ω))]
    · rw [Finset.sum_eq_single (perm l (v ω))]
      · simp
      · intro τ _ hτ; simp [hτ.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro σ _ hσ
      refine Finset.sum_eq_zero fun τ _ => ?_
      simp [hσ.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq]
  refine Finset.measurable_fun_sum _ fun σ _ => Finset.measurable_fun_sum _ fun τ _ => ?_
  have h1 : MeasurableSet {ω | perm l (u ω) = σ} := by
    have hm : Measurable (fun ω => if perm l (u ω) = σ then (1 : ℝ) else 0) :=
      (permAnyMeas (fun π => if π = σ then (1 : ℝ) else 0)).comp hu
    have hs : {ω | perm l (u ω) = σ} = (fun ω => if perm l (u ω) = σ then (1 : ℝ) else 0) ⁻¹' {1} := by
      ext ω; simp
    rw [hs]; exact hm (measurableSet_singleton 1)
  have h2 : MeasurableSet {ω | perm l (v ω) = τ} := by
    have hm : Measurable (fun ω => if perm l (v ω) = τ then (1 : ℝ) else 0) :=
      (permAnyMeas (fun π => if π = τ then (1 : ℝ) else 0)).comp hv
    have hs : {ω | perm l (v ω) = τ} = (fun ω => if perm l (v ω) = τ then (1 : ℝ) else 0) ⁻¹' {1} := by
      ext ω; simp
    rw [hs]; exact hm (measurableSet_singleton 1)
  exact Measurable.ite (h1.inter h2) measurable_const measurable_const

lemma sortedPerm {l : ℕ} (w v : Z l) (hp : w.Perm v) (hv : valid w) :
    sorted w = sorted v := by
  let r : E l × ℝ → E l × ℝ → Prop := fun a b => decide (a.2 ≤ b.2) = true
  let _ : IsTrans (E l × ℝ) r := ⟨fun a b c => by simp only [r, decide_eq_true_eq]; exact le_trans⟩
  let _ : Std.Total r := ⟨fun a b => by simp only [r, decide_eq_true_eq]; exact le_total _ _⟩
  have h₁ := List.perm_insertionSort r w
  have h₂ := List.perm_insertionSort r v
  refine (h₁.trans (hp.trans h₂.symm)).eq_of_pairwise ?_
    (List.pairwise_insertionSort r w) (List.pairwise_insertionSort r v)
  intro a b ha hb hab hba
  simp only [r, decide_eq_true_eq] at hab hba
  exact List.inj_on_of_nodup_map hv (h₁.mem_iff.mp ha) (hp.mem_iff.mpr (h₂.mem_iff.mp hb))
    (le_antisymm hab hba)

lemma perm_eq_of_perm {l : ℕ} (w v : Z l) (hp : w.Perm v) (hv : valid w) :
    perm l w = perm l v := by
  unfold perm
  rw [sortedPerm w v hp hv]

lemma validErase {l : ℕ} {w : Z l} (hw : valid w) (i : ℕ) : valid (w.eraseIdx i) :=
  List.Nodup.sublist ((w.eraseIdx_sublist i).map _) hw

lemma valid_perm_iff {l : ℕ} {w v : Z l} (hp : w.Perm v) : valid w ↔ valid v :=
  (hp.map Prod.snd).nodup_iff

/-! ### Sorting and permutation concatenation identities -/

lemma foldl_trans_eq_reverse_prod {l : ℕ} (L : List (Equiv.Perm (X l))) (x : Equiv.Perm (X l)) :
    L.foldl (fun a s => a.trans s) x = L.reverse.prod * x := by
  induction L generalizing x with
  | nil => simp
  | cons s tl ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
    rw [ih (x.trans s), mul_assoc]
    have hxs : x.trans s = s * x := Equiv.ext fun _ => rfl
    rw [hxs]

lemma net_eq_reverse_prod {l n : ℕ} (e : Fin n → E l) :
    net e = ((List.finRange n).map (fun i => step (e i))).reverse.prod := by
  unfold net step
  have h : (List.finRange n).foldl (fun (a : Equiv.Perm (X l)) (i : Fin n) =>
      a.trans (Equiv.swap (e i).1 (tip (e i)))) 1 =
      ((List.finRange n).map (fun i => Equiv.swap (e i).1 (tip (e i)))).foldl
        (fun (a : Equiv.Perm (X l)) (s : Equiv.Perm (X l)) => a.trans s) 1 := by
    rw [List.foldl_map]
  rw [h, foldl_trans_eq_reverse_prod, mul_one]

lemma reIdx {n : ℕ} {q : List (Fin n)} (h : q.Perm (List.finRange n)) :
    ∃ j : Fin n ≃ Fin n, (List.finRange n).map j = q := by
  have hn : q.length = n := h.length_eq.trans List.length_finRange
  have hnd := h.nodup_iff.mpr (List.nodup_finRange n)
  let j : Fin n → Fin n := q.get ∘ Fin.cast hn.symm
  have hj : Function.Injective j :=
    (List.nodup_iff_injective_get.mp hnd).comp (Fin.cast_injective _)
  refine ⟨Equiv.ofBijective j (Finite.injective_iff_bijective.mp hj), ?_⟩
  change (List.finRange n).map j = _
  apply List.ext_get
  · simp [hn]
  · intro i hi hi'
    simp [j]

lemma perm_tagged_eq_net (l : ℕ) {n : ℕ} (t : Fin n → ℝ) :
    ∃ j : Fin n ≃ Fin n, ∀ e : Fin n → E l,
      perm l (List.ofFn (fun i => (e i, t i))) = net (e ∘ j) := by
  let b := (List.finRange n).insertionSort (fun i j => decide (t i ≤ t j))
  have hp : b.Perm (List.finRange n) := List.perm_insertionSort _ _
  obtain ⟨j, hj⟩ := reIdx hp
  refine ⟨j, fun e => ?_⟩
  let g := fun i : Fin n => (e i, t i)
  have hs : sorted (List.ofFn g) = b.map g := by
    rw [show List.ofFn g = (List.finRange n).map g from List.ofFn_eq_map]
    exact (List.map_insertionSort (fun i j : Fin n => decide (t i ≤ t j))
      (fun a b : E l × ℝ => decide (a.2 ≤ b.2)) g (List.finRange n)
      (fun _ _ _ _ => Iff.rfl)).symm
  unfold perm
  rw [hs, List.map_map, net_eq_reverse_prod]
  congr 2
  rw [← hj, List.map_map]
  rfl

lemma sorted_append_of_lt {l : ℕ} {w₁ w₂ : Z l} {b : ℝ}
    (h₁ : ∀ c ∈ w₁, c.2 < b) (h₂ : ∀ c ∈ w₂, b < c.2) :
    sorted (w₁ ++ w₂) = sorted w₁ ++ sorted w₂ := by
  induction w₁ with
  | nil => simp [sorted]
  | cons a tl ih =>
    have ha : a.2 < b := h₁ a (by simp)
    have htl : ∀ c ∈ tl, c.2 < b := fun c hc => h₁ c (by simp [hc])
    simp only [List.cons_append, sorted, List.insertionSort_cons] at ih ⊢
    rw [ih htl]
    have hall₂ : ∀ c ∈ sorted w₂, b < c.2 := fun c hc =>
      h₂ c ((List.perm_insertionSort _ w₂).mem_iff.mp hc)
    have hins : ∀ (L R : Z l), (∀ c ∈ R, b < c.2) →
        List.orderedInsert (fun x y => decide (x.2 ≤ y.2) = true) a (L ++ R) =
        List.orderedInsert (fun x y => decide (x.2 ≤ y.2) = true) a L ++ R := by
      intro L R hR
      induction L with
      | nil =>
        cases R with
        | nil => simp
        | cons r rs =>
          have hr : b < r.2 := hR r (by simp)
          have hle : a.2 ≤ r.2 := by linarith
          simp [List.orderedInsert_cons, hle]
      | cons x xs ihL =>
        simp only [List.cons_append, List.orderedInsert_cons]
        split_ifs
        · rfl
        · rw [ihL, List.cons_append]
    exact hins (sorted tl) (sorted w₂) hall₂

lemma perm_append_of_lt {l : ℕ} {w₁ w₂ : Z l} {b : ℝ}
    (h₁ : ∀ c ∈ w₁, c.2 < b) (h₂ : ∀ c ∈ w₂, b < c.2) :
    perm l (w₁ ++ w₂) = perm l w₂ * perm l w₁ := by
  unfold perm
  rw [sorted_append_of_lt h₁ h₂, List.map_append, List.reverse_append, List.prod_append]

lemma sorted_cons_between {l : ℕ} {w₁ w₂ : Z l} {e : E l} {b : ℝ}
    (h₁ : ∀ c ∈ w₁, c.2 < b) (h₂ : ∀ c ∈ w₂, b < c.2) :
    sorted ((e, b) :: (w₁ ++ w₂)) = sorted w₁ ++ (e, b) :: sorted w₂ := by
  have h1s : ∀ c ∈ sorted w₁, c.2 < b := fun c hc =>
    h₁ c ((List.perm_insertionSort _ w₁).mem_iff.mp hc)
  have h2s : ∀ c ∈ sorted w₂, b < c.2 := fun c hc =>
    h₂ c ((List.perm_insertionSort _ w₂).mem_iff.mp hc)
  change List.orderedInsert (fun x y => decide (x.2 ≤ y.2) = true) (e, b) (sorted (w₁ ++ w₂)) = _
  rw [sorted_append_of_lt h₁ h₂]
  have hins : ∀ (L R : Z l), (∀ c ∈ L, c.2 < b) → (∀ c ∈ R, b < c.2) →
      List.orderedInsert (fun x y => decide (x.2 ≤ y.2) = true) (e, b) (L ++ R) =
      L ++ (e, b) :: R := by
    intro L R hL hR
    induction L with
    | nil =>
      cases R with
      | nil => simp
      | cons r rs =>
        have hr : b < r.2 := hR r (by simp)
        have hle : b ≤ r.2 := hr.le
        simp [List.orderedInsert_cons, hle]
    | cons x xs ihL =>
      have hx : x.2 < b := hL x (by simp)
      have hgt : ¬ (b ≤ x.2) := not_le.mpr hx
      rw [List.cons_append, List.orderedInsert_cons, ite_eq_right (by simp [hgt]),
        ihL (fun c hc => hL c (by simp [hc])), List.cons_append]
  exact hins (sorted w₁) (sorted w₂) h1s h2s

lemma perm_cons_between {l : ℕ} {w₁ w₂ : Z l} {e : E l} {b : ℝ}
    (h₁ : ∀ c ∈ w₁, c.2 < b) (h₂ : ∀ c ∈ w₂, b < c.2) :
    perm l ((e, b) :: (w₁ ++ w₂)) = perm l w₂ * step e * perm l w₁ := by
  unfold perm step
  rw [sorted_cons_between h₁ h₂, List.map_append, List.map_cons, List.reverse_append,
    List.reverse_cons, List.prod_append, List.prod_append, List.prod_singleton, mul_assoc]

lemma perm_cons_exists_split {l : ℕ} (e : E l) (b : ℝ) (v : Z l) :
    ∃ A_L A_R : Equiv.Perm (X l),
      perm l v = A_R * A_L ∧ perm l ((e, b) :: v) = A_R * step e * A_L := by
  let r : E l × ℝ → E l × ℝ → Prop := fun x y => decide (x.2 ≤ y.2) = true
  have hord : sorted ((e, b) :: v) =
      (sorted v).takeWhile (fun y => decide (¬ r (e, b) y)) ++
      (e, b) :: (sorted v).dropWhile (fun y => decide (¬ r (e, b) y)) := by
    change List.orderedInsert r (e, b) (sorted v) = _
    exact List.orderedInsert_eq_take_drop r (e, b) (sorted v)
  let L := (sorted v).takeWhile (fun y => decide (¬ r (e, b) y))
  let R := (sorted v).dropWhile (fun y => decide (¬ r (e, b) y))
  have hLR : L ++ R = sorted v := List.takeWhile_append_dropWhile
  refine ⟨(L.map (fun a => step a.1)).reverse.prod,
          (R.map (fun a => step a.1)).reverse.prod, ?_, ?_⟩
  · unfold perm step
    rw [← hLR, List.map_append, List.reverse_append, List.prod_append]
  · unfold perm step
    rw [hord, List.map_append, List.map_cons, List.reverse_append, List.reverse_cons,
      List.prod_append, List.prod_append, List.prod_singleton, mul_assoc]

lemma perm_cons_conj_swap {l : ℕ} (e : E l) (b : ℝ) (v : Z l) :
    ∃ x y : X l, x ≠ y ∧ perm l ((e, b) :: v) = perm l v * Equiv.swap x y := by
  obtain ⟨A_L, A_R, hv, hcons⟩ := perm_cons_exists_split e b v
  refine ⟨A_L⁻¹ e.1, A_L⁻¹ (tip e), fun h => tip_ne_fst e (A_L⁻¹.injective h.symm), ?_⟩
  have hsw : A_L⁻¹ * step e * A_L = Equiv.swap (A_L⁻¹ e.1) (A_L⁻¹ (tip e)) := by
    ext z
    simp only [step, Equiv.Perm.mul_apply]
    by_cases h1 : z = A_L⁻¹ e.1
    · subst h1; simp
    · by_cases h2 : z = A_L⁻¹ (tip e)
      · subst h2; simp
      · have h1' : A_L z ≠ e.1 := fun h => h1 (by simpa using congrArg (⇑A_L⁻¹) h)
        have h2' : A_L z ≠ tip e := fun h => h2 (by simpa using congrArg (⇑A_L⁻¹) h)
        rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
        simp
  rw [hcons, hv, ← hsw]
  group

/-! ### Poisson bridge measures on intervals and eqLaw -/

def volIoc (l : ℕ) (a b : ℝ) : ℝ := 3 * (b - a) * (V l : ℝ)
def rateIoc (l : ℕ) (a b : ℝ) : ℝ := volIoc l a b / 2

def markIoc (l : ℕ) (a b : ℝ) : Measure (E l × ℝ) :=
  (ProbabilityTheory.cond (Measure.count : Measure (E l)) Set.univ).prod
    (ProbabilityTheory.cond volume (Set.Ioc a b))

def mark (l : ℕ) (B : ℝ) : Measure (E l × ℝ) := markIoc l 0 B

def iid {A : Type} [MeasurableSpace A] (μ : Measure A) (n : ℕ) : Measure (List A) :=
  (Measure.pi (fun _ : Fin n => μ)).map List.ofFn

def law {A : Type} [MeasurableSpace A] (μ : Measure A) (D : ℝ) : Measure (List A) :=
  (poissonMeasure D.toNNReal).bind (iid μ)

def baseLawIoc (l : ℕ) (a b : ℝ) : Measure (Z l) :=
  law (markIoc l a b) (rateIoc l a b)

def baseLaw (l : ℕ) (B : ℝ) : Measure (Z l) := baseLawIoc l 0 B

def cntLen (l : ℕ) (B : ℝ) (w : Z l) : ℝ := (w.length : ℝ) / (3 * B * (V l : ℝ) / 2)

lemma rateIoc_zero_eq_Dval (B : ℕ → ℝ) (l : ℕ) : rateIoc l 0 (B l) = Dval B l := by
  unfold rateIoc volIoc Dval
  ring

lemma volIoc_pos (l : ℕ) {a b : ℝ} (hab : a < b) : 0 < volIoc l a b := by
  unfold volIoc
  have hv : (0 : ℝ) < V l := by exact_mod_cast V_pos l
  have hba : 0 < b - a := sub_pos.mpr hab
  positivity

lemma rateIoc_pos (l : ℕ) {a b : ℝ} (hab : a < b) : 0 < rateIoc l a b := by
  unfold rateIoc
  exact div_pos (volIoc_pos l hab) two_pos

lemma markCard (l : ℕ) :
    (Measure.count : Measure (E l)) Set.univ = ((3 * V l : ℕ) : ℝ≥0∞) := by
  rw [Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe, card_E]

lemma count_cond_prob (l : ℕ) :
    IsProbabilityMeasure (ProbabilityTheory.cond (Measure.count : Measure (E l)) Set.univ) :=
  cond_isProbabilityMeasure (by rw [markCard]; have := V_pos l; positivity)

lemma markIoc_prob (l : ℕ) {a b : ℝ} (hab : a < b) : IsProbabilityMeasure (markIoc l a b) := by
  let _ := count_cond_prob l
  have h₂ : (volume : Measure ℝ) (Set.Ioc a b) ≠ 0 := by
    rw [Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have h₃ : (volume : Measure ℝ) (Set.Ioc a b) ≠ ∞ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  let _ := cond_isProbabilityMeasure_of_finite h₂ h₃
  unfold markIoc
  infer_instance

lemma mark_prob (l : ℕ) {B : ℝ} (hB : 0 < B) : IsProbabilityMeasure (mark l B) :=
  markIoc_prob l hB

lemma markIoc_raw (l : ℕ) {a b : ℝ} (_hab : a < b) :
    markIoc l a b = (ENNReal.ofReal (volIoc l a b))⁻¹ •
      (Measure.count.prod ((volume : Measure ℝ).restrict (Set.Ioc a b))) := by
  have hm : ENNReal.ofReal (volIoc l a b) =
      (Measure.count : Measure (E l)) Set.univ * (volume : Measure ℝ) (Set.Ioc a b) := by
    rw [markCard, Real.volume_Ioc, volIoc,
      show 3 * (b - a) * (V l : ℝ) = ((3 * V l : ℕ) : ℝ) * (b - a) by push_cast; ring,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hm, ENNReal.mul_inv (Or.inr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (Or.inl (measure_ne_top _ _)), markIoc, ProbabilityTheory.cond, ProbabilityTheory.cond,
    Measure.restrict_univ, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]

lemma intBdd {A : Type} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    {f : A → ℝ} {C : ℝ} (hf : Measurable f) (hb : ∀ w, |f w| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => by
    simpa only [Real.norm_eq_abs] using hb x)

lemma markIoc_avg (l : ℕ) {a b : ℝ} (hab : a < b) (f : E l × ℝ → ℝ)
    (hf : Measurable f) (hbound : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    (∫ x, f x ∂markIoc l a b) = (∑ u : E l, ∫ t in a..b, f (u, t)) / volIoc l a b := by
  obtain ⟨C, hC⟩ := hbound
  have hi : Integrable f (Measure.count.prod (volume.restrict (Set.Ioc a b))) :=
    Integrable.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  rw [markIoc_raw l hab, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal
    (volIoc_pos l hab).le, integral_prod f hi, integral_count, smul_eq_mul]
  simp only [intervalIntegral.integral_of_le hab.le, div_eq_mul_inv, mul_comm]

lemma markIoc_pi_raw (l : ℕ) {a b : ℝ} (hab : a < b) (n : ℕ) :
    Measure.pi (fun _ : Fin n => markIoc l a b) =
      ((ENNReal.ofReal (volIoc l a b))⁻¹) ^ n •
        Measure.pi (fun _ : Fin n =>
          (Measure.count : Measure (E l)).prod (volume.restrict (Set.Ioc a b))) := by
  let _ := markIoc_prob l hab
  apply Measure.pi_eq
  intro s _
  rw [smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [markIoc_raw l hab, smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma markTimePi (n : ℕ) (a b : ℝ) :
    Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Ioc a b)) =
      volume.restrict (Set.Icc (fun _ : Fin n => a) (fun _ : Fin n => b)) := by
  simp_rw [restrict_Ioc_eq_restrict_Icc]
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]

lemma markCountPi (l n : ℕ) :
    Measure.pi (fun _ : Fin n => (Measure.count : Measure (E l))) = Measure.count := by
  apply Measure.ext_of_singleton
  intro x
  simp only [Measure.pi_singleton, Measure.count_singleton, Finset.prod_const_one]

lemma markIoc_pi_avg (l : ℕ) {a b : ℝ} (hab : a < b) (n : ℕ)
    (f : Z l → ℝ) (hf : Measurable f) (hbound : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    (∫ v : Fin n → E l × ℝ, f (List.ofFn v) ∂Measure.pi (fun _ : Fin n => markIoc l a b)) =
      (∑ e : Fin n → E l, ∫ t in Set.Icc (fun _ : Fin n => a) (fun _ => b),
        f (List.ofFn (fun i => (e i, t i)))) / (volIoc l a b) ^ n := by
  obtain ⟨C, hC⟩ := hbound
  let u := MeasurableEquiv.arrowProdEquivProdArrow (E l) ℝ (Fin n)
  let g := fun x : (Fin n → E l) × (Fin n → ℝ) => f (List.ofFn (u.symm x))
  have hm : Measurable g := (hf.comp ofFnMeas).comp u.symm.measurable
  have he := (measurePreserving_arrowProdEquivProdArrow (E l) ℝ (Fin n)
    (fun _ => Measure.count) (fun _ => volume.restrict (Set.Ioc a b))).symm
  have hi : Integrable g ((Measure.pi (fun _ : Fin n => (Measure.count : Measure (E l)))).prod
    (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Ioc a b)))) :=
    Integrable.of_bound hm.aestronglyMeasurable C
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC _)
  rw [markIoc_pi_raw l hab n, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (volIoc_pos l hab).le, smul_eq_mul,
    ← he.integral_comp' (fun v => f (List.ofFn v)), integral_prod g hi,
    markCountPi, integral_count, markTimePi, div_eq_mul_inv, inv_pow, mul_comm]
  rfl

section LawGeneral
variable {A : Type} [MeasurableSpace A]

lemma lawProb (μ : Measure A) [IsProbabilityMeasure μ] (D : ℝ) :
    IsProbabilityMeasure (law μ D) := by
  unfold law
  apply isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
  exact ae_of_all _ fun _ => by unfold iid; infer_instance

lemma lawSum (μ : Measure A) (D : ℝ) :
    law μ D = Measure.sum (fun n => poissonMeasure D.toNNReal {n} • iid μ n) := by
  ext s hs
  rw [law, Measure.bind_apply hs (measurable_of_countable _).aemeasurable,
    lintegral_countable', Measure.sum_apply _ hs]
  exact tsum_congr fun n => mul_comm _ _

lemma lawHasSum (μ : Measure A) {D : ℝ} (hD : 0 < D) (f : List A → ℝ)
    (hf : Measurable f) (hi : Integrable f (law μ D)) :
    HasSum (fun n : ℕ => Real.exp (-D) * (D ^ n / (n.factorial : ℝ) *
      ∫ v : Fin n → A, f (List.ofFn v) ∂Measure.pi (fun _ : Fin n => μ)))
      (∫ w, f w ∂law μ D) := by
  rw [lawSum] at hi ⊢
  refine (hasSum_integral_measure hi).congr_fun ?_
  intro n
  rw [integral_smul_measure, ← measureReal_def, poissonMeasure_real_singleton,
    Real.coe_toNNReal _ hD.le, iid, integral_map ofFnMeas.aemeasurable hf.aestronglyMeasurable,
    smul_eq_mul]
  ring

lemma lawAvgInt (μ : Measure A) {D : ℝ} (hD : 0 < D) (f : List A → ℝ)
    (hf : Measurable f) (hi : Integrable f (law μ D)) :
    (∫ w, f w ∂law μ D) = Real.exp (-D) * ∑' n : ℕ, D ^ n / (n.factorial : ℝ) *
      ∫ v : Fin n → A, f (List.ofFn v) ∂Measure.pi (fun _ : Fin n => μ) := by
  rw [← tsum_mul_left]
  exact (lawHasSum μ hD f hf hi).tsum_eq.symm

lemma lawLength (μ : Measure A) [IsProbabilityMeasure μ] (D : ℝ) :
    (law μ D).map List.length = poissonMeasure D.toNNReal := by
  have hi : (fun n => (iid μ n).map List.length) = Measure.dirac := by
    funext n
    rw [iid, Measure.map_map lengthMeas ofFnMeas]
    simp only [Function.comp_def, List.length_ofFn, Measure.map_const, measure_univ, one_smul]
  unfold law
  rw [Measure.map_bind (measurable_of_countable _).aemeasurable lengthMeas.aemeasurable,
    hi, Measure.bind_dirac]

lemma lawLengthMoment (μ : Measure A) [IsProbabilityMeasure μ] {D : ℝ} (hD : 0 < D)
    (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) {m : ℝ}
    (hs : HasSum (fun n : ℕ => Real.exp (-D) * D ^ n / (n.factorial : ℝ) * g n) m) :
    Integrable (fun w : List A => g w.length) (law μ D) ∧
      (∫ w : List A, g w.length ∂law μ D) = m := by
  have hh : Measurable g := measurable_of_countable _
  constructor
  · apply (integrable_map_measure hh.aestronglyMeasurable lengthMeas.aemeasurable).mp
    rw [lawLength, integrable_poissonMeasure_iff]
    simpa only [Real.coe_toNNReal _ hD.le, Real.norm_eq_abs, abs_of_nonneg (hg _)]
      using hs.summable
  · rw [← integral_map lengthMeas.aemeasurable hh.aestronglyMeasurable,
      lawLength, integral_poissonMeasure]
    simpa only [Real.coe_toNNReal _ hD.le, smul_eq_mul] using hs.tsum_eq

lemma lawForward {D : ℝ} (hD : 0 < D) (g : ℕ → ℝ) {m : ℝ}
    (hs : HasSum (fun n : ℕ => Real.exp (-D) * D ^ n / (n.factorial : ℝ) * g (n + 1)) m) :
    HasSum (fun n : ℕ => Real.exp (-D) * D ^ n / (n.factorial : ℝ) * ((n : ℝ) / D * g n)) m := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_div, zero_mul, mul_zero, sub_zero]
  refine hs.congr_fun fun n => ?_
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

lemma lawMassSeries {D : ℝ} (hD : 0 < D) :
    HasSum (fun n : ℕ => Real.exp (-D) * D ^ n / (n.factorial : ℝ)) 1 := by
  simpa only [Real.coe_toNNReal _ hD.le] using hasSum_one_poissonMeasure D.toNNReal

lemma lawLength_int (μ : Measure A) [IsProbabilityMeasure μ] {D : ℝ} (hD : 0 < D) :
    Integrable (fun w : List A => (w.length : ℝ) / D) (law μ D) := by
  have h1 : HasSum (fun n : ℕ => Real.exp (-D) * D ^ n / (n.factorial : ℝ) * ((n : ℝ) / D)) 1 := by
    simpa only [mul_one] using lawForward hD (fun _ => 1)
      (by simpa only [mul_one] using lawMassSeries hD)
  exact (lawLengthMoment μ hD (fun n => (n : ℝ) / D) (fun _ => by positivity) h1).1

lemma lawLengthSq_int (μ : Measure A) [IsProbabilityMeasure μ] {D : ℝ} (hD : 0 < D) :
    Integrable (fun w : List A => ((w.length : ℝ) / D) ^ 2) (law μ D) := by
  have h0 := lawMassSeries hD
  have h1 : HasSum (fun n : ℕ => Real.exp (-D) * D ^ n / (n.factorial : ℝ) * ((n : ℝ) / D)) 1 := by
    simpa only [mul_one] using lawForward hD (fun _ => 1)
      (by simpa only [mul_one] using h0)
  have h2 := lawForward hD (fun n => (n : ℝ) / D) (m := 1 + 1 / D) (by
    refine (h1.add (h0.div_const D)).congr_fun fun n => ?_
    push_cast; ring)
  have h2' : HasSum (fun n : ℕ => Real.exp (-D) * D ^ n / (n.factorial : ℝ) * ((n : ℝ) / D) ^ 2)
      (1 + 1 / D) :=
    h2.congr_fun fun n => by ring
  exact (lawLengthMoment μ hD (fun n => ((n : ℝ) / D) ^ 2) (fun _ => sq_nonneg _) h2').1

end LawGeneral

lemma baseLawIoc_prob (l : ℕ) {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (baseLawIoc l a b) := by
  let _ := markIoc_prob l hab
  exact lawProb (markIoc l a b) (rateIoc l a b)

lemma baseLaw_prob (l : ℕ) {B : ℝ} (hB : 0 < B) : IsProbabilityMeasure (baseLaw l B) :=
  baseLawIoc_prob l hB

lemma baseLawIoc_valid (l : ℕ) {a b : ℝ} (hab : a < b) :
    ∀ᵐ w ∂baseLawIoc l a b, valid w := by
  let _ := count_cond_prob l
  let _ := markIoc_prob l hab
  have hn : ∀ t : ℝ, (markIoc l a b).map Prod.snd {t} = 0 := by
    intro t
    rw [markIoc, Measure.map_snd_prod, measure_univ, one_smul]
    simp [ProbabilityTheory.cond]
  rw [baseLawIoc, lawSum, Measure.ae_sum_iff]
  intro n
  apply Measure.ae_smul_measure
  rw [iid, ae_map_iff ofFnMeas.aemeasurable (validMeas l)]
  simp only [valid, List.map_ofFn, List.nodup_ofFn, Function.Injective, Function.comp_apply]
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases hij : i = j
  · exact ae_of_all _ fun _ _ => hij
  let ν := Measure.pi (fun _ : Fin n => markIoc l a b)
  let t (i : Fin n) (v : Fin n → E l × ℝ) := (v i).2
  have ht (i : Fin n) : Measurable (t i) := (measurable_pi_apply i).snd
  have hm (i : Fin n) : ν.map (t i) = (markIoc l a b).map Prod.snd := by
    change ν.map (Prod.snd ∘ Function.eval i) = _
    rw [← Measure.map_map measurable_snd (measurable_pi_apply i),
      (measurePreserving_eval (fun _ : Fin n => markIoc l a b) i).map_eq]
  have hi : IndepFun (t i) (t j) ν :=
    (iIndepFun_pi (μ := fun _ : Fin n => markIoc l a b) (X := fun _ => Prod.snd)
      (fun _ => measurable_snd.aemeasurable)).indepFun hij
  have hmap := hi.map_prod_eq_prod_map_map (ht i).aemeasurable (ht j).aemeasurable
  have hs : MeasurableSet {z : ℝ × ℝ | z.1 ≠ z.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hne : ∀ᵐ v ∂ν, t i v ≠ t j v := by
    rw [← ae_map_iff ((ht i).prodMk (ht j)).aemeasurable hs, hmap, hm j,
      Measure.ae_prod_iff_ae_ae hs]
    refine ae_of_all _ fun x => ?_
    rw [ae_iff]
    exact measure_mono_null (fun y hy => (not_not.mp hy).symm) (hn x)
  exact hne.mono fun _ h he => (h he).elim

lemma memIooMeas (l : ℕ) (a b : ℝ) :
    MeasurableSet {w : Z l | ∀ c ∈ w, a < c.2 ∧ c.2 < b} := by
  apply listSetMeas.mpr
  intro n
  simp only [Set.mem_ofPred_eq]
  have hset : {v : Fin n → E l × ℝ | ∀ c ∈ List.ofFn v, a < c.2 ∧ c.2 < b} =
      ⋂ i : Fin n, ({v : Fin n → E l × ℝ | a < (v i).2} ∩ {v : Fin n → E l × ℝ | (v i).2 < b}) := by
    ext v
    simp [List.mem_ofFn]
  rw [hset]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_lt measurable_const (measurable_pi_apply i).snd).inter
      (measurableSet_lt (measurable_pi_apply i).snd measurable_const)

lemma baseLawIoc_mem_Ioo (l : ℕ) {a b : ℝ} (hab : a < b) :
    ∀ᵐ w ∂baseLawIoc l a b, ∀ c ∈ w, a < c.2 ∧ c.2 < b := by
  let _ := markIoc_prob l hab
  have hS : MeasurableSet {w : Z l | ∀ c ∈ w, a < c.2 ∧ c.2 < b} := memIooMeas l a b
  rw [baseLawIoc, lawSum, Measure.ae_sum_iff]
  intro n
  apply Measure.ae_smul_measure
  rw [iid, ae_map_iff ofFnMeas.aemeasurable hS]
  have h1 : ∀ᵐ x ∂markIoc l a b, a < x.2 ∧ x.2 < b := by
    rw [ae_iff, markIoc_raw l hab, smul_apply, smul_eq_mul]
    have h0 : (Measure.count.prod ((volume : Measure ℝ).restrict (Set.Ioc a b)))
        {x : E l × ℝ | ¬ (a < x.2 ∧ x.2 < b)} = 0 := by
      have hsub : {x : E l × ℝ | ¬ (a < x.2 ∧ x.2 < b)} = Set.univ ×ˢ (Set.Ioo a b)ᶜ := by
        ext x; simp [Set.mem_Ioo]
      rw [hsub, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo.compl]
      have hinter : (Set.Ioo a b)ᶜ ∩ Set.Ioc a b ⊆ {b} := by
        intro t ⟨h1, h2⟩
        simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt] at h1
        rcases h1 with h1 | h1
        · exact absurd h2.1 (not_lt.mpr h1)
        · exact Set.mem_singleton_iff.mpr (le_antisymm h2.2 h1)
      have hv0 : volume ((Set.Ioo a b)ᶜ ∩ Set.Ioc a b) = 0 :=
        measure_mono_null hinter Real.volume_singleton
      rw [hv0, mul_zero]
    rw [h0, mul_zero]
  have hall : ∀ i : Fin n, ∀ᵐ v ∂Measure.pi (fun _ : Fin n => markIoc l a b),
      a < (v i).2 ∧ (v i).2 < b := fun i =>
    (measurePreserving_eval (fun _ : Fin n => markIoc l a b) i).quasiMeasurePreserving.ae h1
  filter_upwards [ae_all_iff.mpr hall] with v hv
  intro c hc
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
  exact hv i

lemma baseLawIoc_avg_eq (l : ℕ) {a b : ℝ} (hab : a < b)
    (f : Z l → ℝ) (hf : Measurable f) (hbound : ∃ C : ℝ, ∀ w, |f w| ≤ C) :
    (∫ w, f w ∂baseLawIoc l a b) =
      Real.exp (-3 * (V l : ℝ) * (b - a) / 2) *
        ∑' n : ℕ, (1 / 2 : ℝ) ^ n / (n.factorial : ℝ) *
          ∑ e : Fin n → E l,
            ∫ t in Set.Icc (fun _ : Fin n => a) (fun _ => b),
              f (List.ofFn (fun i => (e i, t i))) := by
  let _ := markIoc_prob l hab
  let _ := lawProb (markIoc l a b) (rateIoc l a b)
  obtain ⟨C, hC⟩ := hbound
  have hD := rateIoc_pos l hab
  rw [baseLawIoc, lawAvgInt _ hD f hf (intBdd _ hf hC)]
  have hexp : -rateIoc l a b = -3 * (V l : ℝ) * (b - a) / 2 := by
    unfold rateIoc volIoc; ring
  rw [hexp]
  congr 1
  refine tsum_congr fun n => ?_
  rw [markIoc_pi_avg l hab n f hf ⟨C, hC⟩]
  have hV : volIoc l a b ≠ 0 := (volIoc_pos l hab).ne'
  have hr : rateIoc l a b = volIoc l a b / 2 := rfl
  rw [hr, div_pow, div_div, one_div, inv_pow]
  have hpow : (volIoc l a b) ^ n ≠ 0 := pow_ne_zero n hV
  field_simp [hpow]

lemma boxConst {n : ℕ} {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    (∫ _t in Set.Icc (fun _ : Fin n => a) (fun _ => b), x) = (b - a) ^ n * x := by
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc_pi]
  simp [hab]

lemma baseLawIoc_perm_avg (l : ℕ) {a b : ℝ} (hab : a < b) (f : Equiv.Perm (X l) → ℝ) :
    (∫ w, f (perm l w) ∂baseLawIoc l a b) = bg l (b - a) f := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ σ : Equiv.Perm (X l), |f σ| ≤ C :=
    ⟨∑ σ : Equiv.Perm (X l), |f σ|, fun σ =>
      Finset.single_le_sum (f := fun τ : Equiv.Perm (X l) => |f τ|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)⟩
  rw [baseLawIoc_avg_eq l hab (fun w => f (perm l w)) (permAnyMeas f) ⟨C, fun w => hC _⟩]
  unfold bg tot
  congr 1
  refine tsum_congr fun n => ?_
  have hint : ∀ e : Fin n → E l,
      IntegrableOn (fun t : Fin n → ℝ => f (perm l (List.ofFn (fun i => (e i, t i)))))
        (Set.Icc (fun _ => a) (fun _ => b)) := by
    intro e
    have hm : Measurable (fun t : Fin n → ℝ => f (perm l (List.ofFn (fun i => (e i, t i))))) :=
      (permAnyMeas f).comp (ofFnMeas.comp (Measurable.of_eval fun i =>
        measurable_const.prodMk (measurable_pi_apply i)))
    have : IsFiniteMeasure (volume.restrict (Set.Icc (fun _ : Fin n => a) (fun _ => b))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    exact intBdd _ hm (fun _ => hC _)
  rw [← integral_finsetSum _ (fun e _ => hint e)]
  have hsum : (fun t : Fin n → ℝ =>
      ∑ e : Fin n → E l, f (perm l (List.ofFn (fun i => (e i, t i))))) =
      fun _ => ∑ e : Fin n → E l, f (net e) := by
    funext t
    obtain ⟨j, hj⟩ := perm_tagged_eq_net l t
    simp_rw [hj]
    exact (j.symm.arrowCongr (Equiv.refl (E l))).sum_comp (fun e => f (net e))
  rw [hsum, boxConst hab.le, div_pow, div_pow, one_pow]
  ring

lemma baseLawIoc_perm_avg_p0 (l : ℕ) {a b : ℝ} (hab : a < b) (f : Equiv.Perm (X l) → ℝ) :
    (∫ w, f (perm l w) ∂baseLawIoc l a b) = ∑ σ : Equiv.Perm (X l), p0 l (b - a) σ * f σ := by
  rw [baseLawIoc_perm_avg l hab, bg_eq_sum_p0]

lemma one_le_wt0 {l : ℕ} (σ : Equiv.Perm (X l)) : (1 : ℝ) ≤ wt0 σ := by
  rw [wt0_eq_two_pow_cyc]
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

lemma cycCount_le_V {l : ℕ} (σ : Equiv.Perm (X l)) : cycCount σ ≤ V l := by
  unfold cycCount
  calc (Finset.univ.image (fun x : X l => Finset.univ.filter (fun y : X l => σ.SameCycle x y))).card
      ≤ (Finset.univ : Finset (X l)).card := Finset.card_image_le
    _ = V l := by rw [Finset.card_univ, card_X]

lemma wt0_le_two_pow_V {l : ℕ} (σ : Equiv.Perm (X l)) : wt0 σ ≤ (2 : ℝ) ^ (V l) := by
  rw [wt0_eq_two_pow_cyc]
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (cycCount_le_V σ)

def eqDensity (l : ℕ) (B : ℝ) (w : Z l) : ℝ := wt0 (perm l w) / bg l B wt0

def eqLaw (l : ℕ) (B : ℝ) : Measure (Z l) :=
  (baseLaw l B).withDensity (fun w => ENNReal.ofReal (eqDensity l B w))

lemma eqDensity_pos (l : ℕ) {B : ℝ} (hB : 0 < B) (w : Z l) : 0 < eqDensity l B w :=
  div_pos (wt0_pos _) (bg_wt0_pos l hB.le)

lemma eqDensity_meas (l : ℕ) (B : ℝ) : Measurable (eqDensity l B) :=
  permAnyMeas (fun σ => wt0 σ / bg l B wt0)

lemma eqLaw_prob (l : ℕ) {B : ℝ} (hB : 0 < B) : IsProbabilityMeasure (eqLaw l B) := by
  let _ := baseLaw_prob l hB
  refine ⟨?_⟩
  rw [eqLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (eqDensity l B) (baseLaw l B) :=
    intBdd _ (eqDensity_meas l B) (C := (2 : ℝ) ^ (V l) / bg l B wt0) fun w => by
      rw [abs_of_pos (eqDensity_pos l hB w)]
      exact div_le_div_of_nonneg_right (wt0_le_two_pow_V _) (bg_wt0_pos l hB.le).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun w => (eqDensity_pos l hB w).le)]
  have hval : (∫ w, eqDensity l B w ∂baseLaw l B) = 1 := by
    unfold eqDensity
    rw [integral_div, baseLaw, baseLawIoc_perm_avg l hB wt0, sub_zero,
      div_self (bg_wt0_pos l hB.le).ne']
  rw [hval, ENNReal.ofReal_one]

lemma integral_eqLaw (l : ℕ) {B : ℝ} (hB : 0 < B) (f : Z l → ℝ) :
    (∫ w, f w ∂eqLaw l B) = (∫ w, wt0 (perm l w) * f w ∂baseLaw l B) / bg l B wt0 := by
  rw [eqLaw, integral_withDensity_eq_integral_toReal_smul
    ((eqDensity_meas l B).ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have heq : (fun w : Z l => (ENNReal.ofReal (eqDensity l B w)).toReal • f w) =
      fun w => (wt0 (perm l w) * f w) / bg l B wt0 := by
    funext w
    rw [smul_eq_mul, ENNReal.toReal_ofReal (eqDensity_pos l hB w).le, eqDensity, div_mul_eq_mul_div]
  rw [heq, integral_div]

lemma integrable_eqLaw_iff (l : ℕ) {B : ℝ} (hB : 0 < B) {f : Z l → ℝ} :
    Integrable f (eqLaw l B) ↔ Integrable f (baseLaw l B) := by
  have hbg := bg_wt0_pos l hB.le
  let d : Z l → ℝ≥0 := fun w => (eqDensity l B w).toNNReal
  have hd_meas : Measurable d := (eqDensity_meas l B).real_toNNReal
  have hd_eq : (fun w : Z l => ENNReal.ofReal (eqDensity l B w)) = fun w => (d w : ℝ≥0∞) := by
    funext w; rfl
  rw [eqLaw, hd_eq, integrable_withDensity_iff_integrable_smul₀ hd_meas.aemeasurable]
  have hrew : (fun w : Z l => d w • f w) = fun w => eqDensity l B w * f w := by
    funext w
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (eqDensity_pos l hB w).le]
  rw [hrew]
  constructor
  · intro h
    have hsm : AEStronglyMeasurable f (baseLaw l B) := by
      have hdiv : AEStronglyMeasurable (fun w => (eqDensity l B w)⁻¹ * (eqDensity l B w * f w))
          (baseLaw l B) :=
        ((eqDensity_meas l B).inv.aestronglyMeasurable).mul h.aestronglyMeasurable
      refine hdiv.congr (ae_of_all _ fun w => ?_)
      dsimp only
      rw [← mul_assoc, inv_mul_cancel₀ (eqDensity_pos l hB w).ne', one_mul]
    refine (h.norm.const_mul (bg l B wt0)).mono' hsm (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (eqDensity_pos l hB w), eqDensity,
      ← mul_assoc, mul_div_cancel₀ _ hbg.ne']
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_wt0 _)
  · intro h
    refine (h.norm.const_mul ((2 : ℝ) ^ (V l) / bg l B wt0)).mono'
      ((eqDensity_meas l B).aestronglyMeasurable.mul h.aestronglyMeasurable) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (eqDensity_pos l hB w)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (wt0_le_two_pow_V _) hbg.le) (abs_nonneg _)

lemma eqLaw_valid (l : ℕ) {B : ℝ} (hB : 0 < B) : ∀ᵐ w ∂eqLaw l B, valid w :=
  (withDensity_absolutelyContinuous _ _).ae_le (baseLawIoc_valid l hB)

lemma start_eq_integral_eqLaw (β : ℕ → ℝ) (l : ℕ) (hB : 0 < β l)
    (f : Z l → ℝ) (hf : Measurable f) (hbound : ∃ C : ℝ, ∀ w, |f w| ≤ C) :
    start β l f = ∫ w, f w ∂eqLaw l (β l) := by
  obtain ⟨C, hC⟩ := hbound
  rw [integral_eqLaw l hB f]
  have hm : Measurable (fun w : Z l => wt0 (perm l w) * f w) :=
    (permAnyMeas wt0).mul hf
  have hbd : ∃ C' : ℝ, ∀ w : Z l, |wt0 (perm l w) * f w| ≤ C' := by
    refine ⟨(2 : ℝ) ^ (V l) * max C 0, fun w => ?_⟩
    rw [abs_mul, abs_of_pos (wt0_pos _)]
    exact mul_le_mul (wt0_le_two_pow_V _) ((hC w).trans (le_max_left _ _))
      (abs_nonneg _) (by positivity)
  rw [baseLaw, baseLawIoc_avg_eq l hB _ hm hbd]
  unfold start bg
  have hexp : Real.exp (-3 * (V l : ℝ) * (β l - 0) / 2) = Real.exp (-3 * (V l : ℝ) * β l / 2) := by
    ring_nf
  rw [hexp, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  have hwt : ∀ w : Z l, wt 0 (perm l w) = wt0 (perm l w) := fun w => wt_zero_eq_wt0 _
  have hwt_fn : wt (l := l) 0 = wt0 := funext fun σ => wt_zero_eq_wt0 σ
  simp_rw [hwt, hwt_fn]
  rfl

lemma integral_eqLaw_perm (l : ℕ) {B : ℝ} (hB : 0 < B) (f : Equiv.Perm (X l) → ℝ) :
    (∫ w, f (perm l w) ∂eqLaw l B) = av0 l B f := by
  rw [integral_eqLaw l hB, baseLaw, baseLawIoc_perm_avg l hB (fun σ => wt0 σ * f σ), sub_zero]
  rfl

lemma integral_eqLaw_perm_conj (l : ℕ) {B : ℝ} (hB : 0 < B) (f : Equiv.Perm (X l) → ℝ)
    (hconj : ∀ γ σ : Equiv.Perm (X l), f (γ * σ * γ⁻¹) = f σ) :
    (∫ w, f (perm l w) ∂eqLaw l B) = ∑ σ : Equiv.Perm (X l), Ferro_conj l B σ * f σ := by
  rw [integral_eqLaw_perm l hB f, Ferro_conj_avg_eq l f hconj]

/-! ### Poisson superposition on disjoint intervals -/

lemma measure_finset_sum_apply {A : Type} [MeasurableSpace A] {ι : Type*}
    (t : Finset ι) (μ : ι → Measure A) (s : Set A) :
    (∑ i ∈ t, μ i) s = ∑ i ∈ t, μ i s := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]

lemma integrable_finset_sum_meas {A : Type} [MeasurableSpace A] {ι : Type*}
    (t : Finset ι) (μ : ι → Measure A) (f : A → ℝ) (hf : ∀ i ∈ t, Integrable f (μ i)) :
    Integrable f (∑ i ∈ t, μ i) := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.sum_cons]
    exact (hf a (by simp)).add_measure (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

lemma integral_finset_sum_meas {A : Type} [MeasurableSpace A] {ι : Type*}
    (t : Finset ι) (μ : ι → Measure A) (f : A → ℝ) (hf : ∀ i ∈ t, Integrable f (μ i)) :
    (∫ x, f x ∂(∑ i ∈ t, μ i)) = ∑ i ∈ t, ∫ x, f x ∂(μ i) := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have hsum : Integrable f (∑ i ∈ t, μ i) :=
      integrable_finset_sum_meas t μ f fun i hi => hf i (Finset.mem_cons_of_mem hi)
    rw [integral_add_measure (hf a (by simp)) hsum, ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))]

lemma pi_add_measure {A : Type} [MeasurableSpace A] (ν₁ ν₂ : Measure A)
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] (n : ℕ) :
    Measure.pi (fun _ : Fin n => ν₁ + ν₂) =
      ∑ c : Fin n → Bool, Measure.pi (fun i => if c i then ν₁ else ν₂) := by
  apply Measure.pi_eq
  intro s _
  rw [measure_finset_sum_apply]
  have hpi (c : Fin n → Bool) :
      (Measure.pi (fun i : Fin n => if c i then ν₁ else ν₂)) (Set.univ.pi s) =
      ∏ i : Fin n, (if c i then ν₁ else ν₂) (s i) := by
    have : ∀ i : Fin n, SigmaFinite (if c i then ν₁ else ν₂) := by
      intro i
      cases c i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance
    exact Measure.pi_pi _ _
  simp_rw [hpi, add_apply]
  rw [Fintype.prod_add (fun i => ν₁ (s i)) (fun i => ν₂ (s i))]
  let eB : Finset (Fin n) ≃ (Fin n → Bool) :=
    { toFun := fun S i => decide (i ∈ S)
      invFun := fun c => Finset.univ.filter (fun i => c i = true)
      left_inv := fun S => by ext i; simp
      right_inv := fun c => by funext i; cases h : c i <;> simp [h] }
  symm
  refine Finset.sum_equiv eB (by simp) fun S _ => ?_
  dsimp only [eB, Equiv.coe_fn_mk]
  have h1 : (∏ i : Fin n, if (decide (i ∈ S)) then ν₁ (s i) else ν₂ (s i)) =
      (∏ i ∈ S, ν₁ (s i)) * ∏ i ∈ Sᶜ, ν₂ (s i) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ S)]
    congr 1
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.prod_congr rfl fun i hi => by simp [hi]
    · have hcompl : Finset.univ.filter (fun i : Fin n => i ∉ S) = Sᶜ := by ext i; simp
      rw [hcompl]
      exact Finset.prod_congr rfl fun i hi => by
        have hni : i ∉ S := Finset.mem_compl.mp hi
        simp [hni]
  rw [← h1]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [hi]

lemma pi_smul_bool {A : Type} [MeasurableSpace A] (μ₁ μ₂ : Measure A)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {p q : ℝ≥0∞}
    (hp : p ≠ ⊤) (hq : q ≠ ⊤) {n : ℕ} (c : Fin n → Bool) :
    Measure.pi (fun i : Fin n => if c i then p • μ₁ else q • μ₂) =
      (p ^ (Finset.univ.filter (fun i => c i = true)).card *
       q ^ (Finset.univ.filter (fun i => c i = false)).card) •
        Measure.pi (fun i : Fin n => if c i then μ₁ else μ₂) := by
  have hsf : ∀ i : Fin n, SigmaFinite (if c i then p • μ₁ else q • μ₂) := by
    intro i
    cases c i <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have : IsFiniteMeasure (q • μ₂) := ⟨by rw [smul_apply, measure_univ, smul_eq_mul, mul_one]; exact lt_top_iff_ne_top.mpr hq⟩
      infer_instance
    · have : IsFiniteMeasure (p • μ₁) := ⟨by rw [smul_apply, measure_univ, smul_eq_mul, mul_one]; exact lt_top_iff_ne_top.mpr hp⟩
      infer_instance
  apply Measure.pi_eq
  intro s _
  rw [smul_apply, smul_eq_mul, Measure.pi_pi]
  have hsplit : (∏ i : Fin n, (if c i then p • μ₁ else q • μ₂) (s i)) =
      (∏ i : Fin n, (if c i then p else q)) *
      ∏ i : Fin n, (if c i then μ₁ else μ₂) (s i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases c i <;> simp
  rw [hsplit]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => c i = true)]
  congr 1
  · rw [← Finset.prod_const p]
    exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
  · have hnf : Finset.univ.filter (fun i : Fin n => ¬ c i = true) =
        Finset.univ.filter (fun i : Fin n => c i = false) := by
      ext i; simp
    rw [hnf, ← Finset.prod_const q]
    exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]

lemma markIoc_split_measure (l : ℕ) {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    markIoc l a c =
      ENNReal.ofReal (rateIoc l a b / rateIoc l a c) • markIoc l a b +
      ENNReal.ofReal (rateIoc l b c / rateIoc l a c) • markIoc l b c := by
  have hac : a < c := hab.trans hbc
  have hvol_ab := volIoc_pos l hab
  have hvol_bc := volIoc_pos l hbc
  have hvol_ac := volIoc_pos l hac
  have hrate_ac := rateIoc_pos l hac
  rw [markIoc_raw l hac, markIoc_raw l hab, markIoc_raw l hbc, smul_smul, smul_smul]
  have hc1 : ENNReal.ofReal (rateIoc l a b / rateIoc l a c) * (ENNReal.ofReal (volIoc l a b))⁻¹ =
      (ENNReal.ofReal (volIoc l a c))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hvol_ab, ← ENNReal.ofReal_inv_of_pos hvol_ac,
      ← ENNReal.ofReal_mul (div_nonneg (rateIoc_pos l hab).le hrate_ac.le)]
    congr 1
    unfold rateIoc
    field_simp [hvol_ab.ne', hvol_ac.ne']
  have hc2 : ENNReal.ofReal (rateIoc l b c / rateIoc l a c) * (ENNReal.ofReal (volIoc l b c))⁻¹ =
      (ENNReal.ofReal (volIoc l a c))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hvol_bc, ← ENNReal.ofReal_inv_of_pos hvol_ac,
      ← ENNReal.ofReal_mul (div_nonneg (rateIoc_pos l hbc).le hrate_ac.le)]
    congr 1
    unfold rateIoc
    field_simp [hvol_bc.ne', hvol_ac.ne']
  rw [hc1, hc2, ← smul_add]
  congr 1
  have hunion : Set.Ioc a c = Set.Ioc a b ∪ Set.Ioc b c := (Set.Ioc_union_Ioc_eq_Ioc hab.le hbc.le).symm
  have hdisj : Disjoint (Set.Ioc a b) (Set.Ioc b c) :=
    Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1.2 h2.1
  rw [hunion, Measure.restrict_union hdisj measurableSet_Ioc]
  refine Measure.prod_eq fun s t _ _ => ?_
  rw [add_apply, Measure.prod_prod, Measure.prod_prod, add_apply, mul_add]

lemma ofFn_perm_append {A : Type} {n k m : ℕ} (e : Fin k ⊕ Fin m ≃ Fin n)
    (v₁ : Fin k → A) (v₂ : Fin m → A) :
    (List.ofFn (fun i : Fin n => Sum.elim v₁ v₂ (e.symm i))).Perm
      (List.ofFn v₁ ++ List.ofFn v₂) := by
  have h1 : List.ofFn (fun i : Fin n => Sum.elim v₁ v₂ (e.symm i)) =
      (List.finRange n).map (fun i => Sum.elim v₁ v₂ (e.symm i)) := List.ofFn_eq_map
  have h2 : List.ofFn v₁ ++ List.ofFn v₂ =
      ((List.finRange k).map Sum.inl ++ (List.finRange m).map Sum.inr).map (Sum.elim v₁ v₂) := by
    rw [List.map_append, List.map_map, List.map_map, ← List.ofFn_eq_map, ← List.ofFn_eq_map]
    rfl
  rw [h1, h2]
  have hmap : (List.finRange n).map (fun i => Sum.elim v₁ v₂ (e.symm i)) =
      ((List.finRange n).map e.symm).map (Sum.elim v₁ v₂) := by
    rw [List.map_map]; rfl
  rw [hmap]
  refine List.Perm.map _ ?_
  refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr ?_
  · exact (List.nodup_finRange n).map e.symm.injective
  · rw [List.nodup_append]
    refine ⟨(List.nodup_finRange k).map Sum.inl_injective,
      (List.nodup_finRange m).map Sum.inr_injective, ?_⟩
    intro x hx y hy
    simp only [List.mem_map] at hx hy
    rcases hx with ⟨a, _, rfl⟩
    rcases hy with ⟨b, _, rfl⟩
    simp
  · intro x
    simp only [List.mem_map, List.mem_finRange, true_and, List.mem_append]
    constructor
    · intro _
      cases x with
      | inl a => left; exact ⟨a, rfl⟩
      | inr b => right; exact ⟨b, rfl⟩
    · intro _
      exact ⟨e x, e.symm_apply_apply x⟩

lemma poisson_singleton_ne_zero {D : ℝ} (hD : 0 < D) (n : ℕ) :
    poissonMeasure D.toNNReal {n} ≠ 0 := by
  rw [poissonMeasure_singleton]
  have hr : (0 : ℝ) < (D.toNNReal : ℝ) := by simpa [Real.coe_toNNReal _ hD.le] using hD
  exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)

lemma ae_of_smul_ne_zero {A : Type} [MeasurableSpace A] {μ : Measure A} {c : ℝ≥0∞}
    (hc : c ≠ 0) {p : A → Prop} (h : ∀ᵐ x ∂(c • μ), p x) : ∀ᵐ x ∂μ, p x := by
  rw [ae_iff] at h ⊢
  rw [smul_apply, smul_eq_mul, mul_eq_zero] at h
  exact h.resolve_left hc

lemma integral_pi_bool_split (l : ℕ) {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (f : Z l → ℝ) (hf : Measurable f) (hbound : ∃ C : ℝ, ∀ w, |f w| ≤ C)
    (hperm : ∀ u v : Z l, u.Perm v → valid u → f u = f v)
    (n : ℕ) (s : Fin n → Bool) :
    let k := (Finset.univ.filter (fun i : Fin n => s i = true)).card
    (∫ v : Fin n → E l × ℝ, f (List.ofFn v)
      ∂Measure.pi (fun i => if s i then markIoc l a b else markIoc l b c)) =
    ∫ v₁ : Fin k → E l × ℝ, ∫ v₂ : Fin (n - k) → E l × ℝ,
      f (List.ofFn v₁ ++ List.ofFn v₂)
      ∂Measure.pi (fun _ : Fin (n - k) => markIoc l b c)
      ∂Measure.pi (fun _ : Fin k => markIoc l a b) := by
  intro k
  obtain ⟨C, hC⟩ := hbound
  let _ := markIoc_prob l hab
  let _ := markIoc_prob l hbc
  let S := Finset.univ.filter (fun i : Fin n => s i = true)
  let Sc := Finset.univ.filter (fun i : Fin n => s i = false)
  have hdisj : Disjoint S Sc := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp_all
  have hunion : S ∪ Sc = Finset.univ := by
    ext i; simp only [S, Sc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases s i <;> simp
  have hcardSc : Sc.card = n - k := by
    have ht := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at ht
    have hk : S.card = k := rfl
    omega
  let e1 : Fin k ≃ S := S.equivFin.symm
  let e2 : Fin (n - k) ≃ Sc := (Fin.castOrderIso hcardSc.symm).toEquiv.trans Sc.equivFin.symm
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    { toFun := Sum.elim (fun i => (e1 i).1) (fun j => (e2 j).1)
      invFun := fun i =>
        if hi : i ∈ S then Sum.inl (e1.symm ⟨i, hi⟩)
        else Sum.inr (e2.symm ⟨i, by
          have := Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ i)
          exact this.resolve_left hi⟩)
      left_inv := fun x => by
        cases x with
        | inl i => simp [(e1 i).2]
        | inr j =>
          have hj : (e2 j).1 ∉ S := Finset.disjoint_right.mp hdisj (e2 j).2
          simp [hj]
      right_inv := fun i => by
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi] }
  let μs : Fin n → Measure (E l × ℝ) := fun i => if s i then markIoc l a b else markIoc l b c
  have hμs_prob : ∀ i : Fin n, IsProbabilityMeasure (μs i) := by
    intro i; dsimp only [μs]; cases s i <;> infer_instance
  let Φ : ((Fin k → E l × ℝ) × (Fin (n - k) → E l × ℝ)) ≃ᵐ (Fin n → E l × ℝ) :=
    { toFun := fun p i => Sum.elim p.1 p.2 (e.symm i)
      invFun := fun v => (fun i => v (e (Sum.inl i)), fun j => v (e (Sum.inr j)))
      left_inv := fun ⟨p₁, p₂⟩ => by
        apply Prod.ext <;> funext i <;> simp
      right_inv := fun v => by
        funext i
        dsimp only
        cases h : e.symm i with
        | inl j => simp [show e (Sum.inl j) = i by rw [← h, e.apply_symm_apply]]
        | inr j => simp [show e (Sum.inr j) = i by rw [← h, e.apply_symm_apply]]
      measurable_toFun := by
        refine Measurable.of_eval fun i => ?_
        cases h : e.symm i with
        | inl j =>
          have heq : (fun p : (Fin k → E l × ℝ) × (Fin (n - k) → E l × ℝ) =>
              Sum.elim p.1 p.2 (e.symm i)) = (fun f : Fin k → E l × ℝ => f j) ∘ Prod.fst := by
            funext p; rw [h]; rfl
          simpa only [Equiv.coe_fn_mk, heq] using (measurable_pi_apply j).comp measurable_fst
        | inr j =>
          have heq : (fun p : (Fin k → E l × ℝ) × (Fin (n - k) → E l × ℝ) =>
              Sum.elim p.1 p.2 (e.symm i)) = (fun f : Fin (n - k) → E l × ℝ => f j) ∘ Prod.snd := by
            funext p; rw [h]; rfl
          simpa only [Equiv.coe_fn_mk, heq] using (measurable_pi_apply j).comp measurable_snd
      measurable_invFun :=
        (Measurable.of_eval fun i => measurable_pi_apply (e (Sum.inl i))).prodMk
          (Measurable.of_eval fun j => measurable_pi_apply (e (Sum.inr j))) }
  have hmp : MeasurePreserving Φ
      ((Measure.pi (fun _ : Fin k => markIoc l a b)).prod
        (Measure.pi (fun _ : Fin (n - k) => markIoc l b c)))
      (Measure.pi μs) := by
    refine ⟨Φ.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun t ht => ?_
    rw [Measure.map_apply Φ.measurable (MeasurableSet.univ_pi ht)]
    have hpre : Φ ⁻¹' Set.univ.pi t =
        (Set.univ.pi (fun i : Fin k => t (e (Sum.inl i)))) ×ˢ
        (Set.univ.pi (fun j : Fin (n - k) => t (e (Sum.inr j)))) := by
      ext ⟨p₁, p₂⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Φ, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk]
      constructor
      · intro h
        refine ⟨fun i => ?_, fun j => ?_⟩
        · simpa using h (e (Sum.inl i))
        · simpa using h (e (Sum.inr j))
      · rintro ⟨h1, h2⟩ i
        cases hi : e.symm i with
        | inl j => simpa [show e (Sum.inl j) = i by rw [← hi, e.apply_symm_apply]] using h1 j
        | inr j => simpa [show e (Sum.inr j) = i by rw [← hi, e.apply_symm_apply]] using h2 j
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    have hprod_sum : (∏ i : Fin n, μs i (t i)) =
        ∏ x : Fin k ⊕ Fin (n - k), μs (e x) (t (e x)) :=
      (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
    rw [hprod_sum, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hsi : s (e (Sum.inl i)) = true := (Finset.mem_filter.mp (e1 i).2).2
      simp [μs, hsi]
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hsj : s (e (Sum.inr j)) = false := (Finset.mem_filter.mp (e2 j).2).2
      simp [μs, hsj]
  rw [← hmp.integral_comp' (fun v => f (List.ofFn v))]
  have hae : ∀ᵐ p ∂((Measure.pi (fun _ : Fin k => markIoc l a b)).prod
      (Measure.pi (fun _ : Fin (n - k) => markIoc l b c))),
      valid (List.ofFn p.1 ++ List.ofFn p.2) := by
    have hv1 : ∀ᵐ v₁ ∂Measure.pi (fun _ : Fin k => markIoc l a b),
        valid (List.ofFn v₁) ∧ ∀ x ∈ List.ofFn v₁, a < x.2 ∧ x.2 < b := by
      have hval := baseLawIoc_valid l hab
      have hmem := baseLawIoc_mem_Ioo l hab
      rw [baseLawIoc, lawSum, Measure.ae_sum_iff] at hval hmem
      have hk_ne := poisson_singleton_ne_zero (rateIoc_pos l hab) k
      have hvalk := ae_of_smul_ne_zero hk_ne (hval k)
      have hmemk := ae_of_smul_ne_zero hk_ne (hmem k)
      rw [iid, ae_map_iff ofFnMeas.aemeasurable (validMeas l)] at hvalk
      rw [iid, ae_map_iff ofFnMeas.aemeasurable (memIooMeas l a b)] at hmemk
      exact hvalk.and hmemk
    have hv2 : ∀ᵐ v₂ ∂Measure.pi (fun _ : Fin (n - k) => markIoc l b c),
        valid (List.ofFn v₂) ∧ ∀ x ∈ List.ofFn v₂, b < x.2 ∧ x.2 < c := by
      have hval := baseLawIoc_valid l hbc
      have hmem := baseLawIoc_mem_Ioo l hbc
      rw [baseLawIoc, lawSum, Measure.ae_sum_iff] at hval hmem
      have hm_ne := poisson_singleton_ne_zero (rateIoc_pos l hbc) (n - k)
      have hvalm := ae_of_smul_ne_zero hm_ne (hval (n - k))
      have hmemm := ae_of_smul_ne_zero hm_ne (hmem (n - k))
      rw [iid, ae_map_iff ofFnMeas.aemeasurable (validMeas l)] at hvalm
      rw [iid, ae_map_iff ofFnMeas.aemeasurable (memIooMeas l b c)] at hmemm
      exact hvalm.and hmemm
    have hprod1 := (Measure.quasiMeasurePreserving_fst
      (μ := Measure.pi (fun _ : Fin k => markIoc l a b))
      (ν := Measure.pi (fun _ : Fin (n - k) => markIoc l b c))).ae hv1
    have hprod2 := (Measure.quasiMeasurePreserving_snd
      (μ := Measure.pi (fun _ : Fin k => markIoc l a b))
      (ν := Measure.pi (fun _ : Fin (n - k) => markIoc l b c))).ae hv2
    filter_upwards [hprod1, hprod2] with p ⟨h1v, h1m⟩ ⟨h2v, h2m⟩
    unfold valid
    rw [List.map_append, List.nodup_append]
    refine ⟨h1v, h2v, fun x hx y hy => ?_⟩
    obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hx
    obtain ⟨c2, hc2, rfl⟩ := List.mem_map.mp hy
    linarith [(h1m c1 hc1).2, (h2m c2 hc2).1]
  have hcongr : (fun p : (Fin k → E l × ℝ) × (Fin (n - k) → E l × ℝ) => f (List.ofFn (Φ p))) =ᵐ[
      (Measure.pi (fun _ : Fin k => markIoc l a b)).prod
        (Measure.pi (fun _ : Fin (n - k) => markIoc l b c))]
      (fun p => f (List.ofFn p.1 ++ List.ofFn p.2)) := by
    filter_upwards [hae] with p hp
    have hpp := ofFn_perm_append e p.1 p.2
    exact hperm _ _ hpp ((valid_perm_iff hpp).mpr hp)
  rw [integral_congr_ae hcongr]
  have hi : Integrable (fun p : (Fin k → E l × ℝ) × (Fin (n - k) → E l × ℝ) =>
      f (List.ofFn p.1 ++ List.ofFn p.2))
      ((Measure.pi (fun _ : Fin k => markIoc l a b)).prod
        (Measure.pi (fun _ : Fin (n - k) => markIoc l b c))) :=
    intBdd _ (hf.comp (appendMeas.comp ((ofFnMeas.comp measurable_fst).prodMk
      (ofFnMeas.comp measurable_snd)))) (fun _ => hC _)
  exact integral_prod _ hi

lemma baseLawIoc_split (l : ℕ) {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (f : Z l → ℝ) (hf : Measurable f) (hbound : ∃ C : ℝ, ∀ w, |f w| ≤ C)
    (hperm : ∀ u v : Z l, u.Perm v → valid u → f u = f v) :
    (∫ w, f w ∂baseLawIoc l a c) =
      ∫ w₁, ∫ w₂, f (w₁ ++ w₂) ∂baseLawIoc l b c ∂baseLawIoc l a b := by
  obtain ⟨C, hC⟩ := hbound
  have hC0 : 0 ≤ C := (abs_nonneg (f [])).trans (hC [])
  have hac : a < c := hab.trans hbc
  let _ := markIoc_prob l hab
  let _ := markIoc_prob l hbc
  let _ := markIoc_prob l hac
  let _ := baseLawIoc_prob l hab
  let _ := baseLawIoc_prob l hbc
  let _ := baseLawIoc_prob l hac
  let D₁ := rateIoc l a b
  let D₂ := rateIoc l b c
  let D := rateIoc l a c
  have hD₁ : 0 < D₁ := rateIoc_pos l hab
  have hD₂ : 0 < D₂ := rateIoc_pos l hbc
  have hD : 0 < D := rateIoc_pos l hac
  let _ := lawProb (markIoc l a b) D₁
  let _ := lawProb (markIoc l b c) D₂
  let _ := lawProb (markIoc l a c) D
  have hDsum : D₁ + D₂ = D := by
    dsimp only [D₁, D₂, D]; unfold rateIoc volIoc; ring
  let I (k m : ℕ) : ℝ :=
    ∫ v₁ : Fin k → E l × ℝ, ∫ v₂ : Fin m → E l × ℝ,
      f (List.ofFn v₁ ++ List.ofFn v₂)
      ∂Measure.pi (fun _ : Fin m => markIoc l b c)
      ∂Measure.pi (fun _ : Fin k => markIoc l a b)
  have hI_bdd (k m : ℕ) : |I k m| ≤ C := by
    have hm2 (v₁ : Fin k → E l × ℝ) :
        Measurable (fun v₂ : Fin m → E l × ℝ => f (List.ofFn v₁ ++ List.ofFn v₂)) :=
      hf.comp (appendMeas.comp (measurable_const.prodMk ofFnMeas))
    have hinner (v₁ : Fin k → E l × ℝ) :
        |∫ v₂ : Fin m → E l × ℝ, f (List.ofFn v₁ ++ List.ofFn v₂)
          ∂Measure.pi (fun _ : Fin m => markIoc l b c)| ≤ C := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      simpa using integral_mono (intBdd (Measure.pi (fun _ : Fin m => markIoc l b c)) (hm2 v₁)
        (fun _ => hC _)).norm (integrable_const C) (fun v₂ => (Real.norm_eq_abs _).le.trans (hC _))
    have hm1 : Measurable (fun v₁ : Fin k → E l × ℝ =>
        ∫ v₂ : Fin m → E l × ℝ, f (List.ofFn v₁ ++ List.ofFn v₂)
          ∂Measure.pi (fun _ : Fin m => markIoc l b c)) :=
      (hf.comp (appendMeas.comp ((ofFnMeas.comp measurable_fst).prodMk
        (ofFnMeas.comp measurable_snd)))).stronglyMeasurable.integral_prod_right'.measurable
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa using integral_mono (intBdd (Measure.pi (fun _ : Fin k => markIoc l a b)) hm1 hinner).norm
      (integrable_const C) (fun v₁ => (Real.norm_eq_abs _).le.trans (hinner v₁))
  have hlhs_term : ∀ n : ℕ,
      Real.exp (-D) * (D ^ n / (n.factorial : ℝ) *
        ∫ v : Fin n → E l × ℝ, f (List.ofFn v) ∂Measure.pi (fun _ : Fin n => markIoc l a c)) =
      ∑ k ∈ Finset.range (n + 1),
        (Real.exp (-D₁) * D₁ ^ k / (k.factorial : ℝ)) *
        (Real.exp (-D₂) * D₂ ^ (n - k) / ((n - k).factorial : ℝ)) * I k (n - k) := by
    intro n
    let p : ℝ≥0∞ := ENNReal.ofReal (D₁ / D)
    let q : ℝ≥0∞ := ENNReal.ofReal (D₂ / D)
    have hp_fin : IsFiniteMeasure (p • markIoc l a b) := ⟨by simp [p]⟩
    have hq_fin : IsFiniteMeasure (q • markIoc l b c) := ⟨by simp [q]⟩
    have hpi : Measure.pi (fun _ : Fin n => markIoc l a c) =
        ∑ s : Fin n → Bool,
          (p ^ (Finset.univ.filter (fun i => s i = true)).card *
           q ^ (Finset.univ.filter (fun i => s i = false)).card) •
            Measure.pi (fun i => if s i then markIoc l a b else markIoc l b c) := by
      rw [markIoc_split_measure l hab hbc, pi_add_measure]
      refine Finset.sum_congr rfl fun s _ => ?_
      exact pi_smul_bool (markIoc l a b) (markIoc l b c) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top s
    have hint_s (s : Fin n → Bool) :
        Integrable (fun v : Fin n → E l × ℝ => f (List.ofFn v))
          ((p ^ (Finset.univ.filter (fun i => s i = true)).card *
            q ^ (Finset.univ.filter (fun i => s i = false)).card) •
            Measure.pi (fun i => if s i then markIoc l a b else markIoc l b c)) := by
      have hfin : IsFiniteMeasure
          ((p ^ (Finset.univ.filter (fun i => s i = true)).card *
            q ^ (Finset.univ.filter (fun i => s i = false)).card) •
            Measure.pi (fun i => if s i then markIoc l a b else markIoc l b c)) := by
        have hpi_prob : IsProbabilityMeasure
            (Measure.pi (fun i : Fin n => if s i then markIoc l a b else markIoc l b c)) := by
          have : ∀ i : Fin n, IsProbabilityMeasure (if s i then markIoc l a b else markIoc l b c) := by
            intro i; cases s i <;> infer_instance
          infer_instance
        refine ⟨?_⟩
        rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
        exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
          (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
      exact intBdd _ (hf.comp ofFnMeas) (fun _ => hC _)
    rw [hpi, integral_finset_sum_meas Finset.univ _ _ (fun s _ => hint_s s)]
    have hterm_s : ∀ s : Fin n → Bool,
        (∫ v : Fin n → E l × ℝ, f (List.ofFn v)
          ∂((p ^ (Finset.univ.filter (fun i => s i = true)).card *
             q ^ (Finset.univ.filter (fun i => s i = false)).card) •
            Measure.pi (fun i => if s i then markIoc l a b else markIoc l b c))) =
        (D₁ / D) ^ (Finset.univ.filter (fun i => s i = true)).card *
        (D₂ / D) ^ (n - (Finset.univ.filter (fun i => s i = true)).card) *
        I (Finset.univ.filter (fun i => s i = true)).card
          (n - (Finset.univ.filter (fun i => s i = true)).card) := by
      intro s
      have hcard_f : (Finset.univ.filter (fun i : Fin n => s i = false)).card =
          n - (Finset.univ.filter (fun i : Fin n => s i = true)).card := by
        have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => s i = true))
            (Finset.univ.filter (fun i : Fin n => s i = false)) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp_all
        have hunion : Finset.univ.filter (fun i : Fin n => s i = true) ∪
            Finset.univ.filter (fun i : Fin n => s i = false) = Finset.univ := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          cases s i <;> simp
        have ht := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin] at ht
        omega
      rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal (div_nonneg hD₁.le hD.le),
        ENNReal.toReal_ofReal (div_nonneg hD₂.le hD.le), hcard_f,
        integral_pi_bool_split l hab hbc f hf ⟨C, hC⟩ hperm n s]
    simp_rw [hterm_s]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1))
      (g := fun s : Fin n → Bool => (Finset.univ.filter (fun i => s i = true)).card)
      (fun s _ => Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.card_filter_le _ _).trans_eq (by simp))))]
    have hfib : ∀ k ∈ Finset.range (n + 1),
        (∑ s ∈ Finset.univ.filter (fun s : Fin n → Bool =>
            (Finset.univ.filter (fun i => s i = true)).card = k),
          (D₁ / D) ^ (Finset.univ.filter (fun i => s i = true)).card *
          (D₂ / D) ^ (n - (Finset.univ.filter (fun i => s i = true)).card) *
          I (Finset.univ.filter (fun i => s i = true)).card
            (n - (Finset.univ.filter (fun i => s i = true)).card)) =
        ((n.choose k : ℕ) : ℝ) * ((D₁ / D) ^ k * (D₂ / D) ^ (n - k) * I k (n - k)) := by
      intro k hk
      have hconst : ∀ s ∈ Finset.univ.filter (fun s : Fin n → Bool =>
            (Finset.univ.filter (fun i => s i = true)).card = k),
          (D₁ / D) ^ (Finset.univ.filter (fun i => s i = true)).card *
          (D₂ / D) ^ (n - (Finset.univ.filter (fun i => s i = true)).card) *
          I (Finset.univ.filter (fun i => s i = true)).card
            (n - (Finset.univ.filter (fun i => s i = true)).card) =
          (D₁ / D) ^ k * (D₂ / D) ^ (n - k) * I k (n - k) := fun s hs => by
        rw [(Finset.mem_filter.mp hs).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : (Finset.univ.filter (fun s : Fin n → Bool =>
          (Finset.univ.filter (fun i => s i = true)).card = k)).card = n.choose k := by
        have heq : Finset.univ.filter (fun s : Fin n → Bool =>
            (Finset.univ.filter (fun i => s i = true)).card = k) =
            (Finset.powersetCard k (Finset.univ : Finset (Fin n))).image
              (fun S => fun i : Fin n => decide (i ∈ S)) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_powersetCard, Finset.subset_univ]
          constructor
          · intro h
            refine ⟨Finset.univ.filter (fun i => s i = true), h, ?_⟩
            funext i; by_cases hi : s i = true <;> simp [hi]
          · rintro ⟨S, hSc, rfl⟩
            have : (Finset.univ.filter fun i : Fin n => decide (i ∈ S) = true) = S := by
              ext i; simp
            rw [this, hSc]
        rw [heq, Finset.card_image_of_injOn, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin]
        intro S₁ _ S₂ _ h
        ext i
        have hi := congrFun h i
        simpa using hi
      exact_mod_cast hcard
    rw [Finset.sum_congr rfl hfib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hDn : D ^ n = D ^ k * D ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
    have hexp : Real.exp (-D) = Real.exp (-D₁) * Real.exp (-D₂) := by
      rw [← Real.exp_add, ← hDsum]; ring_nf
    rw [div_pow, div_pow, hexp, hDn]
    have hf1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have hf2 : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    have hfn : (n.factorial : ℝ) ≠ 0 := by positivity
    have hDk : D ^ k ≠ 0 := pow_ne_zero k hD.ne'
    have hDmk : D ^ (n - k) ≠ 0 := pow_ne_zero (n - k) hD.ne'
    have hch' : (n.choose k : ℝ) / (n.factorial : ℝ) =
        1 / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
      rw [div_eq_div_iff hfn (mul_ne_zero hf1 hf2)]
      linarith
    calc Real.exp (-D₁) * Real.exp (-D₂) * (D ^ k * D ^ (n - k) / (n.factorial : ℝ) *
          ((n.choose k : ℝ) * (D₁ ^ k / D ^ k * (D₂ ^ (n - k) / D ^ (n - k)) * I k (n - k))))
        = Real.exp (-D₁) * Real.exp (-D₂) * (D ^ k * D ^ (n - k)) *
          ((n.choose k : ℝ) / (n.factorial : ℝ)) *
          (D₁ ^ k / D ^ k * (D₂ ^ (n - k) / D ^ (n - k))) * I k (n - k) := by ring
      _ = Real.exp (-D₁) * Real.exp (-D₂) * (D ^ k * D ^ (n - k)) *
          (1 / ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) *
          (D₁ ^ k / D ^ k * (D₂ ^ (n - k) / D ^ (n - k))) * I k (n - k) := by rw [hch']
      _ = (Real.exp (-D₁) * D₁ ^ k / (k.factorial : ℝ)) *
          (Real.exp (-D₂) * D₂ ^ (n - k) / ((n - k).factorial : ℝ)) * I k (n - k) := by
          field_simp [hDk, hDmk, hf1, hf2]
  let a_term (k m : ℕ) : ℝ :=
    (Real.exp (-D₁) * D₁ ^ k / (k.factorial : ℝ)) *
    (Real.exp (-D₂) * D₂ ^ m / (m.factorial : ℝ)) * I k m
  have hsum_prod : Summable (fun p : ℕ × ℕ => a_term p.1 p.2) := by
    have hmaj : Summable (fun p : ℕ × ℕ =>
        (Real.exp (-D₁) * D₁ ^ p.1 / (p.1.factorial : ℝ)) *
        (Real.exp (-D₂) * D₂ ^ p.2 / (p.2.factorial : ℝ)) * C) := by
      have h1 : Summable (fun k => Real.exp (-D₁) * D₁ ^ k / (k.factorial : ℝ)) :=
        (lawMassSeries hD₁).summable
      have h2 : Summable (fun m => Real.exp (-D₂) * D₂ ^ m / (m.factorial : ℝ)) :=
        (lawMassSeries hD₂).summable
      exact (h1.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity)).mul_right C
    refine Summable.of_norm_bounded hmaj fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hI_bdd p.1 p.2) (by positivity)
  have hlhs_sum : HasSum (fun n => ∑ k ∈ Finset.range (n + 1), a_term k (n - k))
      (∫ w, f w ∂baseLawIoc l a c) := by
    have h := lawHasSum (markIoc l a c) hD f hf (intBdd (law (markIoc l a c) D) hf hC)
    exact h.congr_fun fun n => (hlhs_term n).symm
  have hanti : (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), a_term k (n - k)) =
      ∑' k : ℕ, ∑' m : ℕ, a_term k m := by
    rw [← hsum_prod.tsum_prod]
    let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
      { toFun := fun ⟨n, k⟩ => (k.val, n - k.val)
        invFun := fun ⟨k, m⟩ => ⟨k + m, ⟨k, by omega⟩⟩
        left_inv := fun ⟨n, k⟩ => by
          dsimp only
          have hn : k.val + (n - k.val) = n := by omega
          exact Sigma.ext hn ((Fin.heq_ext_iff (congrArg (· + 1) hn)).mpr rfl)
        right_inv := fun ⟨k, m⟩ => by simp }
    have h1 := Equiv.tsum_eq e (fun p : ℕ × ℕ => a_term p.1 p.2)
    rw [← h1]
    have hs_sig : Summable (fun x : Σ n : ℕ, Fin (n + 1) => a_term (e x).1 (e x).2) :=
      (e.summable_iff).mpr hsum_prod
    rw [hs_sig.tsum_sigma]
    refine tsum_congr fun n => ?_
    rw [tsum_fintype]
    dsimp only [e, Equiv.coe_fn_mk]
    exact (Fin.sum_univ_eq_sum_range (fun k => a_term k (n - k)) (n + 1)).symm
  have hrhs_eq : (∫ w₁, ∫ w₂, f (w₁ ++ w₂) ∂baseLawIoc l b c ∂baseLawIoc l a b) =
      ∑' k : ℕ, ∑' m : ℕ, a_term k m := by
    let g (w₁ : Z l) : ℝ := ∫ w₂, f (w₁ ++ w₂) ∂baseLawIoc l b c
    have hg_meas : Measurable g :=
      (hf.comp appendMeas).stronglyMeasurable.integral_prod_right'.measurable
    have hg_bdd (w₁ : Z l) : |g w₁| ≤ C := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      simpa using integral_mono
        (intBdd (baseLawIoc l b c) (hf.comp (appendMeas.comp (measurable_const.prodMk measurable_id)))
          (fun _ => hC _)).norm
        (integrable_const C) (fun w₂ => (Real.norm_eq_abs _).le.trans (hC _))
    have houter := (lawHasSum (markIoc l a b) hD₁ g hg_meas
      (intBdd (law (markIoc l a b) D₁) hg_meas hg_bdd)).tsum_eq.symm
    change (∫ w₁, g w₁ ∂law (markIoc l a b) D₁) = _
    rw [houter]
    refine tsum_congr fun k => ?_
    have hinner_has (v₁ : Fin k → E l × ℝ) :
        HasSum (fun m : ℕ => Real.exp (-D₂) * (D₂ ^ m / (m.factorial : ℝ) *
          ∫ v₂ : Fin m → E l × ℝ, f (List.ofFn v₁ ++ List.ofFn v₂)
            ∂Measure.pi (fun _ : Fin m => markIoc l b c)))
          (g (List.ofFn v₁)) :=
      lawHasSum (markIoc l b c) hD₂ (fun w₂ => f (List.ofFn v₁ ++ w₂))
        (hf.comp (appendMeas.comp (measurable_const.prodMk measurable_id)))
        (intBdd (law (markIoc l b c) D₂)
          (hf.comp (appendMeas.comp (measurable_const.prodMk measurable_id))) (fun _ => hC _))
    have hswap : (∫ v₁ : Fin k → E l × ℝ, g (List.ofFn v₁)
          ∂Measure.pi (fun _ : Fin k => markIoc l a b)) =
        ∑' m : ℕ, Real.exp (-D₂) * (D₂ ^ m / (m.factorial : ℝ) * I k m) := by
      have hge : (fun v₁ : Fin k → E l × ℝ => g (List.ofFn v₁)) =
          fun v₁ => ∑' m : ℕ, Real.exp (-D₂) * (D₂ ^ m / (m.factorial : ℝ) *
            ∫ v₂ : Fin m → E l × ℝ, f (List.ofFn v₁ ++ List.ofFn v₂)
              ∂Measure.pi (fun _ : Fin m => markIoc l b c)) :=
        funext fun v₁ => (hinner_has v₁).tsum_eq.symm
      rw [hge, integral_tsum]
      · refine tsum_congr fun m => ?_
        rw [integral_const_mul, integral_const_mul]
      · intro m
        exact ((hf.comp (appendMeas.comp ((ofFnMeas.comp measurable_fst).prodMk
          (ofFnMeas.comp measurable_snd)))).stronglyMeasurable.integral_prod_right'.measurable.const_mul _).const_mul _ |>.aestronglyMeasurable
      · refine ne_of_lt ?_
        have hbd (m : ℕ) :
            ∫⁻ v₁ : Fin k → E l × ℝ,
              ‖Real.exp (-D₂) * (D₂ ^ m / (m.factorial : ℝ) *
                ∫ v₂ : Fin m → E l × ℝ, f (List.ofFn v₁ ++ List.ofFn v₂)
                  ∂Measure.pi (fun _ : Fin m => markIoc l b c))‖ₑ
              ∂Measure.pi (fun _ : Fin k => markIoc l a b) ≤
            ENNReal.ofReal (Real.exp (-D₂) * D₂ ^ m / (m.factorial : ℝ) * C) := by
          refine (lintegral_mono
            (g := fun _ => ENNReal.ofReal (Real.exp (-D₂) * D₂ ^ m / (m.factorial : ℝ) * C))
            fun v₁ => ?_).trans ?_
          · have h1 : |∫ v₂ : Fin m → E l × ℝ, f (List.ofFn v₁ ++ List.ofFn v₂)
                ∂Measure.pi (fun _ : Fin m => markIoc l b c)| ≤ C := by
              rw [← Real.norm_eq_abs]
              refine (norm_integral_le_integral_norm _).trans ?_
              simpa using integral_mono
                (intBdd (Measure.pi (fun _ : Fin m => markIoc l b c))
                  (hf.comp (appendMeas.comp (measurable_const.prodMk ofFnMeas)))
                  (fun _ => hC _)).norm
                (integrable_const C) (fun _ => (Real.norm_eq_abs _).le.trans (hC _))
            rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul,
              abs_of_pos (Real.exp_pos _), abs_of_nonneg (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            calc Real.exp (-D₂) * (D₂ ^ m / (m.factorial : ℝ) *
                    |∫ v₂ : Fin m → E l × ℝ, f (List.ofFn v₁ ++ List.ofFn v₂)
                      ∂Measure.pi (fun _ : Fin m => markIoc l b c)|)
                ≤ Real.exp (-D₂) * (D₂ ^ m / (m.factorial : ℝ) * C) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
                    (Real.exp_pos _).le
              _ = Real.exp (-D₂) * D₂ ^ m / (m.factorial : ℝ) * C := by ring
          · rw [lintegral_const, measure_univ, mul_one]
        refine lt_of_le_of_lt (tsum_le_tsum hbd) ?_
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
          ((lawMassSeries hD₂).summable.mul_right C)]
        exact ENNReal.ofReal_lt_top
    rw [hswap, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    dsimp only [a_term]
    ring
  rw [← hlhs_sum.tsum_eq, hanti, ← hrhs_eq]

lemma baseLaw_split3 (l : ℕ) {B b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (h12 : b₁ < b₂) (hb₂ : b₂ < B)
    (F : Z l → ℝ) (hF : Measurable F) (hFb : ∃ C : ℝ, ∀ w, |F w| ≤ C)
    (hFperm : ∀ u v : Z l, u.Perm v → valid u → F u = F v) :
    (∫ w, F w ∂baseLaw l B) =
      ∫ w₁, ∫ w₂, ∫ w₃, F (w₁ ++ w₂ ++ w₃)
        ∂baseLawIoc l b₂ B ∂baseLawIoc l b₁ b₂ ∂baseLawIoc l 0 b₁ := by
  obtain ⟨C, hC⟩ := hFb
  let _ := baseLawIoc_prob l hb₁
  let _ := baseLawIoc_prob l h12
  let _ := baseLawIoc_prob l hb₂
  let _ := baseLawIoc_prob l (h12.trans hb₂)
  rw [baseLaw, baseLawIoc_split l hb₁ (h12.trans hb₂) F hF ⟨C, hC⟩ hFperm]
  refine integral_congr_ae ?_
  filter_upwards [baseLawIoc_valid l hb₁, baseLawIoc_mem_Ioo l hb₁] with w₁ hw₁v hw₁m
  let g (u : Z l) : ℝ := if ∀ c ∈ u, b₁ < c.2 then F (w₁ ++ u) else 0
  have hS : MeasurableSet {u : Z l | ∀ c ∈ u, b₁ < c.2} := by
    apply listSetMeas.mpr; intro n; simp only [Set.mem_ofPred_eq]
    have : {v : Fin n → E l × ℝ | ∀ c ∈ List.ofFn v, b₁ < c.2} =
        ⋂ i : Fin n, {v : Fin n → E l × ℝ | b₁ < (v i).2} := by
      ext v; simp [List.mem_ofFn]
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i).snd
  have hg_meas : Measurable g :=
    Measurable.ite hS (hF.comp (appendMeas.comp (measurable_const.prodMk measurable_id)))
      measurable_const
  have hg_bdd : ∃ C' : ℝ, ∀ u : Z l, |g u| ≤ C' := by
    refine ⟨max C 0, fun u => ?_⟩
    dsimp only [g]; split_ifs
    · exact (hC _).trans (le_max_left _ _)
    · simp
  have hg_perm : ∀ u v : Z l, u.Perm v → valid u → g u = g v := by
    intro u v hp hu
    have hiff : (∀ c ∈ u, b₁ < c.2) ↔ (∀ c ∈ v, b₁ < c.2) :=
      ⟨fun h c hc => h c (hp.mem_iff.mpr hc), fun h c hc => h c (hp.mem_iff.mp hc)⟩
    dsimp only [g]
    by_cases h : ∀ c ∈ u, b₁ < c.2
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      have hval : valid (w₁ ++ u) := by
        unfold valid
        rw [List.map_append, List.nodup_append]
        refine ⟨hw₁v, hu, fun x hx y hy => ?_⟩
        obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hx
        obtain ⟨c2, hc2, rfl⟩ := List.mem_map.mp hy
        linarith [(hw₁m c1 hc1).2, h c2 hc2]
      exact hFperm (w₁ ++ u) (w₁ ++ v) (hp.append_left w₁) hval
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  have hcongr1 : (fun w₂₃ : Z l => F (w₁ ++ w₂₃)) =ᵐ[baseLawIoc l b₁ B] g := by
    filter_upwards [baseLawIoc_mem_Ioo l (h12.trans hb₂)] with w₂₃ hw₂₃
    dsimp only [g]
    rw [ite_eq_left (fun c hc => (hw₂₃ c hc).1)]
  rw [integral_congr_ae hcongr1, baseLawIoc_split l h12 hb₂ g hg_meas hg_bdd hg_perm]
  refine integral_congr_ae ?_
  filter_upwards [baseLawIoc_mem_Ioo l h12] with w₂ hw₂
  refine integral_congr_ae ?_
  filter_upwards [baseLawIoc_mem_Ioo l hb₂] with w₃ hw₃
  have hall : ∀ c ∈ w₂ ++ w₃, b₁ < c.2 := by
    intro c hc
    rcases List.mem_append.mp hc with h2 | h3
    · exact (hw₂ c h2).1
    · exact h12.trans (hw₃ c h3).1
  dsimp only [g]
  rw [ite_eq_left hall, List.append_assoc]

/-! ### 1st and 2nd Palm / Mecke identities on baseLaw -/

lemma palmErase {A : Type} {n : ℕ} (v : Fin (n + 1) → A) (i : Fin (n + 1)) :
    (List.ofFn v).eraseIdx i.val = List.ofFn (fun j => v (i.succAbove j)) := by
  have hi : i.val < (List.ofFn v).length := by simpa using i.isLt
  refine List.ext_getElem
    (by rw [List.length_eraseIdx_of_lt hi, List.length_ofFn, List.length_ofFn]; rfl) ?_
  intro j hj hj'
  by_cases h : j < i.val
  · rw [List.getElem_eraseIdx_of_lt hj h, List.getElem_ofFn, List.getElem_ofFn,
      Fin.succAbove_of_castSucc_lt _ _ (by exact h)]
    rfl
  · rw [List.getElem_eraseIdx_of_ge hj (le_of_not_gt h), List.getElem_ofFn, List.getElem_ofFn,
      Fin.succAbove_of_le_castSucc _ _ (by exact le_of_not_gt h)]
    rfl

lemma palm1_raw {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    {D : ℝ} (hD : 0 < D) (H : List A → List A → ℝ)
    (hH : Measurable (Function.uncurry H))
    (hsym : ∀ u v w : List A, v.Perm w → H u v = H u w)
    {C : ℝ} (hC : ∀ u v : List A, |H u v| ≤ C) :
    (∫ w, ((∑ i : Fin w.length, H (w.eraseIdx i.val) w) / D) ∂law μ D) =
      ∫ v, (∫ x, H v (x :: v) ∂μ) ∂law μ D := by
  let _ := lawProb μ D
  have hC0 : 0 ≤ C := (abs_nonneg (H [] [])).trans (hC [] [])
  let lhs (w : List A) : ℝ := (∑ i : Fin w.length, H (w.eraseIdx i.val) w) / D
  let rhs (v : List A) : ℝ := ∫ x, H v (x :: v) ∂μ
  have hm_lhs : Measurable lhs := by
    rw [listMeas]
    intro n
    have he (w : List A) : lhs w = (∑ i ∈ Finset.range w.length, H (w.eraseIdx i) w) / D :=
      congrArg (fun z : ℝ => z / D)
        (Fin.sum_univ_eq_sum_range (fun i => H (w.eraseIdx i) w) w.length)
    simp only [he, List.length_ofFn]
    refine (Finset.measurable_fun_sum _ fun i _ => ?_).div_const _
    exact hH.comp (((eraseMeas i).comp ofFnMeas).prodMk ofFnMeas)
  have hm_rhs : Measurable rhs :=
    (hH.comp (measurable_snd.prodMk (consMeas.comp (measurable_fst.prodMk measurable_snd)))).stronglyMeasurable.integral_prod_left'.measurable
  have hi_lhs : Integrable lhs (law μ D) := by
    refine ((lawLength_int μ hD).mul_const C).mono' hm_lhs.aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs]
    dsimp only [lhs]
    rw [abs_div, abs_of_pos hD, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hD.le
    exact (Finset.sum_le_sum fun _ _ => hC _ _).trans_eq (by simp)
  have hi_rhs : Integrable rhs (law μ D) := by
    refine intBdd (law μ D) hm_rhs (C := C) fun v => ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hm_v : Measurable (fun x : A => H v (x :: v)) :=
      hH.comp (measurable_const.prodMk (consMeas.comp (measurable_id.prodMk measurable_const)))
    simpa using integral_mono (intBdd μ hm_v (fun _ => hC _ _)).norm (integrable_const C)
      (fun x => (Real.norm_eq_abs _).le.trans (hC _ _))
  have h1 := lawHasSum μ hD lhs hm_lhs hi_lhs
  have h2 := lawHasSum μ hD rhs hm_rhs hi_rhs
  have hshift := (hasSum_nat_add_iff' 1).mpr h1
  have hzero (v : Fin 0 → A) : lhs (List.ofFn v) = 0 := by simp [lhs]
  simp only [Finset.sum_range_one, hzero, integral_zero, mul_zero, sub_zero] at hshift
  refine hshift.unique (h2.congr_fun fun n => ?_)
  let K (p : A × (Fin n → A)) : ℝ := H (List.ofFn p.2) (p.1 :: List.ofFn p.2)
  have hmK : Measurable K :=
    hH.comp ((ofFnMeas.comp measurable_snd).prodMk
      (consMeas.comp (measurable_fst.prodMk (ofFnMeas.comp measurable_snd))))
  have hiK : Integrable K (μ.prod (Measure.pi (fun _ : Fin n => μ))) :=
    intBdd _ hmK (fun _ => hC _ _)
  let T (i : Fin (n + 1)) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => A) i
  have hp (i : Fin (n + 1)) : MeasurePreserving (T i)
      (Measure.pi (fun _ : Fin (n + 1) => μ)) (μ.prod (Measure.pi (fun _ : Fin n => μ))) :=
    measurePreserving_piFinSuccAbove (α := fun _ => A) (fun _ => μ) i
  have hsum (v : Fin (n + 1) → A) : lhs (List.ofFn v) = (∑ i : Fin (n + 1), K (T i v)) / D := by
    dsimp only [lhs]
    rw [Fin.sum_univ_eq_sum_range (fun k => H ((List.ofFn v).eraseIdx k) (List.ofFn v)),
      List.length_ofFn, ← Fin.sum_univ_eq_sum_range]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi' : i.val < (List.ofFn v).length := by simpa using i.isLt
    have hperm := List.getElem_cons_eraseIdx_perm hi'
    rw [List.getElem_ofFn, palmErase] at hperm
    rw [palmErase, hsym _ _ _ hperm.symm]
    rfl
  simp_rw [hsum]
  have hint_i (i : Fin (n + 1)) : Integrable (fun v => K (T i v)) (Measure.pi (fun _ : Fin (n + 1) => μ)) :=
    (hp i).integrable_comp_of_integrable (g := K) hiK
  rw [integral_div, integral_finsetSum Finset.univ (fun i _ => hint_i i)]
  simp_rw [fun i => (hp i).integral_comp' K]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    integral_prod_symm K hiK, Nat.factorial_succ, pow_succ]
  have hKrhs : (∫ y : Fin n → A, ∫ x : A, K (x, y) ∂μ ∂Measure.pi (fun _ : Fin n => μ)) =
      ∫ v : Fin n → A, rhs (List.ofFn v) ∂Measure.pi (fun _ : Fin n => μ) := rfl
  rw [hKrhs]
  push_cast
  field_simp

lemma palmValidCons (l : ℕ) {B : ℝ} (hB : 0 < B) {w : Z l} (hw : valid w) :
    ∀ᵐ x ∂mark l B, valid (x :: w) := by
  let S := {t : ℝ | t ∈ w.map Prod.snd}
  have hS : S.Finite := List.finite_toSet _
  have hn : mark l B (Prod.snd ⁻¹' S) = 0 := by
    rw [← Measure.map_apply measurable_snd hS.measurableSet, mark, markIoc_raw l hB,
      Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, smul_apply, smul_apply]
    simp [hS.countable.measure_zero (volume.restrict (Set.Ioc 0 B))]
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hn
  by_contra h
  exact hx (List.nodup_cons.mpr ⟨h, hw⟩)

lemma palm1_baseLaw (l : ℕ) {B : ℝ} (hB : 0 < B) (H : Z l → Z l → ℝ)
    (hH : Measurable (Function.uncurry H))
    (hsym : ∀ u v w : Z l, v.Perm w → valid v → H u v = H u w)
    {C : ℝ} (hC : ∀ u v : Z l, |H u v| ≤ C) :
    (∫ w, ((∑ i : Fin w.length, H (w.eraseIdx i.val) w) / rateIoc l 0 B) ∂baseLaw l B) =
      ∫ v, (∫ x, H v (x :: v) ∂mark l B) ∂baseLaw l B := by
  let _ := mark_prob l hB
  let _ := baseLaw_prob l hB
  let K (u v : Z l) : ℝ := if valid v then H u v else 0
  have hK : Measurable (Function.uncurry K) :=
    Measurable.ite (measurable_snd (validMeas l)) hH measurable_const
  have hKsym : ∀ u v w : Z l, v.Perm w → K u v = K u w := by
    intro u v w hp
    have he := valid_perm_iff hp
    by_cases hv : valid v
    · simp [K, hv, he.mp hv, hsym u v w hp hv]
    · simp [K, hv, mt he.mpr hv]
  have hKC : ∀ u v : Z l, |K u v| ≤ max C 0 := by
    intro u v; dsimp only [K]; split_ifs
    · exact (hC u v).trans (le_max_left _ _)
    · simp
  have hl : (fun w : Z l => (∑ i : Fin w.length, H (w.eraseIdx i.val) w) / rateIoc l 0 B) =ᵐ[baseLaw l B]
      (fun w : Z l => (∑ i : Fin w.length, K (w.eraseIdx i.val) w) / rateIoc l 0 B) := by
    filter_upwards [baseLawIoc_valid l hB] with w hw
    simp [K, hw]
  have hr : (fun v : Z l => ∫ x, H v (x :: v) ∂mark l B) =ᵐ[baseLaw l B]
      (fun v : Z l => ∫ x, K v (x :: v) ∂mark l B) := by
    filter_upwards [baseLawIoc_valid l hB] with v hv
    refine integral_congr_ae ?_
    filter_upwards [palmValidCons l hB hv] with x hx
    simp [K, hx]
  rw [integral_congr_ae hl, integral_congr_ae hr]
  exact palm1_raw (mark l B) (rateIoc_pos l hB) K hK hKsym hKC

lemma eraseIdx_perm_cons_succAbove {A : Type} {n : ℕ} (v : Fin (n + 2) → A)
    (i : Fin (n + 2)) (k : Fin (n + 1)) :
    let u : Fin (n + 1) → A := fun m => v (i.succAbove m)
    let z : Fin n → A := fun m => u (k.succAbove m)
    ((List.ofFn v).eraseIdx i.val).Perm (u k :: List.ofFn z) ∧
    ((List.ofFn v).eraseIdx (i.succAbove k).val).Perm (v i :: List.ofFn z) ∧
    (List.ofFn v).Perm (v i :: u k :: List.ofFn z) := by
  intro u z
  have hu_eq : (List.ofFn v).eraseIdx i.val = List.ofFn u := palmErase v i
  have hk_lt : k.val < (List.ofFn u).length := by rw [List.length_ofFn]; exact k.isLt
  have h1 : (List.ofFn u).Perm (u k :: List.ofFn z) := by
    have h := (List.getElem_cons_eraseIdx_perm hk_lt).symm
    rwa [List.getElem_ofFn, palmErase] at h
  have hi_lt : i.val < (List.ofFn v).length := by rw [List.length_ofFn]; exact i.isLt
  have h3 : (List.ofFn v).Perm (v i :: u k :: List.ofFn z) := by
    have h := (List.getElem_cons_eraseIdx_perm hi_lt).symm
    rw [List.getElem_ofFn, hu_eq] at h
    exact h.trans (h1.cons (v i))
  have h2 : ((List.ofFn v).eraseIdx (i.succAbove k).val).Perm (v i :: List.ofFn z) := by
    have hjk_lt : (i.succAbove k).val < (List.ofFn v).length := by
      rw [List.length_ofFn]; exact (i.succAbove k).isLt
    have h := (List.getElem_cons_eraseIdx_perm hjk_lt).symm
    rw [List.getElem_ofFn] at h
    have hperm_both : (u k :: (List.ofFn v).eraseIdx (i.succAbove k).val).Perm
        (u k :: v i :: List.ofFn z) :=
      h.symm.trans (h3.trans (List.Perm.swap _ _ _))
    exact (List.perm_cons (u k)).mp hperm_both
  exact ⟨hu_eq ▸ h1, h2, h3⟩

lemma palm2_raw {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    {D : ℝ} (hD : 0 < D) (H : List A → List A → List A → ℝ)
    (hH : Measurable (fun p : (List A × List A) × List A => H p.1.1 p.1.2 p.2))
    (hsym : ∀ u₁ u₂ v₁ v₂ w₁ w₂ : List A,
      u₁.Perm u₂ → v₁.Perm v₂ → w₁.Perm w₂ → H u₁ v₁ w₁ = H u₂ v₂ w₂)
    {C : ℝ} (hC : ∀ u v w : List A, |H u v w| ≤ C) :
    (∫ w, ((∑ i : Fin w.length, ∑ j : Fin w.length,
        if i ≠ j then H (w.eraseIdx i.val) (w.eraseIdx j.val) w else 0) / D ^ 2) ∂law μ D) =
      ∫ v, (∫ x₁, (∫ x₂, H (x₂ :: v) (x₁ :: v) (x₁ :: x₂ :: v) ∂μ) ∂μ) ∂law μ D := by
  let _ := lawProb μ D
  have hC0 : 0 ≤ C := (abs_nonneg (H [] [] [])).trans (hC [] [] [])
  let lhs (w : List A) : ℝ :=
    (∑ i : Fin w.length, ∑ j : Fin w.length,
      if i ≠ j then H (w.eraseIdx i.val) (w.eraseIdx j.val) w else 0) / D ^ 2
  let rhs (v : List A) : ℝ := ∫ x₁, (∫ x₂, H (x₂ :: v) (x₁ :: v) (x₁ :: x₂ :: v) ∂μ) ∂μ
  have hm_lhs : Measurable lhs := by
    rw [listMeas]
    intro n
    have he (v : Fin n → A) : lhs (List.ofFn v) =
        (∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j then H ((List.ofFn v).eraseIdx i.val) ((List.ofFn v).eraseIdx j.val)
            (List.ofFn v) else 0) / D ^ 2 := by
      dsimp only [lhs]
      congr 1
      let e : Fin (List.ofFn v).length ≃ Fin n := finCongr List.length_ofFn
      refine Fintype.sum_equiv e _ _ fun i => ?_
      refine Fintype.sum_equiv e _ _ fun j => ?_
      have hne : (i ≠ j) ↔ (e i ≠ e j) := e.injective.ne_iff.symm
      by_cases hij : i ≠ j
      · rw [ite_eq_left hij, ite_eq_left (hne.mp hij)]; rfl
      · rw [ite_eq_right hij, ite_eq_right (mt hne.mpr hij)]
    simp_rw [he]
    refine (Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_).div_const _
    by_cases hij : i ≠ j
    · simp_rw [ite_eq_left hij]
      exact hH.comp ((((eraseMeas i.val).comp ofFnMeas).prodMk
        ((eraseMeas j.val).comp ofFnMeas)).prodMk ofFnMeas)
    · simp_rw [ite_eq_right hij]; exact measurable_const
  have hm_inner : Measurable (fun p : (A × List A) =>
      ∫ x₂, H (x₂ :: p.2) (p.1 :: p.2) (p.1 :: x₂ :: p.2) ∂μ) := by
    have hm3 : Measurable (fun q : A × (A × List A) =>
        H (q.1 :: q.2.2) (q.2.1 :: q.2.2) (q.2.1 :: q.1 :: q.2.2)) :=
      hH.comp (((consMeas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).prodMk
        (consMeas.comp measurable_snd)).prodMk
        (consMeas.comp ((measurable_fst.comp measurable_snd).prodMk
          (consMeas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))))
    exact hm3.stronglyMeasurable.integral_prod_left'.measurable
  have hm_rhs : Measurable rhs :=
    hm_inner.stronglyMeasurable.integral_prod_left'.measurable
  have hi_lhs : Integrable lhs (law μ D) := by
    refine ((lawLengthSq_int μ hD).mul_const C).mono' hm_lhs.aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs]
    dsimp only [lhs]
    rw [abs_div, abs_of_pos (sq_pos_of_pos hD), div_pow, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg D)
    calc |∑ i : Fin w.length, ∑ j : Fin w.length,
            if i ≠ j then H (w.eraseIdx i.val) (w.eraseIdx j.val) w else 0|
        ≤ ∑ i : Fin w.length, ∑ j : Fin w.length, C := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          split_ifs
          · exact hC _ _ _
          · simpa using hC0
      _ = (w.length : ℝ) ^ 2 * C := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hi_rhs : Integrable rhs (law μ D) := by
    refine intBdd (law μ D) hm_rhs (C := C) fun v => ?_
    have hinner_bdd (x₁ : A) : |∫ x₂, H (x₂ :: v) (x₁ :: v) (x₁ :: x₂ :: v) ∂μ| ≤ C := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hm2 : Measurable (fun x₂ : A => H (x₂ :: v) (x₁ :: v) (x₁ :: x₂ :: v)) :=
        hH.comp (((consMeas.comp (measurable_id.prodMk measurable_const)).prodMk measurable_const).prodMk
          (consMeas.comp (measurable_const.prodMk (consMeas.comp (measurable_id.prodMk measurable_const)))))
      simpa using integral_mono (intBdd μ hm2 (fun _ => hC _ _ _)).norm (integrable_const C)
        (fun _ => (Real.norm_eq_abs _).le.trans (hC _ _ _))
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hm1 : Measurable (fun x₁ : A => ∫ x₂, H (x₂ :: v) (x₁ :: v) (x₁ :: x₂ :: v) ∂μ) :=
      hm_inner.comp (measurable_id.prodMk measurable_const)
    simpa using integral_mono (intBdd μ hm1 hinner_bdd).norm (integrable_const C)
      (fun x₁ => (Real.norm_eq_abs _).le.trans (hinner_bdd x₁))
  have h1 := lawHasSum μ hD lhs hm_lhs hi_lhs
  have h2 := lawHasSum μ hD rhs hm_rhs hi_rhs
  have hshift := (hasSum_nat_add_iff' 2).mpr h1
  have hz0 : lhs (List.ofFn (Fin.elim0 : Fin 0 → A)) = 0 := by simp [lhs]
  have hz1 (v : Fin 1 → A) : lhs (List.ofFn v) = 0 := by
    dsimp only [lhs]
    have h0 : (∑ i : Fin (List.ofFn v).length, ∑ j : Fin (List.ofFn v).length,
        if i ≠ j then H ((List.ofFn v).eraseIdx i.val) ((List.ofFn v).eraseIdx j.val)
          (List.ofFn v) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have hij : i = j := by
        have hlen : (List.ofFn v).length = 1 := List.length_ofFn
        ext; have hi := i.isLt; have hj := j.isLt; omega
      simp [hij]
    rw [h0, zero_div]
  have hrange2 : ∑ i ∈ Finset.range 2, Real.exp (-D) * (D ^ i / (i.factorial : ℝ) *
      ∫ v : Fin i → A, lhs (List.ofFn v) ∂Measure.pi (fun _ : Fin i => μ)) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0' : (∫ v : Fin 0 → A, lhs (List.ofFn v) ∂Measure.pi (fun _ : Fin 0 => μ)) = 0 := by
      have : (fun v : Fin 0 → A => lhs (List.ofFn v)) = fun _ => 0 :=
        funext fun v => by rw [Subsingleton.elim v Fin.elim0, hz0]
      rw [this, integral_zero]
    have h1' : (∫ v : Fin 1 → A, lhs (List.ofFn v) ∂Measure.pi (fun _ : Fin 1 => μ)) = 0 := by
      have : (fun v : Fin 1 → A => lhs (List.ofFn v)) = fun _ => 0 := funext hz1
      rw [this, integral_zero]
    rw [h0', h1']
    ring
  rw [hrange2, sub_zero] at hshift
  refine hshift.unique (h2.congr_fun fun n => ?_)
  let K (q : A × (A × (Fin n → A))) : ℝ :=
    H (q.2.1 :: List.ofFn q.2.2) (q.1 :: List.ofFn q.2.2) (q.1 :: q.2.1 :: List.ofFn q.2.2)
  have hmK : Measurable K :=
    hH.comp (((consMeas.comp ((measurable_fst.comp measurable_snd).prodMk
      (ofFnMeas.comp (measurable_snd.comp measurable_snd)))).prodMk
      (consMeas.comp (measurable_fst.prodMk
        (ofFnMeas.comp (measurable_snd.comp measurable_snd))))).prodMk
      (consMeas.comp (measurable_fst.prodMk
        (consMeas.comp ((measurable_fst.comp measurable_snd).prodMk
          (ofFnMeas.comp (measurable_snd.comp measurable_snd)))))))
  have hiK : Integrable K (μ.prod (μ.prod (Measure.pi (fun _ : Fin n => μ)))) :=
    intBdd _ hmK (fun _ => hC _ _ _)
  let T (i : Fin (n + 2)) (k : Fin (n + 1)) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => A) i).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl A)
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => A) k))
  have hp (i : Fin (n + 2)) (k : Fin (n + 1)) : MeasurePreserving (T i k)
      (Measure.pi (fun _ : Fin (n + 2) => μ))
      (μ.prod (μ.prod (Measure.pi (fun _ : Fin n => μ)))) := by
    have hp1 := measurePreserving_piFinSuccAbove (α := fun _ => A) (fun _ => μ) i
    have hp2 := (MeasurePreserving.id μ).prod
      (measurePreserving_piFinSuccAbove (α := fun _ => A) (fun _ => μ) k)
    exact hp2.comp hp1
  have hsum (v : Fin (n + 2) → A) :
      lhs (List.ofFn v) = (∑ i : Fin (n + 2), ∑ k : Fin (n + 1), K (T i k v)) / D ^ 2 := by
    dsimp only [lhs]
    congr 1
    let e : Fin (List.ofFn v).length ≃ Fin (n + 2) := finCongr List.length_ofFn
    have hreidx :
        (∑ i : Fin (List.ofFn v).length, ∑ j : Fin (List.ofFn v).length,
          if i ≠ j then H ((List.ofFn v).eraseIdx i.val) ((List.ofFn v).eraseIdx j.val)
            (List.ofFn v) else 0) =
        ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
          if i ≠ j then H ((List.ofFn v).eraseIdx i.val) ((List.ofFn v).eraseIdx j.val)
            (List.ofFn v) else 0 := by
      refine Fintype.sum_equiv e _ _ fun i => ?_
      refine Fintype.sum_equiv e _ _ fun j => ?_
      have hne : (i ≠ j) ↔ (e i ≠ e j) := e.injective.ne_iff.symm
      by_cases hij : i ≠ j
      · rw [ite_eq_left hij, ite_eq_left (hne.mp hij)]; rfl
      · rw [ite_eq_right hij, ite_eq_right (mt hne.mpr hij)]
    rw [hreidx]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun j : Fin (n + 2) => i ≠ j) =
        Finset.univ.image i.succAbove := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hij
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
        exact ⟨k, hk⟩
      · rintro ⟨k, rfl⟩
        exact (Fin.succAbove_ne i k).symm
    rw [hfilt, Finset.sum_image (fun k₁ _ k₂ _ h => i.succAbove_right_injective h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨hp1, hp2, hp3⟩ := eraseIdx_perm_cons_succAbove v i k
    exact hsym _ _ _ _ _ _ hp1 hp2 hp3
  simp_rw [hsum]
  have hint_ik (i : Fin (n + 2)) (k : Fin (n + 1)) :
      Integrable (fun v => K (T i k v)) (Measure.pi (fun _ : Fin (n + 2) => μ)) :=
    (hp i k).integrable_comp_of_integrable (g := K) hiK
  rw [integral_div, integral_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun k _ => hint_ik i k))]
  simp_rw [fun i => integral_finsetSum Finset.univ (fun k _ => hint_ik i k),
    fun i k => (hp i k).integral_comp' K]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hswapK : (∫ q, K q ∂(μ.prod (μ.prod (Measure.pi (fun _ : Fin n => μ))))) =
      ∫ z : Fin n → A, rhs (List.ofFn z) ∂Measure.pi (fun _ : Fin n => μ) := by
    rw [integral_prod K hiK]
    have hiK_inner (x₁ : A) :
        Integrable (fun p : A × (Fin n → A) => K (x₁, p))
          (μ.prod (Measure.pi (fun _ : Fin n => μ))) :=
      intBdd _ (hmK.comp (measurable_const.prodMk measurable_id)) (fun _ => hC _ _ _)
    simp_rw [fun x₁ => integral_prod_symm (fun p : A × (Fin n → A) => K (x₁, p)) (hiK_inner x₁)]
    have hiK_outer : Integrable (fun p : A × (Fin n → A) =>
        ∫ x₂, K (p.1, x₂, p.2) ∂μ) (μ.prod (Measure.pi (fun _ : Fin n => μ))) :=
      intBdd (C := C) _ (hm_inner.comp (measurable_fst.prodMk (ofFnMeas.comp measurable_snd)))
        (fun p => by
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          have hm2 : Measurable (fun x₂ : A => K (p.1, x₂, p.2)) :=
            hmK.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
          simpa using integral_mono (intBdd μ hm2 (fun _ => hC _ _ _)).norm (integrable_const C)
            (fun _ => (Real.norm_eq_abs _).le.trans (hC _ _ _)))
    rw [← integral_prod_symm (fun p : A × (Fin n → A) => ∫ x₂, K (p.1, x₂, p.2) ∂μ) hiK_outer]
    exact (integral_prod (fun p : A × (Fin n → A) => ∫ x₂, K (p.1, x₂, p.2) ∂μ) hiK_outer).symm
  rw [hswapK]
  have hfact : ((n + 2).factorial : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hpow : D ^ (n + 2) = D ^ n * D ^ 2 := by rw [pow_add]
  rw [hfact, hpow]
  have hDne : D ≠ 0 := hD.ne'
  have h1ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hDne, h1ne, h2ne]

lemma palm2_baseLaw (l : ℕ) {B : ℝ} (hB : 0 < B) (H : Z l → Z l → Z l → ℝ)
    (hH : Measurable (fun p : (Z l × Z l) × Z l => H p.1.1 p.1.2 p.2))
    (hsym : ∀ u₁ u₂ v₁ v₂ w₁ w₂ : Z l,
      u₁.Perm u₂ → v₁.Perm v₂ → w₁.Perm w₂ → valid u₁ → valid v₁ → valid w₁ →
        H u₁ v₁ w₁ = H u₂ v₂ w₂)
    {C : ℝ} (hC : ∀ u v w : Z l, |H u v w| ≤ C) :
    (∫ w, ((∑ i : Fin w.length, ∑ j : Fin w.length,
        if i ≠ j then H (w.eraseIdx i.val) (w.eraseIdx j.val) w else 0) /
          (rateIoc l 0 B) ^ 2) ∂baseLaw l B) =
      ∫ v, (∫ x₁, (∫ x₂, H (x₂ :: v) (x₁ :: v) (x₁ :: x₂ :: v) ∂mark l B) ∂mark l B)
        ∂baseLaw l B := by
  let _ := mark_prob l hB
  let _ := baseLaw_prob l hB
  let K (u v w : Z l) : ℝ := if valid u ∧ valid v ∧ valid w then H u v w else 0
  have hK : Measurable (fun p : (Z l × Z l) × Z l => K p.1.1 p.1.2 p.2) :=
    Measurable.ite
      (((measurable_fst.comp measurable_fst) (validMeas l)).inter
        (((measurable_snd.comp measurable_fst) (validMeas l)).inter (measurable_snd (validMeas l))))
      hH measurable_const
  have hKsym : ∀ u₁ u₂ v₁ v₂ w₁ w₂ : Z l,
      u₁.Perm u₂ → v₁.Perm v₂ → w₁.Perm w₂ → K u₁ v₁ w₁ = K u₂ v₂ w₂ := by
    intro u₁ u₂ v₁ v₂ w₁ w₂ hu hv hw
    have he1 := valid_perm_iff hu
    have he2 := valid_perm_iff hv
    have he3 := valid_perm_iff hw
    by_cases h : valid u₁ ∧ valid v₁ ∧ valid w₁
    · simp [K, h, he1.mp h.1, he2.mp h.2.1, he3.mp h.2.2, hsym u₁ u₂ v₁ v₂ w₁ w₂ hu hv hw h.1 h.2.1 h.2.2]
    · have h' : ¬ (valid u₂ ∧ valid v₂ ∧ valid w₂) := fun ⟨h1, h2, h3⟩ =>
        h ⟨he1.mpr h1, he2.mpr h2, he3.mpr h3⟩
      simp [K, h, h']
  have hKC : ∀ u v w : Z l, |K u v w| ≤ max C 0 := by
    intro u v w; dsimp only [K]; split_ifs
    · exact (hC u v w).trans (le_max_left _ _)
    · simp
  have hl : (fun w : Z l => (∑ i : Fin w.length, ∑ j : Fin w.length,
        if i ≠ j then H (w.eraseIdx i.val) (w.eraseIdx j.val) w else 0) / (rateIoc l 0 B) ^ 2)
      =ᵐ[baseLaw l B]
      (fun w : Z l => (∑ i : Fin w.length, ∑ j : Fin w.length,
        if i ≠ j then K (w.eraseIdx i.val) (w.eraseIdx j.val) w else 0) / (rateIoc l 0 B) ^ 2) := by
    filter_upwards [baseLawIoc_valid l hB] with w hw
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp [K, hw, validErase hw i.val, validErase hw j.val]
    · rfl
  have hr : (fun v : Z l => ∫ x₁, (∫ x₂, H (x₂ :: v) (x₁ :: v) (x₁ :: x₂ :: v) ∂mark l B) ∂mark l B)
      =ᵐ[baseLaw l B]
      (fun v : Z l => ∫ x₁, (∫ x₂, K (x₂ :: v) (x₁ :: v) (x₁ :: x₂ :: v) ∂mark l B) ∂mark l B) := by
    filter_upwards [baseLawIoc_valid l hB] with v hv
    refine integral_congr_ae ?_
    filter_upwards [palmValidCons l hB hv] with x₁ hx₁
    refine integral_congr_ae ?_
    filter_upwards [palmValidCons l hB hx₁] with x₂ hx₂
    have hsw : valid (x₁ :: x₂ :: v) :=
      (valid_perm_iff (List.Perm.swap x₁ x₂ v)).mp hx₂
    have hx₂v : valid (x₂ :: v) := by
      have hsub : (x₂ :: v).Sublist (x₁ :: x₂ :: v) := List.Sublist.cons x₁ (List.Sublist.refl _)
      exact List.Nodup.sublist (hsub.map _) hsw
    simp [K, hsw, hx₁, hx₂v]
  rw [integral_congr_ae hl, integral_congr_ae hr]
  exact palm2_raw (mark l B) (rateIoc_pos l hB) K hK hKsym hKC

end FerroBridge
