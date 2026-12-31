import Mathlib
import Conjectures.EdgePublic.TothTimedInterchangeJoneWindow

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory ProbabilityTheory Filter Topology
open Equiv (Perm)
open scoped Classical ENNReal NNReal
noncomputable section
namespace Air495

scoped instance msList {A : Type} [MeasurableSpace A] : MeasurableSpace (List A) :=
  MeasurableSpace.comap List.equivSigmaTuple inferInstance

def iid {A : Type} [MeasurableSpace A] (μ : Measure A) (n : ℕ) : Measure (List A) :=
  (Measure.pi (fun _ : Fin n => μ)).map List.ofFn
def law {A : Type} [MeasurableSpace A] (μ : Measure A) (D : ℝ) : Measure (List A) :=
  (poissonMeasure D.toNNReal).bind (iid μ)
def plus {A : Type} [MeasurableSpace A] (μ : Measure A) (f : List A → ℝ) (w : List A) : ℝ :=
  ∫ x, f (x :: w) ∂μ
def minus {A : Type} (D : ℝ) (f : List A → ℝ) (w : List A) : ℝ :=
  (∑ i : Fin w.length, f (w.eraseIdx i.val)) / D
def cnt {A : Type} (D : ℝ) (w : List A) : ℝ := (w.length : ℝ) / D

section

variable {A : Type} [MeasurableSpace A]

lemma ofFnM {n : ℕ} : Measurable (List.ofFn (α:=A) (n:=n)) := by
  apply (measurable_comap_iff (g := List.equivSigmaTuple)).mpr
  have he : List.equivSigmaTuple ∘ (List.ofFn (α:=A) (n:=n)) =
      Sigma.mk (β := fun m => Fin m → A) n :=
    funext fun v => List.equivSigmaTuple.apply_symm_apply ⟨n,v⟩
  rw [he]
  exact measurable_iff_le_map.mpr (iInf_le _ n)

lemma lawLengthM : Measurable (List.length (α := A)) := by
  have he : Measurable (List.equivSigmaTuple (α := A)) := measurable_iff_comap_le.mpr le_rfl
  have hm : Measurable (Sigma.fst (β := fun n => Fin n → A)) := by
    refine measurable_iff_comap_le.mpr (le_iInf fun n => ?_)
    exact measurable_iff_le_map.mp (measurable_comap_iff.mpr (measurable_const (a := n)))
  exact hm.comp he

lemma lawProb (μ : Measure A) [IsProbabilityMeasure μ] {D : ℝ} (_hD : 0 < D) :
    IsProbabilityMeasure (law μ D) := by
  unfold law
  apply isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
  exact ae_of_all _ fun _ => by unfold iid; infer_instance

lemma lawLength (μ : Measure A) [IsProbabilityMeasure μ] (D : ℝ) :
    (law μ D).map List.length = poissonMeasure D.toNNReal := by
  have hi : (fun n => (iid μ n).map List.length) = Measure.dirac := by
    funext n
    rw [iid, Measure.map_map lawLengthM ofFnM]
    simp only [Function.comp_def, List.length_ofFn, Measure.map_const, measure_univ, one_smul]
  unfold law
  rw [Measure.map_bind (measurable_of_countable _).aemeasurable lawLengthM.aemeasurable,
    hi, Measure.bind_dirac]

lemma lawSum (μ : Measure A) (D : ℝ) :
    law μ D = Measure.sum (fun n => poissonMeasure D.toNNReal {n} • iid μ n) := by
  ext s hs
  rw [law, Measure.bind_apply hs (measurable_of_countable _).aemeasurable,
    lintegral_countable', Measure.sum_apply _ hs]
  exact tsum_congr fun n => mul_comm _ _

lemma lawHasSum (μ : Measure A) {D : ℝ} (hD : 0 < D) (f : List A → ℝ)
    (hf : Measurable f) (hi : Integrable f (law μ D)) :
    HasSum (fun n : ℕ => Real.exp (-D) * (D^n / (n.factorial:ℝ) *
      ∫ v : Fin n → A, f (List.ofFn v) ∂Measure.pi (fun _ : Fin n => μ)))
      (∫ w, f w ∂law μ D) := by
  rw [lawSum] at hi ⊢
  refine (hasSum_integral_measure hi).congr_fun ?_
  intro n
  rw [integral_smul_measure, ← measureReal_def, poissonMeasure_real_singleton,
    Real.coe_toNNReal _ hD.le, iid, integral_map ofFnM.aemeasurable hf.aestronglyMeasurable,
    smul_eq_mul]
  ring

lemma lawAvgInt (μ : Measure A) {D : ℝ} (hD : 0 < D) (f : List A → ℝ)
    (hf : Measurable f) (hi : Integrable f (law μ D)) :
    (∫ w, f w ∂law μ D) = Real.exp (-D) * ∑' n : ℕ, D^n / (n.factorial:ℝ) *
      ∫ v : Fin n → A, f (List.ofFn v) ∂Measure.pi (fun _ : Fin n => μ) := by
  rw [← tsum_mul_left]
  exact (lawHasSum μ hD f hf hi).tsum_eq.symm

lemma lawAvg (μ : Measure A) [IsProbabilityMeasure μ] {D : ℝ} (hD : 0 < D)
    (f : List A → ℝ) (hf : Measurable f) (hb : ∀ w, |f w| ≤ 1) :
    (∫ w, f w ∂law μ D) = Real.exp (-D) * ∑' n : ℕ, D^n / (n.factorial:ℝ) *
      ∫ v : Fin n → A, f (List.ofFn v) ∂Measure.pi (fun _ : Fin n => μ) := by
  let _ := lawProb μ hD
  exact lawAvgInt μ hD f hf (Integrable.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hb w))

lemma lawLengthMoment (μ : Measure A) [IsProbabilityMeasure μ] {D : ℝ} (hD : 0 < D)
    (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) {m : ℝ}
    (hs : HasSum (fun n : ℕ => Real.exp (-D) * D^n / (n.factorial:ℝ) * g n) m) :
    Integrable (fun w : List A => g w.length) (law μ D) ∧
      (∫ w : List A, g w.length ∂law μ D) = m := by
  have hh : Measurable g := measurable_of_countable _
  constructor
  · apply (integrable_map_measure hh.aestronglyMeasurable lawLengthM.aemeasurable).mp
    rw [lawLength, integrable_poissonMeasure_iff]
    simpa only [Real.coe_toNNReal _ hD.le, Real.norm_eq_abs, abs_of_nonneg (hg _)]
      using hs.summable
  · rw [← integral_map lawLengthM.aemeasurable hh.aestronglyMeasurable,
      lawLength, integral_poissonMeasure]
    simpa only [Real.coe_toNNReal _ hD.le, smul_eq_mul] using hs.tsum_eq

lemma lawForward {D : ℝ} (hD : 0 < D) (g : ℕ → ℝ) {m : ℝ}
    (hs : HasSum (fun n : ℕ => Real.exp (-D) * D^n / (n.factorial:ℝ) * g (n+1)) m) :
    HasSum (fun n : ℕ => Real.exp (-D) * D^n / (n.factorial:ℝ) * ((n:ℝ) / D * g n)) m := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_div, zero_mul, mul_zero, sub_zero]
  refine hs.congr_fun fun n => ?_
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

lemma lawMassSeries {D : ℝ} (hD : 0 < D) :
    HasSum (fun n : ℕ => Real.exp (-D) * D^n / (n.factorial:ℝ)) 1 := by
  simpa only [Real.coe_toNNReal _ hD.le] using hasSum_one_poissonMeasure D.toNNReal

lemma lawCountSeries {D : ℝ} (hD : 0 < D) :
    HasSum (fun n : ℕ => Real.exp (-D) * D^n / (n.factorial:ℝ) * ((n:ℝ) / D)) 1 := by
  simpa only [mul_one] using lawForward hD (fun _ => 1)
    (by simpa only [mul_one] using lawMassSeries hD :
      HasSum (fun n : ℕ => Real.exp (-D) * D^n / (n.factorial:ℝ) * 1) 1)

lemma lawCnt (μ : Measure A) [IsProbabilityMeasure μ] {D : ℝ} (hD : 0 < D) :
    Integrable (cnt D) (law μ D) ∧ (∫ w, cnt D w ∂law μ D) = 1 :=
  lawLengthMoment μ hD (fun n => (n:ℝ)/D) (fun n => by positivity) (lawCountSeries hD)

lemma lawCnt2 (μ : Measure A) [IsProbabilityMeasure μ] {D : ℝ} (hD : 0 < D) :
    Integrable (fun w => (cnt D w - 1)^2) (law μ D) ∧
      (∫ w, (cnt D w - 1)^2 ∂law μ D) = 1/D := by
  refine lawLengthMoment μ hD (fun n => ((n:ℝ)/D - 1)^2) (fun n => sq_nonneg _) ?_
  have h0 := lawMassSeries hD
  have h1 := lawCountSeries hD
  have h2 := lawForward hD (fun n => (n:ℝ)/D) (m := 1 + 1/D) (by
    refine (h1.add (h0.div_const D)).congr_fun ?_
    intro n
    push_cast
    ring)
  rw [show 1/D = (1 + 1/D) - 2*1 + 1 by ring]
  refine ((h2.sub (h1.mul_left 2)).add h0).congr_fun fun n => ?_
  ring


end

section ListMeasurable
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

lemma listSetMeas {s : Set (List A)} :
    MeasurableSet s ↔ ∀ n : ℕ, MeasurableSet {v : Fin n → A | List.ofFn v ∈ s} := by
  constructor
  · rintro ⟨t, ht, rfl⟩ n
    have he (v : Fin n → A) : List.equivSigmaTuple (List.ofFn v) = ⟨n,v⟩ :=
      List.equivSigmaTuple.apply_symm_apply ⟨n,v⟩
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
    ext ⟨b,l⟩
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
  let c (p : A × (Fin n → A)) : Fin (n+1) → A := Fin.cons p.1 p.2
  have hc : Measurable c := by
    apply Measurable.of_eval
    intro i
    cases i using Fin.cases with
    | zero => simpa only [c, Fin.cons_zero] using (measurable_fst : Measurable (@Prod.fst A (Fin n → A)))
    | succ j => simpa only [c, Fin.cons_succ, Function.comp_def] using
        ((measurable_pi_apply j).comp (measurable_snd : Measurable (@Prod.snd A (Fin n → A))))
  simpa only [Function.comp_def, c, List.ofFn_cons] using ofFnMeas.comp hc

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
      have ht : Measurable (fun v : Fin (m+1) → A => fun i : Fin m => v i.succ) :=
        Measurable.of_eval fun i => measurable_pi_apply i.succ
      cases n with
      | zero =>
          simp only [List.ofFn_succ, List.eraseIdx_cons_zero]
          exact ofFnMeas.comp ht
      | succ n =>
          simp only [List.ofFn_succ, List.eraseIdx_cons_succ]
          exact consMeas.comp ((measurable_pi_apply 0).prodMk ((ih n).comp ht))

lemma minusMeas (D : ℝ) {f : List A → ℝ} (hf : Measurable f) :
    Measurable (minus D f) := by
  rw [listMeas]
  intro n
  have he (w : List A) : minus D f w = (∑ i ∈ Finset.range w.length, f (w.eraseIdx i)) / D :=
    congrArg (fun z : ℝ => z / D)
      (Fin.sum_univ_eq_sum_range (fun i => f (w.eraseIdx i)) w.length)
  simp only [he, List.length_ofFn]
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  exact fun i _ => hf.comp ((eraseMeas i).comp ofFnMeas)

end ListMeasurable

def sorted {E : Type} (w : List (E × ℝ)) :=
  List.insertionSort (fun a b => decide (a.2 ≤ b.2)) w

def valid {E : Type} (w : List (E × ℝ)) : Prop := (w.map Prod.snd).Nodup

section SortMeasurable
variable {E : Type} [MeasurableSpace E]

lemma validMeas : MeasurableSet {w : List (E × ℝ) | valid w} := by
  apply listSetMeas.mpr
  intro n
  simp only [Set.mem_ofPred_eq, valid, List.map_ofFn, List.nodup_ofFn, Function.Injective, Function.comp_apply]
  apply measurableSet_setOfPred.mpr
  apply Measurable.forall
  intro i
  apply Measurable.forall
  intro j
  exact ((measurable_pi_apply i).snd.eq (measurable_pi_apply j).snd).imp measurable_const

lemma orderedMeas : Measurable (fun p : (E × ℝ) × List (E × ℝ) =>
    List.orderedInsert (fun a b => decide (a.2 ≤ b.2)) p.1 p.2) := by
  apply listProdMeas
  intro n
  induction n with
  | zero =>
      simp only [List.ofFn_zero, List.orderedInsert_nil]
      exact consMeas.comp (measurable_fst.prodMk measurable_const)
  | succ n ih =>
      let P := (E × ℝ) × (Fin (n+1) → E × ℝ)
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

lemma sortedMeas : Measurable (sorted (E := E)) := by
  rw [listMeas]
  intro n
  induction n with
  | zero =>
      simp only [List.ofFn_zero]
      exact measurable_const
  | succ n ih =>
      have ht : Measurable (fun v : Fin (n+1) → E × ℝ => fun i : Fin n => v i.succ) :=
        Measurable.of_eval fun i => measurable_pi_apply i.succ
      simp only [sorted, List.ofFn_succ, List.insertionSort_cons]
      exact orderedMeas.comp ((measurable_pi_apply 0).prodMk (ih.comp ht))

end SortMeasurable


open WindowCouplingQ31
abbrev Y := ℕ → ℝ
abbrev Z (d l : ℕ) := List (E d l × ℝ)
def vol (d l : ℕ) (β : ℝ) := β * d * V d l
def perm {d l : ℕ} (w : Z d l) :=
  (((sorted w).map (fun a => step d l a.1)).reverse.prod)
def score {d l : ℕ} (w : Z d l) := ranks d l (perm w)
def edgeOp (d l : ℕ) (f : Y → ℝ) (σ : Perm (X d l)) :=
  (∑ u : E d l, f (ranks d l (step d l u * σ))) / ((d:ℝ)*V d l)
def mark (d l : ℕ) (β : ℝ) : Measure (E d l × ℝ) :=
  (ProbabilityTheory.cond (Measure.count : Measure (E d l)) Set.univ).prod
    (ProbabilityTheory.cond volume (Set.Ioc 0 β))
def clocks (d l : ℕ) (β : ℝ) := law (mark d l β) (vol d l β)

theorem reIdx {n : ℕ} {q : List (Fin n)} (h : q.Perm (List.finRange n)) :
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

def tagged {d l n : ℕ} (a : Fin n → E d l) (t : Fin n → ℝ) : Z d l :=
  List.ofFn (fun i => (a i,t i))

theorem cutOrder (d l : ℕ) {n : ℕ} (t : Fin n → ℝ) (x : ℝ) :
    ∃ j : Fin n ≃ Fin n, ∀ a : Fin n → E d l,
    score (tagged a t) = ranks d l (net d l n (a ∘ j)) ∧
    ∀ u : E d l, score ((u,x)::tagged a t) =
      ranks d l (step d l u * net d l n (a ∘ j)) := by
  let b := (List.finRange n).insertionSort (fun i j => decide (t i ≤ t j))
  let P : Fin n → Bool := fun i => decide (¬ decide (x ≤ t i) = true)
  let L := b.takeWhile P
  let R := b.dropWhile P
  have hLR : L ++ R = b := List.takeWhile_append_dropWhile
  have hp : (L.reverse ++ R.reverse).Perm (List.finRange n) := by
    apply ((L.reverse_perm).append R.reverse_perm).trans
    rw [hLR]
    exact List.perm_insertionSort _ _
  obtain ⟨j,hj⟩ := reIdx hp
  refine ⟨j, fun a => ?_⟩
  let g := fun i => (a i,t i)
  let p := fun i => step d l (a i)
  have hs : sorted (tagged a t) = b.map g := by
    rw [show tagged a t = (List.finRange n).map g from List.ofFn_eq_map]
    exact (List.map_insertionSort (fun i j : Fin n => decide (t i ≤ t j))
      (fun i j : E d l × ℝ => decide (i.2 ≤ j.2)) g (List.finRange n) (fun _ _ _ _ => Iff.rfl)).symm
  have hr : net d l n (a ∘ j) = (L.reverse.map p).prod * (R.reverse.map p).prod := by
    change ((List.finRange n).map (p ∘ j)).prod = _
    rw [←List.map_map,hj,List.map_append,List.prod_append]
  constructor
  · unfold score perm
    rw [hs,←hLR,List.map_map,List.map_append,List.reverse_append,List.prod_append,hr]
    simp only [List.map_reverse]
    exact ranks_mul_comm _ _ _ _
  · intro u
    have ht : sorted ((u,x)::tagged a t) =
        (L.map g ++ (u,x)::R.map g) := by
      change List.orderedInsert (fun a b : E d l × ℝ => decide (a.2 ≤ b.2))
        (u,x) (sorted (tagged a t)) = _
      rw [List.orderedInsert_eq_take_drop,hs,List.takeWhile_map,List.dropWhile_map]
      rfl
    unfold score perm
    rw [ht, List.map_append,List.map_cons,List.reverse_append,List.reverse_cons,
      List.prod_append,List.prod_append,List.prod_singleton,List.map_map,List.map_map,hr]
    simp only [List.map_reverse, mul_assoc]
    exact ranks_mul_comm _ _ _ _

def zAvg {d l : ℕ} (β : ℝ) (f : Z d l → ℝ) :=
 Real.exp (-vol d l β) * ∑' n : ℕ, (1/(n.factorial:ℝ)) * ∑ e : Fin n → E d l,
 ∫ t in Set.Icc (0:Fin n → ℝ) (fun _ => β), f (tagged e t)

theorem boxConst {n : ℕ} {β : ℝ} (hb : 0 < β) (x : ℝ) :
    (∫ _t in Set.Icc (0:Fin n → ℝ) (fun _ => β), x) = β^n*x := by
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc_pi]
  simp [hb.le]

theorem edgeCollect (d l : ℕ) {β : ℝ} (hb : 0 < β) (a : ℝ)
    (f : Z d l → ℝ) (F : Perm (X d l) → ℝ)
    (hmi : ∀ n (e : Fin n → E d l), IntegrableOn (fun t => f (tagged e t))
       (Set.Icc 0 (fun _ => β)))
    (h : ∀ n (t : Fin n → ℝ) (j : Fin n ≃ Fin n) (e : Fin n → E d l),
      score (tagged e t) = ranks d l (net d l n (e ∘ j)) →
      (∀ u, score ((u,a)::tagged e t) =
        ranks d l (step d l u * net d l n (e ∘ j))) →
      f (tagged e t) = F (net d l n (e ∘ j))) :
    zAvg β f = avg d l β F := by
  have hd : -vol d l β = -(d:ℝ)*V d l*β := by unfold vol; ring
  unfold zAvg avg
  rw [hd]
  congr 1
  refine tsum_congr fun n => ?_
  rw [← integral_finsetSum _ (fun e _ => hmi n e)]
  have hs : (fun t : Fin n → ℝ => ∑ e : Fin n → E d l, f (tagged e t)) =
      fun _ => ∑ e : Fin n → E d l, F (net d l n e) := by
    funext t
    obtain ⟨j,hj⟩ := cutOrder d l t a
    refine Eq.trans (Finset.sum_congr rfl (fun e _ =>
      h _ t j e (hj e).1 (hj e).2)) ?_
    exact (j.symm.arrowCongr (Equiv.refl (E d l))).sum_comp (fun e => F (net d l n e))
  rw [hs, boxConst hb]
  ring


section
variable {A : Type} [MeasurableSpace A]

lemma intBdd (μ : Measure A) [IsFiniteMeasure μ] {f : A → ℝ} {C : ℝ}
    (hf : Measurable f) (hb : ∀ w, |f w| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => by
    simpa only [Real.norm_eq_abs] using hb x)

lemma intPay (μ : Measure A) [IsProbabilityMeasure μ] {f : A → ℝ} {C : ℝ}
    (hf : Measurable f) (hb : ∀ w, |f w| ≤ C) : |∫ x, f x ∂μ| ≤ C := by
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa using integral_mono (intBdd μ hf hb).norm (integrable_const C)
    (fun x => (Real.norm_eq_abs _).le.trans (hb x))

lemma plusMeas (μ : Measure A) [SFinite μ] {f : List A → ℝ} (hf : Measurable f) :
    Measurable (plus μ f) :=
  (hf.comp consMeas).stronglyMeasurable.integral_prod_left'.measurable

lemma plusBdd (μ : Measure A) [IsProbabilityMeasure μ] {f : List A → ℝ} {C : ℝ}
    (hf : Measurable f) (hb : ∀ w, |f w| ≤ C) (w : List A) :
    |plus μ f w| ≤ C :=
  intPay μ (hf.comp (consMeas.comp (measurable_id.prodMk measurable_const))) (fun x => hb (x::w))

omit [MeasurableSpace A] in
lemma cntNonneg {D : ℝ} (hD : 0 < D) (w : List A) : 0 ≤ cnt D w := by
  unfold cnt
  positivity

omit [MeasurableSpace A] in
lemma minusBdd {D : ℝ} (hD : 0 < D) {f : List A → ℝ}
    (hb : ∀ w, |f w| ≤ 1) (w : List A) : |minus D f w| ≤ cnt D w := by
  rw [minus, abs_div, abs_of_pos hD]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun _ _ => hb _)).trans_eq (by simp))) hD.le
end

lemma volPos {d l : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β) : 0 < vol d l β := by
  have hv := V_pos d l
  unfold vol
  positivity

def edgeAv (d l : ℕ) (f : E d l → ℝ) := (∑ u, f u) / ((d:ℝ)*V d l)

lemma edgeBdd {d l : ℕ} (hd : 3 ≤ d) {f : E d l → ℝ} (hf : ∀ u, |f u| ≤ 1) :
    |edgeAv d l f| ≤ 1 := by
  have hv := V_pos d l
  have h : 0 < (d:ℝ)*V d l := by positivity
  rw [edgeAv, abs_div, abs_of_pos h, div_le_iff₀ h,one_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun _ _ => hf _)).trans_eq (by simp [mul_comm]))

def atEdge {d l : ℕ} (f : Y → ℝ) (w : Z d l) (a : ℝ) :=
  edgeAv d l (fun u => f (score ((u,a)::w)))

lemma atEdgeMeas {d l : ℕ} {f : Y → ℝ} (hm : Measurable (fun w : Z d l => f (score w))) :
    Measurable (fun p : Z d l × ℝ => atEdge f p.1 p.2) := by
  unfold atEdge edgeAv
  refine (Finset.measurable_fun_sum _ fun u _ => ?_).div_const _
  exact hm.comp (consMeas.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst))

lemma atEdgeBdd {d l : ℕ} (hd : 3 ≤ d) {f : Y → ℝ} (hf : ∀ y, |f y| ≤ 1)
    (w : Z d l) (a : ℝ) : |atEdge f w a| ≤ 1 := edgeBdd hd (fun _ => hf _)


def Starts (d l : ℕ) (β : ℝ) :=
  ∀ f : Z d l → ℝ, Measurable f → (∃ C : ℝ, ∀ w, |f w| ≤ C) →
    zAvg β f = ∫ w, f w ∂clocks d l β

def Adds (d l : ℕ) (β : ℝ) :=
  ∀ f : E d l × ℝ → ℝ, Measurable f → (∃ C : ℝ, ∀ w, |f w| ≤ C) →
    (∫ z, f z ∂mark d l β) = (∑ u : E d l, ∫ t in (0:ℝ)..β, f (u,t)) / vol d l β

lemma capInt {d l : ℕ} {f : Z d l → ℝ} (hm : Measurable f)
    {C : ℝ} (hf : ∀ w, |f w| ≤ C) {β : ℝ} (n : ℕ) (e : Fin n → E d l) :
    IntegrableOn (fun t => f (tagged e t)) (Set.Icc 0 (fun _ => β)) := by
  have hi : Measurable (fun t : Fin n → ℝ => f (tagged e t)) :=
    hm.comp (ofFnM.comp (measurable_pi_iff.mpr fun i =>
      (measurable_const (a:=e i)).prodMk (measurable_pi_apply i)))
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : Fin n → ℝ) (fun _ => β))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  unfold IntegrableOn
  exact intBdd _ hi (fun _ => hf _)

lemma baseCollect {d l : ℕ} {β : ℝ} (hb : 0 < β) (hs : Starts d l β)
    (f : Y → ℝ) (hm : Measurable (fun w : Z d l => f (score w)))
    {C : ℝ} (hf : ∀ y, |f y| ≤ C) :
    (∫ w, f (score w) ∂clocks d l β) =
      avg d l β (fun σ => f (ranks d l σ)) := by
  rw [←hs _ hm ⟨C, fun _ => hf _⟩]
  exact edgeCollect _ _ hb 0 _ _ (capInt hm (fun _ => hf _))
    (by intro n t j e he _; rw [he])

lemma edgeLin {d l : ℕ} (_hd : 3 ≤ d) {β : ℝ} (hb : 0 < β) (ha : Adds d l β)
    {f : Y → ℝ} (hm : Measurable (fun w : Z d l => f (score w)))
    (hf : ∀ y, |f y| ≤ 1) (w : Z d l) :
    plus (mark d l β) (fun z => f (score z)) w =
       (∫ a in Set.Ioc 0 β, atEdge f w a) / β := by
  have hm' : Measurable (fun z : E d l × ℝ => f (score (z :: w))) :=
    hm.comp (consMeas.comp (measurable_id.prodMk (measurable_const (a:=w))))
  rw [plus, ha _ hm' ⟨1,fun _ => hf _⟩]
  simp_rw [intervalIntegral.integral_of_le hb.le]
  unfold atEdge edgeAv vol
  simp only [integral_div]
  rw [integral_finsetSum _ (fun i _ => ?_)]
  · ring
  · exact intBdd _ (hm'.comp ((measurable_const (a:=i)).prodMk measurable_id))
      (fun _ => hf _)


lemma cutFubini {d l : ℕ} {β : ℝ} (hb : 0 < β) (hs : Starts d l β)
    [IsProbabilityMeasure (clocks d l β)] (aF : Z d l → ℝ → ℝ)
    (G : Perm (X d l) → ℝ)
    (hm : Measurable (fun p : Z d l × ℝ => aF p.1 p.2))
    {C : ℝ} (hf : ∀ w a, |aF w a| ≤ C)
    (h : ∀ (a : ℝ) n (t : Fin n → ℝ) (j : Fin n ≃ Fin n) (e : Fin n → E d l),
      score (tagged e t) = ranks d l (net d l n (e ∘ j)) →
      (∀ u, score ((u,a)::tagged e t) =
        ranks d l (step d l u * net d l n (e ∘ j))) →
      aF (tagged e t) a = G (net d l n (e ∘ j))) :
    (∫ w, (∫ a in Set.Ioc 0 β, aF w a) / β ∂clocks d l β) = avg d l β G := by
  have hi := intBdd ((clocks d l β).prod (volume.restrict (Set.Ioc 0 β))) hm
    (fun _ => hf _ _)
  have he (a : ℝ) : (∫ w, aF w a ∂clocks d l β) = avg d l β G := by
    have m : Measurable (fun w => aF w a) :=
      hm.comp (measurable_id.prodMk measurable_const)
    rw [←hs _ m ⟨C,fun _ => hf _ a⟩]
    exact edgeCollect d l hb a _ _ (capInt m (fun _ => hf _ a)) (h a)
  rw [integral_div, integral_integral_swap hi]
  simp_rw [he]
  simp [hb.le, hb.ne', mul_comm β]


lemma palmErase {A : Type} {n : ℕ} (v : Fin (n+1) → A) (i : Fin (n+1)) :
    (List.ofFn v).eraseIdx i.val = List.ofFn (fun j => v (i.succAbove j)) := by
  have hi : i.val < (List.ofFn v).length := by simpa using i.isLt
  refine List.ext_getElem (by rw [List.length_eraseIdx_of_lt hi, List.length_ofFn, List.length_ofFn]; rfl) ?_
  intro j hj hj'
  by_cases h : j < i.val
  · rw [List.getElem_eraseIdx_of_lt hj h, List.getElem_ofFn, List.getElem_ofFn,
      Fin.succAbove_of_castSucc_lt _ _ (by exact h)]
    rfl
  · rw [List.getElem_eraseIdx_of_ge hj (le_of_not_gt h), List.getElem_ofFn, List.getElem_ofFn,
      Fin.succAbove_of_le_castSucc _ _ (by exact le_of_not_gt h)]
    rfl

lemma palmFinite {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (D : ℝ) (f g : List A → ℝ)
    (hs : ∀ u v : List A, u.Perm v → g u = g v) (n : ℕ)
    (hi : Integrable (fun p : A × (Fin n → A) => f (List.ofFn p.2) * g (p.1 :: List.ofFn p.2))
      (μ.prod (Measure.pi (fun _ : Fin n => μ)))) :
    (∫ v : Fin (n+1) → A, minus D f (List.ofFn v) * g (List.ofFn v)
      ∂Measure.pi (fun _ : Fin (n+1) => μ)) =
    ((n:ℝ)+1) / D * ∫ v : Fin n → A, f (List.ofFn v) * plus μ g (List.ofFn v)
      ∂Measure.pi (fun _ : Fin n => μ) := by
  let H (p : A × (Fin n → A)) := f (List.ofFn p.2) * g (p.1 :: List.ofFn p.2)
  let T (i : Fin (n+1)) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A) i
  have hp (i : Fin (n+1)) : MeasurePreserving (T i)
      (Measure.pi (fun _ : Fin (n+1) => μ)) (μ.prod (Measure.pi (fun _ : Fin n => μ))) :=
    measurePreserving_piFinSuccAbove (α := fun _ => A) (fun _ => μ) i
  have he (v : Fin (n+1) → A) (i : Fin (n+1)) :
      f ((List.ofFn v).eraseIdx i.val) * g (List.ofFn v) = H (T i v) := by
    have hi' : i.val < (List.ofFn v).length := by simpa using i.isLt
    have eq := hs _ _ (List.getElem_cons_eraseIdx_perm hi')
    rw [List.getElem_ofFn, palmErase] at eq
    rw [palmErase, ← eq]
    rfl
  have hsum (v : Fin (n+1) → A) :
      minus D f (List.ofFn v) * g (List.ofFn v) = (∑ i, H (T i v)) / D := by
    unfold minus
    rw [Fin.sum_univ_eq_sum_range (fun k => f ((List.ofFn v).eraseIdx k)),
      List.length_ofFn, ← Fin.sum_univ_eq_sum_range, div_mul_eq_mul_div, Finset.sum_mul]
    exact congrArg (fun x => x / D) (Finset.sum_congr rfl fun i _ => he v i)
  have hint (i : Fin (n+1)) : Integrable (fun v => H (T i v))
      (Measure.pi (fun _ : Fin (n+1) => μ)) :=
    (hp i).integrable_comp_of_integrable (g := H) hi
  simp_rw [hsum]
  rw [integral_div, integral_finsetSum _ (fun i _ => hint i)]
  simp_rw [fun i => (hp i).integral_comp' H]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    integral_prod_symm H hi]
  simp only [H, integral_const_mul, plus, Nat.cast_add, Nat.cast_one]
  ring

lemma palm {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    {D : ℝ} (hD : 0 < D) (f g : List A → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hs : ∀ u v : List A, u.Perm v → g u = g v)
    (hi : Integrable (fun w => minus D f w * g w) (law μ D))
    (hj : Integrable (fun w => f w * plus μ g w) (law μ D))
    (bf : ∀ n : ℕ, ∃ C : ℝ, ∀ w : List A, w.length = n → |f w| ≤ C)
    (bg : ∀ n : ℕ, ∃ C : ℝ, ∀ w : List A, w.length = n → |g w| ≤ C) :
    (∫ w, minus D f w * g w ∂law μ D) = ∫ w, f w * plus μ g w ∂law μ D := by
  have hp : Measurable (plus μ g) :=
    ((hg.comp consMeas).stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  have hi' := lawHasSum μ hD (fun w => minus D f w * g w) ((minusMeas D hf).mul hg) hi
  have hj' := lawHasSum μ hD (fun w => f w * plus μ g w) (hf.mul hp) hj
  have hshift := (hasSum_nat_add_iff' 1).mpr hi'
  have hzero (v : Fin 0 → A) : minus D f (List.ofFn v) * g (List.ofFn v) = 0 := by
    simp [minus]
  simp only [Finset.sum_range_one, hzero, integral_zero, mul_zero, sub_zero] at hshift
  refine hshift.unique (hj'.congr_fun ?_)
  intro n
  obtain ⟨C,hC⟩ := bf n
  obtain ⟨B,hB⟩ := bg (n+1)
  have hiProd : Integrable (fun p : A × (Fin n → A) =>
      f (List.ofFn p.2) * g (p.1 :: List.ofFn p.2)) (μ.prod (Measure.pi (fun _ : Fin n => μ))) := by
    have hm : Measurable (fun p : A × (Fin n → A) => f (List.ofFn p.2) * g (p.1 :: List.ofFn p.2)) :=
      (hf.comp (ofFnMeas.comp measurable_snd)).mul
        (hg.comp (consMeas.comp (measurable_fst.prodMk (ofFnMeas.comp measurable_snd))))
    refine Integrable.of_bound hm.aestronglyMeasurable (C * B) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have ha := hC (List.ofFn p.2) List.length_ofFn
    have hb := hB (p.1 :: List.ofFn p.2) (by rw [List.length_cons, List.length_ofFn])
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  rw [palmFinite μ D f g hs n hiProd, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp




lemma scoreMeas {d l : ℕ} : Measurable (score (d:=d) (l:=l)) := by
  have hu : Measurable (fun w : Z d l => ranks d l ((w.map (fun a => step d l a.1)).reverse.prod)) := by
    rw [listMeas]
    intro n
    let g (e : Fin n → E d l) := ranks d l (((List.ofFn e).map (step d l)).reverse.prod)
    have hg : Measurable g := measurable_of_countable _
    have hproj : Measurable (fun v : Fin n → E d l × ℝ => fun i => (v i).1) :=
      Measurable.of_eval fun i => (measurable_pi_apply i).fst
    simpa only [Function.comp_def, g, List.map_ofFn] using hg.comp hproj
  exact hu.comp sortedMeas

lemma sortedPerm {E : Type} (w v : List (E × ℝ)) (hp : w.Perm v) (hv : valid w) :
    sorted w = sorted v := by
  let r : E × ℝ → E × ℝ → Prop := fun a b => decide (a.2 ≤ b.2) = true
  let _ : IsTrans (E × ℝ) r := ⟨fun a b c => by simp only [r, decide_eq_true_eq]; exact le_trans⟩
  let _ : Std.Total r := ⟨fun a b => by simp only [r, decide_eq_true_eq]; exact le_total _ _⟩
  have h₁ := List.perm_insertionSort r w
  have h₂ := List.perm_insertionSort r v
  refine (h₁.trans (hp.trans h₂.symm)).eq_of_pairwise ?_
    (List.pairwise_insertionSort r w) (List.pairwise_insertionSort r v)
  intro a b ha hb hab hba
  simp only [r, decide_eq_true_eq] at hab hba
  exact List.inj_on_of_nodup_map hv (h₁.mem_iff.mp ha) (hp.mem_iff.mpr (h₂.mem_iff.mp hb))
    (le_antisymm hab hba)

lemma scorePerm {d l : ℕ} (w v : Z d l) (hp : w.Perm v) (hv : valid w) :
    score w = score v := by
  unfold score perm
  rw [sortedPerm w v hp hv]

lemma validErase {E : Type} {w : List (E × ℝ)} (hw : valid w) (i : ℕ) :
    valid (w.eraseIdx i) :=
  List.Nodup.sublist ((w.eraseIdx_sublist i).map _) hw

lemma lawValid {E : Type} [MeasurableSpace E] (μ : Measure (E × ℝ))
    [IsProbabilityMeasure μ] (hn : ∀ t : ℝ, μ.map Prod.snd {t} = 0) (D : ℝ) :
    ∀ᵐ w ∂law μ D, valid w := by
  rw [lawSum, Measure.ae_sum_iff]
  intro n
  apply Measure.ae_smul_measure
  rw [iid, ae_map_iff ofFnMeas.aemeasurable validMeas]
  simp only [valid, List.map_ofFn, List.nodup_ofFn, Function.Injective, Function.comp_apply]
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases hij : i = j
  · exact ae_of_all _ fun _ _ => hij
  let ν := Measure.pi (fun _ : Fin n => μ)
  let t (i : Fin n) (v : Fin n → E × ℝ) := (v i).2
  have ht (i : Fin n) : Measurable (t i) := (measurable_pi_apply i).snd
  have hm (i : Fin n) : ν.map (t i) = μ.map Prod.snd := by
    change ν.map (Prod.snd ∘ Function.eval i) = _
    rw [← Measure.map_map measurable_snd (measurable_pi_apply i),
      (measurePreserving_eval (fun _ : Fin n => μ) i).map_eq]
  have hi : IndepFun (t i) (t j) ν :=
    (iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ => Prod.snd)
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

lemma clocks_valid (d l : ℕ) (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β) :
    ∀ᵐ w ∂clocks d l β, valid w := by
  let _ : NeZero d := ⟨by omega⟩
  let _ : IsProbabilityMeasure (ProbabilityTheory.cond (Measure.count : Measure (E d l)) Set.univ) :=
    cond_isProbabilityMeasure (by simp; omega)
  let _ : IsProbabilityMeasure (ProbabilityTheory.cond volume (Set.Ioc 0 β)) :=
    cond_isProbabilityMeasure_of_finite (by simp [Real.volume_Ioc, hb])
      (by simp [Real.volume_Ioc])
  let _ : IsProbabilityMeasure (mark d l β) := by unfold mark; infer_instance
  apply lawValid
  intro t
  rw [mark, Measure.map_snd_prod, measure_univ, one_smul]
  simp [ProbabilityTheory.cond]

def eraseSum {B : Type} (f : List B → ℝ) (w : List B) := ∑ i : Fin w.length, f (w.eraseIdx i.val)

lemma eraseSum_cons {B : Type} (f : List B → ℝ) (a : B) (w : List B) :
    eraseSum f (a :: w) = f w + eraseSum (fun v => f (a :: v)) w := by
  simp [eraseSum, Fin.sum_univ_succ]

lemma eraseSumPerm {B : Type} (f : List B → ℝ) (hf : ∀ w v : List B, w.Perm v → f w = f v)
    (w v : List B) (hp : w.Perm v) : eraseSum f w = eraseSum f v := by
  induction hp generalizing f with
  | nil => rfl
  | cons a hp ih =>
      rw [eraseSum_cons, eraseSum_cons, hf _ _ hp, ih (fun w => f (a :: w))
        (fun u v h => hf _ _ (h.cons a))]
  | swap a b w =>
      rw [eraseSum_cons, eraseSum_cons, eraseSum_cons, eraseSum_cons]
      rw [← add_assoc, ← add_assoc, add_comm (f (a :: w)) (f (b :: w))]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => hf _ _ (List.Perm.swap _ _ _)
  | trans _ _ ih ij => exact (ih _ hf).trans (ij _ hf)

lemma minusPerm {B : Type} (D : ℝ) {f : List B → ℝ} (hf : ∀ w v : List B, w.Perm v → f w = f v)
    (w v : List B) (hp : w.Perm v) : minus D f w = minus D f v :=
  congrArg (fun x : ℝ => x / D) (eraseSumPerm f hf w v hp)

lemma minusValidPerm {E : Type} (D : ℝ) {f : List (E × ℝ) → ℝ}
    (hf : ∀ w v : List (E × ℝ), w.Perm v → valid w → f w = f v)
    (w v : List (E × ℝ)) (hp : w.Perm v) (hv : valid w) :
    minus D f w = minus D f v := by
  let g := fun w => if valid w then f w else 0
  have hg (u v : List (E × ℝ)) (h : u.Perm v) : g u = g v := by
    have he : valid u ↔ valid v := (h.map Prod.snd).nodup_iff
    by_cases hu : valid u
    · simp [g, hu, he.mp hu, hf u v h hu]
    · simp [g, hu, mt he.mpr hu]
  have hgf (u : List (E × ℝ)) (h : valid u) : minus D g u = minus D f u := by
    unfold minus
    exact congrArg (fun x : ℝ => x / D)
      (Finset.sum_congr rfl fun i _ => by simp [g, validErase h i.val])
  rw [← hgf w hv, ← hgf v ((hp.map Prod.snd).nodup_iff.mp hv), minusPerm D hg w v hp]




lemma markCard (d l : ℕ) :
    (Measure.count : Measure (E d l)) Set.univ = (↑d : ℝ≥0∞) * V d l := by
  rw [Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  simp only [E, X, V, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card,
    Nat.cast_mul, mul_comm]

lemma markVolPos (d l : ℕ) (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β) :
    0 < vol d l β := by
  have hd' : 0 < d := by omega
  unfold vol V
  positivity

lemma markProb (d l : ℕ) (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β) :
    IsProbabilityMeasure (mark d l β) := by
  have hd' : 0 < d := by omega
  have h₁ : (Measure.count : Measure (E d l)) Set.univ ≠ 0 := by
    rw [markCard, V]
    positivity
  have h₂ : (volume : Measure ℝ) (Set.Ioc 0 β) ≠ 0 := by
    rw [Real.volume_Ioc, sub_zero]
    positivity
  have h₃ : (volume : Measure ℝ) (Set.Ioc 0 β) ≠ ∞ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  let _ := cond_isProbabilityMeasure h₁
  let _ := cond_isProbabilityMeasure_of_finite h₂ h₃
  unfold mark
  infer_instance

lemma markRaw (d l : ℕ) {β : ℝ} (hb : 0 < β) :
    mark d l β = (ENNReal.ofReal (vol d l β))⁻¹ •
      (Measure.count.prod ((volume : Measure ℝ).restrict (Set.Ioc 0 β))) := by
  have hm : ENNReal.ofReal (vol d l β) =
      (Measure.count : Measure (E d l)) Set.univ * (volume : Measure ℝ) (Set.Ioc 0 β) := by
    rw [markCard, Real.volume_Ioc, sub_zero, vol,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hb.le,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    ring
  rw [hm, ENNReal.mul_inv (Or.inr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (Or.inl (measure_ne_top _ _)), mark, ProbabilityTheory.cond, ProbabilityTheory.cond,
    Measure.restrict_univ, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]

lemma markAvg (d l : ℕ) (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β) (f : E d l × ℝ → ℝ)
    (hf : Measurable f) (hbound : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    (∫ x, f x ∂mark d l β) = (∑ u : E d l, ∫ a in (0:ℝ)..β, f (u,a)) / vol d l β := by
  obtain ⟨C,hC⟩ := hbound
  have hi : Integrable f (Measure.count.prod (volume.restrict (Set.Ioc 0 β))) :=
    Integrable.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  rw [markRaw d l hb, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal
    (markVolPos d l hd hb).le, integral_prod f hi, integral_count, smul_eq_mul]
  simp only [intervalIntegral.integral_of_le hb.le, div_eq_mul_inv, mul_comm]


lemma markPiRaw (d l : ℕ) (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β) (n : ℕ) :
    Measure.pi (fun _ : Fin n => mark d l β) =
      ((ENNReal.ofReal (vol d l β))⁻¹)^n •
        Measure.pi (fun _ : Fin n =>
          (Measure.count : Measure (E d l)).prod (volume.restrict (Set.Ioc 0 β))) := by
  let _ := markProb d l hd hb
  apply Measure.pi_eq
  intro s _
  rw [smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [markRaw d l hb, smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma markTimePi (n : ℕ) (β : ℝ) :
    Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Ioc 0 β)) =
      volume.restrict (Set.Icc (0:Fin n → ℝ) (fun _ => β)) := by
  simp_rw [restrict_Ioc_eq_restrict_Icc]
  rw [←Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  rfl

lemma markCountPi (d l n : ℕ) :
   Measure.pi (fun _ : Fin n => (Measure.count : Measure (E d l))) = Measure.count := by
  apply Measure.ext_of_singleton
  intro x
  simp only [Measure.pi_singleton, Measure.count_singleton, Finset.prod_const_one]

lemma markPiAvg (d l : ℕ) (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β) (n : ℕ)
    (f : Z d l → ℝ) (hf : Measurable f) (hbound : ∃ C:ℝ, ∀ x, |f x| ≤ C) :
    (∫ v : Fin n → E d l × ℝ, f (List.ofFn v) ∂Measure.pi (fun _ : Fin n => mark d l β)) =
      (∑ e : Fin n → E d l, ∫ t in Set.Icc (0:Fin n → ℝ) (fun _ => β), f (tagged e t)) /
        (vol d l β)^n := by
  obtain ⟨C,hC⟩ := hbound
  let u := MeasurableEquiv.arrowProdEquivProdArrow (E d l) ℝ (Fin n)
  let g := fun x : (Fin n → E d l) × (Fin n → ℝ) => f (List.ofFn (u.symm x))
  have hm : Measurable g := (hf.comp ofFnM).comp u.symm.measurable
  have he := (measurePreserving_arrowProdEquivProdArrow (E d l) ℝ (Fin n)
    (fun _ => Measure.count) (fun _ => volume.restrict (Set.Ioc 0 β))).symm
  have hi : Integrable g ((Measure.pi (fun _ : Fin n => (Measure.count : Measure (E d l)))).prod
    (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Ioc 0 β)))) :=
    Integrable.of_bound hm.aestronglyMeasurable C
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC _)
  rw [markPiRaw d l hd hb n, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (markVolPos d l hd hb).le, smul_eq_mul,
    ← he.integral_comp' (fun v => f (List.ofFn v)), integral_prod g hi,
    markCountPi, integral_count, markTimePi, div_eq_mul_inv, inv_pow, mul_comm]
  rfl


lemma startAvg (d l : ℕ) (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    (f : Z d l → ℝ) (hf : Measurable f) (hbound : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    Real.exp (-vol d l β) * (∑' n : ℕ, (1/(n.factorial:ℝ)) * ∑ e : Fin n → E d l,
      ∫ t in Set.Icc (0:Fin n → ℝ) (fun _ => β), f (List.ofFn (fun i => (e i,t i)))) =
      ∫ w, f w ∂clocks d l β := by
  have hv := markVolPos d l hd hb
  let _ := markProb d l hd hb
  let _ := lawProb (mark d l β) hv
  have hi : Integrable f (law (mark d l β) (vol d l β)) := by
    obtain ⟨C,hC⟩ := hbound
    exact Integrable.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  rw [clocks, lawAvgInt _ hv f hf hi]
  refine congrArg (fun r : ℝ => Real.exp (-vol d l β) * r) (tsum_congr fun n => ?_)
  rw [markPiAvg d l hd hb n f hf hbound]
  unfold tagged
  field_simp



end Air495
end

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory ProbabilityTheory Filter Topology
open Equiv (Perm)
open scoped Classical ENNReal NNReal
noncomputable section
namespace Air495
open WindowCouplingQ31

lemma scoreAny {d l : ℕ} (f : Y → ℝ) : Measurable (fun w : Z d l => f (score w)) := by
  have hu : Measurable (fun w : Z d l => f (ranks d l ((w.map (fun a => step d l a.1)).reverse.prod))) := by
    rw [listMeas]
    intro n
    let g (e : Fin n → E d l) := f (ranks d l (((List.ofFn e).map (step d l)).reverse.prod))
    have hg : Measurable g := measurable_of_countable _
    have hproj : Measurable (fun v : Fin n → E d l × ℝ => fun i => (v i).1) :=
      Measurable.of_eval fun i => (measurable_pi_apply i).fst
    simpa only [Function.comp_def, g, List.map_ofFn] using hg.comp hproj
  exact hu.comp sortedMeas

lemma clockProb (d l : ℕ) (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β) :
    IsProbabilityMeasure (clocks d l β) := by
  have := markProb d l hd hb
  exact lawProb _ (volPos hd hb)

lemma edgeSwap {d l : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    {f g : Y → ℝ} (hf : ∀ y, |f y| ≤ 1) (hg : ∀ y, |g y| ≤ 1) :
    (∫ w, g (score w) * plus (mark d l β) (fun z => f (score z)) w ∂clocks d l β) =
      avg d l β (fun σ => g (ranks d l σ) * edgeOp d l f σ) := by
  have := clockProb d l hd hb
  have ha : Adds d l β := markAvg d l hd hb
  have hs : Starts d l β := startAvg d l hd hb
  refine Eq.trans ?_ (cutFubini hb hs (fun w a => g (score w)*atEdge f w a)
    (fun σ => g (ranks d l σ) * edgeOp d l f σ)
    (((scoreAny g).comp measurable_fst).mul (atEdgeMeas (scoreAny f)))
    (C:=1) ?_ ?_)
  · refine integral_congr_ae (ae_of_all _ (fun w => ?_))
    dsimp only
    rw [edgeLin hd hb ha (scoreAny f) hf, integral_const_mul, mul_div_assoc]
  · intro w a
    simp only [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg _)).trans (atEdgeBdd hd hf _ _)
  · intro a n t j e he hi
    unfold atEdge edgeAv edgeOp
    simp only [he, hi]

lemma measAtSnd {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    (g : U → V → ℝ) (h : Measurable (fun p : U × V => g p.1 p.2)) (u : U) :
    Measurable (g u) := h.comp ((measurable_const (a:=u)).prodMk (measurable_id (α:=V)))

lemma edgeInt {d l : ℕ} (hd : 3 ≤ d) {f : Y → ℝ} (hf : ∀ y, |f y| ≤ 1)
    (w : Z d l) (β : ℝ) : IntegrableOn (atEdge f w) (Set.Ioc 0 β) := by
  have hm : Measurable (atEdge f w) := by
    exact measAtSnd (@atEdge d l f) (atEdgeMeas (scoreAny f)) w
  exact intBdd (volume.restrict (Set.Ioc 0 β)) hm (atEdgeBdd hd hf w)

lemma edgeGap {d l : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    {f g : Y → ℝ} (hf : ∀ y, |f y| ≤ 1) (hg : ∀ y, |g y| ≤ 1) :
    (∫ w, |plus (mark d l β) (fun z => f (score z)) w - g (score w)| ∂clocks d l β) ≤
      avg d l β (fun σ => |edgeOp d l f σ - g (ranks d l σ)|) := by
  have := clockProb d l hd hb
  have := markProb d l hd hb
  have ha : Adds d l β := markAvg d l hd hb
  have hs : Starts d l β := startAvg d l hd hb
  have hC : ∀ (w : Z d l) (a : ℝ), |atEdge f w a - g (score w)| ≤ 2 :=
    fun w a => (abs_sub _ _).trans (by linarith [atEdgeBdd hd hf w a,hg (score w)])
  have hM : Measurable (fun p : Z d l × ℝ => atEdge f p.1 p.2 - g (score p.1)) :=
    (atEdgeMeas (scoreAny f)).sub ((scoreAny g).comp measurable_fst)
  refine le_of_le_of_eq ?_ (cutFubini hb hs (fun w a => |atEdge f w a - g (score w)|)
    (fun σ => |edgeOp d l f σ - g (ranks d l σ)|) hM.abs (C:=2)
    (fun w a => (abs_abs _).le.trans (hC w a)) ?_)
  · have hU := intBdd ((clocks d l β).prod (volume.restrict (Set.Ioc 0 β))) hM.abs
      (fun _ => (abs_abs _).le.trans (hC _ _))
    refine integral_mono (intBdd _ (((plusMeas _ (scoreAny f)).sub (scoreAny g)).abs)
      (C:=2) (fun w => ?_)) (hU.integral_prod_left.div_const _) (fun w => ?_)
    · rw [abs_abs]
      exact (abs_sub _ _).trans ((add_le_add
        (plusBdd (mark d l β) (scoreAny f) (fun _ => hf _) w) (hg _)).trans (by norm_num))
    · rw [edgeLin hd hb ha (scoreAny f) hf]
      have hu : IntegrableOn (atEdge f w) (Set.Ioc 0 β) :=
        edgeInt hd hf w β
      have hi : (∫ a in Set.Ioc 0 β, atEdge f w a - g (score w)) / β =
          (∫ a in Set.Ioc 0 β, atEdge f w a) / β - g (score w) := by
        rw [integral_sub hu (integrable_const _)]
        simp [hb.le, hb.ne', sub_div, mul_comm β]
      rw [←hi,abs_div,abs_of_pos hb]
      exact div_le_div_of_nonneg_right (abs_integral_le_integral_abs) hb.le
  · intro a n t j e he hi
    unfold atEdge edgeAv edgeOp
    simp only [he, hi]

end Air495
end

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory ProbabilityTheory Filter Topology
open Equiv (Perm)
open scoped Classical ENNReal NNReal
noncomputable section
namespace Air495
open WindowCouplingQ31
def rate {d l : ℕ} (β : ℝ) (w : Z d l) : ℝ := 1 + cnt (vol d l β) w
def term (d l : ℕ) (β T : ℝ) (F : (ℝ → Y) → ℝ) (n : ℕ) (u : ℝ) (w : Z d l) (q : ℝ → Y) : ℝ :=
  let base := fun (a : ℝ) (v : Z d l) (b : ℝ → Y) => Real.exp (-(T-a)*rate β v)*F b
  let go := fun (h : ℝ → Z d l → (ℝ → Y) → ℝ) (a : ℝ) (v : Z d l) (b : ℝ → Y) =>
    ∫ t in a..T, Real.exp (-(t-a)*rate β v) *
     (let next := fun z : Z d l => h t z (fun s => if s < t then b s else score z)
      ((∑ e : E d l, ∫ c in (0:ℝ)..β, next ((e,c)::v)) +
       ∑ i : Fin v.length, next (v.eraseIdx i.val))/vol d l β)
  (go^[n] base) u w q

def piece (d l : ℕ) (β T : ℝ) (F : (ℝ → Y) → ℝ) (n : ℕ) (w : Z d l) : ℝ :=
  term d l β T F n 0 w (fun _ => score w)

def whole (d l : ℕ) (β T : ℝ) (F : (ℝ → Y) → ℝ) (w : Z d l) : ℝ :=
  ∑' n : ℕ, piece d l β T F n w

end Air495
end

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory ProbabilityTheory Filter Topology
open Equiv (Perm)
open scoped Classical ENNReal NNReal
noncomputable section
namespace Air495
open WindowCouplingQ31

section PalmTwo
variable {A : Type} [MeasurableSpace A]

lemma palmPlusFinite (μ : Measure A) [IsProbabilityMeasure μ]
    {u : List A → ℝ} {C : ℝ} (hu : Measurable u) (bu : ∀ w, |u w| ≤ C) (n : ℕ) :
    (∫ v : Fin n → A, plus μ u (List.ofFn v) ∂Measure.pi (fun _ : Fin n => μ)) =
    ∫ v : Fin (n+1) → A, u (List.ofFn v) ∂Measure.pi (fun _ : Fin (n+1) => μ) := by
  let H (p : A × (Fin n → A)) := u (p.1 :: List.ofFn p.2)
  let T := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A) 0
  have hp : MeasurePreserving T (Measure.pi (fun _ : Fin (n+1) => μ))
      (μ.prod (Measure.pi (fun _ : Fin n => μ))) :=
    measurePreserving_piFinSuccAbove (α := fun _ => A) (fun _ => μ) 0
  have hi : Integrable H (μ.prod (Measure.pi (fun _ : Fin n => μ))) :=
    intBdd _ (hu.comp (consMeas.comp (measurable_fst.prodMk (ofFnMeas.comp measurable_snd))))
      (fun _ => bu _)
  have he (v : Fin (n+1) → A) : u (List.ofFn v) = H (T v) := by
    change u (List.ofFn v) = u (v 0 :: List.ofFn (fun j => v ((0 : Fin (n+1)).succAbove j)))
    rw [List.ofFn_succ, Fin.succAbove_zero]
  simp_rw [he]
  rw [hp.integral_comp' H, integral_prod_symm H hi]
  rfl

lemma palmPlus (μ : Measure A) [IsProbabilityMeasure μ] {D : ℝ} (hD : 0 < D)
    {u : List A → ℝ} {C : ℝ} (hu : Measurable u) (bu : ∀ w, |u w| ≤ C) :
    (∫ w, plus μ u w ∂law μ D) = ∫ w, cnt D w * u w ∂law μ D := by
  let _ := lawProb μ hD
  have hm : Measurable (fun w : List A => cnt D w * u w) :=
    ((measurable_of_countable (fun n : ℕ => (n:ℝ) / D)).comp lengthMeas).mul hu
  have hi : Integrable (fun w : List A => cnt D w * u w) (law μ D) := by
    refine ((lawCnt μ hD).1.mul_const C).mono' hm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cntNonneg hD w)]
    exact mul_le_mul_of_nonneg_left (bu w) (cntNonneg hD w)
  have h1 := lawHasSum μ hD (plus μ u) (plusMeas μ hu)
    (intBdd _ (plusMeas μ hu) (plusBdd μ hu bu))
  have h2 := lawHasSum μ hD _ hm hi
  have hshift := (hasSum_nat_add_iff' 1).mpr h2
  have hzero (v : Fin 0 → A) : cnt D (List.ofFn v) * u (List.ofFn v) = 0 := by
    simp [cnt]
  simp only [Finset.sum_range_one, hzero, integral_zero, mul_zero, sub_zero] at hshift
  symm
  refine hshift.unique (h1.congr_fun ?_)
  intro n
  rw [palmPlusFinite μ hu bu n, Nat.factorial_succ, pow_succ]
  simp only [cnt, List.length_ofFn, integral_const_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

lemma palmMinus (μ : Measure A) [IsProbabilityMeasure μ] {D : ℝ} (hD : 0 < D)
    {u : List A → ℝ} {C : ℝ} (hu : Measurable u) (bu : ∀ w, |u w| ≤ C) :
    (∫ w, minus D u w ∂law μ D) = ∫ w, u w ∂law μ D := by
  let _ := lawProb μ hD
  have hi : Integrable (minus D u) (law μ D) := by
    refine ((lawCnt μ hD).1.mul_const C).mono' (minusMeas D hu).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, minus, abs_div, abs_of_pos hD, cnt, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hD.le
    exact (Finset.sum_le_sum (fun _ _ => bu _)).trans_eq (by simp)
  have hb (w : List A) : plus μ (fun _ => 1) w = 1 := by simp [plus]
  simpa only [hb, mul_one] using palm μ hD u (fun _ => 1) hu measurable_const
    (fun _ _ _ => rfl) (by simpa only [mul_one] using hi)
    (by simpa only [hb, mul_one] using intBdd (law μ D) hu bu)
    (fun _ => ⟨C, fun w _ => bu w⟩) (fun _ => ⟨1, fun w _ => by simp⟩)

lemma palmExchange (μ : Measure A) [IsProbabilityMeasure μ] (D : ℝ)
    {u : List A → ℝ} {C : ℝ} (hu : Measurable u) (bu : ∀ w, |u w| ≤ C) (w : List A) :
    plus μ (minus D u) w = minus D (plus μ u) w + u w / D := by
  have h (x : A) : minus D u (x :: w) =
      (u w + ∑ i : Fin w.length, u (x :: w.eraseIdx i.val)) / D :=
    congrArg (fun a => a / D) (eraseSum_cons u x w)
  have hi (i : Fin w.length) : Integrable (fun x => u (x :: w.eraseIdx i.val)) μ :=
    intBdd _ (hu.comp (consMeas.comp (measurable_id.prodMk measurable_const))) (fun _ => bu _)
  unfold plus
  simp_rw [h]
  rw [integral_div, integral_add (integrable_const _) (integrable_finsetSum _ (fun i _ => hi i)),
    integral_finsetSum _ (fun i _ => hi i), integral_const, probReal_univ, one_smul,
    minus, add_div, add_comm]

end PalmTwo

lemma clockMinus (d l : ℕ) (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    {u : Z d l → ℝ} {C : ℝ} (hu : Measurable u) (bu : ∀ w, |u w| ≤ C) :
    (∫ w, minus (vol d l β) u w ∂clocks d l β) = ∫ w, u w ∂clocks d l β := by
  let _ := markProb d l hd hb
  exact palmMinus (mark d l β) (markVolPos d l hd hb) hu bu

lemma clockPlus (d l : ℕ) (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    {u : Z d l → ℝ} {C : ℝ} (hu : Measurable u) (bu : ∀ w, |u w| ≤ C) :
    (∫ w, plus (mark d l β) u w ∂clocks d l β) =
      ∫ w, cnt (vol d l β) w * u w ∂clocks d l β := by
  let _ := markProb d l hd hb
  exact palmPlus (mark d l β) (markVolPos d l hd hb) hu bu


lemma palmValidCons (d l : ℕ) {β : ℝ} (hb : 0 < β)
    {w : Z d l} (hw : valid w) : ∀ᵐ x ∂mark d l β, valid (x :: w) := by
  let S := {t | t ∈ w.map Prod.snd}
  have hS : S.Finite := List.finite_toSet _
  have hn : mark d l β (Prod.snd ⁻¹' S) = 0 := by
    rw [← Measure.map_apply measurable_snd hS.measurableSet, markRaw d l hb,
      Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, smul_apply, smul_apply]
    simp [hS.countable.measure_zero (volume.restrict (Set.Ioc 0 β))]
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hn
  by_contra h
  exact hx (by
    change x.2 ∉ S at h
    exact List.nodup_cons.mpr ⟨h, hw⟩)

lemma palmClockRaw (d l : ℕ) (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    {f g : Z d l → ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ w, |f w| ≤ 1)
    (bg : ∀ n : ℕ, ∃ C : ℝ, ∀ w : Z d l, w.length = n → |g w| ≤ C)
    (sg : ∀ w v, w.Perm v → valid w → g w = g v)
    (hi : Integrable (fun w => minus (vol d l β) f w * g w) (clocks d l β))
    (hj : Integrable (fun w => f w * plus (mark d l β) g w) (clocks d l β)) :
    (∫ w, minus (vol d l β) f w * g w ∂clocks d l β) =
      ∫ w, f w * plus (mark d l β) g w ∂clocks d l β := by
  let _ := markProb d l hd hb
  let k (w : Z d l) := if valid w then g w else 0
  have hk : Measurable k := Measurable.ite validMeas hg measurable_const
  have sk (w v : Z d l) (hp : w.Perm v) : k w = k v := by
    have he : valid w ↔ valid v := (hp.map Prod.snd).nodup_iff
    by_cases hw : valid w
    · simp [k, hw, he.mp hw, sg w v hp hw]
    · simp [k, hw, mt he.mpr hw]
  have bk (n : ℕ) : ∃ C : ℝ, ∀ w : Z d l, w.length = n → |k w| ≤ C := by
    obtain ⟨C,hC⟩ := bg n
    refine ⟨max C 0, fun w hw => ?_⟩
    unfold k
    split
    · exact (hC w hw).trans (le_max_left _ _)
    · simp
  have ei : (fun w => minus (vol d l β) f w * g w) =ᵐ[clocks d l β]
      (fun w => minus (vol d l β) f w * k w) := by
    filter_upwards [clocks_valid d l hd hb] with w hw
    simp [k, hw]
  have ej : (fun w => f w * plus (mark d l β) g w) =ᵐ[clocks d l β]
      (fun w => f w * plus (mark d l β) k w) := by
    filter_upwards [clocks_valid d l hd hb] with w hw
    refine congrArg (fun t => f w * t) (integral_congr_ae ?_)
    filter_upwards [palmValidCons d l hb hw] with x hx
    simp [k, hx]
  rw [integral_congr_ae ei, integral_congr_ae ej]
  exact palm (mark d l β) (markVolPos d l hd hb) f k hf hk sk (hi.congr ei) (hj.congr ej)
    (fun _ => ⟨1, fun w _ => bf w⟩) bk


lemma clockMinusMulInt (d l : ℕ) (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    {f g : Z d l → ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ w, |f w| ≤ 1) (bg : ∀ w, |g w| ≤ 1) :
    Integrable (fun w => minus (vol d l β) f w * g w) (clocks d l β) := by
  let _ := markProb d l hd hb
  have hD := markVolPos d l hd hb
  refine (lawCnt (mark d l β) hD).1.mono' ((minusMeas _ hf).mul hg).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  simpa only [mul_one] using
    mul_le_mul (minusBdd hD bf w) (bg w) (abs_nonneg _) (cntNonneg hD w)

lemma clockAdj (d l : ℕ) (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    {f g : Z d l → ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ w, |f w| ≤ 1) (bg : ∀ w, |g w| ≤ 1)
    (sg : ∀ w v, w.Perm v → valid w → g w = g v) :
    (∫ w, minus (vol d l β) f w * g w ∂clocks d l β) =
      ∫ w, f w * plus (mark d l β) g w ∂clocks d l β := by
  let _ := markProb d l hd hb
  let _ : IsProbabilityMeasure (clocks d l β) := lawProb (mark d l β) (markVolPos d l hd hb)
  refine palmClockRaw d l hd hb hf hg bf (fun _ => ⟨1, fun w _ => bg w⟩) sg
    (clockMinusMulInt d l hd hb hf hg bf bg) ?_
  refine intBdd _ (hf.mul (plusMeas _ hg)) (C := 1) fun w => ?_
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul (bf w) (plusBdd (mark d l β) hg bg w)
    (abs_nonneg _) zero_le_one

lemma clockMinusSqInt (d l : ℕ) (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    {f : Z d l → ℝ} (hf : Measurable f) (bf : ∀ w, |f w| ≤ 1) :
    Integrable (fun w => (minus (vol d l β) f w)^2) (clocks d l β) := by
  let _ := markProb d l hd hb
  have hD := markVolPos d l hd hb
  have h1 := (lawCnt (mark d l β) hD).1.const_mul 2
  have h2 := (lawCnt2 (mark d l β) hD).1
  refine (h2.add h1).mono' ((minusMeas _ hf).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (minusBdd hD bf w) 2
  rw [sq_abs] at hh
  linarith

lemma clockSq (d l : ℕ) (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    {f : Z d l → ℝ} (hf : Measurable f) (bf : ∀ w, |f w| ≤ 1)
    (sf : ∀ w v, w.Perm v → valid w → f w = f v) :
    (∫ w, (minus (vol d l β) f w)^2 ∂clocks d l β) =
      (∫ w, (plus (mark d l β) f w)^2 ∂clocks d l β) +
        (∫ w, (f w)^2 ∂clocks d l β) / vol d l β := by
  let μ := mark d l β
  let D := vol d l β
  let P := clocks d l β
  have hD : 0 < D := markVolPos d l hd hb
  let _ : IsProbabilityMeasure μ := markProb d l hd hb
  let _ : IsProbabilityMeasure P := lawProb μ hD
  have bm (n : ℕ) : ∃ C : ℝ, ∀ w : Z d l, w.length = n → |minus D f w| ≤ C := by
    refine ⟨(n : ℝ) / D, fun w hw => ?_⟩
    simpa only [cnt, hw] using minusBdd hD bf w
  have hi : Integrable (fun w => minus D f w * minus D f w) P := by
    simpa only [sq] using clockMinusSqInt d l hd hb hf bf
  have h1 : Integrable (fun w => minus D (plus μ f) w * f w) P :=
    clockMinusMulInt d l hd hb (plusMeas μ hf) hf (plusBdd μ hf bf) bf
  have h2 : Integrable (fun w => (f w)^2 / D) P := by
    refine (intBdd P (hf.pow_const 2) (C := 1) ?_).div_const D
    intro w
    rw [abs_pow]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (bf w) 2
  have he : (fun w => f w * plus μ (minus D f) w) =
      (fun w => minus D (plus μ f) w * f w + (f w)^2 / D) := by
    funext w
    rw [palmExchange μ D hf bf w]
    ring
  have hj : Integrable (fun w => f w * plus μ (minus D f) w) P := by
    rw [he]
    exact h1.add h2
  have hr := palmClockRaw d l hd hb hf (minusMeas D hf) bf bm
    (minusValidPerm D sf) hi hj
  change (∫ w, minus D f w * minus D f w ∂P) =
    ∫ w, f w * plus μ (minus D f) w ∂P at hr
  rw [he, integral_add h1 h2, integral_div, clockAdj d l hd hb
    (plusMeas μ hf) hf (plusBdd μ hf bf) bf sf] at hr
  simpa only [sq, μ, D, P] using hr




open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory Filter Topology
open Path765 RefreshPath
open scoped Classical

def tailF (G : List (ℕ → ℝ) → ℝ) (w : List (ℕ → ℝ)) : ℝ := G w.tail

lemma tailObs {G : List (ℕ → ℝ) → ℝ} (hg : observable G) : observable (tailF G) := by
  refine ⟨fun _ => hg.1 _, ?_, ?_⟩
  · rintro (_|n)
    · simp only [List.ofFn_zero]
      exact measurable_const
    · simp only [tailF, List.ofFn_succ, List.tail_cons]
      exact (hg.2.1 n).comp (Measurable.of_eval fun i => measurable_pi_apply i.succ)
  · rintro (_|n) x y r hr hxy
    · simpa only [List.ofFn_zero, sub_self, abs_zero] using hr
    · simp only [tailF, List.ofFn_succ, List.tail_cons]
      exact hg.2.2 n _ _ r hr (fun i => hxy i.succ)

lemma balRecTail {k : ℕ} (u q : ℝ) (G : List Y → ℝ) (n : ℕ) (a : Y) (w : List Y) :
    recPath k u q (tailF G) n (a :: w) = recPath k u q G n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    funext π
    rw [rec_succ, rec_succ, List.cons_append, ih]

def balMix (k : ℕ) (q : ℝ) (f : Equiv.Perm (Fin k) → ℝ) (π : Equiv.Perm (Fin k)) :=
  (1-q) * f π + q * K_op k f π

lemma balFiniteTail (k : ℕ) (u q : ℝ) (G : List Y → ℝ) (n : ℕ) :
    finitePath k u q (tailF G) (n+1) = balMix k q (finitePath k u q G n) := by
  funext π
  change recPath k u q (tailF G) (n+1) [] π = _
  rw [rec_succ, List.nil_append, balRecTail]
  rfl

lemma balMixAdj (k : ℕ) (q : ℝ) (f g : Equiv.Perm (Fin k) → ℝ) :
    unifK k (fun π => balMix k q f π * g π) = unifK k (fun π => f π * balMix k q g π) := by
  have hl : (fun π => balMix k q f π * g π) =
      (fun π => (1-q) * (f π * g π) + q * (K_op k f π * g π)) := by
    funext π
    unfold balMix
    ring
  have hr : (fun π => f π * balMix k q g π) =
      (fun π => (1-q) * (f π * g π) + q * (f π * K_op k g π)) := by
    funext π
    unfold balMix
    ring
  rw [hl, hr, unifK_add, unifK_add]
  simp only [unifK_smul, K_op_self_adjoint]

lemma balFinite (k : ℕ) (u q : ℝ) (G : List Y → ℝ) (n : ℕ) :
    unifK k (fun π => finitePath k u q (tailF G) (n+1) π *
      finitePath k u q (tailF G) (n+1) π) =
    unifK k (fun π => finitePath k u q G n π *
      finitePath k u q (tailF (tailF G)) (n+1+1) π) := by
  rw [balFiniteTail k u q (tailF G) (n+1), balFiniteTail k u q G n]
  exact balMixAdj _ _ _ _

lemma balEventLength {d : ℕ} (hr : Tendsto (Win490.speed d) atTop (𝓝 0))
    (n : ℕ) :
    ∀ᶠ l in atTop, 16 ≤ k_param d l → (n : ℝ) ≤ Real.sqrt (k_param d l : ℝ) / 8 := by
  have ho : ((n : ℝ) * 8) * 0 < 1 := by simp
  filter_upwards [(hr.const_mul ((n:ℝ)*8)).eventually (gt_mem_nhds ho)] with l hl hk
  have hk0 : 0 < k_param d l := by omega
  have ha : 0 < Real.sqrt (k_param d l : ℝ) := by positivity
  rw [Win490.speed, ← mul_div_assoc, mul_one] at hl
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 8)).mpr
  simpa only [one_mul] using ((div_lt_iff₀ ha).mp hl).le

lemma balPairDiff {a b u v C D z : ℝ} (hb : |b| ≤ 1) (hu : |u| ≤ 1)
    (ha : |a-u| ≤ C*z) (hv : |b-v| ≤ D*z) :
    |a*b-u*v| ≤ (C+D)*z := by
  have h₁ : |(a-u)*b| ≤ C*z := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans ha
  have h₂ : |u*(b-v)| ≤ D*z := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hv
  rw [show a*b-u*v = (a-u)*b+u*(b-v) by ring, add_mul C D]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

lemma balPoint {d l : ℕ} (hd : 3 ≤ d) {s M D c : ℝ} (hs : 0 ≤ s)
    (sp : WindowParamsSpec d l hd s M D c) (hD : 0 < D)
    {η p : ℝ} (he : 1/8 ≤ η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {G H : List Y → ℝ} (hg : observable G) (hh : observable H) (n m : ℕ)
    (hn : (n:ℝ) ≤ Real.sqrt (k_param d l : ℝ)/8)
    (hm : (m:ℝ) ≤ Real.sqrt (k_param d l : ℝ)/8) :
    |avg d l s (fun σ => ip η p G n [] (ranks d l σ) * ip η p H m [] (ranks d l σ))
    - unifK (k_param d l) (fun π =>
      finitePath (k_param d l) (eta_L d l s) p G n π *
      finitePath (k_param d l) (eta_L d l s) p H m π)| ≤
      3 * Win490.speed d l + (200*(1+(n:ℝ)) + 200*(1+(m:ℝ))) *
        ((20*D+20)*Win490.speed d l + (|η - eta_L d l s| + Win490.speed d l)) := by
  have he0 : 0 ≤ η := le_trans (by norm_num) he
  have hk : 16 ≤ k_param d l := sp.hk_ge16
  refine Win490.cutBound hd hs sp hD _ _ ?_ (by positivity) ?_
  · intro σ
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (ip_bound he0 he' hp hp' hh m [] _ (rank_state σ))).trans
      (ip_bound he0 he' hp hp' hg n [] _ (rank_state σ))
  intro σ π
  refine balPairDiff (ip_bound he0 he' hp hp' hh m [] _ (rank_state σ))
    (finite_bound (by omega) _ _ hp hp' _ hg _ π) ?_ ?_
  · simpa only [sub_self, abs_zero, add_zero, add_assoc, Win490.speed, Path765.ideal, ip] using
      ideal_compare hk η p _ p he he' hp hp' sp.heta_lo sp.heta_hi hp hp' G hg n hn
        _ (rank_state σ) π
  · simpa only [sub_self, abs_zero, add_zero, add_assoc, Win490.speed, Path765.ideal, ip] using
      ideal_compare hk η p _ p he he' hp hp' sp.heta_lo sp.heta_hi hp hp' H hh m hm
        _ (rank_state σ) π

lemma balPair {d : ℕ} (hd : 3 ≤ d) {s : ℕ → ℝ} {M D c : ℝ}
    (hs : ∀ᶠ l in atTop, 0 ≤ s l) (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd (s l) M D c)
    (hD : 0 < D)
    {η p : ℝ} (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hz : Tendsto (Win490.zr d) atTop (𝓝 0))
    (hu : Tendsto (fun l => eta_L d l (s l)) atTop (𝓝 η))
    {G H : List Y → ℝ} (hg : observable G) (hh : observable H) (n m : ℕ) :
    Tendsto (fun l => avg d l (s l) (fun σ =>
      ip η p G n [] (ranks d l σ) * ip η p H m [] (ranks d l σ))
      - unifK (k_param d l) (fun π =>
        finitePath (k_param d l) (eta_L d l (s l)) p G n π *
        finitePath (k_param d l) (eta_L d l (s l)) p H m π)) atTop (𝓝 0) := by
  have he4 : 1/4 ≤ η := ge_of_tendsto hu (sp.mono fun _ h => h.heta_lo)
  have he : 1/8 ≤ η := le_trans (by norm_num) he4
  have hv := Win490.speedSeq hd sp hz
  have hlim : Tendsto (fun l => 3 * Win490.speed d l +
      (200*(1+(n:ℝ)) + 200*(1+(m:ℝ))) *
      ((20*D+20)*Win490.speed d l + (|η - eta_L d l (s l)| + Win490.speed d l)))
      atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, mul_zero, add_zero] using (hv.const_mul 3).add
      (((hv.const_mul (20*D+20)).add (((hu.const_sub η).abs).add hv)).const_mul
        (200*(1+(n:ℝ)) + 200*(1+(m:ℝ))))
  refine Win490.paramsNear (tendsto_const_nhds (x := (0:ℝ))) hlim ?_
  filter_upwards [hs, sp, balEventLength hv n, balEventLength hv m] with l hl spec hn hm
  rw [sub_zero]
  exact balPoint hd hl spec hD he he' hp hp' hg hh n m
    (hn spec.hk_ge16) (hm spec.hk_ge16)

theorem balanceSeq {d : ℕ} (hd : 3 ≤ d) {s : ℕ → ℝ} {M D c : ℝ}
    (hs : ∀ᶠ l in atTop, 0 ≤ s l) (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd (s l) M D c)
    (hD : 0 < D) (_hc : 0 < c)
    {η p : ℝ} (_he : 0 ≤ η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hz : Tendsto (Win490.zr d) atTop (𝓝 0))
    (hu : Tendsto (fun l => eta_L d l (s l)) atTop (𝓝 η))
    (_hq : Tendsto (fun l => lambda_ball d l (by omega) (R_ball_param l) (a_loc l) (s l))
      atTop (𝓝 p))
    {G : List Y → ℝ} (hg : observable G) (n : ℕ) :
    Tendsto (fun l => avg d l (s l) (fun σ =>
      (ip η p (tailF G) (n+1) [] (ranks d l σ)) ^ 2 -
      ip η p G n [] (ranks d l σ) *
      ip η p (tailF (tailF G)) (n+1+1) [] (ranks d l σ))) atTop (𝓝 0) := by
  have h₁ := balPair hd hs sp hD he' hp hp' hz hu (tailObs hg) (tailObs hg) (n+1) (n+1)
  have h₂ := balPair hd hs sp hD he' hp hp' hz hu hg (tailObs (tailObs hg)) n (n+1+1)
  have h := h₁.sub h₂
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun l => ?_)
  simp only [pow_two, PoissonInsertion.avg_sub, balFinite, sub_sub_sub_cancel_right]



open LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 Path765 Win490

def pointShift (d l : ℕ) (f : Perm (X d l) → ℝ) (σ : Perm (X d l)) : ℝ :=
  (∑ u : E d l, f (step d l u * σ)) / ((d:ℝ)*V d l)

lemma pointShiftEdge (d l n : ℕ) (f : Perm (X d l) → ℝ) :
    edgeAvg d l n (fun e => pointShift d l f (net d l n e)) =
      edgeAvg d l (n+1) (fun e => f (net d l (n+1) e)) := by
  have h : ∀ (u : E d l) (e : Fin n → E d l),
      net d l (n+1) (Fin.cons u e) = step d l u * net d l n e := by
    intro u e
    simp only [net, List.finRange_succ, List.map_cons, List.map_map, Function.comp_def,
      Fin.cons_succ, Fin.cons_zero, List.prod_cons]
  unfold pointShift edgeAvg
  rw [← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => E d l)), Fintype.sum_prod_type,
    ← Finset.sum_div, Finset.sum_comm, card_E, Nat.cast_mul]
  simp only [Fin.consEquiv_apply, h, pow_succ, div_eq_mul_inv, mul_inv]
  ring

lemma pointHas (d l : ℕ) (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    (f : Perm (X d l) → ℝ) :
    HasSum (fun n : ℕ => Real.exp (-vol d l β) * (vol d l β)^n / (n.factorial : ℝ) *
      edgeAvg d l n (fun e => f (net d l n e))) (avg d l β f) := by
  have he : 1 ≤ d := by omega
  rw [avg_eq_poisson_edgeAvg d l he, show (d:ℝ) * V d l * β = vol d l β by unfold vol; ring]
  obtain ⟨B, hB⟩ := (Set.finite_range (fun σ => |f σ|)).bddAbove
  have hd' : 0 < d := by omega
  have hv : 0 < vol d l β := by unfold vol V; positivity
  have hs : Summable (fun n : ℕ => (vol d l β)^n / (n.factorial : ℝ) *
      edgeAvg d l n (fun e => f (net d l n e))) := by
    apply Summable.of_norm_bounded ((Real.summable_pow_div_factorial (vol d l β)).mul_right B)
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ vol d l β ^ n / (n.factorial:ℝ))]
    exact mul_le_mul_of_nonneg_left (edgeAvg_le_of_bound he (fun e => hB ⟨_,rfl⟩)) (by positivity)
  refine (hs.hasSum.mul_left (Real.exp (-vol d l β))).congr_fun fun n => ?_
  ring

lemma pointVariance {D : ℝ} (hD : 0 < D) :
    HasSum (fun n : ℕ => Real.exp (-D) * D^n / (n.factorial:ℝ) *
      ((n:ℝ) / D - 1)^2) (1 / D) := by
  have p := lawMassSeries hD
  have m := lawCountSeries hD
  have z := lawForward hD (fun n => (n:ℝ)/D - 1) (m := 1/D)
    (by
      rw [show 1/D = 1 + 1/D - 1 by ring]
      refine ((m.add (p.div_const D)).sub p).congr_fun ?_
      intro n
      push_cast
      ring)
  rw [show 1/D = 1/D - 1 + 1 by ring]
  refine ((z.sub m).add p).congr_fun fun n => ?_
  ring


lemma pointAdded (d l : ℕ) (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    (f : Perm (X d l) → ℝ) (hf : ∀ σ, 0 ≤ f σ) (hbnd : ∀ σ, f σ ≤ 2) :
    avg d l β (pointShift d l f) ≤ 2 * avg d l β f + 2 / vol d l β := by
  have hd' : 0 < d := by omega
  have hv : 0 < vol d l β := by unfold vol V; positivity
  let a (n : ℕ) := edgeAvg d l n (fun e => f (net d l n e))
  have h1 := lawForward hv a (m := avg d l β (pointShift d l f)) (by
    simpa only [pointShiftEdge, a] using pointHas d l hd hb (pointShift d l f))
  rw [show 2 / vol d l β = 2 * (1 / vol d l β) by ring]
  refine hasSum_le ?_ h1 (((pointHas d l hd hb f).mul_left 2).add
    ((pointVariance hv).mul_left 2))
  intro n
  have hn : 0 ≤ a n := by
    rw [← edgeAvg_const d l n hd' 0]
    exact edgeAvg_mono (fun e => hf _)
  have ht : a n ≤ 2 := by
    rw [← edgeAvg_const d l n hd' 2]
    exact edgeAvg_mono (fun e => hbnd _)
  have hxy (x : ℝ) : x * a n ≤ 2 * a n + 2 * (x - 1)^2 := by
    have h : x ≤ 2 + (x - 1)^2 := by nlinarith [sq_nonneg (x - 3/2)]
    nlinarith [mul_le_mul_of_nonneg_right h hn,
      mul_le_mul_of_nonneg_left ht (sq_nonneg (x-1))]
  have hmul := mul_le_mul_of_nonneg_left (hxy ((n:ℝ) / vol d l β))
    (show 0 ≤ Real.exp (-vol d l β) * vol d l β ^ n / (n.factorial:ℝ) by positivity)
  convert hmul using 1
  unfold a
  ring

lemma pointActual (d l : ℕ) (G : List Y → ℝ) (n : ℕ) (σ : Perm (X d l)) :
    actual d l (tailF G) (n+1) σ = pointShift d l (actual d l G n) σ := by
  unfold actual pointShift
  rw [← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => E d l)), Fintype.sum_prod_type,
    ← Finset.sum_div, pow_succ, ← div_div]
  apply congrArg (· / ((d:ℝ) * V d l))
  apply congrArg (· / ((d:ℝ) * V d l)^n)
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro e _
  unfold tailF
  rw [List.ofFn_succ, List.tail_cons]
  refine congrArg G (congrArg List.ofFn (funext fun i => ?_))
  simp only [List.finRange_succ, Fin.val_succ, List.take_succ_cons, ← List.map_take,
    List.map_cons, List.map_map, Function.comp_def, Fin.consEquiv_apply, Fin.cons_succ,
    Fin.cons_zero, List.reverse_cons, List.prod_append, List.prod_singleton, mul_assoc]


lemma pointStep (d l : ℕ) (η p : ℝ) (G : List Y → ℝ) (n : ℕ) (σ : Perm (X d l)) :
    |edgeOp d l (ip η p G n []) σ - ip η p (tailF G) (n+1) [] (ranks d l σ)| ≤
      pointShift d l (fun τ => |Path765.diff d l η p G n τ|) σ +
      |Path765.diff d l η p (tailF G) (n+1) σ| := by
  refine (abs_sub_le _ (actual d l (tailF G) (n+1) σ) _).trans (add_le_add ?_ le_rfl)
  rw [abs_sub_comm, pointActual]
  unfold pointShift edgeOp Path765.diff
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div,
    abs_of_nonneg (by positivity : 0 ≤ (d:ℝ) * V d l)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

lemma pointVolTop {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β) :
    Tendsto (fun l => vol d l β) atTop atTop := by
  have hv : Tendsto (fun l : ℕ => V d l) atTop atTop :=
    (tendsto_pow_atTop (by omega : d ≠ 0)).comp (tendsto_add_atTop_nat 3)
  have hd' : 0 < d := by omega
  exact (tendsto_natCast_atTop_atTop.comp hv).const_mul_atTop
    (show 0 < β * (d:ℝ) by positivity)

theorem pointSeq {d : ℕ} (hd : 3 ≤ d) {β M D c : ℝ} (hb : 0 < β)
    (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M D c) (hD : 0 < D) (hc : 0 < c)
    {η p : ℝ} (he : 0 ≤ η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hz : Tendsto (Win490.zr d) atTop (𝓝 0))
    (hu : Tendsto (fun l => eta_L d l β) atTop (𝓝 η))
    (hq : Tendsto (fun l => lambda_ball d l (by omega) (R_ball_param l) (a_loc l) β)
      atTop (𝓝 p))
    {G : List Y → ℝ} (hg : observable G) (n : ℕ) :
    Tendsto (fun l => avg d l β (fun σ =>
      |edgeOp d l (ip η p G n []) σ - ip η p (tailF G) (n+1) [] (ranks d l σ)|))
      atTop (𝓝 0) := by
  have hseq {F : List Y → ℝ} (hf : observable F) (m : ℕ) :=
    Win490.condSeq hd (s := fun _ => β) (Eventually.of_forall fun _ => hb.le)
      sp hD hc he he' hp hp' hz hu hq hf m
  have ht := (((hseq hg n).const_mul 2).add ((pointVolTop hd hb).const_div_atTop 2)).add
    (hseq (tailObs hg) (n+1))
  rw [mul_zero, zero_add, zero_add] at ht
  refine squeeze_zero (fun l => avg_nonneg d l hb.le (fun _ => abs_nonneg _)) ?_ ht
  intro l
  refine (avg_mono d l β hb.le _ _ (pointStep d l η p G n)).trans ?_
  rw [avg_add]
  exact add_le_add (pointAdded d l hd hb _ (fun σ => abs_nonneg _)
    (Path765.diff_bound hd he he' hp hp' hg n)) le_rfl



end Air495
end

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory ProbabilityTheory Filter Topology
open Equiv (Perm)
open scoped Classical ENNReal NNReal
noncomputable section
namespace Air495
open WindowCouplingQ31
open LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 Path765 Win490

def preF (G : List Y → ℝ) (y : Y) (w : List Y) : ℝ := G (y :: w)

lemma prePair {G : List Y → ℝ} (hg : observable G) {ε : ℝ} (hε : 0 ≤ ε)
    {y y' : Y} (hy : ∀ i, |y i - y' i| ≤ ε) {n : ℕ} {z z' : Fin n → Y}
    (hz : ∀ i j, |z i j - z' i j| ≤ ε) :
    |preF G y (List.ofFn z) - preF G y' (List.ofFn z')| ≤ ε := by
  unfold preF
  rw [← List.ofFn_cons, ← List.ofFn_cons]
  apply hg.2.2 _ _ _ _ hε
  intro i j
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using hy j
  | succ i => simpa only [Fin.cons_succ] using hz i j

lemma preObs {G : List Y → ℝ} (hg : observable G) (y : Y) : observable (preF G y) := by
  refine ⟨fun _ => hg.1 _, ?_, ?_⟩
  · intro n
    have hm : Measurable (fun x : Fin n → Y => (Fin.cons y x : Fin (n+1) → Y)) := by
      apply Measurable.of_eval
      intro i
      cases i using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact measurable_const
      | succ i => simp only [Fin.cons_succ]; exact measurable_pi_apply i
    simpa only [preF, Function.comp_def, List.ofFn_cons] using (hg.2.1 (n+1)).comp hm
  · intro n z z' ε hε hz
    exact prePair hg hε (fun i => by simpa using hε) hz

lemma preDist {G : List Y → ℝ} (hg : observable G) {ε : ℝ} (hε : 0 ≤ ε)
    {y y' : Y} (hy : ∀ i, |y i - y' i| ≤ ε) (w : List Y) :
    |preF G y w - preF G y' w| ≤ ε := by
  simpa only [List.ofFn_get] using
    prePair hg hε hy (z := w.get) (z' := w.get) (fun i j => by simpa using hε)

lemma ipPreCons (η p : ℝ) (G : List Y → ℝ) (y : Y) (n : ℕ) (w : List Y) :
    ip η p (preF G y) n w = ip η p G n (y :: w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [ip_step, ip_step, List.cons_append, ih]

lemma ipPre (η p : ℝ) (G : List Y → ℝ) (y : Y) (n : ℕ) (z : Y) :
    ip η p (preF G y) n [] z = ip η p G n [y] z := by
  rw [ipPreCons]

lemma ipTailCons (η p : ℝ) (G : List Y → ℝ) (y : Y) (n : ℕ) (w : List Y) :
    ip η p (tailF G) n (y :: w) = ip η p G n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [ip_step, ip_step, List.cons_append, ih]

lemma ipTail (η p : ℝ) (G : List Y → ℝ) (n : ℕ) (x : Y) :
    ip η p (tailF G) (n+1) [] x = Path765.kernel η p (ip η p G n []) x := by
  rw [ip_step, List.nil_append, ipTailCons]

lemma preMove {η p : ℝ} (he : 0 < η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {G : List Y → ℝ} (hg : observable G) {ε : ℝ} (hε : 0 ≤ ε)
    {y y' : Y} (hy : ∀ i, |y i - y' i| ≤ ε) (n : ℕ) (x : Y) (hx : RefreshPath.State x) :
    |ip η p (preF G y) n [] x - ip η p (preF G y') n [] x| ≤ ε :=
  (Win490.testMove he he' hp hp' (preObs hg y) (preObs hg y') hε
    (preDist hg hε hy) n x hx).1

lemma stateNet {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Finset Y, ∀ x : Y, RefreshPath.State x →
      ∃ y ∈ A, ∀ i, |x i - y i| ≤ ε := by
  have ht : ∀ᶠ i : ℕ in atTop, 1 / ((i:ℝ) + 1) < ε :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ht
  let cap (i : Fin N) := 1 / ((i.val:ℝ) + 1)
  let lift (v : Fin N → ℝ) : Y := fun i => if h : i < N then v ⟨i,h⟩ else 0
  obtain ⟨s, _, hs, hcov⟩ :=
    (isCompact_Icc (a := (0 : Fin N → ℝ)) (b := cap)).finite_cover_balls hε
  refine ⟨hs.toFinset.image lift, ?_⟩
  intro x hx
  let u : Fin N → ℝ := fun i => x i.val
  have hu : u ∈ Set.Icc 0 cap :=
    ⟨fun i => (scIndex hx _).1, fun i => (scIndex hx _).2⟩
  obtain ⟨v,hv,hvu⟩ := Set.mem_iUnion₂.mp (hcov hu)
  refine ⟨lift v, Finset.mem_image.mpr ⟨v,hs.mem_toFinset.mpr hv,rfl⟩, ?_⟩
  intro i
  by_cases hi : i < N
  · have h := ((dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hvu) ⟨i,hi⟩).le
    simpa only [Real.dist_eq, lift, dite_eq_left hi, u] using h
  · simp only [lift, dite_eq_right hi, sub_zero, abs_of_nonneg (scIndex hx i).1]
    exact (scIndex hx i).2.trans (hN i (le_of_not_gt hi)).le

lemma rankNet {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Finset Y, ∀ (d l : ℕ) (σ : Perm (X d l)),
      ∃ y ∈ A, ∀ i, |ranks d l σ i - y i| ≤ ε := by
  obtain ⟨A,hA⟩ := stateNet hε
  exact ⟨A,fun _ _ σ => hA _ (Path765.rank_state σ)⟩

lemma preRestart (η p : ℝ) (G : List Y → ℝ) (n : ℕ) (x : Y) :
    ip η p (tailF (preF G x)) (n+1) [] x = ip η p G (n+1) [] x := by
  rw [ipTail, ipPreCons, ip_step, List.nil_append]

lemma preRestartMove {η p : ℝ} (he : 0 < η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {G : List Y → ℝ} (hg : observable G) {ε : ℝ} (hε : 0 ≤ ε)
    {x y : Y} (hy : ∀ i, |x i - y i| ≤ ε) (n : ℕ) (hx : RefreshPath.State x) :
    |ip η p G (n+1) [] x - ip η p (tailF (preF G y)) (n+1) [] x| ≤ ε := by
  rw [← preRestart]
  exact (Win490.testMove he he' hp hp' (tailObs (preObs hg x)) (tailObs (preObs hg y))
    hε (fun w => preDist hg hε hy w.tail) (n+1) x hx).1


def sector {n : ℕ} (u T : ℝ) : Set (Fin n → ℝ) :=
  {t | StrictMono t ∧ ∀ i, u < t i ∧ t i < T}

def hold {d l : ℕ} (β : ℝ) (a b : ℝ) (w : Z d l) : ℝ :=
  Real.exp (-(max 0 (b-a))*rate β w)

def walk (d l : ℕ) (β T C : ℝ) : (n : ℕ) → (Fin n → ℝ) → ℝ → (List Y → ℝ) → Z d l → ℝ
  | 0, _, u, G, w => hold β u T w * G [score w]
  | n + 1, t, u, G, w =>
    if cnt (vol d l β) w ≤ C then
      let next := walk d l β T C n (Fin.tail t) (t 0) (preF G (score w))
      hold β u (t 0) w * (plus (mark d l β) next w + minus (vol d l β) next w)
    else 0

end Air495
end

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory ProbabilityTheory Filter Topology
open Equiv (Perm)
open scoped Classical ENNReal NNReal
noncomputable section
namespace Air495
open WindowCouplingQ31
open LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 Path765 Win490

lemma sectorOpen {n : ℕ} (u T : ℝ) : IsOpen (sector (n:=n) u T) := by
  have ht : {t : Fin n → ℝ | StrictMono t} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {t | t i < t j} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h _ _ h' => h h',fun h _ _ h' => h _ _ h'⟩
  unfold sector
  rw [Set.ofPred_and,ht]
  apply IsOpen.inter
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) (continuous_apply j)
  · rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_apply i) continuous_const)

lemma sectorMeas {n : ℕ} (u T : ℝ) : MeasurableSet (sector (n:=n) u T) :=
  (sectorOpen _ _).measurableSet

lemma sectorFinite {n : ℕ} (u T : ℝ) : IsFiniteMeasure (volume.restrict (sector (n:=n) u T)) := by
  refine isFiniteMeasure_restrict.mpr (ne_of_lt ?_)
  have h : sector (n:=n) u T ⊆ Set.Icc (fun _ => u) (fun _ => T) :=
    fun _ ht => ⟨fun i => (ht.2 i).1.le,fun i => (ht.2 i).2.le⟩
  exact (measure_mono h).trans_lt isCompact_Icc.measure_lt_top

lemma sectorMark {n : ℕ} {T : ℝ} (hT : 0<T) {t : Fin n → ℝ}
    (ht : t ∈ sector 0 T) : Function.Injective (thMark T t) := by
  rintro (_|(_|i)) (_|(_|j)) h
  · rfl
  · exact (hT.ne h).elim
  · exact ((ht.2 j).1.ne h).elim
  · exact (hT.ne' h).elim
  · rfl
  · exact ((ht.2 j).2.ne' h).elim
  · exact ((ht.2 i).1.ne' h).elim
  · exact ((ht.2 i).2.ne h).elim
  · exact congrArg (fun k => some (some k)) (ht.1.injective h)

lemma sectorTime {n : ℕ} {T : ℝ} {F : (ℝ → Y) → ℝ} (hT : 0<T) (hF : JL T F)
    {t : Fin n → ℝ} (ht : t ∈ sector 0 T) (ε : ℝ) (he : 0<ε) :
    ∀ᶠ v in 𝓝 t, ∀ z, |useF F v z - useF F t z| ≤ ε := by
  filter_upwards [thOrderNear (sectorMark hT ht) he] with v hv
  obtain ⟨φ,h0,h1,hd,hm⟩ := hv
  intro z
  rw [abs_sub_comm]
  unfold useF
  refine hF.2 _ _ φ ε he.le h0 h1 (fun u _ => ⟨hd u,fun i => ?_⟩)
  have heq : Finset.univ.filter (fun j => t j ≤ u) =
      Finset.univ.filter (fun j => v j ≤ φ u) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hm j, φ.le_iff_le]
  unfold path
  rw [heq, sub_self, abs_zero]
  exact he.le

lemma useFSector {n : ℕ} {F : (ℝ → Y) → ℝ} {T : ℝ} (hT : 0<T) (hF : JL T F)
    (z : List Y) :
    Measurable ((sector (n:=n) 0 T).indicator (fun t => useF F t z)) := by
  have hc : ContinuousOn (fun t : Fin n → ℝ => useF F t z) (sector 0 T) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [sectorTime hT hF ht _ (half_pos he)] with v hv
    exact (Real.dist_eq _ _).trans_lt ((hv z).trans_lt (half_lt_self he))
  exact hc.measurable_piecewise continuousOn_const (sectorMeas 0 T)


lemma countMeas {A : Type} [MeasurableSpace A] (D : ℝ) :
    Measurable (cnt (A:=A) D) := ((measurable_of_countable (fun i : ℕ => (i:ℝ))).comp lengthMeas).div_const D

lemma childPreM {d l : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {G : Ω → List Y → ℝ} {v : Ω → Z d l} (hG : ∀ z,Measurable fun x => G x z)
    (hv : Measurable v) (z : List Y) :
    Measurable fun x => preF (G x) (score (v x)) z := by
  let R := Set.range (ranks d l)
  have hr : R.Finite := Set.finite_range _
  let : Countable R := hr.countable.to_subtype
  let f : Ω → R := fun x => ⟨score (v x), perm (v x), rfl⟩
  have hf : Measurable f := (scoreMeas.comp hv).subtype_mk
  have hm : Measurable (fun y : Ω × R => G y.1 (y.2.val :: z)) :=
    measurable_from_prod_countable_left (fun y => hG (y.val :: z))
  exact hm.comp (measurable_id.prodMk hf)

lemma holdMeas {d l : ℕ} {β : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {a b : Ω → ℝ} {v : Ω → Z d l} (ha : Measurable a) (hb : Measurable b)
    (hv : Measurable v) : Measurable fun x => hold β (a x) (b x) (v x) :=
  (Measurable.mul (measurable_const.max (hb.sub ha)).neg
    (measurable_const.add ((countMeas _).comp hv))).exp

lemma walkJoint {d l : ℕ} (hd : 3 ≤ d) {β T C : ℝ} (hb : 0 < β)
    {Ω : Type} [MeasurableSpace Ω] (n : ℕ) {t : Ω → Fin n → ℝ} {u : Ω → ℝ}
    {G : Ω → List Y → ℝ} {v : Ω → Z d l} (ht : Measurable t) (hu : Measurable u)
    (hG : ∀ z,Measurable fun x => G x z) (hv : Measurable v) :
    Measurable fun x => walk d l β T C n (t x) (u x) (G x) (v x) := by
  let := markProb d l hd hb
  induction n generalizing Ω with
  | zero =>
    simp only [walk]
    exact (holdMeas hu measurable_const hv).mul (childPreM hG hv [])
  | succ n ih =>
    let g (x : Ω) (w : Z d l) :=
      walk d l β T C n (Fin.tail (t x)) (t x 0) (preF (G x) (score (v x))) w
    have hl : Measurable fun x => Fin.tail (t x) :=
      Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp ht
    have hz := (measurable_pi_apply 0).comp ht
    have hp : Measurable fun x => plus (mark d l β) (g x) (v x) := by
      have hj : Measurable (fun y : (E d l × ℝ) × Ω => g y.2 (y.1 :: v y.2)) :=
        ih (hl.comp measurable_snd) (hz.comp measurable_snd)
          (fun z => (childPreM hG hv z).comp measurable_snd)
          (consMeas.comp (measurable_fst.prodMk (hv.comp measurable_snd)))
      exact hj.stronglyMeasurable.integral_prod_left'.measurable
    have hm : Measurable fun x => minus (vol d l β) (g x) (v x) := by
      have hj : Measurable fun y : Ω × ℕ => ∑ i ∈ Finset.range y.2, g y.1 ((v y.1).eraseIdx i) :=
        measurable_from_prod_countable_left fun k => Finset.measurable_fun_sum (Finset.range k) fun i _ =>
          ih hl hz (childPreM hG hv) ((eraseMeas i).comp hv)
      have eq (x : Ω) : minus (vol d l β) (g x) (v x) =
          (∑ i ∈ Finset.range (v x).length, g x ((v x).eraseIdx i)) / vol d l β :=
        congrArg (fun z : ℝ => z / vol d l β)
          (Fin.sum_univ_eq_sum_range (fun i => g x ((v x).eraseIdx i)) _)
      simp only [eq]
      exact (hj.comp (measurable_id.prodMk (lengthMeas.comp hv))).div_const _
    simp only [walk]
    exact Measurable.ite (measurableSet_le ((countMeas _).comp hv) measurable_const)
      ((holdMeas hu hz hv).mul (hp.add hm)) measurable_const


lemma holdBdd {d l : ℕ} {β : ℝ} (hd : 3 ≤ d) (hb : 0 < β) (u a : ℝ)
    (w : Z d l) : |hold β u a w| ≤ 1 := by
  unfold hold
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_left _ _))
    (add_nonneg zero_le_one (cntNonneg (volPos hd hb) w))

lemma minusC {A : Type} {D C : ℝ} (hD : 0 < D) {f : List A → ℝ}
    (hb : ∀ w, |f w| ≤ C) (w : List A) : |minus D f w| ≤ cnt D w * C := by
  rw [minus, abs_div, abs_of_pos hD, cnt, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun _ _ => hb _)).trans_eq (by simp))) hD.le

lemma walkMeas {d l : ℕ} (hd : 3 ≤ d) {β T C : ℝ} (hb : 0 < β)
    (n : ℕ) (t : Fin n → ℝ) (u : ℝ) (G : List Y → ℝ) :
    Measurable (walk d l β T C n t u G) :=
  walkJoint hd hb n (t:=fun _ => t) (u:=fun _ => u) (G:=fun _ => G)
    measurable_const measurable_const (fun _ => measurable_const) measurable_id

lemma walkBdd {d l : ℕ} (hd : 3 ≤ d) {β T C : ℝ} (hb : 0 < β) (hC : 0 ≤ C)
    (n : ℕ) (t : Fin n → ℝ) (u : ℝ) {G : List Y → ℝ} (hG : ∀ z, |G z| ≤ 1)
    (w : Z d l) : |walk d l β T C n t u G w| ≤ (1+C)^n := by
  let _ := markProb d l hd hb
  induction n generalizing u G w with
  | zero =>
    rw [walk,abs_mul,pow_zero]
    exact (mul_le_of_le_one_left (abs_nonneg _) (holdBdd hd hb _ _ _)).trans (hG _)
  | succ n ih =>
    rw [walk]
    split
    next h =>
      let f := walk d l β T C n (Fin.tail t) (t 0) (preF G (score w))
      have bf : ∀ z, |f z| ≤ (1+C)^n := ih _ _ (fun _ => hG _)
      have bm := minusC (volPos (l:=l) hd hb) bf w
      have bp := plusBdd (mark d l β) (walkMeas hd hb _ _ _ _) bf w
      change |hold β u (t 0) w * (plus (mark d l β) f w + minus (vol d l β) f w)| ≤ _
      rw [abs_mul,pow_succ']
      refine (mul_le_of_le_one_left (abs_nonneg _) (holdBdd hd hb _ _ _)).trans ?_
      rw [add_mul,one_mul]
      exact (abs_add_le _ _).trans (add_le_add bp (bm.trans
        (mul_le_mul_of_nonneg_right h (by positivity))))
    next => rw [abs_zero]; positivity

end Air495
end
