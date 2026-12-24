import Conjectures.AntimagicGraphs.FoundationsObstructionsAndFamilies.AntimagicBase

/- The final isomorphism transport uses the verified foundations of @dts0,
commit 2b601e5ff39829f0e08374d78fb898d1b41a0aec (CI job_ea219936d85c20ae2c50aad9).
The finite edge indexing and rank-by-score construction follow the method used
in the verified lexicographic product proof by @thecats-jfm,
commit bc77a02850a8d3699de0d9e4823e5ef3923b1c9e (CI job_6c2753c09c38a27c32824b20).
Here the fibers are regular, not necessarily connected, and the three disjoint
blocks label fiber edges, base edges, and the center-to-fiber edges. -/

namespace CoronaLabels
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {U W : Type}

private def corona (A : SimpleGraph U) (H : SimpleGraph W) : SimpleGraph (U ⊕ (U × W)) :=
  SimpleGraph.fromRel fun a b =>
    match a, b with
    | .inl u, .inl v => A.Adj u v
    | .inl u, .inr (v, _) => u = v
    | .inr (u, x), .inr (v, y) => u = v ∧ H.Adj x y
    | _, _ => False

private theorem adjLL (A : SimpleGraph U) (H : SimpleGraph W) (u v : U) :
    (corona A H).Adj (.inl u) (.inl v) ↔ A.Adj u v := by
  constructor
  · rintro ⟨_,h|h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨fun e => h.ne (Sum.inl.inj e),Or.inl h⟩

private theorem adjLR (A : SimpleGraph U) (H : SimpleGraph W) (u v : U) (x : W) :
    (corona A H).Adj (.inl u) (.inr (v,x)) ↔ u = v := by
  constructor
  · rintro ⟨_,h|h⟩
    · exact h
    · exact h.elim
  · intro h
    exact ⟨Sum.inl_ne_inr,Or.inl h⟩

private theorem adjRR (A : SimpleGraph U) (H : SimpleGraph W) (u v : U) (x y : W) :
    (corona A H).Adj (.inr (u,x)) (.inr (v,y)) ↔ u = v ∧ H.Adj x y := by
  constructor
  · rintro ⟨_,h|h⟩
    · exact h
    · exact ⟨h.1.symm,h.2.symm⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨fun e => h₂.ne (congrArg Prod.snd (Sum.inr.inj e)),Or.inl ⟨h₁,h₂⟩⟩

private def L {G : SimpleGraph U} (e : G.edgeSet) : U := (Quot.out e.val).1
private def R {G : SimpleGraph U} (e : G.edgeSet) : U := (Quot.out e.val).2

private theorem ends {G : SimpleGraph U} (e : G.edgeSet) : s(L e,R e) = e.val := by
  change Quot.mk (Sym2.Rel U) (Quot.out e.val) = e.val
  exact Quot.out_eq e.val

private theorem joins {G : SimpleGraph U} (e : G.edgeSet) : G.Adj (L e) (R e) := by
  rw [← G.mem_edgeSet,ends]
  exact e.property

private abbrev Edges (A : SimpleGraph U) (H : SimpleGraph W) :=
  (U × H.edgeSet) ⊕ (A.edgeSet ⊕ (U × W))

private def edge (A : SimpleGraph U) (H : SimpleGraph W) : Edges A H → Sym2 (U ⊕ (U × W))
  | .inl (u,e) => s(.inr (u,L e),.inr (u,R e))
  | .inr (.inl e) => s(.inl (L e),.inl (R e))
  | .inr (.inr (u,x)) => s(.inl u,.inr (u,x))

private theorem sameEdge {G : SimpleGraph U} {e f : G.edgeSet}
    (h : s(L e,R e) = s(L f,R f)) : e = f := by
  rw [ends,ends] at h
  exact Subtype.ext h

private theorem edgeInj (A : SimpleGraph U) (H : SimpleGraph W) : Function.Injective (edge A H) := by
  rintro (⟨u,e⟩|e|⟨u,x⟩) (⟨v,f⟩|f|⟨v,y⟩) h <;>
    simp only [edge,Sym2.eq_iff,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,
      Sum.inr_ne_inl,Prod.mk.injEq,false_and,and_false,or_false] at h
  · have huv : u = v := h.elim (fun t => t.1.1) (fun t => t.1.1)
    have hef : e = f := sameEdge (Sym2.eq_iff.mpr (h.imp
      (fun t => ⟨t.1.2,t.2.2⟩) (fun t => ⟨t.1.2,t.2.2⟩)))
    rw [huv,hef]
  · rw [sameEdge (Sym2.eq_iff.mpr h)]
  · rw [h.1,h.2.2]

private theorem edgeRange (A : SimpleGraph U) (H : SimpleGraph W) :
    Set.range (edge A H) = (corona A H).edgeSet := by
  ext e
  constructor
  · rintro ⟨(⟨u,f⟩|f|⟨u,x⟩),rfl⟩
    · exact (corona A H).mem_edgeSet.mpr ((adjRR A H _ _ _ _).mpr ⟨rfl,joins f⟩)
    · exact (corona A H).mem_edgeSet.mpr ((adjLL A H _ _).mpr (joins f))
    · exact (corona A H).mem_edgeSet.mpr ((adjLR A H _ _ _).mpr rfl)
  · induction e using Sym2.inductionOn with
    | _ a b =>
      rcases a with u|⟨u,x⟩ <;> rcases b with v|⟨v,y⟩
      · rw [SimpleGraph.mem_edgeSet,adjLL]
        intro h
        let f : A.edgeSet := ⟨s(u,v),A.mem_edgeSet.mpr h⟩
        exact ⟨.inr (.inl f),congrArg (Sym2.map Sum.inl) (ends f)⟩
      · rw [SimpleGraph.mem_edgeSet,adjLR]
        rintro rfl
        exact ⟨.inr (.inr (u,y)),rfl⟩
      · rw [SimpleGraph.mem_edgeSet,adj_comm,adjLR]
        rintro rfl
        exact ⟨.inr (.inr (v,x)),Sym2.eq_swap⟩
      · rw [SimpleGraph.mem_edgeSet,adjRR]
        rintro ⟨rfl,h⟩
        let f : H.edgeSet := ⟨s(x,y),H.mem_edgeSet.mpr h⟩
        exact ⟨.inl (u,f),congrArg (Sym2.map (fun w => Sum.inr (u,w))) (ends f)⟩

variable [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
variable (A : SimpleGraph U) (H : SimpleGraph W) [DecidableRel A.Adj] [DecidableRel H.Adj]

private def score (f : Edges A H → ℕ) (z : U ⊕ (U × W)) : ℕ :=
  ∑ e, if z ∈ edge A H e then f e else 0

private theorem realize [DecidableRel (corona A H).Adj] (f : Edges A H → ℕ)
    (inj : Function.Injective f)
    (bd : ∀ e, 1 ≤ f e ∧ f e ≤ Fintype.card (Edges A H))
    (distinct : Function.Injective (score A H f)) : AntimagicResearch.IsAntimagic (corona A H) := by
  let C := corona A H
  let g := Function.extend (edge A H) f (fun _ => 0)
  have he (e) : g (edge A H e) = f e := (edgeInj A H).extend_apply _ _ _
  have full : univ.image (edge A H) = C.edgeFinset := by
    ext x
    rw [SimpleGraph.mem_edgeFinset,mem_image]
    change _ ↔ x ∈ (corona A H).edgeSet
    rw [← edgeRange]
    simp [Set.mem_range]
  have count : C.edgeFinset.card = Fintype.card (Edges A H) := by
    rw [← full,card_image_of_injective _ (edgeInj A H),card_univ]
  have im : univ.image f = Icc 1 C.edgeFinset.card := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨e,_,rfl⟩ := mem_image.mp ht
      rw [mem_Icc,count]
      exact bd e
    · rw [card_image_of_injective _ inj,card_univ,Nat.card_Icc,count]
      omega
  have rep (e : Sym2 (U ⊕ (U × W))) (h : e ∈ C.edgeSet) : ∃ a, edge A H a = e := by
    exact (show e ∈ Set.range (edge A H) by rw [edgeRange]; exact h)
  refine ⟨g, ⟨?_,?_,?_⟩, ?_⟩
  · intro e h
    obtain ⟨a,rfl⟩ := rep _ h
    change 1 ≤ g (edge A H a) ∧ g (edge A H a) ≤ C.edgeFinset.card
    rw [he,count]
    exact bd a
  · intro e h e' h' eq
    obtain ⟨a,rfl⟩ := rep _ h
    obtain ⟨b,rfl⟩ := rep _ h'
    rw [he,he] at eq
    exact congrArg _ (inj eq)
  · intro t ht
    have mem : t ∈ univ.image f := by rw [im,mem_Icc]; exact ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp mem
    refine ⟨edge A H a, ?_, he a⟩
    rw [← edgeRange]
    exact Set.mem_range_self _
  · have eq (x : U ⊕ (U × W)) : (∑ e ∈ C.incidenceFinset x, g e) = score A H f x := by
      rw [C.incidenceFinset_eq_filter,sum_filter,← full,sum_image (edgeInj A H).injOn]
      simp only [he,score]
    intro x y h
    exact distinct ((eq x).symm.trans (h.trans (eq y)))

private theorem ranking {X : Type} [Fintype X] (s : X → ℕ) :
    ∃ j : X ≃ Fin (Fintype.card X), ∀ u v, (j u).val < (j v).val → s u ≤ s v := by
  classical
  let N := Fintype.card X
  let f := Fintype.equivFin X
  let t := fun x => s x * N + (f x).val
  have mono (x y : X) (a : s x < s y) : t x < t y := by
    have l := Nat.mul_le_mul_right N (show s x + 1 ≤ s y from a)
    rw [Nat.succ_mul] at l
    have r : (f x).val < N := (f x).isLt
    unfold t
    omega
  have ti : Function.Injective t := by
    intro x y h
    rcases lt_trichotomy (s x) (s y) with a|a|a
    · exact ((mono x y a).ne h).elim
    · apply f.injective
      apply Fin.ext
      dsimp only [t] at h
      rw [a] at h
      omega
    · exact ((mono y x a).ne h.symm).elim
  let D := fun x => univ.filter (fun u => t u < t x)
  have lt (x y : X) (a : t x < t y) : (D x).card < (D y).card := by
    apply card_lt_card
    refine ⟨fun u hu => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hu).2).trans a⟩,?_⟩
    intro b
    exact lt_irrefl _ (mem_filter.mp (b (show x ∈ D y from mem_filter.mpr ⟨mem_univ _,a⟩))).2
  have bound (x : X) : (D x).card < N := by
    change (D x).card < Fintype.card X
    rw [← card_univ]
    apply card_lt_card
    exact ⟨subset_univ _,fun b => lt_irrefl _ (mem_filter.mp (b (mem_univ x))).2⟩
  let j : X → Fin N := fun x => ⟨(D x).card,bound x⟩
  have ji : Function.Injective j := by
    intro x y h
    have h' := congrArg Fin.val h
    change (D x).card = (D y).card at h'
    rcases lt_trichotomy (t x) (t y) with a|a|a
    · exact ((lt x y a).ne h').elim
    · exact ti a
    · exact ((lt y x a).ne h'.symm).elim
  let e := Equiv.ofBijective j ((Fintype.bijective_iff_injective_and_card j).mpr ⟨ji,by simp [N]⟩)
  exact ⟨e,fun u v h => le_of_not_gt (fun a => (lt v u (mono v u a)).not_ge h.le)⟩


private def num {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : Sym2 V) : ℕ :=
  if h : e ∈ G.edgeSet then (Fintype.equivFin G.edgeSet ⟨e,h⟩).val + 1 else 0

private theorem numBound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : G.edgeSet) : 1 ≤ num G e.val ∧ num G e.val ≤ G.edgeFinset.card := by
  have hh := (Fintype.equivFin G.edgeSet e).isLt
  have hh' : (Fintype.equivFin G.edgeSet e).val < G.edgeFinset.card :=
    hh.trans_le (Nat.le_of_eq G.card_edgeSet)
  simp only [num,dite_eq_left e.property]
  change 1 ≤ (Fintype.equivFin G.edgeSet e).val + 1 ∧
    (Fintype.equivFin G.edgeSet e).val + 1 ≤ G.edgeFinset.card
  omega

private theorem numInj {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Function.Injective (fun e : G.edgeSet => num G e.val) := by
  intro e f hf
  simp only [num,dite_eq_left e.property,dite_eq_left f.property] at hf
  change (Fintype.equivFin G.edgeSet e).val + 1 = (Fintype.equivFin G.edgeSet f).val + 1 at hf
  apply (Fintype.equivFin G.edgeSet).injective
  apply Fin.ext
  omega

private abbrev B (_A : SimpleGraph U) (H : SimpleGraph W) [DecidableRel H.Adj] :=
  Fintype.card U * H.edgeFinset.card
private abbrev T := B A H + A.edgeFinset.card

private def fiberSum (x : W) : ℕ := ∑ e ∈ H.incidenceFinset x, num H e
private def baseSum (u : U) : ℕ := ∑ e ∈ A.incidenceFinset u, (B A H + num A e)

private def labels (i : U ≃ Fin (Fintype.card U)) (j : W ≃ Fin (Fintype.card W)) : Edges A H → ℕ
  | .inl (u,e) => H.edgeFinset.card * (i u).val + num H e.val
  | .inr (.inl e) => B A H + num A e.val
  | .inr (.inr (u,x)) => T A H + Fintype.card W * (i u).val + ((j x).val + 1)

private theorem edgeTotal : Fintype.card (Edges A H) =
    T A H + Fintype.card U * Fintype.card W := by
  simp only [Edges,Fintype.card_sum,Fintype.card_prod,SimpleGraph.card_edgeSet,T,B]
  omega

private theorem blockUpper {k i N a : ℕ} (hi : i < N) (ha : a ≤ k) :
    k * i + a ≤ k * N := by
  have hl := Nat.mul_le_mul_left k (show i + 1 ≤ N by omega)
  rw [Nat.mul_add,Nat.mul_one] at hl
  omega

private theorem blockLt {k i j a b : ℕ} (hij : i < j) (ha : a ≤ k) (hb : 1 ≤ b) :
    k * i + a < k * j + b := by
  have hl := blockUpper (k := k) hij ha
  omega

private theorem blockEq {k i j a b : ℕ} (ha₁ : 1 ≤ a) (ha₂ : a ≤ k)
    (hb₁ : 1 ≤ b) (hb₂ : b ≤ k) (he : k*i+a = k*j+b) : i = j ∧ a = b := by
  have hij : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · exact ((blockLt h ha₂ hb₁).ne he).elim
    · exact h
    · exact ((blockLt h hb₂ ha₁).ne he.symm).elim
  subst j
  exact ⟨rfl, by omega⟩

private theorem intBound (i : U ≃ Fin (Fintype.card U)) (u : U) (e : H.edgeSet) :
    1 ≤ H.edgeFinset.card * (i u).val + num H e.val ∧
    H.edgeFinset.card * (i u).val + num H e.val ≤ B A H := by
  have b := numBound H e
  exact ⟨by omega, by simpa [B, Nat.mul_comm] using blockUpper (i u).isLt b.2⟩

private theorem baseBound (e : A.edgeSet) :
    B A H < B A H + num A e.val ∧ B A H + num A e.val ≤ T A H := by
  have b := numBound A e
  dsimp [T]
  omega

private theorem spokeBound (i : U ≃ Fin (Fintype.card U)) (j : W ≃ Fin (Fintype.card W)) (u : U) (x : W) :
    T A H < T A H + Fintype.card W * (i u).val + ((j x).val + 1) ∧
    T A H + Fintype.card W * (i u).val + ((j x).val + 1) ≤
      T A H + Fintype.card U * Fintype.card W := by
  have hb := blockUpper (i u).isLt (show (j x).val + 1 ≤ Fintype.card W from (j x).isLt)
  rw [Nat.mul_comm (Fintype.card W) (Fintype.card U)] at hb
  omega

private theorem labelBounds (i : U ≃ Fin (Fintype.card U)) (j : W ≃ Fin (Fintype.card W)) :
    ∀ e, 1 ≤ labels A H i j e ∧ labels A H i j e ≤ Fintype.card (Edges A H) := by
  rintro (⟨u,e⟩|e|⟨u,x⟩)
  · have h := intBound A H i u e
    simp only [labels,edgeTotal]
    dsimp [T] at *
    omega
  · have h := baseBound A H e
    simp only [labels,edgeTotal]
    omega
  · have h := spokeBound A H i j u x
    simp only [labels,edgeTotal]
    omega

private theorem labelsInj (i : U ≃ Fin (Fintype.card U)) (j : W ≃ Fin (Fintype.card W)) :
    Function.Injective (labels A H i j) := by
  rintro (⟨u,e⟩|e|⟨u,x⟩) (⟨v,f⟩|f|⟨v,y⟩) h <;> simp only [labels] at h
  · have b := numBound H e
    have c := numBound H f
    obtain ⟨hu,he⟩ := blockEq b.1 b.2 c.1 c.2 h
    rw [i.injective (Fin.ext hu), numInj H he]
  · have b := (intBound A H i u e).2
    have c := (baseBound A H f).1
    omega
  · have b := (intBound A H i u e).2
    have c := (spokeBound A H i j v y).1
    have hBT : B A H ≤ T A H := Nat.le_add_right _ _
    omega
  · have b := (baseBound A H e).1
    have c := (intBound A H i v f).2
    omega
  · have he : num A e.val = num A f.val := by omega
    rw [numInj A he]
  · have b := (baseBound A H e).2
    have c := (spokeBound A H i j v y).1
    omega
  · have b := (spokeBound A H i j u x).1
    have c := (intBound A H i v f).2
    have hBT : B A H ≤ T A H := Nat.le_add_right _ _
    omega
  · have b := (spokeBound A H i j u x).1
    have c := (baseBound A H f).2
    omega
  · have he : Fintype.card W * (i u).val + ((j x).val + 1) =
        Fintype.card W * (i v).val + ((j y).val + 1) := by omega
    obtain ⟨hu,hx⟩ := blockEq (by omega : 1 ≤ (j x).val + 1) (j x).isLt
      (by omega : 1 ≤ (j y).val + 1) (j y).isLt he
    have hxy : x = y := j.injective (Fin.ext (show (j x).val = (j y).val by omega))
    rw [i.injective (Fin.ext hu),hxy]


private theorem memInterior (u v : U) (x : W) (e : H.edgeSet) :
    Sum.inr (u,x) ∈ edge A H (.inl (v,e)) ↔ u = v ∧ x ∈ e.val := by
  rw [← ends e]
  simp only [edge,Sym2.mem_iff,Sum.inr.injEq,Prod.mk.injEq,and_or_left]

private theorem memBase (u : U) (e : A.edgeSet) :
    Sum.inl u ∈ edge A H (.inr (.inl e)) ↔ u ∈ e.val := by
  rw [← ends e]
  simp only [edge,Sym2.mem_iff,Sum.inl.injEq]

private theorem memSpokeBase (u v : U) (x : W) :
    Sum.inl u ∈ edge A H (.inr (.inr (v,x))) ↔ u = v := by
  simp [edge,Sym2.mem_iff]

private theorem memSpokeFiber (u v : U) (x y : W) :
    Sum.inr (u,x) ∈ edge A H (.inr (.inr (v,y))) ↔ u = v ∧ x = y := by
  simp [edge,Sym2.mem_iff]

private theorem incidenceSum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (f : Sym2 V → ℕ) :
    (∑ e : G.edgeSet, if v ∈ e.val then f e.val else 0) = ∑ e ∈ G.incidenceFinset v, f e := by
  rw [G.incidenceFinset_eq_filter,sum_filter]
  exact (sum_subtype G.edgeFinset (fun e => G.mem_edgeFinset)
    (f := fun e => if v ∈ e then f e else 0)).symm

private def rankSum (j : W ≃ Fin (Fintype.card W)) : ℕ := ∑ x, ((j x).val + 1)

private theorem scoreBase (i : U ≃ Fin (Fintype.card U)) (j : W ≃ Fin (Fintype.card W)) (u : U) :
    score A H (labels A H i j) (.inl u) =
    baseSum A H u + Fintype.card W * (T A H + Fintype.card W * (i u).val) + rankSum j := by
  have hI : (∑ p : U × H.edgeSet, if Sum.inl u ∈ edge A H (.inl p)
      then labels A H i j (.inl p) else 0) = 0 := by
    apply sum_eq_zero
    intro p _
    obtain ⟨v,e⟩ := p
    simp [edge,Sym2.mem_iff]
  have hA : (∑ e : A.edgeSet, if Sum.inl u ∈ edge A H (.inr (.inl e))
      then labels A H i j (.inr (.inl e)) else 0) = baseSum A H u := by
    simp only [memBase,labels]
    exact incidenceSum A u (fun e => B A H + num A e)
  have hS : (∑ p : U × W, if Sum.inl u ∈ edge A H (.inr (.inr p))
      then labels A H i j (.inr (.inr p)) else 0) =
      Fintype.card W * (T A H + Fintype.card W * (i u).val) + rankSum j := by
    rw [Fintype.sum_prod_type,sum_eq_single u]
    · simp only [memSpokeBase,labels,ite_true]
      rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul]
      rfl
    · intro v _ hv
      simp [memSpokeBase,Ne.symm hv]
    · simp
  unfold score
  simp only [Fintype.sum_sum_type]
  rw [hI,hA,hS]
  omega

private theorem scoreFiber (i : U ≃ Fin (Fintype.card U)) (j : W ≃ Fin (Fintype.card W))
    {k : ℕ} (reg : H.IsRegularOfDegree k) (u : U) (x : W) :
    score A H (labels A H i j) (.inr (u,x)) =
    k * (H.edgeFinset.card * (i u).val) + fiberSum H x +
      (T A H + Fintype.card W * (i u).val + ((j x).val + 1)) := by
  have hI : (∑ p : U × H.edgeSet, if Sum.inr (u,x) ∈ edge A H (.inl p)
      then labels A H i j (.inl p) else 0) =
      k * (H.edgeFinset.card * (i u).val) + fiberSum H x := by
    rw [Fintype.sum_prod_type,sum_eq_single u]
    · simp only [memInterior,true_and,labels]
      rw [incidenceSum H x (fun e => H.edgeFinset.card * (i u).val + num H e)]
      rw [sum_add_distrib,sum_const,H.card_incidenceFinset_eq_degree,reg x,smul_eq_mul]
      rfl
    · intro v _ hv
      simp [memInterior,Ne.symm hv]
    · simp
  have hA : (∑ e : A.edgeSet, if Sum.inr (u,x) ∈ edge A H (.inr (.inl e))
      then labels A H i j (.inr (.inl e)) else 0) = 0 := by
    apply sum_eq_zero
    intro e _
    simp [edge,Sym2.mem_iff]
  have hS : (∑ p : U × W, if Sum.inr (u,x) ∈ edge A H (.inr (.inr p))
      then labels A H i j (.inr (.inr p)) else 0) =
      T A H + Fintype.card W * (i u).val + ((j x).val + 1) := by
    rw [Fintype.sum_prod_type,sum_eq_single u]
    · simp only [memSpokeFiber,true_and,labels]
      rw [sum_eq_single x]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
      · simp
    · intro v _ hv
      simp [memSpokeFiber,Ne.symm hv]
    · simp
  unfold score
  simp only [Fintype.sum_sum_type]
  rw [hI,hA,hS]
  omega

private theorem fiberBounds {k : ℕ} (reg : H.IsRegularOfDegree k) (x : W) :
    k ≤ fiberSum H x ∧ fiberSum H x ≤ k * H.edgeFinset.card := by
  have b (e : Sym2 W) (he : e ∈ H.incidenceFinset x) :
      1 ≤ num H e ∧ num H e ≤ H.edgeFinset.card :=
    numBound H ⟨e,H.mem_edgeFinset.mp (H.incidenceFinset_subset x he)⟩
  constructor
  · have t := sum_le_sum (s := H.incidenceFinset x) (fun e he => (b e he).1)
    simpa only [sum_const,H.card_incidenceFinset_eq_degree,reg x,smul_eq_mul,mul_one,fiberSum] using t
  · have t := sum_le_sum (s := H.incidenceFinset x) (fun e he => (b e he).2)
    simpa only [sum_const,H.card_incidenceFinset_eq_degree,reg x,smul_eq_mul,fiberSum] using t

private theorem baseLower (ha : A.Connected) (hn : 2 ≤ Fintype.card U) (u : U) :
    B A H + 1 ≤ baseSum A H u := by
  letI : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hd := ha.preconnected.degree_pos_of_nontrivial u
  rw [← A.card_incidenceFinset_eq_degree] at hd
  obtain ⟨e,he⟩ := card_pos.mp hd
  have hb := numBound A ⟨e,A.mem_edgeFinset.mp (A.incidenceFinset_subset u he)⟩
  change 1 ≤ num A e ∧ num A e ≤ A.edgeFinset.card at hb
  have h := single_le_sum (f := fun e => B A H + num A e) (fun _ _ => Nat.zero_le _) he
  change B A H + num A e ≤ baseSum A H u at h
  omega

private theorem rankLower (j : W ≃ Fin (Fintype.card W)) : Fintype.card W ≤ rankSum j := by
  have hh := sum_le_sum (s := (univ : Finset W)) (f := fun _ => 1) (g := fun x => (j x).val + 1)
    (fun _ _ => by omega)
  simpa [rankSum] using hh


private theorem numericGap {n r k K M : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hkr : k < r)
    (hK : 2 * K = r * k) (hM : n ≤ M + 1) :
    k * (n * K) + (n * K + M) + n * r < n * K + 1 + r * (n * K + M) + r := by
  by_cases hr3 : 3 ≤ r
  · have hpos : 1 ≤ r-k := by omega
    have hdk : 2 ≤ (r-k)*k := by
      by_cases hk1 : k = 1
      · rw [hk1,Nat.mul_one]
        omega
      · have hk2 : 2 ≤ k := by omega
        have h := Nat.mul_le_mul hpos hk2
        simpa using h
    have htwo : 2*((r-k)*K) = r*((r-k)*k) := calc
      _ = (r-k)*(2*K) := by ring
      _ = (r-k)*(r*k) := by rw [hK]
      _ = _ := by ring
    have hmul := Nat.mul_le_mul_left r hdk
    have hKlow : r ≤ (r-k)*K := by omega
    have hnlow := Nat.mul_le_mul_left n hKlow
    have hsplit : r*(n*K+M) = k*(n*K)+n*((r-k)*K)+r*M := calc
      _ = (k+(r-k))*(n*K)+r*M := by rw [Nat.add_sub_of_le hkr.le,Nat.mul_add]
      _ = _ := by ring
    have hMM : M ≤ r*M := Nat.le_mul_of_pos_left M (by omega)
    omega
  · have hr2 : r = 2 := by omega
    subst r
    have hk1 : k = 1 := by omega
    subst k
    have hK1 : K = 1 := by omega
    subst K
    simp only [Nat.mul_one,Nat.one_mul] at *
    omega

private theorem centerIncreasing (i : U ≃ Fin (Fintype.card U)) (j : W ≃ Fin (Fintype.card W))
    (hr : 0 < Fintype.card W)
    (mono : ∀ u v, (i u).val < (i v).val → baseSum A H u ≤ baseSum A H v)
    (u v : U) (h : (i u).val < (i v).val) :
    score A H (labels A H i j) (.inl u) < score A H (labels A H i j) (.inl v) := by
  rw [scoreBase,scoreBase]
  have h₁ := Nat.mul_lt_mul_of_pos_left h hr
  have h₂ : T A H + Fintype.card W * (i u).val <
      T A H + Fintype.card W * (i v).val := by omega
  have h₃ := Nat.mul_lt_mul_of_pos_left h₂ hr
  have h₄ := mono u v h
  omega

private theorem fiberIncreasing (i : U ≃ Fin (Fintype.card U)) (j : W ≃ Fin (Fintype.card W))
    {k : ℕ} (reg : H.IsRegularOfDegree k) (u v : U) (x y : W) (h : (i u).val < (i v).val) :
    score A H (labels A H i j) (.inr (u,x)) < score A H (labels A H i j) (.inr (v,y)) := by
  rw [scoreFiber A H i j reg,scoreFiber A H i j reg]
  have h₁ := blockUpper (k := H.edgeFinset.card) h (le_refl H.edgeFinset.card)
  have h₂ := Nat.mul_le_mul_left k h₁
  rw [Nat.mul_add] at h₂
  have h₃ := blockUpper (k := Fintype.card W) h (le_refl (Fintype.card W))
  have hx := (fiberBounds H reg x).2
  have hy := (fiberBounds H reg y).1
  have hjx := (j x).isLt
  omega

private theorem withinFiberIncreasing (i : U ≃ Fin (Fintype.card U)) (j : W ≃ Fin (Fintype.card W))
    {k : ℕ} (reg : H.IsRegularOfDegree k)
    (mono : ∀ x y, (j x).val < (j y).val → fiberSum H x ≤ fiberSum H y)
    (u : U) (x y : W) (h : (j x).val < (j y).val) :
    score A H (labels A H i j) (.inr (u,x)) < score A H (labels A H i j) (.inr (u,y)) := by
  rw [scoreFiber A H i j reg,scoreFiber A H i j reg]
  have hs := mono x y h
  omega

private theorem centerFiberSeparate (i : U ≃ Fin (Fintype.card U)) (j : W ≃ Fin (Fintype.card W))
    {k : ℕ} (reg : H.IsRegularOfDegree k) (ha : A.Connected) (hn : 2 ≤ Fintype.card U)
    (hr : 2 ≤ Fintype.card W) (hk : 1 ≤ k) (hkr : k < Fintype.card W)
    (u v : U) (x : W) :
    score A H (labels A H i j) (.inr (u,x)) < score A H (labels A H i j) (.inl v) := by
  have hK : 2*H.edgeFinset.card = Fintype.card W*k := by
    calc
      _ = ∑ v : W, H.degree v := H.sum_degrees_eq_twice_card_edges.symm
      _ = ∑ _v : W, k := sum_congr rfl (fun v _ => reg v)
      _ = _ := by simp [smul_eq_mul]
  have hM : Fintype.card U ≤ A.edgeFinset.card+1 := by
    simpa only [Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet] using ha.card_vert_le_card_edgeSet_add_one
  have hf : score A H (labels A H i j) (.inr (u,x)) ≤
      k * B A H + T A H + Fintype.card U * Fintype.card W := by
    rw [scoreFiber A H i j reg]
    have h₁ := blockUpper (k := H.edgeFinset.card) (i u).isLt (le_refl H.edgeFinset.card)
    have h₂ := Nat.mul_le_mul_left k h₁
    rw [Nat.mul_add,Nat.mul_comm H.edgeFinset.card (Fintype.card U)] at h₂
    have h₃ := (fiberBounds H reg x).2
    have h₄ := (spokeBound A H i j u x).2
    change k * (H.edgeFinset.card * (i u).val) + k * H.edgeFinset.card ≤ k * B A H at h₂
    omega
  have hc : B A H+1 + Fintype.card W * T A H + Fintype.card W ≤
      score A H (labels A H i j) (.inl v) := by
    rw [scoreBase]
    have h₁ := baseLower A H ha hn v
    have h₂ := rankLower j
    have h₃ := Nat.mul_le_mul_left (Fintype.card W)
      (Nat.le_add_right (T A H) (Fintype.card W * (i v).val))
    omega
  exact hf.trans_lt ((numericGap hr hk hkr hK hM).trans_le hc)

theorem solve [DecidableRel (corona A H).Adj] {k : ℕ} (hn : 2 ≤ Fintype.card U)
    (ha : A.Connected) (hr : 2 ≤ Fintype.card W) (hk : 1 ≤ k) (hkr : k < Fintype.card W)
    (reg : H.IsRegularOfDegree k) : AntimagicResearch.IsAntimagic (corona A H) := by
  obtain ⟨i, monoI⟩ := ranking (baseSum A H)
  obtain ⟨j, monoJ⟩ := ranking (fiberSum H)
  refine realize A H (labels A H i j) (labelsInj A H i j) (labelBounds A H i j) ?_
  have center := centerIncreasing A H i j (by omega : 0 < Fintype.card W) monoI
  have fiber := fiberIncreasing A H i j reg
  have within := withinFiberIncreasing A H i j reg monoJ
  have sep := centerFiberSeparate A H i j reg ha hn hr hk hkr
  rintro (u|⟨u,x⟩) (v|⟨v,y⟩) h
  · rcases lt_trichotomy (i u).val (i v).val with huv|huv|huv
    · exact ((center u v huv).ne h).elim
    · rw [i.injective (Fin.ext huv)]
    · exact ((center v u huv).ne h.symm).elim
  · exact ((sep v u y).ne h.symm).elim
  · exact ((sep u v x).ne h).elim
  · rcases lt_trichotomy (i u).val (i v).val with huv|huv|huv
    · exact ((fiber u v x y huv).ne h).elim
    · have he : u = v := i.injective (Fin.ext huv)
      subst v
      rcases lt_trichotomy (j x).val (j y).val with hxy|hxy|hxy
      · exact ((within u x y hxy).ne h).elim
      · rw [j.injective (Fin.ext hxy)]
      · exact ((within u y x hxy).ne h.symm).elim
    · exact ((fiber v u y x huv).ne h.symm).elim

end
end CoronaLabels

theorem Conjectures.AntimagicGraphs.RegularFiberCoronaProducts :
(by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  let coronaGraph : ∀ {U W : Type}, SimpleGraph U → SimpleGraph W → SimpleGraph (U ⊕ (U × W)) :=
    fun A H =>
      SimpleGraph.fromRel fun a b =>
        match a, b with
        | Sum.inl u, Sum.inl v => A.Adj u v
        | Sum.inl u, Sum.inr (v, _) => u = v
        | Sum.inr (u, x), Sum.inr (v, y) => u = v ∧ H.Adj x y
        | _, _ => False
  let IsRegularFiberCorona : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ (n r : ℕ) (A : SimpleGraph (Fin n)) (H : SimpleGraph (Fin r)) (_ : DecidableRel H.Adj) (k : ℕ),
        2 ≤ n ∧ A.Connected ∧ 2 ≤ r ∧ 1 ≤ k ∧ k < r ∧ H.IsRegularOfDegree k ∧
        Nonempty (G ≃g coronaGraph A H)
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsRegularFiberCorona G → IsAntimagic G) := by
  classical
  intro IsAntimagic coronaGraph IsRegularFiberCorona V _ _ G _ h
  obtain ⟨n,r,A,H,_,k,hn,ha,hr,hk,hkr,reg,⟨e⟩⟩ := h
  change G ≃g CoronaLabels.corona A H at e
  exact (AntimagicResearch.isAntimagic_iso G (CoronaLabels.corona A H) e).mpr
    (CoronaLabels.solve A H (by simpa using hn) ha (by simpa using hr) hk (by simpa using hkr) reg)
