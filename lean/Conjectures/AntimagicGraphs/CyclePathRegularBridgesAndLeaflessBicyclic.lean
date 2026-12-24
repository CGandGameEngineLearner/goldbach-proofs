import Conjectures.AntimagicGraphs.RegularGraphsComplete
import Conjectures.AntimagicGraphs.GeneralizedThetaGraphs

/- The verified antimagic regular-graph theorem and Euler-trail existence
are from @dts0, commit b22ef5fa211d464e06688dcf74b8cb1dd697dcad
(CI job_7bf2ca751280d8fd76f425e9). The theta-graph labeling and adjacent
label arithmetic are from @himdesb, commit 3aba216cdf979c99c2748859d54aec4ef22d57eb
(CI job_73d63357d535dfb2713538d8). We index actual edges and compute
their incident sums exactly. -/

namespace BridgeBicycle
open Finset SimpleGraph
open scoped Classical
noncomputable section

section Realize
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]
    (G : SimpleGraph V) [DecidableRel G.Adj] (edge : X → Sym2 V)

private def score (f : X → ℕ) (v : V) : ℕ := ∑ i, if v ∈ edge i then f i else 0

private lemma coveredEdges (hR : Set.range edge = G.edgeSet) : univ.image edge = G.edgeFinset := by
  ext x
  rw [SimpleGraph.mem_edgeFinset,mem_image,← hR]
  simp [Set.mem_range]

private lemma incidenceImage (hR : Set.range edge = G.edgeSet) (v : V) :
    (univ.filter fun i => v ∈ edge i).image edge = G.incidenceFinset v := by
  ext x
  rw [mem_image,mem_incidenceFinset,incidenceSet,Set.mem_ofPred_eq,← hR]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,rfl⟩,(mem_filter.mp hi).2⟩
  · rintro ⟨⟨i,rfl⟩,hi⟩
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩

private theorem realize (hI : Function.Injective edge) (hR : Set.range edge = G.edgeSet)
    (f : X → ℕ) (inj : Function.Injective f)
    (bd : ∀ i, 1 ≤ f i ∧ f i ≤ Fintype.card X)
    (distinct : Function.Injective (score edge f)) : AntimagicResearch.IsAntimagic G := by
  let g := Function.extend edge f (fun _ => 0)
  have he (i) : g (edge i) = f i := hI.extend_apply _ _ _
  have full := coveredEdges G edge hR
  have count : G.edgeFinset.card = Fintype.card X := by
    rw [← full,card_image_of_injective _ hI,card_univ]
  have im : univ.image f = Icc 1 G.edgeFinset.card := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      rw [mem_Icc,count]
      exact bd i
    · rw [card_image_of_injective _ inj,card_univ,Nat.card_Icc,count]
      omega
  have rep (e : Sym2 V) (h : e ∈ G.edgeSet) : ∃ i, edge i = e :=
    (show e ∈ Set.range edge by rw [hR]; exact h)
  refine ⟨g, ⟨?_,?_,?_⟩, ?_⟩
  · intro e h
    obtain ⟨a,rfl⟩ := rep _ h
    change 1 ≤ g (edge a) ∧ g (edge a) ≤ G.edgeFinset.card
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
    refine ⟨edge a, ?_, he a⟩
    rw [← hR]
    exact Set.mem_range_self _
  · have eq (x : V) : (∑ e ∈ G.incidenceFinset x, g e) = score edge f x := by
      rw [← incidenceImage G edge hR, sum_image hI.injOn, sum_filter]
      simp only [he,score]
    intro x y h
    exact distinct ((eq x).symm.trans (h.trans (eq y)))

private theorem scoreOne (hI : Function.Injective edge) (hR : Set.range edge = G.edgeSet) (v : V) :
    score edge (fun _ => 1) v = G.degree v := by
  rw [← G.card_incidenceFinset_eq_degree,← incidenceImage G edge hR,card_image_of_injective _ hI,
    score,card_filter]

end Realize

section Bridge
variable {W : Type} {q l : ℕ} (H : SimpleGraph W) (v₀ : W)

private abbrev Node := Fin (q-1) ⊕ Fin l ⊕ W
private def bridge (q l : ℕ) (H : SimpleGraph W) (v₀ : W) : SimpleGraph (Node (q:=q) (l:=l) (W:=W)) :=
  SimpleGraph.fromRel fun x y =>
    match x, y with
    | Sum.inl a, Sum.inl b => a.1 + 1 = b.1
    | Sum.inl a, Sum.inr (Sum.inl p) => (a.1 = 0 ∨ a.1 + 2 = q) ∧ p.1 = 0
    | Sum.inl a, Sum.inr (Sum.inr w) => l = 0 ∧ (a.1 = 0 ∨ a.1 + 2 = q) ∧ w = v₀
    | Sum.inr (Sum.inl p), Sum.inr (Sum.inl p') => p.1 + 1 = p'.1
    | Sum.inr (Sum.inl p), Sum.inr (Sum.inr w) => p.1 + 1 = l ∧ w = v₀
    | Sum.inr (Sum.inr u), Sum.inr (Sum.inr v) => H.Adj u v
    | _, _ => False

private def pv (l : ℕ) (v₀ : W) (i : ℕ) : Node (q:=q) (l:=l) (W:=W) :=
  if h : i < l then .inr (.inl ⟨i,h⟩) else .inr (.inr v₀)

private lemma pvInj {i j : ℕ} (hi : i ≤ l) (hj : j ≤ l)
    (he : pv (q:=q) l v₀ i = pv (q:=q) l v₀ j) : i = j := by
  unfold pv at he
  split_ifs at he with a b b <;> simp_all [Fin.ext_iff] <;> omega

private def cEdge (hq : 3 ≤ q) (i : Fin q) : Sym2 (Node (q:=q) (l:=l) (W:=W)) :=
  if h₀ : i.val = 0 then s(pv l v₀ 0, .inl ⟨0,by omega⟩)
  else if h₁ : i.val + 1 = q then s(.inl ⟨q-2,by omega⟩, pv l v₀ 0)
  else s(.inl ⟨i.val-1,by omega⟩, .inl ⟨i.val,by omega⟩)

private def pEdge (i : Fin l) : Sym2 (Node (q:=q) (l:=l) (W:=W)) :=
  s(pv l v₀ i.val,pv l v₀ (i.val+1))

private abbrev Edges := Fin q ⊕ Fin l ⊕ H.edgeSet
private def edgeB (hq : 3 ≤ q) : Edges (q:=q) (l:=l) H → Sym2 (Node (q:=q) (l:=l) (W:=W))
  | .inl i => cEdge (l:=l) v₀ hq i
  | .inr (.inl i) => pEdge (q:=q) v₀ i
  | .inr (.inr e) => Sym2.map (fun w => Sum.inr (Sum.inr w)) e.val

private lemma cHit (hq : 3 ≤ q) (a : Fin (q-1)) (i : Fin q) :
    Sum.inl a ∈ cEdge (l:=l) v₀ hq i ↔ i.val = a.val ∨ i.val = a.val+1 := by
  unfold cEdge
  by_cases hl : 0 < l <;> split_ifs <;> simp [pv,hl,Sym2.mem_iff,Fin.ext_iff] <;> omega

private lemma cPathHit (hq : 3 ≤ q) (a : Fin l) (i : Fin q) :
    Sum.inr (Sum.inl a) ∈ cEdge (l:=l) v₀ hq i ↔ a.val = 0 ∧ (i.val = 0 ∨ i.val+1 = q) := by
  have hl : 0 < l := Nat.zero_lt_of_lt a.isLt
  unfold cEdge
  split_ifs <;> simp [pv,hl,Sym2.mem_iff,Fin.ext_iff] <;> omega

private lemma cHostHit (hq : 3 ≤ q) (w : W) (i : Fin q) :
    Sum.inr (Sum.inr w) ∈ cEdge (l:=l) v₀ hq i ↔
      l = 0 ∧ w = v₀ ∧ (i.val = 0 ∨ i.val+1 = q) := by
  unfold cEdge
  by_cases hl : 0 < l
  · split_ifs <;> simp [pv,hl,Sym2.mem_iff] <;> omega
  · have hz : l = 0 := by omega
    subst l
    split_ifs <;> simp [pv,Sym2.mem_iff] <;> omega

private lemma pCycleHit (a : Fin (q-1)) (i : Fin l) :
    Sum.inl a ∉ pEdge (q:=q) v₀ i := by
  simp [pEdge,pv,Sym2.mem_iff]
  split_ifs <;> simp

private lemma pPathHit (a i : Fin l) :
    Sum.inr (Sum.inl a) ∈ pEdge (q:=q) v₀ i ↔ i.val = a.val ∨ i.val+1 = a.val := by
  unfold pEdge
  by_cases hi : i.val+1 < l
  · simp [pv,i.isLt,hi,Sym2.mem_iff,Fin.ext_iff,eq_comm]
  · simp [pv,i.isLt,hi,Sym2.mem_iff,Fin.ext_iff]
    omega

private lemma pHostHit (w : W) (i : Fin l) :
    Sum.inr (Sum.inr w) ∈ pEdge (q:=q) v₀ i ↔ i.val+1 = l ∧ w = v₀ := by
  unfold pEdge
  by_cases hi : i.val+1 < l
  · simp [pv,i.isLt,hi,Sym2.mem_iff]
    omega
  · have he : i.val+1 = l := by omega
    simp [pv,i.isLt,hi,Sym2.mem_iff,he]


private lemma hCycleHit (a : Fin (q-1)) (e : H.edgeSet) :
    Sum.inl a ∉ (Sym2.map (fun w : W => (Sum.inr (Sum.inr w) : Node (q:=q) (l:=l) (W:=W))) e.val) := by
  simp [Sym2.mem_map]

private lemma hPathHit (a : Fin l) (e : H.edgeSet) :
    (Sum.inr (Sum.inl a) : Node (q:=q) (l:=l) (W:=W)) ∉
      Sym2.map (fun w => Sum.inr (Sum.inr w)) e.val := by
  simp [Sym2.mem_map]

private lemma hHostHit (w : W) (e : H.edgeSet) :
    (Sum.inr (Sum.inr w) : Node (q:=q) (l:=l) (W:=W)) ∈
      Sym2.map (fun w => Sum.inr (Sum.inr w)) e.val ↔ w ∈ e.val := by
  simp [Sym2.mem_map]

private lemma cHas (hq : 3 ≤ q) (i : Fin q) :
    ∃ a : Fin (q-1), Sum.inl a ∈ cEdge (l:=l) v₀ hq i := by
  by_cases hi : i.val < q-1
  · exact ⟨⟨i.val,hi⟩,(cHit v₀ hq _ _).mpr (Or.inl rfl)⟩
  · exact ⟨⟨i.val-1,by omega⟩,(cHit v₀ hq _ _).mpr (Or.inr (by change i.val = (i.val-1)+1; omega))⟩

private lemma cInj (hq : 3 ≤ q) : Function.Injective (cEdge (l:=l) v₀ hq) := by
  intro i j h
  apply Fin.ext
  unfold cEdge at h
  by_cases hl : 0 < l <;> split_ifs at h <;>
    simp [pv,hl,Sym2.eq_iff,Fin.ext_iff] at h <;> omega

private lemma pInj : Function.Injective (pEdge (q:=q) v₀ (l:=l)) := by
  intro i j h
  apply Fin.ext
  rcases Sym2.eq_iff.mp h with ⟨a,b⟩|⟨a,b⟩
  · exact pvInj v₀ i.isLt.le j.isLt.le a
  · have h₁ := pvInj v₀ i.isLt.le j.isLt a
    have h₂ := pvInj v₀ i.isLt j.isLt.le b
    omega

private lemma edgeBInj (hq : 3 ≤ q) : Function.Injective (edgeB H v₀ (l:=l) hq) := by
  rintro (i|i|e) (j|j|f) h <;> simp only [edgeB] at h
  · rw [cInj v₀ hq h]
  · obtain ⟨a,ha⟩ := cHas v₀ hq i
    exact (pCycleHit v₀ a j (h ▸ ha)).elim
  · obtain ⟨a,ha⟩ := cHas v₀ hq i
    exact (hCycleHit H a f (h ▸ ha)).elim
  · obtain ⟨a,ha⟩ := cHas v₀ hq j
    exact (pCycleHit v₀ a i (h.symm ▸ ha)).elim
  · rw [pInj v₀ h]
  · have ha := (pPathHit (q:=q) v₀ i i).mpr (Or.inl rfl)
    exact (hPathHit H i f (h ▸ ha)).elim
  · obtain ⟨a,ha⟩ := cHas v₀ hq j
    exact (hCycleHit H a e (h.symm ▸ ha)).elim
  · have ha := (pPathHit (q:=q) v₀ j j).mpr (Or.inl rfl)
    exact (hPathHit H j e (h.symm ▸ ha)).elim
  · have he : e.val = f.val := Sym2.map.injective (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)) h
    rw [Subtype.ext he]

private lemma adjLL (a b : Fin (q-1)) :
    (bridge q l H v₀).Adj (.inl a) (.inl b) ↔ a.val+1=b.val ∨ b.val+1=a.val := by
  change (Sum.inl a ≠ (Sum.inl b : Node (q:=q) (l:=l) (W:=W)) ∧
    (a.val+1=b.val ∨ b.val+1=a.val)) ↔ _
  simp [Fin.ext_iff]
  omega

private lemma adjLP (a : Fin (q-1)) (p : Fin l) :
    (bridge q l H v₀).Adj (.inl a) (.inr (.inl p)) ↔ (a.val=0 ∨ a.val+2=q) ∧ p.val=0 := by
  change (_ ∧ (((a.val=0 ∨ a.val+2=q) ∧ p.val=0) ∨ False)) ↔ _
  simp

private lemma adjLH (a : Fin (q-1)) (w : W) :
    (bridge q l H v₀).Adj (.inl a) (.inr (.inr w)) ↔ l=0 ∧ (a.val=0 ∨ a.val+2=q) ∧ w=v₀ := by
  change (_ ∧ ((l=0 ∧ (a.val=0 ∨ a.val+2=q) ∧ w=v₀) ∨ False)) ↔ _
  simp

private lemma adjPP (a b : Fin l) :
    (bridge q l H v₀).Adj (.inr (.inl a)) (.inr (.inl b)) ↔ a.val+1=b.val ∨ b.val+1=a.val := by
  change (_ ∧ (a.val+1=b.val ∨ b.val+1=a.val)) ↔ _
  simp [Fin.ext_iff]
  omega

private lemma adjPH (a : Fin l) (w : W) :
    (bridge q l H v₀).Adj (.inr (.inl a)) (.inr (.inr w)) ↔ a.val+1=l ∧ w=v₀ := by
  change (_ ∧ ((a.val+1=l ∧ w=v₀) ∨ False)) ↔ _
  simp

private lemma adjHH (u v : W) :
    (bridge q l H v₀).Adj (.inr (.inr u)) (.inr (.inr v)) ↔ H.Adj u v := by
  change (_ ∧ (H.Adj u v ∨ H.Adj v u)) ↔ _
  rw [H.adj_comm v u,or_self]
  exact ⟨fun h => h.2,fun h => ⟨fun e => h.ne (Sum.inr.inj (Sum.inr.inj e)),h⟩⟩

private lemma edgeBRange (hq : 3 ≤ q) :
    Set.range (edgeB H v₀ (l:=l) hq) = (bridge q l H v₀).edgeSet := by
  ext e
  constructor
  · rintro ⟨(i|i|e),rfl⟩
    · change cEdge (l:=l) v₀ hq i ∈ (bridge q l H v₀).edgeSet
      unfold cEdge
      by_cases h₀ : i.val = 0
      · rw [dite_eq_left h₀,SimpleGraph.mem_edgeSet,SimpleGraph.adj_comm]
        by_cases hl : 0 < l
        · simp [pv,hl,adjLP]
        · have hz : l = 0 := by omega
          simp [pv,hl,adjLH,hz]
      · rw [dite_eq_right h₀]
        by_cases h₁ : i.val+1=q
        · rw [dite_eq_left h₁,SimpleGraph.mem_edgeSet]
          by_cases hl : 0 < l
          · simp [pv,hl,adjLP]
            omega
          · have hz : l=0 := by omega
            simp [pv,hl,adjLH,hz]
            omega
        · rw [dite_eq_right h₁,SimpleGraph.mem_edgeSet,adjLL]
          change i.val-1+1=i.val ∨ i.val+1=i.val-1
          omega
    · unfold edgeB pEdge
      by_cases hi : i.val+1<l
      · simp [pv,i.isLt,hi,SimpleGraph.mem_edgeSet,adjPP]
      · simp [pv,i.isLt,hi,SimpleGraph.mem_edgeSet,adjPH]
        omega
    · obtain ⟨⟨u,v⟩,huv⟩ := Sym2.mk_surjective e.val
      change s(u,v) = e.val at huv
      have ha : H.Adj u v := H.mem_edgeSet.mp (huv.symm ▸ e.property)
      simp only [edgeB,← huv,Sym2.map_mk,SimpleGraph.mem_edgeSet,adjHH]
      exact ha
  · induction e using Sym2.inductionOn with
    | _ a b =>
      rcases a with a|a|a <;> rcases b with b|b|b
      · rw [SimpleGraph.mem_edgeSet,adjLL]
        rintro (h|h)
        · refine ⟨.inl ⟨b.val,by omega⟩,?_⟩
          simp [edgeB,cEdge,show b.val ≠ 0 by omega,show b.val+1 ≠ q by omega,Fin.ext_iff] <;> omega
        · refine ⟨.inl ⟨a.val,by omega⟩,?_⟩
          rw [Sym2.eq_swap]
          simp [edgeB,cEdge,show a.val ≠ 0 by omega,show a.val+1 ≠ q by omega,Fin.ext_iff] <;> omega
      · rw [SimpleGraph.mem_edgeSet,adjLP]
        rintro ⟨h|h,hp⟩
        · refine ⟨.inl ⟨0,by omega⟩,?_⟩
          rw [Sym2.eq_swap]
          simp [edgeB,cEdge,pv,show 0<l by omega,Fin.ext_iff,h,hp]
        · refine ⟨.inl ⟨q-1,by omega⟩,?_⟩
          simp [edgeB,cEdge,pv,show 0<l by omega,show q-1≠0 by omega,
            show q-1+1=q by omega,Fin.ext_iff,hp,show q-2=a.val by omega]
      · rw [SimpleGraph.mem_edgeSet,adjLH]
        rintro ⟨rfl,h|h,rfl⟩
        · refine ⟨.inl ⟨0,by omega⟩,?_⟩
          rw [Sym2.eq_swap]
          simp [edgeB,cEdge,pv,Fin.ext_iff,h]
        · refine ⟨.inl ⟨q-1,by omega⟩,?_⟩
          simp [edgeB,cEdge,pv,show q-1≠0 by omega,show q-1+1=q by omega,
            Fin.ext_iff,show q-2=a.val by omega]
      · rw [SimpleGraph.mem_edgeSet,adj_comm,adjLP]
        rintro ⟨h|h,hp⟩
        · refine ⟨.inl ⟨0,by omega⟩,?_⟩
          simp [edgeB,cEdge,pv,show 0<l by omega,Fin.ext_iff,h,hp]
        · refine ⟨.inl ⟨q-1,by omega⟩,?_⟩
          rw [Sym2.eq_swap]
          simp [edgeB,cEdge,pv,show 0<l by omega,show q-1≠0 by omega,
            show q-1+1=q by omega,Fin.ext_iff,hp,show q-2=b.val by omega]
      · rw [SimpleGraph.mem_edgeSet,adjPP]
        rintro (h|h)
        · refine ⟨.inr (.inl a),?_⟩
          simp [edgeB,pEdge,pv,a.isLt,show a.val+1<l by omega,Fin.ext_iff,h]
        · refine ⟨.inr (.inl b),?_⟩
          rw [Sym2.eq_swap]
          simp [edgeB,pEdge,pv,b.isLt,show b.val+1<l by omega,Fin.ext_iff,h]
      · rw [SimpleGraph.mem_edgeSet,adjPH]
        rintro ⟨h,rfl⟩
        exact ⟨.inr (.inl a),by simp [edgeB,pEdge,pv,a.isLt,h]⟩
      · rw [SimpleGraph.mem_edgeSet,adj_comm,adjLH]
        rintro ⟨rfl,h|h,rfl⟩
        · refine ⟨.inl ⟨0,by omega⟩,?_⟩
          simp [edgeB,cEdge,pv,Fin.ext_iff,h]
        · refine ⟨.inl ⟨q-1,by omega⟩,?_⟩
          rw [Sym2.eq_swap]
          simp [edgeB,cEdge,pv,show q-1≠0 by omega,show q-1+1=q by omega,
            Fin.ext_iff,show q-2=b.val by omega]
      · rw [SimpleGraph.mem_edgeSet,adj_comm,adjPH]
        rintro ⟨h,rfl⟩
        refine ⟨.inr (.inl b),?_⟩
        rw [Sym2.eq_swap]
        simp [edgeB,pEdge,pv,b.isLt,h]
      · rw [SimpleGraph.mem_edgeSet,adjHH]
        intro h
        exact ⟨.inr (.inr ⟨s(a,b),H.mem_edgeSet.mpr h⟩),rfl⟩


private lemma sumAtOne {n : ℕ} (a : Fin n) (f : Fin n → ℕ) :
    (∑ i, if i = a then f i else 0) = f a := by simp

private lemma sumAtTwo {n : ℕ} (a b : Fin n) (hab : a ≠ b) (f : Fin n → ℕ) :
    (∑ i, if i = a ∨ i = b then f i else 0) = f a + f b := by
  rw [← sum_filter]
  have he : univ.filter (fun i => i = a ∨ i = b) = {a,b} := by ext i; simp
  rw [he,sum_pair hab]

private lemma cycleEnds (hq : 3 ≤ q) :
    (∑ i : Fin q, if i.val = 0 ∨ i.val+1=q then i.val+1 else 0) = q+1 := by
  let a : Fin q := ⟨0,by omega⟩
  let b : Fin q := ⟨q-1,by omega⟩
  have he (i : Fin q) : i.val=0 ∨ i.val+1=q ↔ i=a ∨ i=b := by
    simp [a,b,Fin.ext_iff]
    omega
  simp_rw [he]
  rw [sumAtTwo a b (by intro h; have := congrArg Fin.val h; change 0 = q-1 at this; omega)]
  change 0+1+(q-1+1)=q+1
  omega

private lemma cycleInternal (hq : 3 ≤ q) (a : Fin (q-1)) :
    (∑ i : Fin q, if i.val=a.val ∨ i.val=a.val+1 then i.val+1 else 0) = 2*a.val+3 := by
  let b : Fin q := ⟨a.val,by omega⟩
  let c : Fin q := ⟨a.val+1,by omega⟩
  have he (i : Fin q) : i.val=a.val ∨ i.val=a.val+1 ↔ i=b ∨ i=c := by simp [b,c,Fin.ext_iff]
  simp_rw [he]
  rw [sumAtTwo b c (by intro h; have := congrArg Fin.val h; change a.val=a.val+1 at this; omega)]
  change a.val+1+(a.val+1+1)=2*a.val+3
  omega

private lemma pathFirst (a : Fin l) (ha : a.val=0) :
    (∑ i : Fin l, if i.val=a.val ∨ i.val+1=a.val then q+i.val+1 else 0) = q+1 := by
  have he (i : Fin l) : i.val=a.val ∨ i.val+1=a.val ↔ i=a := by rw [Fin.ext_iff]; omega
  simp_rw [he]
  rw [sumAtOne,ha,Nat.add_zero]

private lemma pathInternal (a : Fin l) (ha : 0<a.val) :
    (∑ i : Fin l, if i.val=a.val ∨ i.val+1=a.val then q+i.val+1 else 0) = 2*q+2*a.val+1 := by
  let b : Fin l := ⟨a.val-1,by omega⟩
  have he (i : Fin l) : i.val=a.val ∨ i.val+1=a.val ↔ i=a ∨ i=b := by
    simp [b,Fin.ext_iff]
    omega
  simp_rw [he]
  rw [sumAtTwo a b (by intro h; have := congrArg Fin.val h; change a.val=a.val-1 at this; omega)]
  change q+a.val+1+(q+(a.val-1)+1)=2*q+2*a.val+1
  omega

private lemma pathLast (hl : 0<l) :
    (∑ i : Fin l, if i.val+1=l then q+i.val+1 else 0) = q+l := by
  let a : Fin l := ⟨l-1,by omega⟩
  have he (i : Fin l) : i.val+1=l ↔ i=a := by
    simp [a,Fin.ext_iff]
    omega
  simp_rw [he]
  rw [sumAtOne]
  change q+(l-1)+1=q+l
  omega

variable [Fintype W] [DecidableEq W] [DecidableRel H.Adj]

private def labelB (g : Sym2 W → ℕ) : Edges (q:=q) (l:=l) H → ℕ
  | .inl i => i.val+1
  | .inr (.inl i) => q+i.val+1
  | .inr (.inr e) => q+l+g e.val

private lemma edgeCardB : Fintype.card (Edges (q:=q) (l:=l) H) = q+l+H.edgeFinset.card := by
  simp only [Edges,Fintype.card_sum,Fintype.card_fin,SimpleGraph.card_edgeSet]
  omega

private lemma labelBoundB (g : Sym2 W → ℕ)
    (hg : Set.BijOn g H.edgeSet (Set.Icc 1 H.edgeFinset.card)) :
    ∀ i, 1 ≤ labelB (q:=q) (l:=l) H g i ∧ labelB H g i ≤ Fintype.card (Edges (q:=q) (l:=l) H) := by
  rintro (i|i|i) <;> simp only [labelB,edgeCardB]
  · omega
  · omega
  · have h := hg.1 i.property
    change 1 ≤ g i.val ∧ g i.val ≤ H.edgeFinset.card at h
    omega

private lemma labelInjB (g : Sym2 W → ℕ)
    (hg : Set.BijOn g H.edgeSet (Set.Icc 1 H.edgeFinset.card)) :
    Function.Injective (labelB (q:=q) (l:=l) H g) := by
  rintro (i|i|i) (j|j|j) h <;> simp only [labelB] at h
  · rw [Fin.ext (by omega : i.val=j.val)]
  · omega
  · have hj := hg.1 j.property
    change 1 ≤ g j.val ∧ _ at hj
    omega
  · omega
  · rw [Fin.ext (by omega : i.val=j.val)]
  · have hj := hg.1 j.property
    change 1 ≤ g j.val ∧ _ at hj
    omega
  · have hi := hg.1 i.property
    change 1 ≤ g i.val ∧ _ at hi
    omega
  · have hi := hg.1 i.property
    change 1 ≤ g i.val ∧ _ at hi
    omega
  · have hij : g i.val = g j.val := by omega
    rw [Subtype.ext (hg.2.1 i.property j.property hij)]

private lemma scoreCycle (hq : 3 ≤ q) (g : Sym2 W → ℕ) (a : Fin (q-1)) :
    score (edgeB H v₀ (l:=l) hq) (labelB H g) (.inl a) = 2*a.val+3 := by
  unfold score
  simp only [Fintype.sum_sum_type,edgeB,labelB,cHit,pCycleHit,hCycleHit,ite_false,sum_const_zero,add_zero]
  exact cycleInternal hq a

private lemma scorePath (hq : 3 ≤ q) (g : Sym2 W → ℕ) (a : Fin l) :
    score (edgeB H v₀ hq) (labelB H g) (.inr (.inl a)) =
      if a.val=0 then 2*q+2 else 2*q+2*a.val+1 := by
  unfold score
  simp only [Fintype.sum_sum_type,edgeB,labelB,cPathHit,pPathHit,hPathHit,ite_false,sum_const_zero,add_zero]
  by_cases ha : a.val=0
  · have hp := pathFirst (q:=q) a ha
    rw [ha] at hp
    simp only [ha,true_and,ite_true]
    rw [cycleEnds hq,hp]
    omega
  · simp only [ha,false_and,ite_false,sum_const_zero,zero_add]
    exact pathInternal a (by omega)

private lemma scoreHost (hq : 3 ≤ q) (g : Sym2 W → ℕ) {k : ℕ}
    (reg : H.IsRegularOfDegree k) (w : W) :
    score (edgeB H v₀ (l:=l) hq) (labelB H g) (.inr (.inr w)) =
      k*(q+l) + (∑ e ∈ H.incidenceFinset w, g e) +
      (if w=v₀ then if l=0 then q+1 else q+l else 0) := by
  have hHe : (∑ e : H.edgeSet, if w∈e.val then q+l+g e.val else 0) =
      k*(q+l)+(∑ e∈ H.incidenceFinset w,g e) := by
    calc
      _ = ∑ e ∈ H.incidenceFinset w, (q+l+g e) := by
        rw [H.incidenceFinset_eq_filter,sum_filter]
        exact (sum_subtype H.edgeFinset (fun e => H.mem_edgeFinset)
          (f := fun e => if w∈e then q+l+g e else 0)).symm
      _ = _ := by rw [sum_add_distrib,sum_const,H.card_incidenceFinset_eq_degree,reg w,smul_eq_mul]
  unfold score
  simp only [Fintype.sum_sum_type,edgeB,labelB,cHostHit,pHostHit,hHostHit,hHe]
  by_cases hw : w=v₀
  · simp only [hw,true_and,and_true,ite_true]
    by_cases hl : l=0
    · subst l
      simp only [true_and,ite_true]
      rw [cycleEnds hq]
      simp
      omega
    · simp only [hl,false_and,ite_false,sum_const_zero,zero_add]
      rw [pathLast (q:=q) (by omega : 0<l)]
      omega
  · simp [hw]

private theorem shiftMax (ha : H.Connected)
    (ht : ∀ u v : W, ∃ φ : H ≃g H, φ u=v)
    (g : Sym2 W → ℕ) (hg : Set.BijOn g H.edgeSet (Set.Icc 1 H.edgeFinset.card))
    (hi : Function.Injective (fun v : W => ∑ e ∈ H.incidenceFinset v, g e)) :
    ∃ f : Sym2 W → ℕ, Set.BijOn f H.edgeSet (Set.Icc 1 H.edgeFinset.card) ∧
      Function.Injective (fun v : W => ∑ e ∈ H.incidenceFinset v, f e) ∧
      ∀ v : W, (∑ e ∈ H.incidenceFinset v, f e) ≤ ∑ e ∈ H.incidenceFinset v₀, f e := by
  let weight := fun v : W => ∑ e ∈ H.incidenceFinset v, g e
  haveI : Nonempty W := ha.nonempty
  obtain ⟨u,_,hu⟩ := exists_max_image (univ : Finset W) weight univ_nonempty
  obtain ⟨φ,hφ⟩ := ht v₀ u
  let f : Sym2 W → ℕ := fun e => g (e.map φ)
  have hInv (e : Sym2 W) : Sym2.map φ (e.map φ.symm) = e := by
    induction e using Sym2.inductionOn
    simp
  have hsum (v : W) : (∑ e ∈ H.incidenceFinset v, f e) = weight (φ v) := by
    let emb : Sym2 W ↪ Sym2 W := ⟨Sym2.map φ,Sym2.map.injective φ.injective⟩
    have he : (H.incidenceFinset v).map emb = H.incidenceFinset (φ v) := by
      ext e
      rw [mem_map,mem_incidenceFinset,incidenceSet,Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a,ha,rfl⟩
        rw [mem_incidenceFinset,incidenceSet,Set.mem_ofPred_eq] at ha
        exact ⟨φ.map_mem_edgeSet_iff.mpr ha.1,Sym2.mem_map.mpr ⟨v,ha.2,rfl⟩⟩
      · rintro ⟨he,hv⟩
        refine ⟨e.map φ.symm,?_,hInv e⟩
        rw [mem_incidenceFinset,incidenceSet,Set.mem_ofPred_eq]
        exact ⟨φ.symm.map_mem_edgeSet_iff.mpr he,Sym2.mem_map.mpr ⟨φ v,hv,φ.symm_apply_apply v⟩⟩
    change (∑ e ∈ H.incidenceFinset v, f e) = ∑ e ∈ H.incidenceFinset (φ v), g e
    rw [← he,sum_map]
    rfl
  refine ⟨f,⟨?_,?_,?_⟩,?_,?_⟩
  · intro e he
    exact hg.1 (φ.map_mem_edgeSet_iff.mpr he)
  · intro e he a ha eq
    exact Sym2.map.injective φ.injective (hg.2.1 (φ.map_mem_edgeSet_iff.mpr he)
      (φ.map_mem_edgeSet_iff.mpr ha) eq)
  · intro t ht
    obtain ⟨e,he,rfl⟩ := hg.2.2 ht
    refine ⟨e.map φ.symm,φ.symm.map_mem_edgeSet_iff.mpr he,?_⟩
    change g (Sym2.map φ (e.map φ.symm)) = g e
    rw [hInv]
  · intro a b h
    change (∑ e ∈ H.incidenceFinset a, f e) = ∑ e ∈ H.incidenceFinset b, f e at h
    rw [hsum,hsum] at h
    exact φ.injective (hi h)
  · intro v
    rw [hsum,hsum,hφ]
    exact hu _ (mem_univ _)

private lemma regLow (g : Sym2 W → ℕ)
    (hg : Set.BijOn g H.edgeSet (Set.Icc 1 H.edgeFinset.card))
    {k : ℕ} (reg : H.IsRegularOfDegree k) (w : W) :
    k ≤ ∑ e ∈ H.incidenceFinset w,g e := by
  have hh := sum_le_sum (s := H.incidenceFinset w)
    (f := fun _ => 1) (g := g)
    (fun e he => (hg.1 (H.mem_edgeFinset.mp (H.incidenceFinset_subset _ he))).1)
  simpa only [sum_const,card_incidenceFinset_eq_degree,reg w,smul_eq_mul,mul_one] using hh

theorem solveBridge (hq : 3 ≤ q) {k : ℕ} (hk : 2 ≤ k) (ha : H.Connected)
    (reg : H.IsRegularOfDegree k) (ht : ∀ u v : W, ∃ φ : H ≃g H, φ u=v)
    [DecidableRel (bridge q l H v₀).Adj] : AntimagicResearch.IsAntimagic (bridge q l H v₀) := by
  obtain ⟨g,hg,hi⟩ := Conjectures.AntimagicGraphs.RegularGraphsComplete W H k hk reg
  obtain ⟨f,hf,hfi,hmax⟩ := shiftMax H v₀ ha ht g hg hi
  refine realize (bridge q l H v₀) (edgeB H v₀ (l:=l) hq) (edgeBInj H v₀ hq) (edgeBRange H v₀ hq)
    (labelB H f) (labelInjB H f hf) (labelBoundB H f hf) ?_
  have hC (a : Fin (q-1)) := scoreCycle H v₀ (l:=l) hq f a
  have hP (a : Fin l) := scorePath H v₀ hq f a
  have hH (w : W) := scoreHost H v₀ (l:=l) hq f reg w
  have hlarge (w : W) : 2*(q+l) < score (edgeB H v₀ (l:=l) hq) (labelB H f) (.inr (.inr w)) := by
    rw [hH w]
    have h := regLow H f hf reg w
    have hh := Nat.mul_le_mul_right (q+l) hk
    omega
  have hsmall (a : Fin l) : score (edgeB H v₀ (l:=l) hq) (labelB H f) (.inr (.inl a)) ≤ 2*(q+l) := by
    rw [hP a]
    split_ifs <;> omega
  have hsmallC (a : Fin (q-1)) : score (edgeB H v₀ (l:=l) hq) (labelB H f) (.inl a) ≤ 2*(q+l) := by
    rw [hC a]
    omega
  have cP (a : Fin (q-1)) (b : Fin l) :
      score (edgeB H v₀ (l:=l) hq) (labelB H f) (.inl a) ≠ score (edgeB H v₀ (l:=l) hq) (labelB H f) (.inr (.inl b)) := by
    rw [hC a,hP b]
    split_ifs <;> omega
  have maxStrict (w : W) (hw : w≠v₀) :
      score (edgeB H v₀ (l:=l) hq) (labelB H f) (.inr (.inr w)) <
      score (edgeB H v₀ (l:=l) hq) (labelB H f) (.inr (.inr v₀)) := by
    rw [hH w,hH v₀]
    simp only [hw,ite_false,ite_true]
    have h := hmax w
    split_ifs <;> omega
  rintro (a|a|a) (b|b|b) h
  · rw [hC a,hC b] at h
    rw [Fin.ext (by omega : a.val=b.val)]
  · exact (cP a b h).elim
  · exact ((hlarge b).not_ge (h ▸ hsmallC a)).elim
  · exact (cP b a h.symm).elim
  · rw [hP a,hP b] at h
    split_ifs at h <;> rw [Fin.ext (by omega : a.val=b.val)]
  · exact ((hlarge b).not_ge (h ▸ hsmall a)).elim
  · exact ((hlarge a).not_ge (h.symm ▸ hsmallC b)).elim
  · exact ((hlarge a).not_ge (h.symm ▸ hsmall b)).elim
  · by_cases ha₀ : a = v₀
    · subst a
      by_cases hb₀ : b=v₀
      · subst b; rfl
      · exact ((maxStrict b hb₀).ne h.symm).elim
    · by_cases hb₀ : b=v₀
      · subst b
        exact ((maxStrict a ha₀).ne h).elim
      · rw [hH a,hH b] at h
        simp only [ha₀,hb₀,ite_false,add_zero] at h
        rw [hfi (Nat.add_left_cancel h)]

end Bridge


section Euler
open SimpleGraph.Walk
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {x y : V} (p : G.Walk x y) {n : ℕ}

private def walkEdge (n : ℕ) (p : G.Walk x y) (i : Fin n) : Sym2 V :=
  s(p.getVert i.val,p.getVert (i.val+1))

private lemma walkInj (hp : p.IsEulerian) (hn : p.length=n) :
    Function.Injective (walkEdge G n p) := by
  intro i j he
  apply Fin.ext
  have hi : i.val < p.edges.length := by rw [length_edges,hn]; exact i.isLt
  have hj : j.val < p.edges.length := by rw [length_edges,hn]; exact j.isLt
  have he' : p.edges[i.val] = p.edges[j.val] := by
    rw [getElem_edges hi,getElem_edges hj]
    exact he
  exact (hp.isTrail.edges_nodup.getElem_inj_iff).mp he'

private lemma walkRange (hp : p.IsEulerian) (hn : p.length=n) :
    Set.range (walkEdge G n p) = G.edgeSet := by
  ext e
  constructor
  · rintro ⟨i,rfl⟩
    exact G.mem_edgeSet.mpr (p.adj_getVert_succ (by rw [hn]; exact i.isLt))
  · induction e using Sym2.inductionOn with
    | _ a b =>
      intro h
      obtain ⟨i,hi,he⟩ := (p.mk_mem_edges_iff_exists).mp (hp.mem_edges_iff.mpr h)
      exact ⟨⟨i,by rw [← hn]; exact hi⟩,he⟩

private def innerPositions (p : G.Walk x y) (n : ℕ) (v : V) : Finset (Fin n) :=
  univ.filter (fun i => p.getVert (i.val+1)=v)

private lemma walkScore (hn : p.length=n+1) (f : Fin (n+1) → ℕ) (v : V) :
    score (walkEdge G (n+1) p) f v =
      (if x=v then f 0 else 0) + (if y=v then f (Fin.last n) else 0) +
        ∑ i ∈ innerPositions G p n v, (f i.castSucc + f i.succ) := by
  have he (i : Fin (n+1)) : (if v ∈ walkEdge G (n+1) p i then f i else 0) =
      (if p.getVert i.val=v then f i else 0) +
        (if p.getVert (i.val+1)=v then f i else 0) := by
    have hd := (p.adj_getVert_succ (by rw [hn]; exact i.isLt)).ne
    simp only [walkEdge,Sym2.mem_iff]
    by_cases hl : p.getVert i.val=v <;> by_cases hr : p.getVert (i.val+1)=v <;>
      simp [hl,hr,eq_comm (a:=v)]
    exact (hd (hl.trans hr.symm)).elim
  unfold score
  simp_rw [he]
  rw [sum_add_distrib,Fin.sum_univ_succ (f := fun i : Fin (n+1) => if p.getVert i.val=v then f i else 0),
    Fin.sum_univ_castSucc (f := fun i : Fin (n+1) => if p.getVert (i.val+1)=v then f i else 0)]
  simp only [Fin.val_zero,p.getVert_zero,Fin.val_succ,Fin.val_castSucc,Fin.val_last,← hn,p.getVert_length]
  -- collect the two weights at each interior occurrence
  rw [innerPositions,sum_filter]
  have hh : (∑ i : Fin n, ((if p.getVert (i.val+1)=v then f i.succ else 0) +
      (if p.getVert (i.val+1)=v then f i.castSucc else 0))) =
      ∑ i : Fin n, if p.getVert (i.val+1)=v then f i.castSucc+f i.succ else 0 := by
    apply sum_congr rfl
    intro i _
    split_ifs <;> omega
  rw [sum_add_distrib] at hh
  omega

private lemma walkDegree (hp : p.IsEulerian) (hn : p.length=n+1) (v : V) :
    G.degree v = (if x=v then 1 else 0)+(if y=v then 1 else 0)+2*(innerPositions G p n v).card := by
  have hh := walkScore G p hn (fun _ => 1) v
  rw [scoreOne G _ (walkInj G p hp hn) (walkRange G p hp hn)] at hh
  simp only [sum_const,smul_eq_mul] at hh
  omega

private lemma posUnique (hp : p.IsEulerian) (hn : p.length=n+1) (v : V)
    (hv : G.degree v=(if x=v then 1 else 0)+(if y=v then 1 else 0)+2) :
    ∃ a : Fin n, innerPositions G p n v = {a} := by
  have hh := walkDegree G p hp hn v
  have hc : (innerPositions G p n v).card=1 := by omega
  exact card_eq_one.mp hc

private lemma pos_iff (p : G.Walk x y) (v : V) (a : Fin n) (ha : innerPositions G p n v={a})
    (i : Fin n) : p.getVert (i.val+1)=v ↔ i=a := by
  have h : i ∈ innerPositions G p n v ↔ i∈({a}:Finset (Fin n)) := by rw [ha]
  simpa [innerPositions] using h

private lemma uniqueScore (hn : p.length=n+1) (f : Fin (n+1) → ℕ) (v : V) (a : Fin n)
    (ha : innerPositions G p n v={a}) :
    score (walkEdge G (n+1) p) f v =
    (if x=v then f 0 else 0)+(if y=v then f (Fin.last n) else 0) +
      (f a.castSucc+f a.succ) := by rw [walkScore G p hn,ha,sum_singleton]

private lemma forwardInj (n : ℕ) : Function.Injective (fun i : Fin (n+1) => i.val+1) := by
  intro i j h
  change i.val+1=j.val+1 at h
  exact Fin.ext (by omega)

private lemma reverseInj (n : ℕ) : Function.Injective (fun i : Fin (n+1) => n+1-i.val) := by
  intro i j h
  change n+1-i.val=n+1-j.val at h
  exact Fin.ext (by omega)

private lemma forwardBound (n : ℕ) (i : Fin (n+1)) :
    1 ≤ i.val + 1 ∧ i.val + 1 ≤ Fintype.card (Fin (n+1)) := by rw [Fintype.card_fin]; omega

private lemma reverseBound (n : ℕ) (i : Fin (n+1)) :
    1 ≤ n + 1 - i.val ∧ n + 1 - i.val ≤ Fintype.card (Fin (n+1)) := by rw [Fintype.card_fin]; omega

private lemma singleFour (hp : p.IsEulerian) (hn : p.length=n+1) (hxy : x=y)
    (hx : G.degree x=4) (hd : ∀ v, v≠x → G.degree v=2) : AntimagicResearch.IsAntimagic G := by
  subst y
  obtain ⟨a,ha⟩ := posUnique G p hp hn x (by simp [hx])
  have hPos (v : V) (hv : v≠x) : ∃ i : Fin n, innerPositions G p n v={i} :=
    posUnique G p hp hn v (by simp [hd v hv,Ne.symm hv])
  have hIdx (v w : V) {i j : Fin n} (hi : innerPositions G p n v={i})
      (hj : innerPositions G p n w={j}) (he : i=j) : v=w := by
    subst j
    exact ((pos_iff G p v i hi i).mpr rfl).symm.trans ((pos_iff G p w i hj i).mpr rfl)
  by_cases haLarge : n+1 ≤ 2*(a.val+1)
  · let f := fun i : Fin (n+1) => i.val+1
    refine realize G (walkEdge G (n+1) p) (walkInj G p hp hn) (walkRange G p hp hn)
      f (forwardInj n) (forwardBound n) ?_
    have hxscore : score (walkEdge G (n+1) p) f x = n+1+2*(a.val+1)+2 := by
      rw [uniqueScore G p hn f x a ha]
      simp [f]
      omega
    have hOther (v : V) (hv : v≠x) (i : Fin n) (hi : innerPositions G p n v={i}) :
        score (walkEdge G (n+1) p) f v = 2*i.val+3 := by
      rw [uniqueScore G p hn f v i hi]
      simp [f,Ne.symm hv]
      omega
    intro v w he
    by_cases hv : v=x
    · subst v
      by_cases hw : w=x
      · exact hw.symm
      · obtain ⟨i,hi⟩ := hPos w hw
        rw [hxscore,hOther w hw i hi] at he
        omega
    · obtain ⟨i,hi⟩ := hPos v hv
      by_cases hw : w=x
      · subst w
        rw [hOther v hv i hi,hxscore] at he
        omega
      · obtain ⟨j,hj⟩ := hPos w hw
        rw [hOther v hv i hi,hOther w hw j hj] at he
        exact hIdx v w hi hj (Fin.ext (by omega))
  · let f := fun i : Fin (n+1) => n+1-i.val
    refine realize G (walkEdge G (n+1) p) (walkInj G p hp hn) (walkRange G p hp hn)
      f (reverseInj n) (reverseBound n) ?_
    have hxscore : score (walkEdge G (n+1) p) f x = n+1+2*(n-a.val)+2 := by
      rw [uniqueScore G p hn f x a ha]
      simp [f]
      omega
    have hOther (v : V) (hv : v≠x) (i : Fin n) (hi : innerPositions G p n v={i}) :
        score (walkEdge G (n+1) p) f v = 2*(n-i.val)+1 := by
      rw [uniqueScore G p hn f v i hi]
      simp [f,Ne.symm hv]
      omega
    intro v w he
    by_cases hv : v=x
    · subst v
      by_cases hw : w=x
      · exact hw.symm
      · obtain ⟨i,hi⟩ := hPos w hw
        rw [hxscore,hOther w hw i hi] at he
        omega
    · obtain ⟨i,hi⟩ := hPos v hv
      by_cases hw : w=x
      · subst w
        rw [hOther v hv i hi,hxscore] at he
        omega
      · obtain ⟨j,hj⟩ := hPos w hw
        rw [hOther v hv i hi,hOther w hw j hj] at he
        exact hIdx v w hi hj (Fin.ext (by omega))


private lemma separatedThree (hp : p.IsEulerian) (hn : p.length=n+1) (hxy : x≠y)
    (hx : G.degree x=3) (hy : G.degree y=3) (hd : ∀ v, v≠x → v≠y → G.degree v=2)
    (a b : Fin n) (ha : innerPositions G p n x={a}) (hb : innerPositions G p n y={b})
    (hab : a.val < b.val) : AntimagicResearch.IsAntimagic G := by
  have hPos (v : V) (hv : v≠x) (hv' : v≠y) : ∃ i : Fin n, innerPositions G p n v={i} :=
    posUnique G p hp hn v (by simp [hd v hv hv',Ne.symm hv,Ne.symm hv'])
  have hIdx (v w : V) {i j : Fin n} (hi : innerPositions G p n v={i})
      (hj : innerPositions G p n w={j}) (he : i=j) : v=w := by
    subst j
    exact ((pos_iff G p v i hi i).mpr rfl).symm.trans ((pos_iff G p w i hj i).mpr rfl)
  by_cases hbLarge : n+1 ≤ 2*(b.val+1)
  · let f := fun i : Fin (n+1) => i.val+1
    refine realize G (walkEdge G (n+1) p) (walkInj G p hp hn) (walkRange G p hp hn)
      f (forwardInj n) (forwardBound n) ?_
    have hxscore : score (walkEdge G (n+1) p) f x = 2*a.val+4 := by
      rw [uniqueScore G p hn f x a ha]
      simp [f,Ne.symm hxy]
      omega
    have hyscore : score (walkEdge G (n+1) p) f y = n+1+2*b.val+3 := by
      rw [uniqueScore G p hn f y b hb]
      simp [f,hxy]
      omega
    have hOther (v : V) (hv : v≠x) (hv' : v≠y) (i : Fin n) (hi : innerPositions G p n v={i}) :
        score (walkEdge G (n+1) p) f v = 2*i.val+3 := by
      rw [uniqueScore G p hn f v i hi]
      simp [f,Ne.symm hv,Ne.symm hv']
      omega
    intro v w he
    by_cases hv : v=x
    · subst v
      by_cases hw : w=x
      · exact hw.symm
      · by_cases hw' : w=y
        · subst w
          rw [hxscore,hyscore] at he
          omega
        · obtain ⟨i,hi⟩ := hPos w hw hw'
          rw [hxscore,hOther w hw hw' i hi] at he
          omega
    · by_cases hv' : v=y
      · subst v
        by_cases hw : w=x
        · subst w
          rw [hyscore,hxscore] at he
          omega
        · by_cases hw' : w=y
          · exact hw'.symm
          · obtain ⟨i,hi⟩ := hPos w hw hw'
            rw [hyscore,hOther w hw hw' i hi] at he
            omega
      · obtain ⟨i,hi⟩ := hPos v hv hv'
        by_cases hw : w=x
        · subst w
          rw [hOther v hv hv' i hi,hxscore] at he
          omega
        · by_cases hw' : w=y
          · subst w
            rw [hOther v hv hv' i hi,hyscore] at he
            omega
          · obtain ⟨j,hj⟩ := hPos w hw hw'
            rw [hOther v hv hv' i hi,hOther w hw hw' j hj] at he
            exact hIdx v w hi hj (Fin.ext (by omega))
  · let f := fun i : Fin (n+1) => n+1-i.val
    refine realize G (walkEdge G (n+1) p) (walkInj G p hp hn) (walkRange G p hp hn)
      f (reverseInj n) (reverseBound n) ?_
    have hxscore : score (walkEdge G (n+1) p) f x = n+1+2*(n-a.val)+1 := by
      rw [uniqueScore G p hn f x a ha]
      simp [f,Ne.symm hxy]
      omega
    have hyscore : score (walkEdge G (n+1) p) f y = 2*(n-b.val)+2 := by
      rw [uniqueScore G p hn f y b hb]
      simp [f,hxy]
      omega
    have hOther (v : V) (hv : v≠x) (hv' : v≠y) (i : Fin n) (hi : innerPositions G p n v={i}) :
        score (walkEdge G (n+1) p) f v = 2*(n-i.val)+1 := by
      rw [uniqueScore G p hn f v i hi]
      simp [f,Ne.symm hv,Ne.symm hv']
      omega
    intro v w he
    by_cases hv : v=x
    · subst v
      by_cases hw : w=x
      · exact hw.symm
      · by_cases hw' : w=y
        · subst w
          rw [hxscore,hyscore] at he
          omega
        · obtain ⟨i,hi⟩ := hPos w hw hw'
          rw [hxscore,hOther w hw hw' i hi] at he
          omega
    · by_cases hv' : v=y
      · subst v
        by_cases hw : w=x
        · subst w
          rw [hyscore,hxscore] at he
          omega
        · by_cases hw' : w=y
          · exact hw'.symm
          · obtain ⟨i,hi⟩ := hPos w hw hw'
            rw [hyscore,hOther w hw hw' i hi] at he
            omega
      · obtain ⟨i,hi⟩ := hPos v hv hv'
        by_cases hw : w=x
        · subst w
          rw [hOther v hv hv' i hi,hxscore] at he
          omega
        · by_cases hw' : w=y
          · subst w
            rw [hOther v hv hv' i hi,hyscore] at he
            omega
          · obtain ⟨j,hj⟩ := hPos w hw hw'
            rw [hOther v hv hv' i hi,hOther w hw hw' j hj] at he
            exact hIdx v w hi hj (Fin.ext (by omega))


private def thetaLen (N A B : ℕ) (i : Fin 3) : ℕ :=
  if i=0 then B else if i=1 then A-B else N-A

private lemma thetaLenPos {N A B : ℕ} (hb : 0<B) (hba : B<A) (han : A<N) :
    ∀ i : Fin 3, 1≤thetaLen N A B i := by
  intro i
  unfold thetaLen
  split_ifs <;> omega

private def thetaEdgePos {N A B : ℕ} (hb : 0<B) (hba : B<A) (han : A<N)
    (s : ThetaLabels.Slot (thetaLen N A B)) : Fin N :=
  ⟨if s.1=0 then s.2.val else if s.1=1 then A-1-s.2.val else A+s.2.val,by
    have hs := s.2.isLt
    unfold thetaLen at hs
    split_ifs at hs ⊢ <;> omega⟩

private def thetaInnerPos {N A B : ℕ} (s : (i : Fin 3) × Fin (thetaLen N A B i-1)) : ℕ :=
  if s.1=0 then s.2.val+1 else if s.1=1 then A-1-s.2.val else A+s.2.val+1

private lemma thetaPosInj {N A B : ℕ} (hb : 0<B) (hba : B<A) (han : A<N) :
    Function.Injective (thetaEdgePos hb hba han) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have he := congrArg Fin.val h
  have hu := u.isLt
  have hv := v.isLt
  fin_cases i <;> fin_cases j <;> simp [thetaLen,thetaEdgePos] at he hu hv
  all_goals first | omega | (congr 1; apply Fin.ext; omega)

private lemma thetaPosSurj {N A B : ℕ} (hb : 0<B) (hba : B<A) (han : A<N) :
    Function.Surjective (thetaEdgePos hb hba han) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr ?_ |>.2
  refine ⟨thetaPosInj hb hba han,?_⟩
  rw [Fintype.card_sigma]
  simp only [← Nat.card_eq_fintype_card, Nat.card_fin]
  simp [thetaLen,Fin.sum_univ_succ]
  omega

private lemma thetaInnerBounds {N A B : ℕ} (hb : 0<B) (hba : B<A) (han : A<N)
    (s : (i : Fin 3) × Fin (thetaLen N A B i-1)) :
    0<thetaInnerPos s ∧ thetaInnerPos s<N ∧ thetaInnerPos s≠A ∧ thetaInnerPos s≠B := by
  obtain ⟨i,u⟩ := s
  have hu := u.isLt
  fin_cases i <;> simp [thetaLen,thetaInnerPos] at hu ⊢ <;> omega

private lemma thetaInnerInj {N A B : ℕ} (hb : 0<B) (hba : B<A) (han : A<N) :
    Function.Injective (@thetaInnerPos N A B) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have hu := u.isLt
  have hv := v.isLt
  fin_cases i <;> fin_cases j <;> simp [thetaLen,thetaInnerPos] at h hu hv
  all_goals first | omega | (congr 1; apply Fin.ext; omega)

private lemma thetaInnerSurj {N A B : ℕ} (hb : 0<B) (hba : B<A) (han : A<N)
    (t : ℕ) (ht : 0<t) (htN : t<N) (htA : t≠A) (htB : t≠B) :
    ∃ s : (i : Fin 3) × Fin (thetaLen N A B i-1), thetaInnerPos s=t := by
  by_cases h₁ : t<B
  · refine ⟨⟨0,⟨t-1,by simp [thetaLen]; omega⟩⟩,?_⟩
    simp [thetaInnerPos]
    omega
  · by_cases h₂ : t<A
    · refine ⟨⟨1,⟨A-1-t,by simp [thetaLen]; omega⟩⟩,?_⟩
      simp [thetaInnerPos]
      omega
    · refine ⟨⟨2,⟨t-A-1,by simp [thetaLen]; omega⟩⟩,?_⟩
      simp [thetaInnerPos]
      omega

private def thetaVertex {N A B : ℕ} (p : G.Walk x y) :
    ThetaLabels.Node (thetaLen N A B) → V
  | .inl false => x
  | .inl true => y
  | .inr s => p.getVert (thetaInnerPos s)

private lemma thetaLeft {N A B : ℕ} (hb : 0<B) (hba : B<A) (han : A<N)
    (hA : p.getVert A=x) (hB : p.getVert B=y) (hN : p.length=N)
    (s : ThetaLabels.Slot (thetaLen N A B)) :
    thetaVertex G p (ThetaLabels.left s) =
      p.getVert (if s.1=1 then (thetaEdgePos hb hba han s).val+1 else (thetaEdgePos hb hba han s).val) := by
  obtain ⟨i,u⟩ := s
  have hu := u.isLt
  fin_cases i <;> by_cases h₀ : u.val=0 <;>
    simp [thetaLen,ThetaLabels.left,thetaVertex,thetaEdgePos,thetaInnerPos,h₀] at hu ⊢
  all_goals first | exact hA.symm | (rw [show A-1+1=A by omega,hA]) | (congr 1; omega)

private lemma thetaRight {N A B : ℕ} (hb : 0<B) (hba : B<A) (han : A<N)
    (hA : p.getVert A=x) (hB : p.getVert B=y) (hN : p.length=N)
    (s : ThetaLabels.Slot (thetaLen N A B)) :
    thetaVertex G p (ThetaLabels.right s) =
      p.getVert (if s.1=1 then (thetaEdgePos hb hba han s).val else (thetaEdgePos hb hba han s).val+1) := by
  obtain ⟨i,u⟩ := s
  have hu := u.isLt
  fin_cases i
  · by_cases h₀ : u.val+1=B
    · simp [thetaLen,ThetaLabels.right,thetaVertex,thetaEdgePos,h₀,hB]
    · simp [thetaLen,ThetaLabels.right,thetaVertex,thetaEdgePos,thetaInnerPos,h₀]
  · by_cases h₀ : u.val+1=A-B
    · simp [thetaLen,ThetaLabels.right,thetaVertex,thetaEdgePos,h₀]
      rw [show A-1-u.val=B by omega,hB]
    · simp [thetaLen,ThetaLabels.right,thetaVertex,thetaEdgePos,thetaInnerPos,h₀]
  · by_cases h₀ : u.val+1=N-A
    · simp [thetaLen,ThetaLabels.right,thetaVertex,thetaEdgePos,h₀]
      rw [show A+u.val+1=N by omega,← hN,p.getVert_length]
    · simp [thetaLen,ThetaLabels.right,thetaVertex,thetaEdgePos,thetaInnerPos,h₀]

private lemma thetaEdgeMap {N A B : ℕ} (hb : 0<B) (hba : B<A) (han : A<N)
    (hA : p.getVert A=x) (hB : p.getVert B=y) (hN : p.length=N)
    (s : ThetaLabels.Slot (thetaLen N A B)) :
    Sym2.map (thetaVertex G p) (ThetaLabels.edge s) =
      walkEdge G N p (thetaEdgePos hb hba han s) := by
  simp only [ThetaLabels.edge,Sym2.map_mk,walkEdge,thetaLeft G p hb hba han hA hB hN,
    thetaRight G p hb hba han hA hB hN]
  by_cases h : s.1=1
  · simp [h,Sym2.eq_swap]
  · simp [h]


private lemma alternatingThree (hp : p.IsEulerian) (hn : p.length=n+1) (hxy : x≠y)
    (hd : ∀ v, v≠x → v≠y → G.degree v=2)
    (a b : Fin n) (ha : innerPositions G p n x={a}) (hb : innerPositions G p n y={b})
    (hba : b.val < a.val) : AntimagicResearch.IsAntimagic G := by
  let N := n+1
  let A := a.val+1
  let B := b.val+1
  have hB₀ : 0 < B := by dsimp [B]; omega
  have hBA : B < A := by dsimp [B,A]; omega
  have hAN : A < N := by dsimp [A,N]; omega
  have hA : p.getVert A=x := (pos_iff G p x a ha a).mpr rfl
  have hB : p.getVert B=y := (pos_iff G p y b hb b).mpr rfl
  let L := thetaLen N A B
  let φ : ThetaLabels.Node L → V := thetaVertex G p
  have hL : ∀ i : Fin 3, 1≤L i := thetaLenPos hB₀ hBA hAN
  have hnφ (s : (i : Fin 3) × Fin (L i-1)) : φ (.inr s)≠x ∧ φ (.inr s)≠y := by
    let t := thetaInnerPos s
    obtain ⟨ht,htN,htA,htB⟩ := thetaInnerBounds hB₀ hBA hAN s
    change 0<t at ht
    change t<N at htN
    change t≠A at htA
    change t≠B at htB
    let i : Fin n := ⟨t-1,by dsimp [N] at htN; omega⟩
    have hi : i.val+1=t := by dsimp [i]; omega
    constructor
    · intro he
      change p.getVert t=x at he
      have h := (pos_iff G p x a ha i).mp (by rwa [hi])
      have h' := congrArg Fin.val h
      exact htA (by dsimp [A,i] at *; omega)
    · intro he
      change p.getVert t=y at he
      have h := (pos_iff G p y b hb i).mp (by rwa [hi])
      have h' := congrArg Fin.val h
      exact htB (by dsimp [B,i] at *; omega)
  have hUniq (v : V) (hv : v≠x) (hv' : v≠y) (t u : ℕ) (ht : 0<t) (hu : 0<u)
      (htN : t<N) (huN : u<N) (he : p.getVert t=v) (he' : p.getVert u=v) : t=u := by
    obtain ⟨c,hc⟩ := posUnique G p hp hn v (by simp [hd v hv hv',Ne.symm hv,Ne.symm hv'])
    let i : Fin n := ⟨t-1,by dsimp [N] at htN; omega⟩
    let j : Fin n := ⟨u-1,by dsimp [N] at huN; omega⟩
    have hi : i.val+1=t := by dsimp [i]; omega
    have hj : j.val+1=u := by dsimp [j]; omega
    have hi' := (pos_iff G p v c hc i).mp (by rwa [hi])
    have hj' := (pos_iff G p v c hc j).mp (by rwa [hj])
    exact hi.symm.trans ((congrArg (fun k : Fin n => k.val+1) (hi'.trans hj'.symm)).trans hj)
  have φinj : Function.Injective φ := by
    rintro ((_ | _)|s) ((_ | _)|t) h
    · rfl
    · exact (hxy h).elim
    · exact ((hnφ t).1 h.symm).elim
    · exact (hxy h.symm).elim
    · rfl
    · exact ((hnφ t).2 h.symm).elim
    · exact ((hnφ s).1 h).elim
    · exact ((hnφ s).2 h).elim
    · obtain ⟨hs,hsN,_,_⟩ := thetaInnerBounds hB₀ hBA hAN s
      obtain ⟨ht,htN,_,_⟩ := thetaInnerBounds hB₀ hBA hAN t
      have hu := hUniq (φ (.inr s)) (hnφ s).1 (hnφ s).2 _ _ hs ht hsN htN rfl h.symm
      rw [thetaInnerInj hB₀ hBA hAN hu]
  have φsurj : Function.Surjective φ := by
    intro v
    by_cases hv : v=x
    · exact ⟨.inl false,hv.symm⟩
    by_cases hv' : v=y
    · exact ⟨.inl true,hv'.symm⟩
    obtain ⟨i,hi⟩ := posUnique G p hp hn v (by simp [hd v hv hv',Ne.symm hv,Ne.symm hv'])
    let t := i.val+1
    have he : p.getVert t=v := (pos_iff G p v i hi i).mpr rfl
    have ht : 0<t := by dsimp [t]; omega
    have htN : t<N := by dsimp [t,N]; omega
    have htA : t≠A := fun h => hv (he.symm.trans (h ▸ hA))
    have htB : t≠B := fun h => hv' (he.symm.trans (h ▸ hB))
    obtain ⟨s,hs⟩ := thetaInnerSurj hB₀ hBA hAN t ht htN htA htB
    exact ⟨.inr s,by change p.getVert (thetaInnerPos s)=v; rw [hs]; exact he⟩
  have hmap (s : ThetaLabels.Slot L) :
      Sym2.map φ (ThetaLabels.edge s) = walkEdge G N p (thetaEdgePos hB₀ hBA hAN s) :=
    thetaEdgeMap G p hB₀ hBA hAN hA hB hn s
  have hshort (i : Fin 3) (hi : L i=1) :
      walkEdge G N p (thetaEdgePos hB₀ hBA hAN (ThetaLabels.first hL i)) = s(x,y) := by
    rw [← hmap]
    simp [ThetaLabels.edge,ThetaLabels.left,ThetaLabels.right,ThetaLabels.first,hi,φ,thetaVertex]
  have hsingle : (univ.filter fun i : Fin 3 => L i=1).card≤1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have hh := (hshort i (mem_filter.mp hi).2).trans (hshort j (mem_filter.mp hj).2).symm
    have he := thetaPosInj hB₀ hBA hAN (walkInj G p hp hn hh)
    exact congrArg Sigma.fst he
  let e : ThetaLabels.Node L ≃ V := Equiv.ofBijective φ ⟨φinj,φsurj⟩
  have hEdge : Set.range (fun s : ThetaLabels.Slot L => Sym2.map φ (ThetaLabels.edge s)) = G.edgeSet := by
    ext z
    rw [← walkRange G p hp hn]
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨thetaEdgePos hB₀ hBA hAN s,(hmap s).symm⟩
    · rintro ⟨i,rfl⟩
      obtain ⟨s,hs⟩ := thetaPosSurj hB₀ hBA hAN i
      exact ⟨s,(hmap s).trans (congrArg (walkEdge G N p) hs)⟩
  let equiv : ThetaLabels.graph L ≃g G := ⟨e,by
    intro u v
    change G.Adj (φ u) (φ v) ↔ (ThetaLabels.graph L).Adj u v
    rw [← G.mem_edgeSet,← (ThetaLabels.graph L).mem_edgeSet,← hEdge,← mem_edgeFinset,
      ← ThetaLabels.edge_image]
    constructor
    · rintro ⟨s,hs⟩
      refine mem_image.mpr ⟨s,mem_univ _,?_⟩
      exact Sym2.map.injective φinj hs
    · intro h
      obtain ⟨s,_,hs⟩ := mem_image.mp h
      exact ⟨s,congrArg (Sym2.map φ) hs⟩⟩
  exact (AntimagicResearch.isAntimagic_iso (ThetaLabels.graph L) G equiv).mp
    (ThetaLabels.label (by decide : 3≤3) hL hsingle)

end Euler


section DegreeProfile
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma degreeProfile (hE : G.edgeFinset.card=Fintype.card V+1) (hD : ∀ v, 2≤G.degree v) :
    (∃ x, G.degree x=4 ∧ ∀ v, v≠x → G.degree v=2) ∨
    (∃ x y, x≠y ∧ G.degree x=3 ∧ G.degree y=3 ∧ ∀ v, v≠x → v≠y → G.degree v=2) := by
  let f := fun v : V => G.degree v-2
  have hs : (∑ v, f v)=2 := by
    have h : (∑ v : V, (f v+2)) = ∑ v, G.degree v := by
      apply sum_congr rfl
      intro v _
      exact Nat.sub_add_cancel (hD v)
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,G.sum_degrees_eq_twice_card_edges,hE] at h
    omega
  have hUpper (v : V) : G.degree v≤4 := by
    have h := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_univ v)
    rw [hs] at h
    change G.degree v-2≤2 at h
    omega
  have hx : ∃ x, 2<G.degree x := by
    by_contra! h
    have hz : (∑ v, f v)=0 := sum_eq_zero fun v _ => by change G.degree v-2=0; have := h v; omega
    omega
  obtain ⟨x,hx⟩ := hx
  have hrestore := sum_erase_add univ f (mem_univ x)
  rw [hs] at hrestore
  by_cases hx4 : G.degree x=4
  · left
    refine ⟨x,hx4,?_⟩
    have hzero : (∑ v ∈ univ.erase x,f v)=0 := by
      change (∑ v ∈ univ.erase x,f v)+(G.degree x-2)=2 at hrestore
      omega
    intro v hv
    have hm : v∈univ.erase x := mem_erase.mpr ⟨hv,mem_univ _⟩
    have h := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) hm
    rw [hzero] at h
    change G.degree v-2≤0 at h
    have hh := hD v
    omega
  · right
    have hx3 : G.degree x=3 := by have := hUpper x; omega
    have hone : (∑ v ∈ univ.erase x,f v)=1 := by
      change (∑ v ∈ univ.erase x,f v)+(G.degree x-2)=2 at hrestore
      omega
    have hex : ∃ y ∈ univ.erase x, 0<f y := by
      by_contra! h
      have hz : (∑ v ∈ univ.erase x,f v)=0 := sum_eq_zero fun v hv => by have := h v hv; omega
      omega
    obtain ⟨y,hy,hypos⟩ := hex
    have hybound := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) hy
    rw [hone] at hybound
    change 0<G.degree y-2 at hypos
    change G.degree y-2≤1 at hybound
    have hy3 : G.degree y=3 := by omega
    have hxy : x≠y := (mem_erase.mp hy).1.symm
    refine ⟨x,y,hxy,hx3,hy3,?_⟩
    have hrest := sum_erase_add (univ.erase x) f hy
    rw [hone] at hrest
    have hzero : (∑ v ∈ (univ.erase x).erase y,f v)=0 := by
      change (∑ v ∈ (univ.erase x).erase y,f v)+(G.degree y-2)=1 at hrest
      omega
    intro v hv hv'
    have hm : v∈(univ.erase x).erase y := mem_erase.mpr ⟨hv',mem_erase.mpr ⟨hv,mem_univ _⟩⟩
    have h := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) hm
    rw [hzero] at h
    change G.degree v-2≤0 at h
    have hh := hD v
    omega

private lemma positiveLength {a b : V} (p : G.Walk a b) (hp : p.IsEulerian)
    (hE : G.edgeFinset.card=Fintype.card V+1) : 0<p.length := by
  have h := hp.length_eq_ncard_edgeSet
  have hcard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp
  rw [hcard,hE] at h
  omega

theorem solveBicycle (hc : G.Connected) (hE : G.edgeFinset.card=Fintype.card V+1)
    (hmin : 2≤G.minDegree) : AntimagicResearch.IsAntimagic G := by
  have hD (v) : 2≤G.degree v := hmin.trans (G.minDegree_le_degree v)
  rcases degreeProfile G hE hD with ⟨x,hx,hd⟩|⟨x,y,hxy,hx,hy,hd⟩
  · have heven (v : V) : Even (G.degree v) ↔ x≠x → v≠x ∧ v≠x := by
      by_cases hv : v=x
      · subst v; simp [hx] <;> decide
      · simp [hd v hv,hv] <;> decide
    obtain ⟨p,hp⟩ := AntimagicResearch.RegularEuler.exists_eulerian G hc.preconnected x x heven
    let n := p.length-1
    have hn : p.length=n+1 := by have := positiveLength G p hp hE; dsimp [n]; omega
    exact singleFour G p hp hn rfl hx hd
  · have heven (v : V) : Even (G.degree v) ↔ x≠y → v≠x ∧ v≠y := by
      by_cases hv : v=x
      · subst v; simp [hx,hxy] <;> decide
      · by_cases hv' : v=y
        · subst v; simp [hy,hxy,Ne.symm hxy] <;> decide
        · simp [hd v hv hv',hxy,hv,hv'] <;> decide
    obtain ⟨p,hp⟩ := AntimagicResearch.RegularEuler.exists_eulerian G hc.preconnected x y heven
    let n := p.length-1
    have hn : p.length=n+1 := by have := positiveLength G p hp hE; dsimp [n]; omega
    obtain ⟨a,ha⟩ := posUnique G p hp hn x (by simp [hx,Ne.symm hxy])
    obtain ⟨b,hb⟩ := posUnique G p hp hn y (by simp [hy,hxy])
    rcases lt_trichotomy a.val b.val with hab|hab|hab
    · exact separatedThree G p hp hn hxy hx hy hd a b ha hb hab
    · have he : a=b := Fin.ext hab
      subst b
      exact (hxy (((pos_iff G p x a ha a).mpr rfl).symm.trans ((pos_iff G p y a hb a).mpr rfl))).elim
    · exact alternatingThree G p hp hn hxy hd a b ha hb hab

end DegreeProfile

end
end BridgeBicycle

theorem Conjectures.AntimagicGraphs.CyclePathRegularBridgesAndLeaflessBicyclic :
(by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  let cyclePathBridgeGraph : ∀ {W : Type} (q l : ℕ) (H : SimpleGraph W) (v₀ : W),
      SimpleGraph (Fin (q - 1) ⊕ Fin l ⊕ W) :=
    fun {W} q l H v₀ =>
      SimpleGraph.fromRel fun x y =>
        match x, y with
        | Sum.inl a, Sum.inl b => a.1 + 1 = b.1
        | Sum.inl a, Sum.inr (Sum.inl p) => (a.1 = 0 ∨ a.1 + 2 = q) ∧ p.1 = 0
        | Sum.inl a, Sum.inr (Sum.inr w) => l = 0 ∧ (a.1 = 0 ∨ a.1 + 2 = q) ∧ w = v₀
        | Sum.inr (Sum.inl p), Sum.inr (Sum.inl p') => p.1 + 1 = p'.1
        | Sum.inr (Sum.inl p), Sum.inr (Sum.inr w) => p.1 + 1 = l ∧ w = v₀
        | Sum.inr (Sum.inr u), Sum.inr (Sum.inr v) => H.Adj u v
        | _, _ => False
  let IsCyclePathVTRegBridge : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj) (q l k : ℕ) (v₀ : Fin m),
        3 ≤ q ∧ 2 ≤ k ∧ H.Connected ∧ H.IsRegularOfDegree k ∧
        (∀ u v : Fin m, ∃ φ : H ≃g H, φ u = v) ∧
        Nonempty (G ≃g cyclePathBridgeGraph q l H v₀)
  let IsLeaflessBicyclic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      G.Connected ∧ G.edgeFinset.card = Fintype.card V + 1 ∧ 2 ≤ G.minDegree
  exact
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsCyclePathVTRegBridge G → IsAntimagic G) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsLeaflessBicyclic G → IsAntimagic G)) := by
  classical
  intro IsAntimagic cyclePathBridgeGraph IsCyclePathVTRegBridge IsLeaflessBicyclic
  constructor
  · intro V _ _ G _ h
    obtain ⟨m,H,_,q,l,k,v₀,hq,hk,ha,reg,ht,⟨e⟩⟩ := h
    change G ≃g BridgeBicycle.bridge q l H v₀ at e
    exact (AntimagicResearch.isAntimagic_iso G (BridgeBicycle.bridge q l H v₀) e).mpr
      (BridgeBicycle.solveBridge H v₀ hq hk ha reg ht)
  · intro V _ _ G _ h
    exact BridgeBicycle.solveBicycle G h.1 h.2.1 h.2.2
