import Mathlib
import Conjectures.Vizing.DominationFourMinimalCounterexampleReduction
import Conjectures.Vizing.TargetDominationFourTwoCenterThreeHCore
import Conjectures.Vizing.OrderBoundAndDoubleFourClosure
import Conjectures.Vizing.PackingDeficitTwoConnectivityAndNestedSignals
import Conjectures.Vizing.DominationFourVerticalAssembly
import Conjectures.Vizing.IntersectingWave2VerticalAssembly
import Conjectures.Vizing.TargetDominationFourTwoCenterCore
import Conjectures.Vizing.OneEdgeDropAndPackingPairCompletion
import Conjectures.Vizing.FractionalReceptionElimination
import Conjectures.Vizing.ClusterTargetAndSplitElimination

/- The three conditional implications for wave three.
The verified VizingReduction results are used on the original first graph.
Only the second graph is replaced by an edge-critical supergraph. -/

namespace ThirdV
noncomputable section
open scoped Classical

abbrev cov : {A : Type} → SimpleGraph A → Finset A → Finset A → Prop :=
    fun {_A} K S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ K.Adj u v

abbrev minD : {A : Type} → SimpleGraph A → Finset A → ℕ → Prop :=
    fun {A} K T k => IsLeast {m : ℕ | ∃ S : Finset A, S.card = m ∧ cov K S T} k

abbrev N : {A : Type} → [Fintype A] → SimpleGraph A → A → Finset A :=
    fun {_A} _ K v => Finset.univ.filter (fun u => u = v ∨ K.Adj u v)

abbrev pack : {A : Type} → SimpleGraph A → Finset A → Prop :=
    fun {A} K P => ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
      ¬ ∃ z : A, (u = z ∨ K.Adj u z) ∧ (v = z ∨ K.Adj v z)

abbrev crit : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
    fun {A} _ K k => ∀ u v : A, u ≠ v → ¬ K.Adj u v →
      minD (K ⊔ SimpleGraph.edge u v) Finset.univ (k - 1)

abbrev hasFR : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
    fun {A} _ K k => ∃ (a : ℕ) (w : Finset A → ℕ), 0 < a ∧ w ∅ = 0 ∧
      a * k ≤ ∑ T : Finset A, w T ∧
      ∀ X : Finset A,
        (∑ T ∈ Finset.univ.filter (fun T => (∃ v ∈ T, v ∈ X) ∨ cov K X T), w T) ≤ a * X.card

abbrev hasCluster : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
    fun {A} _ K k => ∃ U : Finset A,
      (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, K.Adj a b → K.Adj b c → a ≠ c → K.Adj a c) ∧ minD K U k

abbrev hasQuot : {A : Type} → [Fintype A] → SimpleGraph A → Prop :=
    fun {A} _ K => ∃ (m : ℕ), m < Fintype.card A ∧
      ∃ (F : SimpleGraph (Fin m)) (f : A → Fin m),
        minD F Finset.univ 4 ∧ Function.Surjective f ∧
        ∀ X : Finset A, X.card < 4 → ∀ v : Fin m,
          (∀ x : A, f x = v → ∃ u ∈ X, u = x ∨ K.Adj u x) →
          ∃ u ∈ X.image f, u = v ∨ F.Adj u v

abbrev W3B1Cont : {V W : Type} → [Fintype V] → [Fintype W] →
      SimpleGraph V → SimpleGraph W → ℕ → Finset (V × W) → Prop → Prop :=
    fun {V W} _ _ G H h D Goal =>
      minD G Finset.univ 4 → minD H Finset.univ h →
      cov (G.boxProd H) D Finset.univ →
      G.Connected → crit G 4 →
      (∀ u v : V, ∃ z : V, (u = z ∨ G.Adj u z) ∧ (v = z ∨ G.Adj v z)) →
      14 ≤ Fintype.card V →
      (∀ u : V, 4 ≤ (Finset.univ.filter (G.Adj u)).card) →
      (∀ u : V, 5 ≤ (Finset.univ \ N G u).card) →
      (∀ u w : V, 3 ≤ (Finset.univ \ (N G u ∪ N G w)).card) →
      (∀ u : V, (∑ w ∈ (Finset.univ \ N G u), (Finset.univ.filter (G.Adj w)).card) +
        3 * (Fintype.card V - 1) ≤ (Fintype.card V - 2) * (Finset.univ \ N G u).card) →
      (∀ (S A B : Finset V), S.card < 4 → A.Nonempty → B.Nonempty →
        Disjoint A B → A ∪ B = Finset.univ \ S → ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) →
      ¬ hasFR G 4 → ¬ hasCluster G 4 → ¬ hasQuot G →
      H.Connected → crit H h → 5 ≤ h →
      (∀ Q : Finset W, pack H Q → Q.card + 2 ≤ h) →
      ¬ hasFR H h → ¬ hasCluster H h → 2 * h + 1 ≤ Fintype.card W →
      1401 * h < 500 * D.card →
      min (Fintype.card V) (Fintype.card W) + 3 ≤ D.card →
      Goal

abbrev W3B1 : Prop :=
    ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
        (G : SimpleGraph V) (H : SimpleGraph W) (h : ℕ) (D : Finset (V × W)),
      W3B1Cont G H h D (4 * h ≤ D.card)

abbrev W3B1Pruned : Prop :=
    ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
        (G : SimpleGraph V) (H : SimpleGraph W) (h : ℕ) (D : Finset (V × W)),
      W3B1Cont G H h D
        ((∀ P : Finset W, pack H P → P.card = h - 2 →
          ¬ minD H (Finset.univ \ P.biUnion (N H)) 2) → 4 * h ≤ D.card)

abbrev W3B2 : Prop :=
    ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
        (G : SimpleGraph V) (H : SimpleGraph W) (g h : ℕ) (P : Finset V) (D : Finset (V × W)),
      5 ≤ g → 4 ≤ h →
      minD G Finset.univ g → minD H Finset.univ h →
      cov (G.boxProd H) D Finset.univ →
      G.Connected →
      pack G P → P.card = g - 2 → minD G (Finset.univ \ P.biUnion (N G)) 2 →
      ¬ hasFR G g → ¬ hasCluster G g →
      H.Connected → crit H h →
      (∀ Q : Finset W, pack H Q → Q.card + 2 ≤ h) →
      ¬ hasFR H h → ¬ hasCluster H h →
      2 * h + 1 ≤ Fintype.card W →
      (3 * g * g - 4 * g + 4) * h ≤ 3 * g * D.card →
      min (Fintype.card V) (Fintype.card W) + 3 ≤ D.card →
      g * h ≤ D.card

abbrev FullFour : Prop :=
    ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
        (h : ℕ) (D : Finset (V × W)),
      minD G Finset.univ 4 → minD H Finset.univ h →
      cov (G.boxProd H) D Finset.univ → 4 * h ≤ D.card

end
end ThirdV

open Finset VizingReduction
namespace ThirdV

private lemma splitPackIso {A B : Type} [DecidableEq B] {G : SimpleGraph A}
    {K : SimpleGraph B} (e : G ≃g K) {P : Finset A} (hp : Pack G P) :
    Pack K (P.image e) := by
  rintro u hu v hv ne ⟨w,hw,kw⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  obtain ⟨z,rfl⟩ := e.surjective w
  exact hp x hx y hy (fun h => ne (congrArg e h)) ⟨z,
    hw.imp (fun h => e.injective h) (fun h => e.map_adj_iff.mp h),
    kw.imp (fun h => e.injective h) (fun h => e.map_adj_iff.mp h)⟩

private lemma splitPackBoth {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B}
    {P : Finset (A ⊕ B)} (hp : Pack (G.sum H) P) : Pack G P.toLeft ∧ Pack H P.toRight := by
  constructor
  · rintro x hx y hy ne ⟨z,xz,yz⟩
    refine hp _ (mem_toLeft.mp hx) _ (mem_toLeft.mp hy)
      (fun h => ne (Sum.inl.inj h)) ⟨Sum.inl z,?_,?_⟩
    · simpa using xz
    · simpa using yz
  · rintro x hx y hy ne ⟨z,xz,yz⟩
    refine hp _ (mem_toRight.mp hx) _ (mem_toRight.mp hy)
      (fun h => ne (Sum.inr.inj h)) ⟨Sum.inr z,?_,?_⟩
    · simpa using xz
    · simpa using yz

/-- In a disjoint union, a failing summand already uses up both missing
packing vertices. It inherits the packing inside a minimum dominating set. -/
theorem gs {A : Type} [Fintype A] [Nonempty A] {G : SimpleGraph A} {g : ℕ}
    (hg : MinD G g) (bad : ¬ ProdBound G g) (disc : ¬ G.Connected)
    {P S : Finset A} (hp : Pack G P) (hs : Cov G S univ)
    (hsz : S.card = g) (sub : P ⊆ S) (pc : P.card + 2 = g) :
    ∃ (B : Type) (f : Fintype B), letI := f; ∃ (K : SimpleGraph B) (k : ℕ),
      k < g ∧ MinD K k ∧ ¬ ProdBound K k ∧
      ∃ (Q T : Finset B), Pack K Q ∧ Cov K T univ ∧ T.card = k ∧ Q ⊆ T ∧ Q.card + 2 = k := by
  classical
  obtain ⟨U,hU,hV,cross⟩ := disconnected_split disc
  let : Nonempty U := hU.to_subtype
  let : Nonempty (Uᶜ : Set A) := hV.to_subtype
  obtain ⟨l,hl⟩ := min_exists (G.induce U)
  obtain ⟨r,hr⟩ := min_exists (G.induce Uᶜ)
  have lp := min_pos hl
  have rp := min_pos hr
  let e := split_iso G U cross
  have total : l + r = g := min_unique (min_iso e (min_sum hl hr)) hg
  let T := S.image e.symm
  let Q := P.image e.symm
  have dom : Cov ((G.induce U).sum (G.induce Uᶜ)) T univ := cov_iso e.symm hs
  obtain ⟨pl,pr⟩ := splitPackBoth (splitPackIso e.symm hp)
  have dc := cov_sum_left T dom
  have ec := cov_sum_right T dom
  have smallL := hl.2 ⟨T.toLeft,rfl,dc⟩
  have smallR := hr.2 ⟨T.toRight,rfl,ec⟩
  have inc : Q ⊆ T := image_subset_image sub
  have incL : Q.toLeft ⊆ T.toLeft := toLeft_subset_toLeft inc
  have incR : Q.toRight ⊆ T.toRight := toRight_subset_toRight inc
  have cardL := card_le_card incL
  have cardR := card_le_card incR
  have tSize : T.card = S.card := card_image_of_injective _ e.symm.injective
  have qSize : Q.card = P.card := card_image_of_injective _ e.symm.injective
  have tParts := T.card_toLeft_add_card_toRight
  have qParts := Q.card_toLeft_add_card_toRight
  by_cases good : ProdBound (G.induce U) l
  · have fail : ¬ ProdBound (G.induce Uᶜ) r := by
      intro ok
      exact bad (total ▸ bound_iso e (bound_sum good ok))
    have r4 : 4 ≤ r := by
      by_contra h
      exact fail (real_small hr (by omega))
    have defR := packing_elimination hr (by omega) fail Q.toRight pr
    exact ⟨_,inferInstance,_,r,by omega,hr,fail,Q.toRight,T.toRight,pr,ec,
      by omega,incR,by omega⟩
  · have l4 : 4 ≤ l := by
      by_contra h
      exact good (real_small hl (by omega))
    have defL := packing_elimination hl (by omega) good Q.toLeft pl
    exact ⟨_,inferInstance,_,l,by omega,hl,good,Q.toLeft,T.toLeft,pl,dc,
      by omega,incL,by omega⟩

end ThirdV

open Finset VizingReduction
namespace ThirdV

def FailingSize {A : Type} [Fintype A] (G : SimpleGraph A) (g m : ℕ) : Prop :=
  ∃ (H : SimpleGraph (Fin m)) (h : ℕ) (D : Finset (A × Fin m)),
    MinD H h ∧ Cov (G.boxProd H) D univ ∧ D.card < g * h

lemma failingSize {A B : Type} [Fintype A] [Fintype B] {G : SimpleGraph A}
    {g : ℕ} (H : SimpleGraph B) (h : ℕ) (D : Finset (A × B))
    (hh : MinD H h) (hd : Cov (G.boxProd H) D univ) (lt : D.card < g * h) :
    FailingSize G g (Fintype.card B) := by
  classical
  let J := H.comap (Fintype.equivFin B).symm
  let e : H ≃g J := (SimpleGraph.Iso.comap (Fintype.equivFin B).symm H).symm
  let f := box_iso (SimpleGraph.Iso.refl : G ≃g G) e
  exact ⟨J,h,D.image f,min_iso e hh,cov_iso f hd,by rw [card_image_of_injective _ f.injective]; exact lt⟩

theorem hs {A : Type} [Fintype A] {G : SimpleGraph A} {g : ℕ}
    (hg : MinD G g) (bad : ¬ ProdBound G g) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (h : ℕ) (D : Finset (A × Fin m)),
      MinD H h ∧ Cov (G.boxProd H) D univ ∧ D.card < g * h ∧
      H.Connected ∧ Critical H h ∧ ¬ ProdBound H h ∧ 4 ≤ h := by
  classical
  have ex : ∃ m, FailingSize G g m := by
    by_contra no
    apply bad
    intro B _ J j D hj hd
    by_contra lt
    exact no ⟨_,failingSize J j D hj hd (Nat.lt_of_not_ge lt)⟩
  let m := Nat.find ex
  have smaller {B : Type} [Fintype B] {J : SimpleGraph B} {j : ℕ}
      (small : Fintype.card B < m) (hj : MinD J j) (E : Finset (A × B))
      (cov : Cov (G.boxProd J) E univ) : g * j ≤ E.card := by
    by_contra lt
    exact Nat.find_min ex small (failingSize J j E hj cov (Nat.lt_of_not_ge lt))
  obtain ⟨J,j,D,hj,dj,lt⟩ := (show FailingSize G g m from Nat.find_spec ex)
  obtain ⟨H,sub,hh,crit⟩ := saturate J j hj
  have hd : Cov (G.boxProd H) D univ := cov_mono (box_mono le_rfl sub) dj
  have fail : ¬ ProdBound H j := by
    intro hb
    let swap := SimpleGraph.boxProdComm G H
    have hi := hb A G g (D.image swap) hg (cov_iso swap hd)
    rw [card_image_of_injective _ swap.injective,Nat.mul_comm j g] at hi
    exact lt.not_ge hi
  have lo : 4 ≤ j := by
    by_contra n
    exact fail (real_small hh (by omega))
  refine ⟨m,H,j,D,hh,hd,lt,?_,crit,fail,lo⟩
  let _ : Nonempty (Fin m) := min_nonempty hh (by omega)
  by_contra dis
  obtain ⟨S,hS,hT,cross⟩ := disconnected_split dis
  obtain ⟨u,hu⟩ := min_exists (H.induce S)
  obtain ⟨v,hv⟩ := min_exists (H.induce Sᶜ)
  let e := split_iso H S cross
  have add : u + v = j := min_unique (min_iso e (min_sum hu hv)) hh
  have left : Fintype.card S < m := by
    obtain ⟨x,hx⟩ := hT
    simpa using Fintype.card_subtype_lt (p := fun x => x ∈ S) hx
  have right : Fintype.card (Sᶜ : Set (Fin m)) < m := by
    obtain ⟨x,hx⟩ := hS
    have notin : x ∉ Sᶜ := fun h => h hx
    exact (Fintype.card_subtype_lt (p := fun x => x ∈ Sᶜ) notin).trans_eq (Fintype.card_fin m)
  let f := (box_iso (SimpleGraph.Iso.refl : G ≃g G) e.symm).trans
    (SimpleGraph.Iso.boxProdSumDistrib G (H.induce S) (H.induce Sᶜ))
  let E := D.image f
  have hE : Cov ((G.boxProd (H.induce S)).sum (G.boxProd (H.induce Sᶜ))) E univ := cov_iso f hd
  have h1 := smaller left hu E.toLeft (cov_sum_left E hE)
  have h2 := smaller right hv E.toRight (cov_sum_right E hE)
  have card : E.card = D.card := card_image_of_injective _ f.injective
  have parts := E.card_toLeft_add_card_toRight
  rw [← add,Nat.mul_add] at lt
  omega

end ThirdV

namespace ThirdV
open Finset

theorem four (core : W3B1) : FullFour := by
  classical
  intro V W iv iw G H h D hg hh hd
  have nv : Nonempty V := by
    obtain ⟨T,sz,_⟩ := hg.1
    obtain ⟨x,_⟩ := card_pos.mp (show 0 < T.card by omega)
    exact ⟨x⟩
  by_cases zero : h = 0
  · simp [zero]
  have nw : Nonempty W := by
    obtain ⟨T,sz,_⟩ := hh.1
    obtain ⟨x,_⟩ := card_pos.mp (show 0 < T.card by omega)
    exact ⟨x⟩
  refine Conjectures.Vizing.DominationFourVerticalAssembly
    (Conjectures.Vizing.IntersectingWave2VerticalAssembly ?_)
    Conjectures.Vizing.TargetDominationFourTwoCenterCore V W G H h ?_ ?_ D ?_
  · intro X Y ix iy nx ny F K k E fm km de fc fr common floor deg outside two density
      nofr nocl noqu kc kr lower pk nofk nock order size
    rcases Conjectures.Vizing.OrderBoundAndDoubleFourClosure with ⟨bound,_,both⟩
    by_cases eq : k = 4
    · subst k
      exact both X Y F K 4 4 E le_rfl le_rfl fm km de
    have conn := Conjectures.Vizing.PackingDeficitTwoConnectivityAndNestedSignals.2.1
      X F 4 fm common
    rcases min_le_iff.mp (bound X Y F K 4 k E le_rfl lower fm km de) with w|w
    · exact w
    exact core X Y F K k E fm km de fc fr common floor deg outside two density conn
      nofr nocl noqu kc kr (by omega) pk nofk nock order size w
  · simpa only [minD,cov,mem_univ,forall_true_left] using hg
  · simpa only [minD,cov,mem_univ,forall_true_left] using hh
  · exact fun v => hd v (mem_univ _)

end ThirdV

namespace ThirdV
open Finset VizingReduction
open scoped Classical

theorem complete {A : Type} [Fintype A] {G : SimpleGraph A} {g : ℕ}
    (hg : MinD G g) (ge : 2 ≤ g) (P : Finset A) (pc : P.card + 2 = g) :
    minD G (univ \ P.biUnion (N G)) 2 ↔
      ∃ S : Finset A, P ⊆ S ∧ S.card = g ∧ Cov G S univ := by
  have eq : univ.filter (fun x => ¬ ∃ u ∈ P, u = x ∨ G.Adj u x) =
      univ \ P.biUnion (N G) := by
    ext x
    simp only [N,mem_sdiff,mem_biUnion,mem_filter,mem_univ,true_and]
    exact not_congr (exists_congr fun u => and_congr_right fun _ =>
      or_congr eq_comm ⟨fun e => e.symm, fun e => e.symm⟩)
  rw [← eq, show 2 = g - P.card by omega]
  exact (Conjectures.Vizing.OneEdgeDropAndPackingPairCompletion A G g ge hg).1 P (by omega)

theorem fourPack {A : Type} [Fintype A] {G : SimpleGraph A}
    (hg : MinD G 4) (P : Finset A) (hp : Pack G P) (pc : P.card + 2 = 4)
    (rem : minD G (univ \ P.biUnion (N G)) 2) : ProdBound G 4 := by
  obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp (show P.card = 2 by omega)
  have far := hp x (by simp) y (by simp) xy
  have sep : Disjoint (Vz.Hood G x) (Vz.Hood G y) :=
    disjoint_left.mpr fun z hx hy =>
      far ⟨z,(Vz.mem_hood.mp hx).symm,(Vz.mem_hood.mp hy).symm⟩
  have hN (v : A) : N G v = Vz.Hood G v := by
    ext u
    simp only [N,mem_filter,mem_univ,true_and,Vz.mem_hood,Vz.Near]
  rw [biUnion_insert, singleton_biUnion, hN x, hN y] at rem
  intro B _ H h D hm hd
  exact Vz.two_center hg hm hd sep rem

end ThirdV

namespace ThirdV
open Finset VizingReduction
open scoped Classical

lemma exclusions {A : Type} [Fintype A] {G : SimpleGraph A} {g : ℕ}
    (bad : ¬ ProdBound G g) : ¬ hasFR G g ∧ ¬ hasCluster G g := by
  classical
  constructor
  · rintro ⟨a,w,pos,zero,tot,row⟩
    apply bad
    intro B _ H h D hh hd
    exact Conjectures.Vizing.FractionalReceptionElimination A B G H g h a w D
      pos zero tot row hh hd
  · rintro ⟨U,closed,mn⟩
    apply bad
    intro B _ H h D hh hd
    exact (Conjectures.Vizing.ClusterTargetAndSplitElimination A B G H g h D hh hd).1
      U closed mn

/-- Only the partner is enlarged to an edge-critical graph. -/
theorem connectedCase (core : W3B2) {A : Type} [Fintype A] [Nonempty A]
    {G : SimpleGraph A} {g : ℕ} (hg : MinD G g) (big : 5 ≤ g) (con : G.Connected)
    (P : Finset A) (hp : Pack G P) (pc : P.card + 2 = g)
    (rem : minD G (univ \ P.biUnion (N G)) 2) : ProdBound G g := by
  classical
  by_contra bad
  obtain ⟨m,H,h,D,hh,hd,lt,hc,crit,fail,ge⟩ := hs hg bad
  let : Nonempty (Fin m) := min_nonempty hh (by omega)
  obtain ⟨nf,nc⟩ := exclusions bad
  obtain ⟨mf,mc⟩ := exclusions fail
  have floor := VizingReduction.order_floor hh (by omega) hc fail
  have gaps := packing_elimination hh (by omega) fail
  have density := Conjectures.Vizing.PackingDeficitTwoConnectivityAndNestedSignals.1
    A (Fin m) G H g h P D (by omega) hg hh hd hp (by omega) rem
  have ord := Conjectures.Vizing.OrderBoundAndDoubleFourClosure.1
    A (Fin m) G H g h D (by omega) ge hg hh hd
  exact lt.not_ge (core A (Fin m) G H g h P D big ge hg hh hd con hp (by omega) rem
    nf nc hc crit gaps mf mc floor density ((min_le_iff.mp ord).resolve_left lt.not_ge))

end ThirdV

namespace ThirdV
open Finset VizingReduction
open scoped Classical

/-- The induction invariant records the packing inside a minimum dominating
set. This form is preserved when passing to a failing connected component. -/
theorem inside (core : W3B2) (g : ℕ) {A : Type} [Fintype A] {G : SimpleGraph A}
    (hg : MinD G g) {P S : Finset A} (hp : Pack G P) (hs : Cov G S univ)
    (hsz : S.card = g) (sub : P ⊆ S) (pc : P.card + 2 = g) : ProdBound G g := by
  classical
  induction g using Nat.strong_induction_on generalizing A with
  | ind g ih =>
    by_cases sm : g ≤ 3
    · exact real_small hg sm
    have rem := (complete hg (by omega) P pc).mpr ⟨S,sub,hsz,hs⟩
    by_cases eq : g = 4
    · subst eq
      exact fourPack hg P hp pc rem
    let : Nonempty A := min_nonempty hg (by omega)
    by_cases con : G.Connected
    · exact connectedCase core hg (by omega) con P hp pc rem
    by_contra bad
    obtain ⟨B,f,K,k,lt,mn,fail,Q,T,pq,ct,sz,sb,eqn⟩ := gs hg bad con hp hs hsz sub pc
    exact fail (ih k lt mn pq ct sz sb eqn)

theorem restored (core : W3B2) {A : Type} [Fintype A] {G : SimpleGraph A} {g : ℕ}
    (big : 5 ≤ g) (hg : MinD G g) (P : Finset A) (hp : Pack G P)
    (pc : P.card = g - 2) (rem : minD G (univ \ P.biUnion (N G)) 2) :
    ProdBound G g := by
  have eq : P.card + 2 = g := by omega
  obtain ⟨S,sub,hsz,hs⟩ := (complete hg (by omega) P eq).mp rem
  exact inside core g hg hp hs hsz sub eq

theorem joint (core : W3B2) (pruned : W3B1Pruned) : FullFour := by
  classical
  apply four
  intro V W _ _ _ _ G H h D hg hh hd gc gcrit common nv deg outer pair density conn
    gf gl gq hc hcrit big pk hf hl order strict bound
  by_cases has : ∃ P : Finset W, Pack H P ∧ P.card = h - 2 ∧
      minD H (univ \ P.biUnion (N H)) 2
  · obtain ⟨P,hp,pc,rem⟩ := has
    let e := SimpleGraph.boxProdComm G H
    have le := restored core big hh P hp pc rem V G 4 (D.image e) hg (cov_iso e hd)
    rwa [card_image_of_injective _ e.injective,Nat.mul_comm h 4] at le
  exact pruned V W G H h D hg hh hd gc gcrit common nv deg outer pair density conn
    gf gl gq hc hcrit big pk hf hl order strict bound
    (fun P hp pc rem => has ⟨P,hp,pc,rem⟩)

end ThirdV

theorem Conjectures.Vizing.WaveThreePostTwocenterVerticalAssembly : (by
  classical
  let cov : {A : Type} → SimpleGraph A → Finset A → Finset A → Prop :=
    fun {A} K S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ K.Adj u v
  let minD : {A : Type} → SimpleGraph A → Finset A → ℕ → Prop :=
    fun {A} K T k => IsLeast {m : ℕ | ∃ S : Finset A, S.card = m ∧ cov K S T} k
  let N : {A : Type} → [Fintype A] → SimpleGraph A → A → Finset A :=
    fun {A} _ K v => Finset.univ.filter (fun u => u = v ∨ K.Adj u v)
  let pack : {A : Type} → SimpleGraph A → Finset A → Prop :=
    fun {A} K P => ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
      ¬ ∃ z : A, (u = z ∨ K.Adj u z) ∧ (v = z ∨ K.Adj v z)
  let crit : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
    fun {A} _ K k => ∀ u v : A, u ≠ v → ¬ K.Adj u v →
      minD (K ⊔ SimpleGraph.edge u v) Finset.univ (k - 1)
  let hasFR : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
    fun {A} _ K k => ∃ (a : ℕ) (w : Finset A → ℕ), 0 < a ∧ w ∅ = 0 ∧
      a * k ≤ ∑ T : Finset A, w T ∧
      ∀ X : Finset A,
        (∑ T ∈ Finset.univ.filter (fun T => (∃ v ∈ T, v ∈ X) ∨ cov K X T), w T) ≤ a * X.card
  let hasCluster : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
    fun {A} _ K k => ∃ U : Finset A,
      (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, K.Adj a b → K.Adj b c → a ≠ c → K.Adj a c) ∧ minD K U k
  let hasQuot : {A : Type} → [Fintype A] → SimpleGraph A → Prop :=
    fun {A} _ K => ∃ (m : ℕ), m < Fintype.card A ∧
      ∃ (F : SimpleGraph (Fin m)) (f : A → Fin m),
        minD F Finset.univ 4 ∧ Function.Surjective f ∧
        ∀ X : Finset A, X.card < 4 → ∀ v : Fin m,
          (∀ x : A, f x = v → ∃ u ∈ X, u = x ∨ K.Adj u x) →
          ∃ u ∈ X.image f, u = v ∨ F.Adj u v
  let W3B1Cont : {V W : Type} → [Fintype V] → [Fintype W] →
      SimpleGraph V → SimpleGraph W → ℕ → Finset (V × W) → Prop → Prop :=
    fun {V W} _ _ G H h D Goal =>
      minD G Finset.univ 4 → minD H Finset.univ h →
      cov (G.boxProd H) D Finset.univ →
      G.Connected → crit G 4 →
      (∀ u v : V, ∃ z : V, (u = z ∨ G.Adj u z) ∧ (v = z ∨ G.Adj v z)) →
      14 ≤ Fintype.card V →
      (∀ u : V, 4 ≤ (Finset.univ.filter (G.Adj u)).card) →
      (∀ u : V, 5 ≤ (Finset.univ \ N G u).card) →
      (∀ u w : V, 3 ≤ (Finset.univ \ (N G u ∪ N G w)).card) →
      (∀ u : V, (∑ w ∈ (Finset.univ \ N G u), (Finset.univ.filter (G.Adj w)).card) +
        3 * (Fintype.card V - 1) ≤ (Fintype.card V - 2) * (Finset.univ \ N G u).card) →
      (∀ (S A B : Finset V), S.card < 4 → A.Nonempty → B.Nonempty →
        Disjoint A B → A ∪ B = Finset.univ \ S → ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) →
      ¬ hasFR G 4 → ¬ hasCluster G 4 → ¬ hasQuot G →
      H.Connected → crit H h → 5 ≤ h →
      (∀ Q : Finset W, pack H Q → Q.card + 2 ≤ h) →
      ¬ hasFR H h → ¬ hasCluster H h → 2 * h + 1 ≤ Fintype.card W →
      1401 * h < 500 * D.card →
      min (Fintype.card V) (Fintype.card W) + 3 ≤ D.card →
      Goal
  let W3B1 : Prop :=
    ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
        (G : SimpleGraph V) (H : SimpleGraph W) (h : ℕ) (D : Finset (V × W)),
      W3B1Cont G H h D (4 * h ≤ D.card)
  let W3B1Pruned : Prop :=
    ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
        (G : SimpleGraph V) (H : SimpleGraph W) (h : ℕ) (D : Finset (V × W)),
      W3B1Cont G H h D
        ((∀ P : Finset W, pack H P → P.card = h - 2 →
          ¬ minD H (Finset.univ \ P.biUnion (N H)) 2) → 4 * h ≤ D.card)
  let W3B2 : Prop :=
    ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
        (G : SimpleGraph V) (H : SimpleGraph W) (g h : ℕ) (P : Finset V) (D : Finset (V × W)),
      5 ≤ g → 4 ≤ h →
      minD G Finset.univ g → minD H Finset.univ h →
      cov (G.boxProd H) D Finset.univ →
      G.Connected →
      pack G P → P.card = g - 2 → minD G (Finset.univ \ P.biUnion (N G)) 2 →
      ¬ hasFR G g → ¬ hasCluster G g →
      H.Connected → crit H h →
      (∀ Q : Finset W, pack H Q → Q.card + 2 ≤ h) →
      ¬ hasFR H h → ¬ hasCluster H h →
      2 * h + 1 ≤ Fintype.card W →
      (3 * g * g - 4 * g + 4) * h ≤ 3 * g * D.card →
      min (Fintype.card V) (Fintype.card W) + 3 ≤ D.card →
      g * h ≤ D.card
  let FullFour : Prop :=
    ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
        (h : ℕ) (D : Finset (V × W)),
      minD G Finset.univ 4 → minD H Finset.univ h →
      cov (G.boxProd H) D Finset.univ → 4 * h ≤ D.card
  exact
    (W3B1 → FullFour) ∧
    (W3B2 →
      ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
          (g h : ℕ) (D : Finset (V × W)),
        5 ≤ g → minD G Finset.univ g → minD H Finset.univ h →
        cov (G.boxProd H) D Finset.univ →
        (∃ P : Finset V, pack G P ∧ P.card = g - 2 ∧
          minD G (Finset.univ \ P.biUnion (N G)) 2) →
        g * h ≤ D.card) ∧
    (W3B2 → W3B1Pruned → FullFour)) := by
  classical
  refine ⟨ThirdV.four, ?_, ThirdV.joint⟩
  intro core V W _ _ G H g h D big hg hh hd existsP
  obtain ⟨P,hp,pc,rem⟩ := existsP
  exact ThirdV.restored core big hg P hp pc rem W H h D hh hd
