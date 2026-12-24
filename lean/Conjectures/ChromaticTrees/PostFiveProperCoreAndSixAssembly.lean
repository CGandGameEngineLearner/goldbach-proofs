import Mathlib
import Conjectures.ChromaticTrees.FourBranchingReconstruction
import Conjectures.ChromaticTrees.FiveBranchingReconstruction
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback
import Conjectures.ChromaticTrees.WaveTwoLosslessCoreAssembly

open SimpleGraph Finset UniformPendant ForestSignature
open scoped Classical
namespace UniformCoreStep

variable {n m r : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}

noncomputable def cb (G : SimpleGraph (Fin n)) :=
  (univ.filter fun x => 2 ≤ G.degree x ∧
    3 ≤ (univ.filter fun y => G.Adj x y ∧ 2 ≤ G.degree y).card).card

noncomputable def bc (G : SimpleGraph (Fin n)) :=
  (univ.filter fun x => 3 ≤ G.degree x).card

def Uniform (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  ∀ x, 2 ≤ G.degree x → (fans G x).card = r

lemma transfer (hg : G.IsTree) (hh : H.IsTree) (he : same G H)
    (gp : good G) (hu : Uniform G r) : Uniform H r := by
  have hnm := same_order he
  subst m
  have eq := (transport_good hg hh he gp).2
  intro x hx
  have hw : 1 + (fans H x).card ∈ weights H :=
    Multiset.mem_map.mpr ⟨x, core_in.mpr hx, rfl⟩
  rw [← eq] at hw
  obtain ⟨y,hy,hyx⟩ := Multiset.mem_map.mp hw
  exact (Nat.add_left_cancel hyx).symm.trans (hu y (core_in.mp hy))

-- Enumerate the nonleaves first, then number the pendant neighbours separately
-- at each vertex. This recovers the core and its branching count together.
set_option maxHeartbeats 1800000 in
lemma unpack (hg : G.IsTree) (hn : 3 ≤ n) (hu : Uniform G r) :
    ∃ k, ∃ J : SimpleGraph (Fin k), J.IsTree ∧ bc J = cb G ∧
      Nonempty (star J r ≃g G) := by
  let C := coreV G
  let k := Fintype.card ↥C
  let e : Fin k ≃ ↥C := (Fintype.equivFin _).symm
  let a (i : Fin k) := (e i).val
  have hi (i) : 2 ≤ G.degree (a i) := core_in.mp (e i).property
  have inj : Function.Injective a := fun _ _ h => e.injective (Subtype.ext h)
  have cover (x) (hx : x ∈ C) : ∃ i, a i = x := by
    obtain ⟨i,h⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val h⟩
  let J := G.comap a
  have hc : full G C := by
    have heq : C = univ \ leaves G univ := by
      ext x
      have := ForestSignature.degree_pos hg (by omega) x
      simp only [C,core_in,mem_sdiff,mem_univ,leaf_all,true_and]
      omega
    rw [heq]
    exact (full_all hg).prune hg.isAcyclic (by simpa) (Subset.refl _)
  have hJ : J.IsTree := by
    let f : J ≃g G.induce (C : Set _) := ⟨e,by intros; rfl⟩
    exact f.isTree_iff.mpr (tree_of_full hg.isAcyclic hc)
  refine ⟨k,J,hJ,?_,?_⟩
  · have deg (i) : J.degree i =
        (univ.filter fun y => G.Adj (a i) y ∧ 2 ≤ G.degree y).card := by
      rw [← J.card_neighborFinset_eq_degree]
      refine card_bij (fun j _ => a j) ?_ (fun _ _ _ _ h => inj h) ?_
      · intro j hj
        exact mem_filter.mpr ⟨mem_univ _, (J.mem_neighborFinset i j).mp hj,hi j⟩
      · intro y hy
        obtain ⟨_,hxy,hy⟩ := mem_filter.mp hy
        obtain ⟨j,rfl⟩ := cover y (core_in.mpr hy)
        exact ⟨j,(J.mem_neighborFinset i j).mpr hxy,rfl⟩
    unfold bc cb
    refine card_bij (fun j _ => a j) ?_ (fun _ _ _ _ h => inj h) ?_
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _,hi j,by rw [← deg]; exact (mem_filter.mp hj).2⟩
    · intro x hx
      obtain ⟨_,h1,h2⟩ := mem_filter.mp hx
      obtain ⟨j,rfl⟩ := cover x (core_in.mpr h1)
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,h2.trans (deg j).ge⟩,rfl⟩
  let b (i : Fin k) : Fin r ≃ ↥(fans G (a i)) :=
    (Fintype.equivFinOfCardEq (by simpa using hu (a i) (hi i))).symm
  let u (i) (l) := (b i l).val
  have hu' (i l) : G.Adj (a i) (u i l) ∧ G.degree (u i l) = 1 :=
    fan_in.mp (b i l).property
  have only (i l x) : G.Adj (u i l) x ↔ x = a i :=
    ⟨fun h => leaf_unique (hu' i l).2 h (hu' i l).1.symm, fun h => h.symm ▸ (hu' i l).1.symm⟩
  have diff (i j l) : a i ≠ u j l := by
    intro h
    have d := hi i
    rw [h,(hu' j l).2] at d
    omega
  let f (x : Fin (k*(r+1))) :=
    let z : Fin k × Fin (r+1) := finProdFinEquiv.symm x
    Fin.cases (motive := fun _ => Fin n) (a z.1) (u z.1) z.2
  have f0 (i) : f (root r i) = a i := by simp only [f,root,v,Equiv.symm_apply_apply,Fin.cases_zero]
  have fs (i) (l : Fin r) : f (leaf i l) = u i l := by simp only [f,leaf,v,Equiv.symm_apply_apply,Fin.cases_succ]
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      rcases casesV x with ⟨i,rfl⟩|⟨i,l,rfl⟩ <;> rcases casesV y with ⟨j,rfl⟩|⟨j,t,rfl⟩
      · rw [f0,f0] at h
        exact congrArg _ (inj h)
      · rw [f0,fs] at h
        exact (diff i j t h).elim
      · rw [fs,f0] at h
        exact (diff j i l h.symm).elim
      · rw [fs,fs] at h
        have eq := inj ((only j t _).mp (h ▸ (hu' i l).1.symm : G.Adj (u j t) (a i)))
        subst j
        exact congrArg _ ((b i).injective (Subtype.ext h))
    · intro x
      by_cases h : x ∈ C
      · obtain ⟨i,rfl⟩ := cover x h
        exact ⟨_,f0 i⟩
      have dx : G.degree x = 1 := by
        have := ForestSignature.degree_pos hg (by omega) x
        simp only [C,core_in] at h
        omega
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (G.neighborFinset x).card by simp [dx])
      have hxy := (G.mem_neighborFinset x y).mp hy
      obtain ⟨i,rfl⟩ := cover y ((not_both hg hn hxy).resolve_left h)
      obtain ⟨l,hl⟩ := (b i).surjective ⟨x,fan_in.mpr ⟨hxy.symm,dx⟩⟩
      exact ⟨_,(fs i l).trans (congrArg Subtype.val hl)⟩
  refine ⟨⟨Equiv.ofBijective f bij,?_⟩⟩
  intro x y
  change G.Adj (f x) (f y) ↔ (star J r).Adj x y
  rcases casesV x with ⟨i,rfl⟩|⟨i,l,rfl⟩ <;> rcases casesV y with ⟨j,rfl⟩|⟨j,t,rfl⟩
  · rw [f0,f0,rrAdj]; rfl
  · rw [f0,fs,adj_comm,only,rlAdj,inj.eq_iff]
  · rw [fs,f0,only,lrAdj,inj.eq_iff,eq_comm]
  · simp [fs,only,Ne.symm (diff i j t)]

lemma cb_le (G : SimpleGraph (Fin n)) : cb G ≤ n := by
  unfold cb
  exact (card_le_univ _).trans (by simp)

lemma bc_le (G : SimpleGraph (Fin n)) : bc G ≤ n := by
  unfold bc
  exact (card_le_univ _).trans (by simp)

-- Two successive three-leaf extensions supply as many branching vertices
-- as needed. The final single leaf at each root enforces weight two.
lemma expanded (hg : G.IsTree) (hn : 4 ≤ n) :
    7 ≤ cb (star (star (star G 3) 3) 1) ∧
    ¬ Wtree.CoreIsCaterpillar (star (star (star G 3) 3) 1) ∧
    ¬ Wtree.CoreIsMultiplicityIsolatedProper (star (star (star G 3) 3) 1) := by
  have ht := treeStar G hg 3
  have h : ∃ x, 3 ≤ (star G 3).degree x := by
    obtain ⟨x⟩ := hg.connected.nonempty
    exact ⟨root 3 x,by rw [rootDeg]; omega⟩
  refine ⟨?_,Wtree.exCore (star G 3) ht (by omega) h⟩
  unfold cb
  rw [branches _ (treeStar _ ht 3) le_rfl (by omega),countV]
  have eq : (univ.filter fun i => 3 ≤ (star (star G 3) 3).degree (root 3 i)) = univ := by
    ext i
    simp [rootDeg]
  rw [eq,card_univ,Fintype.card_fin]
  omega

end UniformCoreStep
open UniformCoreStep

set_option maxHeartbeats 1600000 in
theorem Conjectures.ChromaticTrees.PostFiveProperCoreAndSixAssembly : (by
  classical
  let chromSymPoly {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : MvPolynomial (Fin k) ℤ :=
    ∑ c : (Fin n → Fin k),
      if (∀ u v : Fin n, T.Adj u v → c u ≠ c v) then ∏ v : Fin n, MvPolynomial.X (c v) else 0
  let OrdinaryCSFEq {n m : ℕ} (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)) : Prop :=
    ∀ k : ℕ, chromSymPoly T k = chromSymPoly T' k
  let branchCount {n : ℕ} (T : SimpleGraph (Fin n)) : ℕ :=
    (Finset.univ.filter fun v : Fin n => 3 ≤ T.degree v).card
  let leafNeighborCount {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ T.degree u = 1).card
  let IsProperTree {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    ∀ v : Fin n, T.degree v = 1 ∨ ∃ u : Fin n, T.Adj v u ∧ T.degree u = 1
  let IsKWeightedProper {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
    IsProperTree T ∧ ∀ v : Fin n, (2 ≤ T.degree v → leafNeighborCount T v = k - 1)
  let IsTwoWeightedProper {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    IsProperTree T ∧ ∀ v : Fin n, (2 ≤ T.degree v → leafNeighborCount T v = 1)
  let coreDeg {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u).card
  let coreBranchCount {n : ℕ} (T : SimpleGraph (Fin n)) : ℕ :=
    (Finset.univ.filter fun v : Fin n =>
      2 ≤ T.degree v ∧
      3 ≤ (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u).card).card
  let coreLeafNeighborCount {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u ∧ coreDeg T u = 1).card
  let CoreIsCaterpillar {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    ∀ v : Fin n,
      (2 ≤ T.degree v ∧ 2 ≤ coreDeg T v →
       (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u ∧ 2 ≤ coreDeg T u).card ≤ 2)
  let CoreIsProper {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    ∀ v : Fin n,
      (2 ≤ T.degree v →
       coreDeg T v = 1 ∨ ∃ u : Fin n, T.Adj v u ∧ 2 ≤ T.degree u ∧ coreDeg T u = 1)
  let CoreIsMultiplicityIsolatedProper {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    CoreIsProper T ∧
    ∀ v : Fin n,
      (2 ≤ T.degree v ∧ 2 ≤ coreDeg T v ∧
       2 ≤ (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u ∧ 2 ≤ coreDeg T u).card →
       ∀ w : Fin n,
         (2 ≤ T.degree w ∧ 2 ≤ coreDeg T w ∧ coreLeafNeighborCount T w = coreLeafNeighborCount T v → w = v))
  let ParentConjecture : Prop :=
    (∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
      T.IsTree → T'.IsTree → OrdinaryCSFEq T T' → Nonempty (T ≃g T'))
  let WaveThreeProperCoreConjecture : Prop :=
    (∀ (n m : ℕ) (P : SimpleGraph (Fin n)) (P' : SimpleGraph (Fin m)),
      P.IsTree → P'.IsTree → IsTwoWeightedProper P → IsTwoWeightedProper P' →
      6 ≤ coreBranchCount P → 6 ≤ coreBranchCount P' → 9 ≤ P.diam → 30 ≤ n →
      ¬ CoreIsCaterpillar P → ¬ CoreIsCaterpillar P' →
      ¬ CoreIsMultiplicityIsolatedProper P → ¬ CoreIsMultiplicityIsolatedProper P' →
      OrdinaryCSFEq P P' → Nonempty (P ≃g P'))
  let PostSixDiamSevenCoreConjecture : Prop :=
    (∀ (n m : ℕ) (P : SimpleGraph (Fin n)) (P' : SimpleGraph (Fin m)),
      P.IsTree → P'.IsTree → IsTwoWeightedProper P → IsTwoWeightedProper P' →
      7 ≤ coreBranchCount P → 7 ≤ coreBranchCount P' → 10 ≤ P.diam → 34 ≤ n →
      ¬ CoreIsCaterpillar P → ¬ CoreIsCaterpillar P' →
      ¬ CoreIsMultiplicityIsolatedProper P → ¬ CoreIsMultiplicityIsolatedProper P' →
      OrdinaryCSFEq P P' → Nonempty (P ≃g P'))
  let SixBranchConjecture : Prop :=
    (∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
      T.IsTree → T'.IsTree → branchCount T = 6 → OrdinaryCSFEq T T' → Nonempty (T ≃g T'))
  let DiamSevenConjecture : Prop :=
    (∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
      T.IsTree → T'.IsTree → T.diam = 7 → OrdinaryCSFEq T T' → Nonempty (T ≃g T'))
  exact
    (WaveThreeProperCoreConjecture ↔ ParentConjecture) ∧
    (∀ (n m k : ℕ) (P : SimpleGraph (Fin n)) (P' : SimpleGraph (Fin m)),
      2 ≤ k → P.IsTree → P'.IsTree → IsKWeightedProper P k → coreBranchCount P ≤ 5 →
      OrdinaryCSFEq P P' → Nonempty (P ≃g P')) ∧
    (SixBranchConjecture →
      ∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
        T.IsTree → T'.IsTree → branchCount T ≤ 6 →
        OrdinaryCSFEq T T' → Nonempty (T ≃g T')) ∧
    (DiamSevenConjecture →
      ∀ (n m k : ℕ) (P : SimpleGraph (Fin n)) (P' : SimpleGraph (Fin m)),
        2 ≤ k → P.IsTree → P'.IsTree → IsKWeightedProper P k → P.diam ≤ 9 →
        OrdinaryCSFEq P P' → Nonempty (P ≃g P')) ∧
    (SixBranchConjecture → DiamSevenConjecture →
      (PostSixDiamSevenCoreConjecture → ParentConjecture)) ∧
    ((ParentConjecture → SixBranchConjecture) ∧ (ParentConjecture → DiamSevenConjecture))) := by
  classical
  have wave := Conjectures.ChromaticTrees.WaveTwoLosslessCoreAssembly
  have four := Conjectures.ChromaticTrees.FourBranchingReconstruction
  have five := Conjectures.ChromaticTrees.FiveBranchingReconstruction
  have diam := Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback
  intro poly sameCSF branchesCount ln proper weighted two cd coreB cl cat cp mi parent third after six seven
  have upto := wave.2.2 four five
  have lift (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
      (hg : G.IsTree) (hh : H.IsTree) (hn : 4 ≤ n) (hd : 9 ≤ G.diam) (e : same G H)
      (solve : ∀ (a b : ℕ) (X : SimpleGraph (Fin a)) (Y : SimpleGraph (Fin b)),
        X.IsTree → Y.IsTree → two X → two Y → 7 ≤ coreB X → 7 ≤ coreB Y →
        10 ≤ X.diam → 34 ≤ a → ¬ cat X → ¬ cat Y → ¬ mi X → ¬ mi Y →
        sameCSF X Y → Nonempty (X ≃g Y)) : Nonempty (G ≃g H) := by
    have hm : 4 ≤ m := (same_order e) ▸ hn
    obtain ⟨bg,cg,pg⟩ := expanded hg hn
    obtain ⟨bh,ch,ph⟩ := expanded hh hm
    have tg := treeStar G hg 3
    have th := treeStar H hh 3
    have ug := treeStar _ tg 3
    have uh := treeStar _ th 3
    have e1 := (same_star_iff G H (by decide : 1 ≤ 3)).mp e
    have e2 := (same_star_iff _ _ (by decide : 1 ≤ 3)).mp e1
    have e3 := (same_star_iff _ _ (le_refl 1)).mp e2
    have d : 10 ≤ (star (star (star G 3) 3) 1).diam := by
      rw [diamStar _ ug le_rfl (by omega),diamStar _ tg (by decide) (by omega),
          diamStar G hg (by decide) (by omega)]
      omega
    apply (iso_iff G H hg (by decide : 1 ≤ 3)).mpr
    apply (iso_iff _ _ tg (by decide : 1 ≤ 3)).mpr
    apply (iso_iff _ _ ug (le_refl 1)).mpr
    exact solve _ _ _ _ (treeStar _ ug 1) (treeStar _ uh 1)
      (properStar _ le_rfl) (properStar _ le_rfl) bg bh d (by omega) cg ch pg ph e3
  have reduced (h : after) : parent := by
    apply wave.1.mp
    intro n m G H hg hh _ _ bg _ hd _ _ _ _ _ e
    exact lift n m G H hg hh (le_trans bg (cb_le G)) hd e h
  have pull (n m k : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
      (hk : 2 ≤ k) (hg : G.IsTree) (hh : H.IsTree) (hw : weighted G k) (e : same G H)
      (h : cb G ≤ 5 ∨ (G.diam ≤ 9 ∧ seven)) : Nonempty (G ≃g H) := by
    by_cases hn : 3 ≤ n
    · have hm : 3 ≤ m := (same_order e) ▸ hn
      have hr : 1 ≤ k - 1 := by omega
      have hu : Uniform G (k-1) := hw.2
      obtain ⟨a,X,hx,ex,⟨i⟩⟩ := unpack hg hn hu
      obtain ⟨b,Y,hy,_,⟨j⟩⟩ := unpack hh hm (transfer hg hh e hw.1 hu)
      have ei := BranchAssembly.invariance i
      have ej := BranchAssembly.invariance j
      have eq : same X Y :=
        (same_star_iff X Y hr).mpr (fun l => (ei l).trans ((e l).trans (ej l).symm))
      have core : Nonempty (X ≃g Y) := by
        by_cases hb : bc X ≤ 5
        · exact upto a b X Y hx hy hb eq
        have ha : 2 ≤ a := by have := bc_le X; omega
        rcases h with h|⟨hd,hs⟩
        · exact (hb (ex.le.trans h)).elim
        have dx : (star X (k-1)).diam = G.diam :=
          ((Conjectures.ChromaticTrees.CsfSubforestInvariantsEngine _ _ _ _
            (treeStar _ hx _) hg).2 ei).2.2.2.2.2.1
        rw [diamStar _ hx hr ha] at dx
        by_cases hd7 : X.diam = 7
        · exact hs a b X Y hx hy hd7 eq
        · exact diam.1 a b X Y hx hy (by omega) eq
      obtain ⟨f⟩ := (iso_iff X Y hx hr).mp core
      exact ⟨(i.symm.trans f).trans j⟩
    · exact upto n m G H hg hh (show bc G ≤ 5 from (bc_le G).trans (by omega)) e
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · intro h
    apply reduced
    intro n m G H hg hh w z bg bh hd hn
    exact h n m G H hg hh w z (le_trans (by decide : 6 ≤ 7) bg)
      (le_trans (by decide : 6 ≤ 7) bh) (by omega) (by omega)
  · exact fun h n m G H hg hh _ _ _ _ _ _ _ _ _ _ e => h n m G H hg hh e
  · exact fun n m k G H hk hg hh hw hb e => pull n m k G H hk hg hh hw e (.inl hb)
  · intro hs n m G H hg hh hb e
    rcases hb.eq_or_lt with h|h
    · exact hs n m G H hg hh h e
    · exact upto n m G H hg hh (Nat.le_of_lt_succ h) e
  · exact fun hs n m k G H hk hg hh hw hd e => pull n m k G H hk hg hh hw e (.inr ⟨hd,hs⟩)
  · exact fun _ _ => reduced
  · exact fun h n m G H g j _ e => h n m G H g j e
  · exact fun h n m G H g j _ e => h n m G H g j e
