import Mathlib

import Conjectures.AntimagicGraphs.PrimeCycleListSeparation
open Finset SimpleGraph
namespace PrimeCycleWeights
noncomputable section
open scoped Classical
variable {V K : Type} [DecidableEq V]

def labels (K : Type) [AddCommMonoid K] (S : Finset (Sym2 V)) : Prop :=
  ∀ (w : V → K) (L : Sym2 V → Finset K),
    (∀ e ∈ S, S.card ≤ (L e).card) →
    ∃ f : Sym2 V → K, (∀ e ∈ S, f e ∈ L e) ∧ Set.InjOn f ↑S ∧
      Function.Injective (fun v : V => w v + ∑ e ∈ S.filter (fun e => v ∈ e), f e)

lemma liftLabels [AddCommMonoid K] {A B : Finset (Sym2 V)}
    (h : labels K A) (sub : A ⊆ B) : labels K B := by
  induction B using Finset.strongInductionOn
  rename_i B ih
  ·
    by_cases eq : A = B
    · exact eq ▸ h
    obtain ⟨e,eb,ea⟩ := exists_of_ssubset (show A ⊂ B from ⟨sub,fun ba => eq (Subset.antisymm sub ba)⟩)
    have recu := ih _ (erase_ssubset eb) (by
      exact fun t ta => mem_erase.mpr ⟨fun te => ea (te ▸ ta),sub ta⟩)
    intro w L size
    obtain ⟨a,al⟩ := card_pos.mp ((card_pos.mpr ⟨e,eb⟩).trans_le (size e eb))
    let w' := fun v => w v + if v ∈ e then a else 0
    obtain ⟨f,fl,fi,fv⟩ := recu w' (fun t => (L t).erase a) (by
      intro t tb
      have := size _ (mem_erase.mp tb).2
      have := card_erase_add_one eb
      have := card_le_card_sdiff_add_card (s:=L t) (t:={a})
      rw [card_singleton,sdiff_singleton_eq_erase] at this
      omega)
    let g := fun t => if t = e then a else f t
    have g0 : g e = a := ite_eq_left rfl
    have gf {t} (ht : t ∈ B.erase e) : g t = f t := ite_eq_right (mem_erase.mp ht).1
    have ga {t} (ht : t ∈ B.erase e) : g t ≠ a := by
      rw [gf ht];exact (mem_erase.mp (fl t ht)).1
    refine ⟨g,?_,?_,?_⟩
    · intro t tb
      by_cases te : t = e
      · subst t; rwa [g0]
      have m := mem_erase.mpr ⟨te,tb⟩
      rw [gf m];exact (mem_erase.mp (fl t m)).2
    · intro t tb u ub tu
      by_cases te : t = e
      · subst t
        by_contra ne
        exact ga (mem_erase.mpr ⟨Ne.symm ne,ub⟩) (tu.symm.trans g0)
      have tm := mem_erase.mpr ⟨te,tb⟩
      by_cases ue : u = e
      · subst u; exact (ga tm (tu.trans g0)).elim
      have um := mem_erase.mpr ⟨ue,ub⟩
      rw [gf tm,gf um] at tu
      exact fi tm um tu
    · have same (v : V) : w v + ∑ t ∈ B.filter (fun t => v ∈ t), g t =
          w' v + ∑ t ∈ (B.erase e).filter (fun t => v ∈ t), f t := by
        have aux : (∑ t ∈ (B.erase e).filter (fun t => v ∈ t), g t) =
            ∑ t ∈ (B.erase e).filter (fun t => v ∈ t), f t :=
          sum_congr rfl (fun _ m => gf (mem_filter.mp m).1)
        have ne : e ∉ (B.erase e).filter (fun t => v ∈ t) :=
          fun m => notMem_erase _ _ (mem_filter.mp m).1
        conv => lhs;arg 2;arg 1;rw [← insert_erase eb,filter_insert]
        by_cases m : v ∈ e
        · rw [ite_eq_left m,sum_insert ne,g0,aux,← add_assoc];simp [w',m]
        rw [ite_eq_right m,aux];simp [w',m]
      intro x y he
      exact fv ((same x).symm.trans (he.trans (same y)))

lemma incidence [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.edgeFinset.filter (fun e => v ∈ e) = G.incidenceFinset v := by
  ext e
  rw [mem_filter,mem_edgeFinset,mem_incidenceFinset]
  rfl

lemma twoSeparation {K : Type} [Field K] [CharZero K] {p d : ℕ}
    (hp : p.Prime) (hd : 0 < d) (p3 : 2 < p) (u : Fin p)
    (L : Fin p × Fin d → Finset K) (w : Fin p × Fin d → K)
    (hl : ∀ i, p * d ≤ (L i).card) :
    ∃ f, (∀ i, f i ∈ L i) ∧ Function.Injective f ∧
      Function.Injective fun i : Fin p × Fin d => w i + (f i + f (i.1 + u, i.2)) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let c : Fin p → ℤ := fun t => (if 0 = t then 1 else 0) + (if u = t then 1 else 0)
  have csum : (∑ t, c t) = 2 := by simp [c,sum_add_distrib]
  have nd : ¬ (p : ℤ) ∣ ∑ t, c t := by
    rw [csum]
    intro dv
    have b := Int.le_of_dvd (by decide : (0:ℤ) < 2) dv
    omega
  obtain ⟨f,fl,fi,fv⟩ := Conjectures.AntimagicGraphs.PrimeCycleListSeparation p d hp hd c nd K L w hl
  refine ⟨f,fl,fi,?_⟩
  have eq (i : Fin p × Fin d) :
      (∑ t : Fin p, (c t : K) * f (⟨(i.1.val + t.val) % p, Nat.mod_lt _ hp.pos⟩,i.2)) =
        f i + f (i.1 + u,i.2) := by
    change (∑ t : Fin p, (c t : K) * f (i.1 + t,i.2)) = _
    simp [c,add_mul,ite_mul,sum_add_distrib]
  intro i j he
  apply fv
  dsimp only
  rw [eq,eq]
  exact he
end
end PrimeCycleWeights
open Finset SimpleGraph
namespace PrimeCycleWeights
noncomputable section
open scoped Classical
variable {V K : Type} [DecidableEq V] [Fintype V]
theorem factorLabels [Field K] [CharZero K] (G : SimpleGraph V) [DecidableRel G.Adj]
    {p d : ℕ} (hp : Nat.Prime p) (p2 : p ≠ 2) (hd : 0 < d)
    (e : (Fin d × Fin p) ≃ V)
    (adj : ∀ (i : Fin d) (j : Fin p),
      G.Adj (e (i, j)) (e (i, ⟨(j.val + 1) % p, Nat.mod_lt _ hp.pos⟩))) :
    labels K G.edgeFinset := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have p3 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm p2)
  let u : Fin p := ⟨1,hp.one_lt⟩
  let E := (Equiv.prodComm (Fin p) (Fin d)).trans e
  let N := Equiv.prodCongr (Equiv.addRight u) (Equiv.refl (Fin d))
  let R := fun i => s(E i, E (N i))
  have nn (i) : i ≠ N (N i) := by
    intro hi
    have x : i.1 = i.1 + u + u := congrArg Prod.fst hi
    have h : 0 = u + u := add_left_cancel (a:=i.1) (by rw [add_zero,← add_assoc];exact x)
    have h' := congrArg Fin.val h
    rw [Fin.val_zero,Fin.val_add,show u.val = 1 from rfl,Nat.mod_eq_of_lt p3] at h'
    omega
  have ni (i) : i ≠ N i := fun h => nn i (h.trans (congrArg N h))
  have inj : Function.Injective R := by
    intro i j h
    rcases Sym2.eq_iff.mp h with ⟨a,_⟩|⟨a,b⟩
    · exact E.injective a
    exact (nn i ((E.injective a).trans (congrArg N (E.injective b).symm))).elim
  let A := univ.image R
  have sub : A ⊆ G.edgeFinset := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact mem_edgeFinset.mpr ((G.mem_edgeSet).mpr (adj i.2 i.1))
  apply liftLabels _ sub
  intro w L size
  have sz : A.card = p*d := by
    rw [show A = univ.image R from rfl,card_image_of_injective _ inj]
    simp
  obtain ⟨f,fl,fi,fv⟩ := twoSeparation hp hd p3 u (fun i => L (R i))
    (fun i => w (E (N i))) (fun i => sz ▸ size _ (mem_image_of_mem R (mem_univ i)))
  let _ : Nonempty (Fin p × Fin d) := ⟨(0,⟨0,hd⟩)⟩
  let g := fun a => f (Function.invFun R a)
  have gf (i) : g (R i) = f i := congrArg f (Function.leftInverse_invFun inj i)
  refine ⟨g,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    rw [gf];exact fl i
  · intro a ha b hb hab
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    rw [gf,gf] at hab
    exact congrArg R (fi hab)
  have sum (i) : (∑ a ∈ A.filter (fun a => E (N i) ∈ a), g a) =
      f i + f (i.1 + u,i.2) := by
    have pair : A.filter (fun a => E (N i) ∈ a) = {R i, R (N i)} := by
      ext a
      rw [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨ha,hm⟩
        obtain ⟨j,_,rfl⟩ := mem_image.mp ha
        rcases Sym2.mem_iff.mp hm with b|b
        · exact .inr (congrArg R (E.injective b).symm)
        exact .inl (congrArg R (N.injective (E.injective b)).symm)
      rintro (rfl|rfl)
      · exact ⟨mem_image_of_mem R (mem_univ _),Sym2.mem_iff.mpr (.inr rfl)⟩
      exact ⟨mem_image_of_mem R (mem_univ _),Sym2.mem_iff.mpr (.inl rfl)⟩
    rw [pair,sum_pair (inj.ne (ni i)),gf,gf]
    rfl
  intro x y h
  obtain ⟨i,rfl⟩ := (E.surjective.comp N.surjective) x
  obtain ⟨j,rfl⟩ := (E.surjective.comp N.surjective) y
  simp only [Function.comp_apply,sum] at h
  exact congrArg (E ∘ N) (fv h)
end
end PrimeCycleWeights

theorem Conjectures.AntimagicGraphs.PrimeCycleFactorWeightedListAntimagic : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  let IsWeightedZeroListAntimagic : ∀ (K : Type) [AddCommMonoid K] {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun K _ {V} _ _ G _ =>
      ∀ (w : V → K) (L : Sym2 V → Finset K),
        (∀ e ∈ G.edgeFinset, G.edgeFinset.card ≤ (L e).card) →
        ∃ f : Sym2 V → K,
          (∀ e ∈ G.edgeFinset, f e ∈ L e) ∧
          Set.InjOn f G.edgeSet ∧
          Function.Injective (fun v : V => w v + ∑ e ∈ G.incidenceFinset v, f e)
  let IsOddPrimeCycleFactor : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ (p d : ℕ) (hp : Nat.Prime p),
        p ≠ 2 ∧ 0 < d ∧
        ∃ e : (Fin d × Fin p) ≃ V,
          ∀ (i : Fin d) (j : Fin p),
            G.Adj (e (i, j)) (e (i, ⟨(j.val + 1) % p, Nat.mod_lt _ hp.pos⟩))
  exact
    (∀ (K : Type) [AddCommMonoid K] (V : Type) [Fintype V] [DecidableEq V]
        (H G : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel G.Adj],
      H ≤ G → IsWeightedZeroListAntimagic K H → IsWeightedZeroListAntimagic K G) ∧
    (∀ (K : Type) [Field K] [CharZero K] (V : Type) [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
      IsOddPrimeCycleFactor G → IsWeightedZeroListAntimagic K G) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsOddPrimeCycleFactor G → IsAntimagic G)) := by
  classical
  intro AM W OP
  have link (K : Type) [AddCommMonoid K] (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] : W K G ↔ PrimeCycleWeights.labels K G.edgeFinset := by
    unfold W PrimeCycleWeights.labels
    have edges : (↑G.edgeFinset : Set (Sym2 V)) = G.edgeSet :=
      Set.ext fun _ => SimpleGraph.mem_edgeFinset
    simp only [edges, PrimeCycleWeights.incidence]
  have rich (K : Type) [Field K] [CharZero K] (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (op : OP G) : W K G := by
    obtain ⟨p,d,hp,odd,hd,e,adj⟩ := op
    exact (link K V G).mpr (PrimeCycleWeights.factorLabels G hp odd hd e adj)
  refine ⟨?_,rich,?_⟩
  · intro K _ V _ _ H G _ _ sub lab
    exact (link K V G).mpr (PrimeCycleWeights.liftLabels ((link K V H).mp lab)
      (SimpleGraph.edgeFinset_mono sub))
  intro V _ _ G _ op
  let B := Finset.Icc 1 G.edgeFinset.card
  let L := B.image (fun n : ℕ => (n : ℚ))
  have lb : G.edgeFinset.card ≤ L.card := by
    dsimp only [L,B]
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
    omega
  obtain ⟨f,fl,fi,fv⟩ := rich ℚ V G op (fun _ => 0) (fun _ => L) (fun _ _ => lb)
  have lift : ∀ a ∈ G.edgeFinset, ∃ n ∈ B, (n : ℚ) = f a := by
    intro a ha
    exact Finset.mem_image.mp (fl a ha)
  choose! g bound cast using lift
  have maps : Set.MapsTo g ↑G.edgeFinset ↑B := fun a ha => bound a ha
  have inj : Set.InjOn g ↑G.edgeFinset := by
    intro x hx y hy hxy
    apply fi (SimpleGraph.mem_edgeFinset.mp hx) (SimpleGraph.mem_edgeFinset.mp hy)
    rw [← cast x hx,← cast y hy,hxy]
  have sz : B.card ≤ G.edgeFinset.card := by
    unfold B
    rw [Nat.card_Icc]
    omega
  have bj : Set.BijOn g ↑G.edgeFinset ↑B :=
    ⟨maps,inj,Finset.surjOn_of_injOn_of_card_le _ maps inj sz⟩
  have edges : (↑G.edgeFinset : Set (Sym2 V)) = G.edgeSet :=
    Set.ext fun _ => SimpleGraph.mem_edgeFinset
  have target : (↑B : Set ℕ) = Set.Icc 1 G.edgeFinset.card := by ext; simp [B]
  rw [edges,target] at bj
  refine ⟨g,bj,?_⟩
  have val (v : V) : (↑(∑ a ∈ G.incidenceFinset v, g a) : ℚ) =
      0 + ∑ a ∈ G.incidenceFinset v, f a := by
    rw [zero_add, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro a ha
    exact cast a (SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.mem_incidenceFinset.mp ha).1)
  intro x y xy
  exact fv ((val x).symm.trans ((congrArg (fun n : ℕ => (n : ℚ)) xy).trans (val y)))
