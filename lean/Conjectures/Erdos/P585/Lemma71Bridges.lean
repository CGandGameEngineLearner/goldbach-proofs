import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.BernsteinChernoff
import Conjectures.Erdos.P585.SpectralProjections
import Conjectures.Erdos.P585.Sec678Engine
import Conjectures.Erdos.P585.LoopErasedWalk
import Conjectures.Erdos.P585.CyclesSwitches
import Conjectures.Erdos.P585.Lemma71Trees

/-!
# Section 7 Lemma 7.1: Disjoint Connections Outside `B`

This file completes the formalization of Section 7 Lemma 7.1 of `2612.05410v1`,
proving `lemma71_of_lemma41 : Spec.Prop_Lemma41 → Spec.Prop_Lemma51 → Spec.Prop_Lemma71`.

Structure:
1. Pairing enumeration (`enumerate_pairing`) converting `Spec.IsPairingOn A Pair` into
   `m` pairwise disjoint ordered terminal pairs `(pairL i, pairR i)`.
2. Lazy simple random walk bridges on `H[J]` (Step 6): Poincare-to-lazy-mixing via
   `CyclesSwitches.lazy_mixing_of_poincare`, sequence probabilities `seqProb`,
   loop-erased bridge extraction, and factor-3 initial/suffix visit bounds.
3. Sequential rejection sampling (Step 7) via `Sec678Engine.lemma8_1_rejection_sampling_survival`
   producing pairwise vertex-disjoint lazy bridges with `β_ℓ(Z_J) < T^{-10} / 2`.
4. Path gluing (Step 8) via `LoopErasedWalk.isPath_append_bridge` and
   `Lemma71Trees.disjoint_paths_union_spec`, assembling `lemma71_of_lemma41`.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators Classical
open Finset SimpleGraph

/-! ## Section 1: Pairing Enumeration -/

section PairingEnum

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Enumerate the unordered edges of a pairing `Pair` on `A` as `m ≤ |V|` pairwise disjoint
terminal pairs `(pairL i, pairR i)` covering `A`. -/
theorem enumerate_pairing {A : Finset V} {Pair : SimpleGraph V} [DecidableRel Pair.Adj]
    (hPair : Spec.IsPairingOn A Pair) :
    ∃ (m : ℕ) (pairL pairR : Fin m → V),
      m ≤ Fintype.card V ∧
      (∀ i : Fin m, Pair.Adj (pairL i) (pairR i)) ∧
      (∀ i : Fin m, pairL i ∈ A ∧ pairR i ∈ A) ∧
      (∀ i : Fin m, pairL i ≠ pairR i) ∧
      (∀ u v : V, Pair.Adj u v →
        ∃ i : Fin m, (pairL i = u ∧ pairR i = v) ∨ (pairL i = v ∧ pairR i = u)) ∧
      (∀ u ∈ A, ∃ i : Fin m, u = pairL i ∨ u = pairR i) ∧
      (∀ i j : Fin m, i ≠ j →
        pairL i ≠ pairL j ∧ pairL i ≠ pairR j ∧ pairR i ≠ pairL j ∧ pairR i ≠ pairR j) := by
  let E : Finset (Sym2 V) := Pair.edgeFinset
  let m : ℕ := E.card
  let eEquiv : Fin m ≃ E := E.equivFin.symm
  have hex : ∀ i : Fin m, ∃ p : V × V, s(p.1, p.2) = (eEquiv i).1 ∧ Pair.Adj p.1 p.2 := by
    intro i
    have hmem : (eEquiv i).1 ∈ Pair.edgeSet := Pair.mem_edgeFinset.mp (eEquiv i).2
    rcases Quot.exists_rep (eEquiv i).1 with ⟨⟨u, v⟩, huv⟩
    refine ⟨(u, v), huv, ?_⟩
    rw [← huv] at hmem
    exact Pair.mem_edgeSet.mp hmem
  let pairL : Fin m → V := fun i => (Classical.choose (hex i)).1
  let pairR : Fin m → V := fun i => (Classical.choose (hex i)).2
  have hsym : ∀ i : Fin m, s(pairL i, pairR i) = (eEquiv i).1 :=
    fun i => (Classical.choose_spec (hex i)).1
  have hadj_i : ∀ i : Fin m, Pair.Adj (pairL i) (pairR i) :=
    fun i => (Classical.choose_spec (hex i)).2
  have hmem_i : ∀ i : Fin m, pairL i ∈ A ∧ pairR i ∈ A :=
    fun i => hPair.1 _ _ (hadj_i i)
  have hne_i : ∀ i : Fin m, pairL i ≠ pairR i :=
    fun i => (hadj_i i).ne
  have hpair_adj : ∀ u v : V, Pair.Adj u v →
      ∃ i : Fin m, (pairL i = u ∧ pairR i = v) ∨ (pairL i = v ∧ pairR i = u) := by
    intro u v huv
    let e : E := ⟨s(u, v), Pair.mem_edgeFinset.mpr huv⟩
    refine ⟨eEquiv.symm e, ?_⟩
    have h1 : s(pairL (eEquiv.symm e), pairR (eEquiv.symm e)) = s(u, v) := by
      rw [hsym, Equiv.apply_symm_apply]
    exact Sym2.eq_iff.mp h1
  have hpair_cover : ∀ u ∈ A, ∃ i : Fin m, u = pairL i ∨ u = pairR i := by
    intro u huA
    have hdeg1 : (Pair.neighborFinset u).card = 1 := by
      rw [Pair.card_neighborFinset_eq_degree]
      exact hPair.2.1 u huA
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (Pair.neighborFinset u).card)
    have huv : Pair.Adj u v := (SimpleGraph.mem_neighborFinset Pair u v).mp hv
    rcases hpair_adj u v huv with ⟨i, ⟨hL, _⟩ | ⟨_, hR⟩⟩
    · exact ⟨i, Or.inl hL.symm⟩
    · exact ⟨i, Or.inr hR.symm⟩
  have hdeg_uniq : ∀ u v₁ v₂ : V, Pair.Adj u v₁ → Pair.Adj u v₂ → v₁ = v₂ := by
    intro u v₁ v₂ h1 h2
    have huA : u ∈ A := (hPair.1 u v₁ h1).1
    have hcard : (Pair.neighborFinset u).card ≤ 1 := by
      rw [Pair.card_neighborFinset_eq_degree, hPair.2.1 u huA]
    exact Finset.card_le_one.mp hcard
      v₁ ((SimpleGraph.mem_neighborFinset Pair u v₁).mpr h1)
      v₂ ((SimpleGraph.mem_neighborFinset Pair u v₂).mpr h2)
  have hpair_disj : ∀ i j : Fin m, i ≠ j →
      pairL i ≠ pairL j ∧ pairL i ≠ pairR j ∧ pairR i ≠ pairL j ∧ pairR i ≠ pairR j := by
    intro i j hij
    have hedge_ne : s(pairL i, pairR i) ≠ s(pairL j, pairR j) := by
      rw [hsym i, hsym j]
      intro h
      exact hij (eEquiv.injective (Subtype.ext h))
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have hr : pairR i = pairR j := hdeg_uniq (pairL i) (pairR i) (pairR j) (hadj_i i) (h ▸ hadj_i j)
      exact hedge_ne (by rw [h, hr])
    · intro h
      have hr : pairR i = pairL j :=
        hdeg_uniq (pairL i) (pairR i) (pairL j) (hadj_i i) (h ▸ (hadj_i j).symm)
      exact hedge_ne (by rw [h, hr, Sym2.eq_swap])
    · intro h
      have hl : pairL i = pairR j :=
        hdeg_uniq (pairR i) (pairL i) (pairR j) (hadj_i i).symm (h ▸ hadj_i j)
      exact hedge_ne (by rw [h, hl, Sym2.eq_swap])
    · intro h
      have hl : pairL i = pairL j :=
        hdeg_uniq (pairR i) (pairL i) (pairL j) (hadj_i i).symm (h ▸ (hadj_i j).symm)
      exact hedge_ne (by rw [h, hl])
  have hm_le : m ≤ Fintype.card V := by
    have hinj : Function.Injective pairL := by
      intro i j h
      by_contra hne
      exact (hpair_disj i j hne).1 h
    simpa using Fintype.card_le_of_injective pairL hinj
  exact ⟨m, pairL, pairR, hm_le, hadj_i, hmem_i, hne_i, hpair_adj, hpair_cover, hpair_disj⟩

end PairingEnum

/-! ## Section 2: Step 6 — Lazy Random Walk Bridges on `H[J]` -/

section LazyWalkBridges

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Path probability of a length-`n` vertex sequence `γ : Fin (n + 1) → W` under transition
kernel `L : W → W → ℝ`. -/
def seqProb (L : W → W → ℝ) (n : ℕ) (γ : Fin (n + 1) → W) : ℝ :=
  ∏ t : Fin n, L (γ t.castSucc) (γ t.succ)

omit [Fintype W] [DecidableEq W] in
lemma seqProb_nonneg {L : W → W → ℝ} (hL : ∀ x y : W, 0 ≤ L x y) (n : ℕ)
    (γ : Fin (n + 1) → W) : 0 ≤ seqProb L n γ :=
  Finset.prod_nonneg fun _t _ => hL _ _

omit [Fintype W] [DecidableEq W] in
lemma seqProb_cons (L : W → W → ℝ) (n : ℕ) (x : W) (f : Fin (n + 1) → W) :
    seqProb L (n + 1) (Fin.cons x f) = L x (f 0) * seqProb L n f := by
  unfold seqProb
  rw [Fin.prod_univ_succ]
  congr 1

lemma markovPow_nonneg {L : W → W → ℝ} (hL : ∀ x y : W, 0 ≤ L x y) :
    ∀ (n : ℕ) (x y : W), 0 ≤ markovPow L n x y
  | 0, x, y => by
    unfold markovPow
    split_ifs <;> norm_num
  | n + 1, x, y =>
    Finset.sum_nonneg fun z _ => mul_nonneg (hL x z) (markovPow_nonneg hL n z y)

lemma markovPow_reversible {L : W → W → ℝ} {π : W → ℝ}
    (hrev : ∀ x y : W, π x * L x y = π y * L y x) :
    ∀ (n : ℕ) (x y : W), π x * markovPow L n x y = π y * markovPow L n y x
  | 0, x, y => by
    unfold markovPow
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := Ne.symm hxy
      simp [hxy, hyx]
  | n + 1, x, y => by
    conv_lhs => simp only [markovPow, Finset.mul_sum]
    have hstep : ∀ z : W, π x * (L x z * markovPow L n z y) =
        L z x * (π z * markovPow L n z y) := by
      intro z
      calc π x * (L x z * markovPow L n z y)
          = (π x * L x z) * markovPow L n z y := by ring
        _ = (π z * L z x) * markovPow L n z y := by rw [hrev x z]
        _ = L z x * (π z * markovPow L n z y) := by ring
    have hback : ∀ z : W, L z x * (π y * markovPow L n y z) =
        π y * (markovPow L n y z * L z x) := by
      intro z; ring
    have hrhs : ∑ z : W, markovPow L n y z * L z x = markovPow L (n + 1) y x := by
      clear hstep hback
      induction n generalizing x y with
      | zero =>
        simp [markovPow]
      | succ k ih =>
        conv_lhs => simp only [markovPow, Finset.sum_mul]
        rw [Finset.sum_comm]
        change ∑ w : W, ∑ z : W, L y w * markovPow L k w z * L z x =
          ∑ w : W, L y w * markovPow L (k + 1) w x
        refine Finset.sum_congr rfl fun w _ => ?_
        calc ∑ z : W, L y w * markovPow L k w z * L z x
            = ∑ z : W, L y w * (markovPow L k w z * L z x) :=
              Finset.sum_congr rfl fun z _ => by ring
          _ = L y w * ∑ z : W, markovPow L k w z * L z x := (Finset.mul_sum _ _ _).symm
          _ = L y w * markovPow L (k + 1) w x := by rw [ih x w]
    calc ∑ z : W, π x * (L x z * markovPow L n z y)
        = ∑ z : W, L z x * (π z * markovPow L n z y) := Finset.sum_congr rfl fun z _ => hstep z
      _ = ∑ z : W, L z x * (π y * markovPow L n y z) :=
          Finset.sum_congr rfl fun z _ => by rw [markovPow_reversible hrev n z y]
      _ = ∑ z : W, π y * (markovPow L n y z * L z x) := Finset.sum_congr rfl fun z _ => hback z
      _ = π y * ∑ z : W, markovPow L n y z * L z x := (Finset.mul_sum _ _ _).symm
      _ = π y * markovPow L (n + 1) y x := by rw [hrhs]

lemma seqProb_sum_endpoints (L : W → W → ℝ) :
    ∀ (n : ℕ) (x y : W),
      ∑ γ ∈ Finset.univ.filter (fun γ : Fin (n + 1) → W => γ 0 = x ∧ γ (Fin.last n) = y),
        seqProb L n γ = markovPow L n x y
  | 0, x, y => by
    unfold markovPow seqProb
    by_cases hxy : x = y
    · subst hxy
      have hfilt : Finset.univ.filter (fun γ : Fin 1 → W => γ 0 = x ∧ γ (Fin.last 0) = x) =
          {fun _ => x} := by
        ext γ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; ext i; fin_cases i; exact h.1
        · rintro rfl; exact ⟨rfl, rfl⟩
      rw [hfilt, Finset.sum_singleton]
      simp
    · have hfilt : Finset.univ.filter (fun γ : Fin 1 → W => γ 0 = x ∧ γ (Fin.last 0) = y) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro γ hγ
        rcases (Finset.mem_filter.mp hγ).2 with ⟨h1, h2⟩
        exact hxy (h1.symm.trans h2)
      rw [hfilt, Finset.sum_empty]
      simp [hxy]
  | n + 1, x, y => by
    let F : Finset (Fin (n + 1) → W) :=
      Finset.univ.filter (fun f : Fin (n + 1) → W => f (Fin.last n) = y)
    have hbij :
        ∑ γ ∈ Finset.univ.filter (fun γ : Fin (n + 2) → W => γ 0 = x ∧ γ (Fin.last (n + 1)) = y),
          seqProb L (n + 1) γ =
        ∑ f ∈ F, L x (f 0) * seqProb L n f := by
      refine Finset.sum_bij (fun γ _ => fun i : Fin (n + 1) => γ i.succ) ?_ ?_ ?_ ?_
      · intro γ hγ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hγ).2.2⟩
      · intro γ₁ hγ₁ γ₂ hγ₂ hEq
        ext i
        refine Fin.cases ?_ (fun j => congrFun hEq j) i
        exact ((Finset.mem_filter.mp hγ₁).2.1).trans ((Finset.mem_filter.mp hγ₂).2.1).symm
      · intro f hf
        refine ⟨Fin.cons x f, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hf).2⟩
        · ext i; rfl
      · intro γ hγ
        have hcons : γ = Fin.cons x (fun i : Fin (n + 1) => γ i.succ) := by
          ext i
          refine Fin.cases ?_ (fun _ => rfl) i
          exact (Finset.mem_filter.mp hγ).2.1
        conv_lhs => rw [hcons]
        exact seqProb_cons L n x _
    rw [hbij]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := F) (t := Finset.univ)
      (g := fun f : Fin (n + 1) → W => f 0) (fun _ _ => Finset.mem_univ _)
      (f := fun f => L x (f 0) * seqProb L n f)
    rw [← hfib]
    simp only [markovPow]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hfilt : F.filter (fun f => f 0 = z) =
        Finset.univ.filter (fun f : Fin (n + 1) → W => f 0 = z ∧ f (Fin.last n) = y) := by
      ext f
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [hfilt]
    calc ∑ f ∈ Finset.univ.filter (fun f : Fin (n + 1) → W => f 0 = z ∧ f (Fin.last n) = y),
            L x (f 0) * seqProb L n f
        = ∑ f ∈ Finset.univ.filter (fun f : Fin (n + 1) → W => f 0 = z ∧ f (Fin.last n) = y),
            L x z * seqProb L n f := by
          refine Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2.1]
      _ = L x z * ∑ f ∈ Finset.univ.filter (fun f : Fin (n + 1) → W => f 0 = z ∧ f (Fin.last n) = y),
            seqProb L n f := (Finset.mul_sum _ _ _).symm
      _ = L x z * markovPow L n z y := by rw [seqProb_sum_endpoints L n z y]

lemma seqProb_sum_mid (L : W → W → ℝ) :
    ∀ (n : ℕ) (s : Fin (n + 1)) (x y z : W),
      ∑ γ ∈ Finset.univ.filter
          (fun γ : Fin (n + 1) → W => γ 0 = x ∧ γ (Fin.last n) = y ∧ γ s = z),
        seqProb L n γ = markovPow L s.1 x z * markovPow L (n - s.1) z y
  | 0, s, x, y, z => by
    have hs : s = 0 := Fin.eq_zero s
    subst hs
    simp only [Fin.val_zero, Nat.sub_zero, markovPow, seqProb]
    by_cases hxz : x = z
    · subst hxz
      by_cases hxy : x = y
      · subst hxy
        have hfilt : Finset.univ.filter
            (fun γ : Fin 1 → W => γ 0 = x ∧ γ (Fin.last 0) = x ∧ γ 0 = x) = {fun _ => x} := by
          ext γ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; ext i; fin_cases i; exact h.1
          · rintro rfl; exact ⟨rfl, rfl, rfl⟩
        rw [hfilt, Finset.sum_singleton]
        simp
      · have hfilt : Finset.univ.filter
            (fun γ : Fin 1 → W => γ 0 = x ∧ γ (Fin.last 0) = y ∧ γ 0 = x) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro γ hγ
          rcases (Finset.mem_filter.mp hγ).2 with ⟨h1, h2, _⟩
          exact hxy (h1.symm.trans h2)
        rw [hfilt, Finset.sum_empty]
        simp [hxy]
    · have hfilt : Finset.univ.filter
          (fun γ : Fin 1 → W => γ 0 = x ∧ γ (Fin.last 0) = y ∧ γ 0 = z) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro γ hγ
        rcases (Finset.mem_filter.mp hγ).2 with ⟨h1, _, h3⟩
        exact hxz (h1.symm.trans h3)
      rw [hfilt, Finset.sum_empty]
      simp [hxz]
  | n + 1, s, x, y, z => by
    refine Fin.cases ?_ ?_ s
    · simp only [Fin.val_zero, Nat.sub_zero]
      by_cases hxz : x = z
      · subst hxz
        have hfilt : Finset.univ.filter
            (fun γ : Fin (n + 2) → W => γ 0 = x ∧ γ (Fin.last (n + 1)) = y ∧ γ 0 = x) =
            Finset.univ.filter (fun γ : Fin (n + 2) → W => γ 0 = x ∧ γ (Fin.last (n + 1)) = y) := by
          ext γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [hfilt, seqProb_sum_endpoints L (n + 1) x y]
        simp [markovPow]
      · have hfilt : Finset.univ.filter
            (fun γ : Fin (n + 2) → W => γ 0 = x ∧ γ (Fin.last (n + 1)) = y ∧ γ 0 = z) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro γ hγ
          rcases (Finset.mem_filter.mp hγ).2 with ⟨h1, _, h3⟩
          exact hxz (h1.symm.trans h3)
        rw [hfilt, Finset.sum_empty]
        simp [markovPow, hxz]
    · intro s'
      let F : Finset (Fin (n + 1) → W) :=
        Finset.univ.filter (fun f : Fin (n + 1) → W => f (Fin.last n) = y ∧ f s' = z)
      have hbij :
          ∑ γ ∈ Finset.univ.filter (fun γ : Fin (n + 2) → W =>
              γ 0 = x ∧ γ (Fin.last (n + 1)) = y ∧ γ s'.succ = z),
            seqProb L (n + 1) γ =
          ∑ f ∈ F, L x (f 0) * seqProb L n f := by
        refine Finset.sum_bij (fun γ _ => fun i : Fin (n + 1) => γ i.succ) ?_ ?_ ?_ ?_
        · intro γ hγ
          rcases (Finset.mem_filter.mp hγ).2 with ⟨_, h2, h3⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h3⟩
        · intro γ₁ hγ₁ γ₂ hγ₂ hEq
          ext i
          refine Fin.cases ?_ (fun j => congrFun hEq j) i
          exact ((Finset.mem_filter.mp hγ₁).2.1).trans ((Finset.mem_filter.mp hγ₂).2.1).symm
        · intro f hf
          rcases (Finset.mem_filter.mp hf).2 with ⟨h2, h3⟩
          refine ⟨Fin.cons x f, ?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, h2, h3⟩
          · ext i; rfl
        · intro γ hγ
          have hcons : γ = Fin.cons x (fun i : Fin (n + 1) => γ i.succ) := by
            ext i
            refine Fin.cases ?_ (fun _ => rfl) i
            exact (Finset.mem_filter.mp hγ).2.1
          conv_lhs => rw [hcons]
          exact seqProb_cons L n x _
      rw [hbij]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := F) (t := Finset.univ)
        (g := fun f : Fin (n + 1) → W => f 0) (fun _ _ => Finset.mem_univ _)
        (f := fun f => L x (f 0) * seqProb L n f)
      rw [← hfib]
      simp only [Fin.val_succ, Nat.succ_sub_succ_eq_sub, markovPow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hfilt : F.filter (fun f => f 0 = w) =
          Finset.univ.filter (fun f : Fin (n + 1) → W => f 0 = w ∧ f (Fin.last n) = y ∧ f s' = z) := by
        ext f
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      rw [hfilt]
      calc ∑ f ∈ Finset.univ.filter
              (fun f : Fin (n + 1) → W => f 0 = w ∧ f (Fin.last n) = y ∧ f s' = z),
              L x (f 0) * seqProb L n f
          = ∑ f ∈ Finset.univ.filter
              (fun f : Fin (n + 1) → W => f 0 = w ∧ f (Fin.last n) = y ∧ f s' = z),
              L x w * seqProb L n f :=
            Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2.1]
        _ = L x w * ∑ f ∈ Finset.univ.filter
              (fun f : Fin (n + 1) → W => f 0 = w ∧ f (Fin.last n) = y ∧ f s' = z),
              seqProb L n f := (Finset.mul_sum _ _ _).symm
        _ = L x w * (markovPow L s'.1 w z * markovPow L (n - s'.1) z y) := by
            rw [seqProb_sum_mid L n s' w y z]
        _ = L x w * markovPow L s'.1 w z * markovPow L (n - s'.1) z y := by ring

/-- Extract a genuine graph walk from a positive-probability lazy simple random walk sequence,
staying inside `Finset.univ.image γ`. -/
lemma walk_of_lazy_seqProb_pos (G : SimpleGraph W) [DecidableRel G.Adj] :
    ∀ (n : ℕ) (γ : Fin (n + 1) → W),
      0 < seqProb (lazyKernel (Spec.rwStep G)) n γ →
      ∃ p : G.Walk (γ 0) (γ (Fin.last n)),
        p.IsPath ∧ ∀ v ∈ p.support, v ∈ Finset.univ.image γ := by
  intro n γ hpos
  have hstep : ∀ t : Fin n, γ t.castSucc = γ t.succ ∨ G.Adj (γ t.castSucc) (γ t.succ) := by
    intro t
    have hlt : 0 < lazyKernel (Spec.rwStep G) (γ t.castSucc) (γ t.succ) := by
      by_contra hle
      push Not at hle
      have h0 : lazyKernel (Spec.rwStep G) (γ t.castSucc) (γ t.succ) = 0 :=
        le_antisymm hle (lazyKernel_nonneg _ (fun x y => l71_rwStep_nonneg G x y) _ _)
      have hprod0 : seqProb (lazyKernel (Spec.rwStep G)) n γ = 0 := by
        unfold seqProb
        exact Finset.prod_eq_zero (Finset.mem_univ t) h0
      linarith
    by_contra hnot
    push Not at hnot
    have h0 : lazyKernel (Spec.rwStep G) (γ t.castSucc) (γ t.succ) = 0 := by
      simp [lazyKernel, Spec.rwStep, hnot.1, hnot.2]
    linarith
  have hbuild : ∀ (k : ℕ) (γ' : Fin (k + 1) → W),
      (∀ t : Fin k, γ' t.castSucc = γ' t.succ ∨ G.Adj (γ' t.castSucc) (γ' t.succ)) →
      ∃ w : G.Walk (γ' 0) (γ' (Fin.last k)), ∀ v ∈ w.support, v ∈ Finset.univ.image γ' := by
    intro k
    induction k with
    | zero =>
      intro γ' _
      refine ⟨SimpleGraph.Walk.nil, fun v hv => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
      subst hv
      exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
    | succ k ih =>
      intro γ' hst
      let γ_tail : Fin (k + 1) → W := fun i => γ' i.succ
      have hst_tail : ∀ t : Fin k,
          γ_tail t.castSucc = γ_tail t.succ ∨ G.Adj (γ_tail t.castSucc) (γ_tail t.succ) :=
        fun t => hst t.succ
      obtain ⟨w_tail, hw_tail⟩ := ih γ_tail hst_tail
      have himg_sub : ∀ v ∈ Finset.univ.image γ_tail, v ∈ Finset.univ.image γ' := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
        exact Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, rfl⟩
      rcases hst 0 with heq | hadj
      · refine ⟨w_tail.copy heq.symm rfl, fun v hv => ?_⟩
        have hsupp : (w_tail.copy heq.symm rfl).support = w_tail.support :=
          SimpleGraph.Walk.support_copy w_tail heq.symm rfl
        exact himg_sub v (hw_tail v (Eq.mp (congrArg (v ∈ ·) hsupp) hv))
      · refine ⟨SimpleGraph.Walk.cons hadj w_tail, fun v hv => ?_⟩
        have hsupp : (SimpleGraph.Walk.cons hadj w_tail).support = γ' 0 :: w_tail.support :=
          SimpleGraph.Walk.support_cons hadj w_tail
        rcases List.mem_cons.mp (Eq.mp (congrArg (v ∈ ·) hsupp) hv) with rfl | hvt
        · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
        · exact himg_sub v (hw_tail v hvt)
  obtain ⟨w, hw⟩ := hbuild n γ hstep
  exact ⟨w.toPath, w.toPath.isPath, fun v hv => hw v (w.support_bypass_subset_support hv)⟩

/-- Wire `ConditionP G C_P T` + bounded degree ratio `≤ 24` into `lazy_mixing_of_poincare`
to obtain two-sided mixing `(1/2) π y ≤ L^j(x, y) ≤ (3/2) π y` for all `j ≥ ⌈8 C_P T^3⌉`. -/
theorem lazy_mixing_of_conditionP [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj]
    {C_P T d_min d_max : ℝ}
    (hCP_ge : 1 ≤ C_P) (hT_ge : 4 ≤ T)
    (hd_min_pos : 0 < d_min) (hratio : d_max ≤ 24 * d_min)
    (hcard : (Fintype.card W : ℝ) ≤ Real.exp T)
    (hdeg : ∀ x : W, d_min ≤ (G.degree x : ℝ) ∧ (G.degree x : ℝ) ≤ d_max)
    (hCP : ConditionP G C_P T) :
    let Q := Spec.rwStep G
    let Z_deg : ℝ := ∑ x : W, (G.degree x : ℝ)
    let π : W → ℝ := fun x => (G.degree x : ℝ) / Z_deg
    let L := lazyKernel Q
    let τ : ℕ := Nat.ceil (8 * C_P * T ^ 3)
    0 < Z_deg ∧
    (∀ x : W, 0 < π x) ∧
    (∀ x y : W, π x * L x y = π y * L y x) ∧
    (∀ j : ℕ, τ ≤ j → ∀ x y : W,
      (1 / 2 : ℝ) * π y ≤ markovPow L j x y ∧ markovPow L j x y ≤ (3 / 2 : ℝ) * π y) := by
  intro Q Z_deg π L τ
  have hdeg_pos : ∀ x : W, 0 < G.degree x := by
    intro x
    have h : (0 : ℝ) < (G.degree x : ℝ) := lt_of_lt_of_le hd_min_pos (hdeg x).1
    exact_mod_cast h
  have hZ_pos : 0 < Z_deg :=
    Finset.sum_pos (fun x _ => lt_of_lt_of_le hd_min_pos (hdeg x).1) Finset.univ_nonempty
  have hπ_pos : ∀ x : W, 0 < π x := fun x =>
    div_pos (lt_of_lt_of_le hd_min_pos (hdeg x).1) hZ_pos
  have hπ_sum : ∑ x : W, π x = 1 := by
    dsimp only [π]
    rw [← Finset.sum_div, div_self hZ_pos.ne']
  have hQ_nonneg : ∀ x y : W, 0 ≤ Q x y := fun x y => l71_rwStep_nonneg G x y
  have hQ_row : ∀ x : W, ∑ y : W, Q x y = 1 := fun x => rwStep_sum_eq_one G (hdeg_pos x)
  have hQ_rev : ∀ x y : W, π x * Q x y = π y * Q y x := by
    intro x y
    dsimp only [π, Q]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, rwStep_symm G x y]
  have hπ_stat : ∀ y : W, ∑ x : W, π x * Q x y = π y := by
    intro y
    simp_rw [hQ_rev _ y, ← Finset.mul_sum, hQ_row y, mul_one]
  have hL_rev : ∀ x y : W, π x * L x y = π y * L y x := by
    intro x y
    dsimp only [L, lazyKernel]
    by_cases hxy : x = y
    · subst hxy; rfl
    · have hyx : y ≠ x := Ne.symm hxy
      simp only [hxy, hyx, ↓reduceIte, zero_add]
      have h := hQ_rev x y
      linarith
  let c_gap : ℝ := 1 / (2 * C_P * T ^ 2)
  have hc_pos : 0 < c_gap := by dsimp only [c_gap]; positivity
  have hc_le : c_gap ≤ 2 := by
    dsimp only [c_gap]
    rw [div_le_iff₀ (by positivity)]
    have hT2 : (16 : ℝ) ≤ T ^ 2 := by nlinarith
    nlinarith
  have hpoinc : ∀ g : W → ℝ, (∑ x : W, π x * g x = 0) →
      c_gap * (∑ x : W, π x * (g x) ^ 2) ≤
        (1 / 4 : ℝ) * ∑ x : W, ∑ y : W, π x * Q x y * (g x - g y) ^ 2 := by
    intro g hg_mean
    have hdeg_mean : ∑ x : W, (G.degree x : ℝ) * g x = 0 := by
      have h1 : (∑ x : W, (G.degree x : ℝ) * g x) / Z_deg = 0 := by
        rw [Finset.sum_div]
        simpa only [π, div_mul_eq_mul_div] using hg_mean
      exact (div_eq_zero_iff.mp h1).resolve_right hZ_pos.ne'
    obtain ⟨a, ha⟩ := hCP g
    have hnorm_ge : ∑ x : W, (G.degree x : ℝ) * (g x) ^ 2 ≤ degNormSq G (fun x => g x - a) := by
      rw [degNormSq_eq_sum_sq]
      have hexp : ∑ x : W, (G.degree x : ℝ) * (g x - a) ^ 2 =
          (∑ x : W, (G.degree x : ℝ) * (g x) ^ 2) -
            2 * a * (∑ x : W, (G.degree x : ℝ) * g x) + a ^ 2 * Z_deg := by
        dsimp only [Z_deg]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hexp, hdeg_mean, mul_zero, sub_zero]
      have hnn : 0 ≤ a ^ 2 * Z_deg := mul_nonneg (sq_nonneg a) hZ_pos.le
      linarith
    have hdir_eq : ∑ x : W, ∑ y : W, π x * Q x y * (g x - g y) ^ 2 =
        (2 / Z_deg) * dirichletEnergy G g := by
      unfold dirichletEnergy localDirichlet
      have hinner : ∀ x : W, ∑ y : W, π x * Q x y * (g x - g y) ^ 2 =
          (1 / Z_deg) * ∑ y ∈ G.neighborFinset x, (g x - g y) ^ 2 := by
        intro x
        have hdx : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hdeg_pos x))
        have hpt : ∀ y : W, π x * Q x y * (g x - g y) ^ 2 =
            if y ∈ G.neighborFinset x then (1 / Z_deg) * (g x - g y) ^ 2 else 0 := by
          intro y
          dsimp only [π, Q, Spec.rwStep]
          by_cases hadj : G.Adj x y
          · have hmem : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x y).mpr hadj
            simp only [hadj, hmem, ↓reduceIte]
            field_simp [hdx, hZ_pos.ne']
          · have hmem : y ∉ G.neighborFinset x := by simpa [SimpleGraph.mem_neighborFinset] using hadj
            simp only [hadj, hmem, ↓reduceIte, mul_zero, zero_mul]
        simp_rw [hpt, ← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun y => y ∈ G.neighborFinset x) = G.neighborFinset x := by
          ext y; simp
        rw [hfilt, ← Finset.mul_sum]
      simp_rw [hinner, ← Finset.mul_sum]
      ring
    have hlhs_eq : ∑ x : W, π x * (g x) ^ 2 = (∑ x : W, (G.degree x : ℝ) * (g x) ^ 2) / Z_deg := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => by dsimp only [π]; ring
    rw [hlhs_eq, hdir_eq]
    have hbound : ∑ x : W, (G.degree x : ℝ) * (g x) ^ 2 ≤ C_P * T ^ 2 * dirichletEnergy G g :=
      hnorm_ge.trans ha
    dsimp only [c_gap]
    have hden_pos : 0 < 2 * C_P * T ^ 2 * Z_deg := by positivity
    have hrew_l : 1 / (2 * C_P * T ^ 2) * ((∑ x : W, (G.degree x : ℝ) * (g x) ^ 2) / Z_deg) =
        (∑ x : W, (G.degree x : ℝ) * (g x) ^ 2) / (2 * C_P * T ^ 2 * Z_deg) := by ring
    have hrew_r : (1 / 4 : ℝ) * ((2 / Z_deg) * dirichletEnergy G g) =
        (C_P * T ^ 2 * dirichletEnergy G g) / (2 * C_P * T ^ 2 * Z_deg) := by
      have hCP0 : C_P ≠ 0 := by linarith
      have hT0 : T ≠ 0 := by linarith
      field_simp [hCP0, hT0, hZ_pos.ne']
      ring
    rw [hrew_l, hrew_r]
    exact div_le_div_of_nonneg_right hbound hden_pos.le
  -- Lower bound `π x ≥ (1 / 24) * exp(-T)` and verify mixing threshold for `j ≥ τ`
  have hd_max_nn : 0 ≤ d_max :=
    le_trans hd_min_pos.le (le_trans (hdeg (Classical.arbitrary W)).1 (hdeg (Classical.arbitrary W)).2)
  have hZ_le : Z_deg ≤ Real.exp T * d_max := by
    calc Z_deg ≤ ∑ _x : W, d_max := Finset.sum_le_sum fun x _ => (hdeg x).2
      _ = (Fintype.card W : ℝ) * d_max := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Real.exp T * d_max := mul_le_mul_of_nonneg_right hcard hd_max_nn
  have hπ_ge : ∀ x : W, (1 / 24 : ℝ) * Real.exp (-T) ≤ π x := by
    intro x
    dsimp only [π]
    rw [Real.exp_neg, le_div_iff₀ hZ_pos]
    have h1 : (1 / 24 : ℝ) * (Real.exp T)⁻¹ * Z_deg ≤ (1 / 24 : ℝ) * (Real.exp T)⁻¹ * (Real.exp T * d_max) :=
      mul_le_mul_of_nonneg_left hZ_le (by positivity)
    have h2 : (1 / 24 : ℝ) * (Real.exp T)⁻¹ * (Real.exp T * d_max) = d_max / 24 := by
      have hexp : Real.exp T ≠ 0 := (Real.exp_pos T).ne'
      field_simp [hexp]
    have h3 : d_max / 24 ≤ d_min := by linarith
    exact h1.trans (h2.le.trans (h3.trans (hdeg x).1))
  have hmix : ∀ j : ℕ, τ ≤ j → ∀ x y : W,
      (1 / 2 : ℝ) * π y ≤ markovPow L j x y ∧ markovPow L j x y ≤ (3 / 2 : ℝ) * π y := by
    intro j hj x y
    refine lazy_mixing_of_poincare Q π c_gap hc_le hQ_nonneg hQ_row hπ_pos hπ_sum hπ_stat hpoinc j x y ?_
    have hj_ge : 8 * C_P * T ^ 3 ≤ (j : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hj)
    have hexp_lhs : -(c_gap / 2) * (j : ℝ) ≤ -(2 * T) := by
      dsimp only [c_gap]
      have hden : 0 < 4 * C_P * T ^ 2 := by positivity
      have h1 : 2 * T * (4 * C_P * T ^ 2) = 8 * C_P * T ^ 3 := by ring
      have h2 : 2 * T ≤ (j : ℝ) / (4 * C_P * T ^ 2) := by
        rw [le_div_iff₀ hden]; linarith
      have h3 : -(1 / (2 * C_P * T ^ 2) / 2) * (j : ℝ) = -((j : ℝ) / (4 * C_P * T ^ 2)) := by ring
      linarith
    have h48_le : (48 : ℝ) ≤ Real.exp 4 := by
      have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
      have hexp4 : (Real.exp 1) ^ 4 = Real.exp 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith [show (48 : ℝ) ≤ (2.7 : ℝ) ^ 4 by norm_num]
    have hsqrt_ge : (1 / 24 : ℝ) * Real.exp (-T) ≤ Real.sqrt (π x * π y) := by
      rw [Real.le_sqrt (by positivity) (mul_nonneg (hπ_pos x).le (hπ_pos y).le), sq]
      exact mul_le_mul (hπ_ge x) (hπ_ge y) (by positivity) (hπ_pos x).le
    have hfinal_exp : Real.exp (-(2 * T)) ≤ (1 / 48 : ℝ) * Real.exp (-T) := by
      have hsub : -(2 * T) ≤ -T - 4 := by linarith
      calc Real.exp (-(2 * T)) ≤ Real.exp (-T - 4) := Real.exp_le_exp.mpr hsub
        _ = (Real.exp 4)⁻¹ * Real.exp (-T) := by
            rw [sub_eq_add_neg, Real.exp_add, mul_comm, Real.exp_neg 4]
        _ ≤ (1 / 48 : ℝ) * Real.exp (-T) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            rw [one_div]
            exact inv_anti₀ (by norm_num) h48_le
    calc Real.exp (-(c_gap / 2) * (j : ℝ))
        ≤ Real.exp (-(2 * T)) := Real.exp_le_exp.mpr hexp_lhs
      _ ≤ (1 / 48 : ℝ) * Real.exp (-T) := hfinal_exp
      _ = (1 / 2 : ℝ) * ((1 / 24 : ℝ) * Real.exp (-T)) := by ring
      _ ≤ (1 / 2 : ℝ) * Real.sqrt (π x * π y) := mul_le_mul_of_nonneg_left hsqrt_ge (by norm_num)
  exact ⟨hZ_pos, hπ_pos, hL_rev, hmix⟩

/-- Step 6 visit-probability package: given `m` pairs of pairwise-disjoint leaf sets of size `M`
in `W`, the length-`3τ` lazy walk bridge distributions `bridgeProb i` satisfy:
- `∑ γ, bridgeProb i γ = 1`
- `∑ z, w i z ≤ 3 * τ + 1`
- `∑ i, w i z ≤ 72 * (3 * τ + 1) / M`. -/
theorem lazy_bridge_visit_bounds [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj]
    {m M τ : ℕ} {d_min d_max : ℝ} {π : W → ℝ}
    (hM_pos : 0 < M) (hτ_pos : 0 < τ)
    (hd_min_pos : 0 < d_min) (hratio : d_max ≤ 24 * d_min)
    (hdeg : ∀ x : W, d_min ≤ (G.degree x : ℝ) ∧ (G.degree x : ℝ) ≤ d_max)
    (hπ_def : ∀ x : W, π x = (G.degree x : ℝ) / (∑ w : W, (G.degree w : ℝ)))
    (hπ_pos : ∀ x : W, 0 < π x)
    (hL_rev : ∀ x y : W, π x * lazyKernel (Spec.rwStep G) x y = π y * lazyKernel (Spec.rwStep G) y x)
    (hmix : ∀ j : ℕ, τ ≤ j → ∀ x y : W,
      (1 / 2 : ℝ) * π y ≤ markovPow (lazyKernel (Spec.rwStep G)) j x y ∧
      markovPow (lazyKernel (Spec.rwStep G)) j x y ≤ (3 / 2 : ℝ) * π y)
    (leafL leafR : Fin m → Finset W)
    (hcardL : ∀ i : Fin m, (leafL i).card = M)
    (hcardR : ∀ i : Fin m, (leafR i).card = M)
    (hdisjL : ∀ i j : Fin m, i ≠ j → Disjoint (leafL i) (leafL j))
    (hdisjR : ∀ i j : Fin m, i ≠ j → Disjoint (leafR i) (leafR j)) :
    let L := lazyKernel (Spec.rwStep G)
    let bridgeProb : Fin m → (Fin (3 * τ + 1) → W) → ℝ := fun i γ =>
      if γ 0 ∈ leafL i ∧ γ (Fin.last (3 * τ)) ∈ leafR i then
        seqProb L (3 * τ) γ / ((M : ℝ) ^ 2 * markovPow L (3 * τ) (γ 0) (γ (Fin.last (3 * τ))))
      else 0
    let w : Fin m → W → ℝ := fun i z =>
      ∑ γ : Fin (3 * τ + 1) → W, bridgeProb i γ * (if z ∈ Finset.univ.image γ then 1 else 0)
    (∀ i γ, 0 ≤ bridgeProb i γ) ∧
    (∀ i, ∑ γ : Fin (3 * τ + 1) → W, bridgeProb i γ = 1) ∧
    (∀ i z, 0 ≤ w i z) ∧
    (∀ i, ∑ z : W, w i z ≤ (3 * τ + 1 : ℝ)) ∧
    (∀ z : W, ∑ i : Fin m, w i z ≤ 72 * ((3 * τ + 1 : ℝ) / (M : ℝ))) := by
  intro L bridgeProb w
  have hdeg_pos : ∀ x : W, 0 < G.degree x := by
    intro x
    have h : (0 : ℝ) < (G.degree x : ℝ) := lt_of_lt_of_le hd_min_pos (hdeg x).1
    exact_mod_cast h
  have hL_nonneg : ∀ x y : W, 0 ≤ L x y :=
    lazyKernel_nonneg _ (fun x y => l71_rwStep_nonneg G x y)
  have hL_row : ∀ x : W, ∑ y : W, L x y = 1 :=
    lazyKernel_row_sum _ (fun x => rwStep_sum_eq_one G (hdeg_pos x))
  have hMp_pos : ∀ x y : W, 0 < markovPow L (3 * τ) x y := fun x y =>
    lt_of_lt_of_le (by have := hπ_pos y; positivity) (hmix (3 * τ) (by omega) x y).1
  have hMr_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hbp_nonneg : ∀ i γ, 0 ≤ bridgeProb i γ := by
    intro i γ
    dsimp only [bridgeProb]
    split_ifs
    · exact div_nonneg (seqProb_nonneg hL_nonneg (3 * τ) γ) (by have := hMp_pos (γ 0) (γ (Fin.last (3 * τ))); positivity)
    · exact le_rfl
  have hbp_sum : ∀ i : Fin m, ∑ γ : Fin (3 * τ + 1) → W, bridgeProb i γ = 1 := by
    intro i
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := Finset.univ)
      (g := fun γ : Fin (3 * τ + 1) → W => (γ 0, γ (Fin.last (3 * τ))))
      (fun _ _ => Finset.mem_univ _) (f := bridgeProb i)
    rw [← hfib]
    have hpair : ∀ p : W × W,
        ∑ γ ∈ Finset.univ.filter (fun γ : Fin (3 * τ + 1) → W => (γ 0, γ (Fin.last (3 * τ))) = p),
          bridgeProb i γ =
        if p.1 ∈ leafL i ∧ p.2 ∈ leafR i then 1 / (M : ℝ) ^ 2 else 0 := by
      intro ⟨x, y⟩
      have hfilt_eq : Finset.univ.filter (fun γ : Fin (3 * τ + 1) → W => (γ 0, γ (Fin.last (3 * τ))) = (x, y)) =
          Finset.univ.filter (fun γ : Fin (3 * τ + 1) → W => γ 0 = x ∧ γ (Fin.last (3 * τ)) = y) := by
        ext γ; simp [Prod.ext_iff]
      rw [hfilt_eq]
      by_cases hxy : x ∈ leafL i ∧ y ∈ leafR i
      · simp only [hxy.1, hxy.2, and_self, ↓reduceIte]
        have hpt : ∀ γ ∈ Finset.univ.filter (fun γ : Fin (3 * τ + 1) → W => γ 0 = x ∧ γ (Fin.last (3 * τ)) = y),
            bridgeProb i γ = seqProb L (3 * τ) γ / ((M : ℝ) ^ 2 * markovPow L (3 * τ) x y) := by
          intro γ hγ
          rcases (Finset.mem_filter.mp hγ).2 with ⟨h1, h2⟩
          dsimp only [bridgeProb]
          rw [h1, h2]
          simp only [hxy.1, hxy.2, and_self, ↓reduceIte]
        rw [Finset.sum_congr rfl hpt, ← Finset.sum_div, seqProb_sum_endpoints L (3 * τ) x y]
        have hne : markovPow L (3 * τ) x y ≠ 0 := (hMp_pos x y).ne'
        field_simp [hne, hMr_pos.ne']
      · simp only [hxy, ↓reduceIte]
        refine Finset.sum_eq_zero fun γ hγ => ?_
        rcases (Finset.mem_filter.mp hγ).2 with ⟨h1, h2⟩
        dsimp only [bridgeProb]
        rw [h1, h2]
        simp only [hxy, ↓reduceIte]
    simp_rw [hpair, ← Finset.sum_filter]
    have hprod : Finset.univ.filter (fun p : W × W => p.1 ∈ leafL i ∧ p.2 ∈ leafR i) =
        leafL i ×ˢ leafR i := by
      ext ⟨x, y⟩; simp
    rw [hprod, Finset.sum_const, Finset.card_product, hcardL i, hcardR i, nsmul_eq_mul]
    push_cast
    field_simp [hMr_pos.ne']
  have hw_nonneg : ∀ i z, 0 ≤ w i z := by
    intro i z
    refine Finset.sum_nonneg fun γ _ => mul_nonneg (hbp_nonneg i γ) (by split_ifs <;> norm_num)
  have hw_sum_z : ∀ i : Fin m, ∑ z : W, w i z ≤ (3 * τ + 1 : ℝ) := by
    intro i
    dsimp only [w]
    rw [Finset.sum_comm]
    have hinner : ∀ γ : Fin (3 * τ + 1) → W,
        ∑ z : W, bridgeProb i γ * (if z ∈ Finset.univ.image γ then 1 else 0) ≤
          bridgeProb i γ * (3 * τ + 1 : ℝ) := by
      intro γ
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hbp_nonneg i γ)
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun z => z ∈ Finset.univ.image γ) = Finset.univ.image γ := by
        ext z; simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_le : (Finset.univ.image γ).card ≤ 3 * τ + 1 := by
        calc (Finset.univ.image γ).card ≤ (Finset.univ : Finset (Fin (3 * τ + 1))).card :=
              Finset.card_image_le
          _ = 3 * τ + 1 := by simp
      exact_mod_cast hcard_le
    calc ∑ γ : Fin (3 * τ + 1) → W, ∑ z : W, bridgeProb i γ * (if z ∈ Finset.univ.image γ then 1 else 0)
        ≤ ∑ γ : Fin (3 * τ + 1) → W, bridgeProb i γ * (3 * τ + 1 : ℝ) :=
          Finset.sum_le_sum fun γ _ => hinner γ
      _ = (∑ γ : Fin (3 * τ + 1) → W, bridgeProb i γ) * (3 * τ + 1 : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = (3 * τ + 1 : ℝ) := by rw [hbp_sum i, one_mul]
  -- Column sum bound for `L^k` via reversibility + degree ratio `≤ 24`
  have hcol_sum : ∀ (k : ℕ) (z : W), ∑ x : W, markovPow L k x z ≤ 24 := by
    intro k z
    have hZ_pos : 0 < ∑ u : W, (G.degree u : ℝ) :=
      Finset.sum_pos (fun u _ => lt_of_lt_of_le hd_min_pos (hdeg u).1) Finset.univ_nonempty
    have hpt : ∀ x : W, markovPow L k x z ≤ 24 * markovPow L k z x := by
      intro x
      have hrev := markovPow_reversible hL_rev k x z
      have hratio_π : π z ≤ 24 * π x := by
        rw [hπ_def z, hπ_def x, mul_div_assoc', div_le_div_iff_of_pos_right hZ_pos]
        exact (hdeg z).2.trans (hratio.trans (mul_le_mul_of_nonneg_left (hdeg x).1 (by norm_num)))
      have hmul : π x * markovPow L k x z ≤ π x * (24 * markovPow L k z x) := by
        rw [hrev]
        have h1 := mul_le_mul_of_nonneg_right hratio_π (markovPow_nonneg hL_nonneg k z x)
        linarith
      exact le_of_mul_le_mul_left hmul (hπ_pos x)
    calc ∑ x : W, markovPow L k x z
        ≤ ∑ x : W, 24 * markovPow L k z x := Finset.sum_le_sum fun x _ => hpt x
      _ = 24 * ∑ x : W, markovPow L k z x := (Finset.mul_sum _ _ _).symm
      _ = 24 := by rw [markovPow_row_sum L hL_row k z, mul_one]
  -- Visit sum over `i : Fin m` for fixed `z : W`
  have hw_sum_i : ∀ z : W, ∑ i : Fin m, w i z ≤ 72 * ((3 * τ + 1 : ℝ) / (M : ℝ)) := by
    intro z
    have hpt_w : ∀ i : Fin m, w i z ≤
        ∑ s : Fin (3 * τ + 1), ∑ x ∈ leafL i, ∑ y ∈ leafR i,
          (markovPow L s.1 x z * markovPow L (3 * τ - s.1) z y) /
            ((M : ℝ) ^ 2 * markovPow L (3 * τ) x y) := by
      intro i
      have hind_le : ∀ γ : Fin (3 * τ + 1) → W,
          (if z ∈ Finset.univ.image γ then (1 : ℝ) else 0) ≤
            ∑ s : Fin (3 * τ + 1), if γ s = z then (1 : ℝ) else 0 := by
        intro γ
        by_cases hz : z ∈ Finset.univ.image γ
        · simp only [hz, ↓reduceIte]
          rcases Finset.mem_image.mp hz with ⟨s₀, _, hs₀⟩
          have h1 : (if γ s₀ = z then (1 : ℝ) else 0) = 1 := by simp [hs₀]
          conv_lhs => rw [← h1]
          exact Finset.single_le_sum (f := fun s : Fin (3 * τ + 1) => if γ s = z then (1 : ℝ) else 0)
            (fun s _ => by split_ifs <;> norm_num) (Finset.mem_univ s₀)
        · simp only [hz, ↓reduceIte]
          exact Finset.sum_nonneg fun s _ => by split_ifs <;> norm_num
      have h1 : w i z ≤ ∑ s : Fin (3 * τ + 1),
          ∑ γ : Fin (3 * τ + 1) → W, bridgeProb i γ * (if γ s = z then (1 : ℝ) else 0) := by
        calc w i z
            ≤ ∑ γ : Fin (3 * τ + 1) → W, bridgeProb i γ *
                ∑ s : Fin (3 * τ + 1), (if γ s = z then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (hind_le γ) (hbp_nonneg i γ)
          _ = ∑ s : Fin (3 * τ + 1),
                ∑ γ : Fin (3 * τ + 1) → W, bridgeProb i γ * (if γ s = z then (1 : ℝ) else 0) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine h1.trans (Finset.sum_le_sum fun s _ => ?_)
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ) (t := Finset.univ)
        (g := fun γ : Fin (3 * τ + 1) → W => (γ 0, γ (Fin.last (3 * τ))))
        (fun _ _ => Finset.mem_univ _)
        (f := fun γ => bridgeProb i γ * (if γ s = z then (1 : ℝ) else 0))
      rw [← hfib]
      have hcell : ∀ p : W × W,
          ∑ γ ∈ Finset.univ.filter (fun γ : Fin (3 * τ + 1) → W => (γ 0, γ (Fin.last (3 * τ))) = p),
            bridgeProb i γ * (if γ s = z then (1 : ℝ) else 0) =
          if p.1 ∈ leafL i ∧ p.2 ∈ leafR i then
            (markovPow L s.1 p.1 z * markovPow L (3 * τ - s.1) z p.2) /
              ((M : ℝ) ^ 2 * markovPow L (3 * τ) p.1 p.2)
          else 0 := by
        intro ⟨x, y⟩
        have hfilt_eq : Finset.univ.filter (fun γ : Fin (3 * τ + 1) → W => (γ 0, γ (Fin.last (3 * τ))) = (x, y)) =
            Finset.univ.filter (fun γ : Fin (3 * τ + 1) → W => γ 0 = x ∧ γ (Fin.last (3 * τ)) = y) := by
          ext γ; simp [Prod.ext_iff]
        rw [hfilt_eq]
        by_cases hxy : x ∈ leafL i ∧ y ∈ leafR i
        · simp only [hxy.1, hxy.2, and_self, ↓reduceIte]
          have hpt : ∀ γ ∈ Finset.univ.filter (fun γ : Fin (3 * τ + 1) → W => γ 0 = x ∧ γ (Fin.last (3 * τ)) = y),
              bridgeProb i γ * (if γ s = z then (1 : ℝ) else 0) =
                if γ s = z then seqProb L (3 * τ) γ / ((M : ℝ) ^ 2 * markovPow L (3 * τ) x y) else 0 := by
            intro γ hγ
            rcases (Finset.mem_filter.mp hγ).2 with ⟨h1, h2⟩
            dsimp only [bridgeProb]
            rw [h1, h2]
            simp only [hxy.1, hxy.2, and_self, ↓reduceIte]
            split_ifs <;> simp
          rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
          have hfilt2 :
              (Finset.univ.filter (fun γ : Fin (3 * τ + 1) → W => γ 0 = x ∧ γ (Fin.last (3 * τ)) = y)).filter
                (fun γ => γ s = z) =
              Finset.univ.filter (fun γ : Fin (3 * τ + 1) → W =>
                γ 0 = x ∧ γ (Fin.last (3 * τ)) = y ∧ γ s = z) := by
            ext γ; simp [and_assoc]
          rw [hfilt2, ← Finset.sum_div, seqProb_sum_mid L (3 * τ) s x y z]
        · simp only [hxy, ↓reduceIte]
          refine Finset.sum_eq_zero fun γ hγ => ?_
          rcases (Finset.mem_filter.mp hγ).2 with ⟨h1, h2⟩
          dsimp only [bridgeProb]
          rw [h1, h2]
          simp only [hxy, ↓reduceIte, zero_mul]
      simp_rw [hcell, ← Finset.sum_filter]
      have hprod : Finset.univ.filter (fun p : W × W => p.1 ∈ leafL i ∧ p.2 ∈ leafR i) =
          leafL i ×ˢ leafR i := by ext ⟨x, y⟩; simp
      rw [hprod, Finset.sum_product]
    have hstep_s : ∀ s : Fin (3 * τ + 1),
        ∑ i : Fin m, ∑ x ∈ leafL i, ∑ y ∈ leafR i,
          (markovPow L s.1 x z * markovPow L (3 * τ - s.1) z y) /
            ((M : ℝ) ^ 2 * markovPow L (3 * τ) x y) ≤ 72 / (M : ℝ) := by
      intro s
      by_cases hs : s.1 ≤ 2 * τ
      · -- Prefix regime: `3 * τ - s.1 ≥ τ`, factor-3 comparison on suffix
        have hterm : ∀ x y : W,
            (markovPow L s.1 x z * markovPow L (3 * τ - s.1) z y) /
              ((M : ℝ) ^ 2 * markovPow L (3 * τ) x y) ≤
            (3 / (M : ℝ) ^ 2) * markovPow L s.1 x z := by
          intro x y
          have hratio3 : markovPow L (3 * τ - s.1) z y / markovPow L (3 * τ) x y ≤ 3 :=
            bridge_prefix_factor_three (hπ_pos y)
              (hmix (3 * τ - s.1) (by omega) z y).2 (hmix (3 * τ) (by omega) x y).1
          have hrew : (markovPow L s.1 x z * markovPow L (3 * τ - s.1) z y) /
              ((M : ℝ) ^ 2 * markovPow L (3 * τ) x y) =
              (markovPow L s.1 x z / (M : ℝ) ^ 2) *
                (markovPow L (3 * τ - s.1) z y / markovPow L (3 * τ) x y) := by ring
          rw [hrew]
          have hmul := mul_le_mul_of_nonneg_left hratio3
            (div_nonneg (markovPow_nonneg hL_nonneg s.1 x z) (sq_nonneg (M : ℝ)))
          exact hmul.trans (le_of_eq (by ring))
        have h1 : ∑ i : Fin m, ∑ x ∈ leafL i, ∑ y ∈ leafR i,
            (markovPow L s.1 x z * markovPow L (3 * τ - s.1) z y) /
              ((M : ℝ) ^ 2 * markovPow L (3 * τ) x y) ≤
            (3 / (M : ℝ)) * ∑ i : Fin m, ∑ x ∈ leafL i, markovPow L s.1 x z := by
          calc ∑ i : Fin m, ∑ x ∈ leafL i, ∑ y ∈ leafR i,
                (markovPow L s.1 x z * markovPow L (3 * τ - s.1) z y) /
                  ((M : ℝ) ^ 2 * markovPow L (3 * τ) x y)
              ≤ ∑ i : Fin m, ∑ x ∈ leafL i, ∑ _y ∈ leafR i,
                  (3 / (M : ℝ) ^ 2) * markovPow L s.1 x z :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ =>
                  Finset.sum_le_sum fun y _ => hterm x y
            _ = ∑ i : Fin m, ∑ x ∈ leafL i, (3 / (M : ℝ)) * markovPow L s.1 x z := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.sum_const, hcardR i, nsmul_eq_mul]
                field_simp [hMr_pos.ne']
            _ = (3 / (M : ℝ)) * ∑ i : Fin m, ∑ x ∈ leafL i, markovPow L s.1 x z := by
                simp_rw [← Finset.mul_sum]
        have hdisj_sum : ∑ i : Fin m, ∑ x ∈ leafL i, markovPow L s.1 x z ≤
            ∑ x : W, markovPow L s.1 x z := by
          rw [← Finset.sum_biUnion (fun i _ j _ hij => hdisjL i j hij)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun x _ _ => markovPow_nonneg hL_nonneg s.1 x z
        calc ∑ i : Fin m, ∑ x ∈ leafL i, ∑ y ∈ leafR i,
              (markovPow L s.1 x z * markovPow L (3 * τ - s.1) z y) /
                ((M : ℝ) ^ 2 * markovPow L (3 * τ) x y)
            ≤ (3 / (M : ℝ)) * ∑ i : Fin m, ∑ x ∈ leafL i, markovPow L s.1 x z := h1
          _ ≤ (3 / (M : ℝ)) * ∑ x : W, markovPow L s.1 x z :=
              mul_le_mul_of_nonneg_left hdisj_sum (by positivity)
          _ ≤ (3 / (M : ℝ)) * 24 := mul_le_mul_of_nonneg_left (hcol_sum s.1 z) (by positivity)
          _ = 72 / (M : ℝ) := by ring
      · -- Suffix regime: `s.1 > 2 * τ ≥ τ`, factor-3 comparison on initial via reversibility
        have hs_ge : τ ≤ s.1 := by omega
        have hterm : ∀ x y : W,
            (markovPow L s.1 x z * markovPow L (3 * τ - s.1) z y) /
              ((M : ℝ) ^ 2 * markovPow L (3 * τ) x y) ≤
            (3 / (M : ℝ) ^ 2) * markovPow L (3 * τ - s.1) y z := by
          intro x y
          have h1 := (hmix s.1 hs_ge x z).2
          have h2 := (hmix (3 * τ) (by omega) x y).1
          have hrev := markovPow_reversible hL_rev (3 * τ - s.1) z y
          have hden : 0 < (M : ℝ) ^ 2 * markovPow L (3 * τ) x y :=
            mul_pos (sq_pos_of_pos hMr_pos) (hMp_pos x y)
          rw [div_le_iff₀ hden]
          have hmul1 : π z * (markovPow L s.1 x z * markovPow L (3 * τ - s.1) z y) =
              markovPow L s.1 x z * (π y * markovPow L (3 * τ - s.1) y z) := by
            calc π z * (markovPow L s.1 x z * markovPow L (3 * τ - s.1) z y)
                = markovPow L s.1 x z * (π z * markovPow L (3 * τ - s.1) z y) := by ring
              _ = markovPow L s.1 x z * (π y * markovPow L (3 * τ - s.1) y z) := by rw [hrev]
          have hmul2 : markovPow L s.1 x z * (π y * markovPow L (3 * τ - s.1) y z) ≤
              ((3 / 2 : ℝ) * π z) * (π y * markovPow L (3 * τ - s.1) y z) :=
            mul_le_mul_of_nonneg_right h1 (mul_nonneg (hπ_pos y).le (markovPow_nonneg hL_nonneg _ y z))
          have hmul3 : ((3 / 2 : ℝ) * π z) * (π y * markovPow L (3 * τ - s.1) y z) ≤
              π z * ((3 / (M : ℝ) ^ 2) * markovPow L (3 * τ - s.1) y z *
                ((M : ℝ) ^ 2 * markovPow L (3 * τ) x y)) := by
            have hcancel : (3 / (M : ℝ) ^ 2) * markovPow L (3 * τ - s.1) y z *
                ((M : ℝ) ^ 2 * markovPow L (3 * τ) x y) =
                3 * markovPow L (3 * τ - s.1) y z * markovPow L (3 * τ) x y := by
              field_simp [hMr_pos.ne']
            rw [hcancel]
            have hstep := mul_le_mul_of_nonneg_left h2
              (show 0 ≤ 3 * π z * markovPow L (3 * τ - s.1) y z by
                have := hπ_pos z; have := markovPow_nonneg hL_nonneg (3 * τ - s.1) y z; positivity)
            linarith
          exact le_of_mul_le_mul_left (hmul1.le.trans (hmul2.trans hmul3)) (hπ_pos z)
        have h1 : ∑ i : Fin m, ∑ x ∈ leafL i, ∑ y ∈ leafR i,
            (markovPow L s.1 x z * markovPow L (3 * τ - s.1) z y) /
              ((M : ℝ) ^ 2 * markovPow L (3 * τ) x y) ≤
            (3 / (M : ℝ)) * ∑ i : Fin m, ∑ y ∈ leafR i, markovPow L (3 * τ - s.1) y z := by
          calc ∑ i : Fin m, ∑ x ∈ leafL i, ∑ y ∈ leafR i,
                (markovPow L s.1 x z * markovPow L (3 * τ - s.1) z y) /
                  ((M : ℝ) ^ 2 * markovPow L (3 * τ) x y)
              ≤ ∑ i : Fin m, ∑ _x ∈ leafL i, ∑ y ∈ leafR i,
                  (3 / (M : ℝ) ^ 2) * markovPow L (3 * τ - s.1) y z :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ =>
                  Finset.sum_le_sum fun y _ => hterm x y
            _ = ∑ i : Fin m, ∑ y ∈ leafR i, (3 / (M : ℝ)) * markovPow L (3 * τ - s.1) y z := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_const, hcardL i, nsmul_eq_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => ?_
                field_simp [hMr_pos.ne']
            _ = (3 / (M : ℝ)) * ∑ i : Fin m, ∑ y ∈ leafR i, markovPow L (3 * τ - s.1) y z := by
                simp_rw [← Finset.mul_sum]
        have hdisj_sum : ∑ i : Fin m, ∑ y ∈ leafR i, markovPow L (3 * τ - s.1) y z ≤
            ∑ y : W, markovPow L (3 * τ - s.1) y z := by
          rw [← Finset.sum_biUnion (fun i _ j _ hij => hdisjR i j hij)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun y _ _ => markovPow_nonneg hL_nonneg _ y z
        calc ∑ i : Fin m, ∑ x ∈ leafL i, ∑ y ∈ leafR i,
              (markovPow L s.1 x z * markovPow L (3 * τ - s.1) z y) /
                ((M : ℝ) ^ 2 * markovPow L (3 * τ) x y)
            ≤ (3 / (M : ℝ)) * ∑ i : Fin m, ∑ y ∈ leafR i, markovPow L (3 * τ - s.1) y z := h1
          _ ≤ (3 / (M : ℝ)) * ∑ y : W, markovPow L (3 * τ - s.1) y z :=
              mul_le_mul_of_nonneg_left hdisj_sum (by positivity)
          _ ≤ (3 / (M : ℝ)) * 24 := mul_le_mul_of_nonneg_left (hcol_sum (3 * τ - s.1) z) (by positivity)
          _ = 72 / (M : ℝ) := by ring
    calc ∑ i : Fin m, w i z
        ≤ ∑ i : Fin m, ∑ s : Fin (3 * τ + 1), ∑ x ∈ leafL i, ∑ y ∈ leafR i,
            (markovPow L s.1 x z * markovPow L (3 * τ - s.1) z y) /
              ((M : ℝ) ^ 2 * markovPow L (3 * τ) x y) :=
          Finset.sum_le_sum fun i _ => hpt_w i
      _ = ∑ s : Fin (3 * τ + 1), ∑ i : Fin m, ∑ x ∈ leafL i, ∑ y ∈ leafR i,
            (markovPow L s.1 x z * markovPow L (3 * τ - s.1) z y) /
              ((M : ℝ) ^ 2 * markovPow L (3 * τ) x y) := Finset.sum_comm
      _ ≤ ∑ _s : Fin (3 * τ + 1), (72 / (M : ℝ)) := Finset.sum_le_sum fun s _ => hstep_s s
      _ = 72 * ((3 * τ + 1 : ℝ) / (M : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  exact ⟨hbp_nonneg, hbp_sum, hw_nonneg, hw_sum_z, hw_sum_i⟩

end LazyWalkBridges

end Conjectures.Erdos.P585
