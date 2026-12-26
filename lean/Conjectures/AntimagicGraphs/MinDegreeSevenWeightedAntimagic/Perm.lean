import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.PermCore

/-! Realize affine residue conditions by a permutation of an interval.
Based on Lemma 2.1 and Corollary 2.2 of Deng and Yu, arXiv:2612.08507. -/
namespace WAM

namespace Perm

variable {V E : Type} [AddCommGroup E] [Module K E]

def tests (eq ne : Finset V) (y : V → K) : K :=
  (∏ v ∈ eq, (1 - (y v)^2)) * (∏ v ∈ ne, y v)

lemma tests_ne (eq ne : Finset V) (y : V → K) :
    tests eq ne y ≠ 0 ↔ (∀ v ∈ eq, y v = 0) ∧ (∀ v ∈ ne, y v ≠ 0) := by
  have hh : ∀ x : K, 1 - x^2 ≠ 0 ↔ x = 0 := by decide
  simp only [tests, mul_ne_zero_iff, Finset.prod_ne_zero_iff, hh]

lemma tests_deg (eq ne : Finset V) (L : V → E →ₗ[K] K) (w : V → K) :
    Deg (2 * eq.card + ne.card) (fun x => tests eq ne (fun v => w v + L v x)) := by
  have h1 (v : V) := Deg.affine (L v) (w v)
  have h2 (v : V) : Deg 2 (fun x => 1 - (w v + L v x)^2) := by
    simp only [pow_two]
    exact (Deg.const 2 1).sub ((h1 v).mul (h1 v))
  have hm := (Deg.prod eq _ (fun v _ => h2 v)).mul (Deg.prod ne _ (fun v _ => h1 v))
  simpa only [one_mul, tests] using hm

end Perm

open Perm in
/-- Realization of equations and nonzero conditions by permuting interval labels. -/
theorem perm_residues {ι V : Type} [Fintype ι] [Fintype V] [DecidableEq V]
    (eq ne : Finset V) (coeff : V → ι → ZMod 3) (w : V → ZMod 3) (a : ℕ) (ξ : ι → ZMod 3)
    (hs : ∑ i, ξ i = ∑ n ∈ Finset.Icc (a+1) (a+Fintype.card ι), (n : ZMod 3))
    (he : ∀ v ∈ eq, w v + ∑ i, coeff v i * ξ i = 0)
    (hn : ∀ v ∈ ne, w v + ∑ i, coeff v i * ξ i ≠ 0)
    (hc : 3 * eq.card + 2 * ne.card ≤ Fintype.card ι)
    (ht : Fintype.card ι = 3 * eq.card + 2 * ne.card → 3 ∣ Fintype.card ι →
      ∃ v ∈ eq ∪ ne, ∑ i, coeff v i ≠ 0) :
    ∃ l : ι → ℕ, Set.BijOn l Set.univ (Set.Icc (a+1) (a+Fintype.card ι)) ∧
      (∀ v ∈ eq, w v + ∑ i, coeff v i * (l i : ZMod 3) = 0) ∧
      (∀ v ∈ ne, w v + ∑ i, coeff v i * (l i : ZMod 3) ≠ 0) := by
  classical
  let T := eq ∪ ne
  let E := (↥T → K) × K
  let g : ι → E := fun i => (fun v => coeff v.1 i, 1)
  let t : E →ₗ[K] K := LinearMap.snd K _ _
  let L : V → E →ₗ[K] K := fun v =>
    if h : v ∈ T then (LinearMap.proj ⟨v, h⟩).comp (LinearMap.fst K _ _) else 0
  let P : E → K := fun x => tests eq ne (fun v => w v + L v x)
  have hL (v : V) (hv : v ∈ T) (i : ι) : L v (g i) = coeff v i := by
    simp [L, hv, g]
    rfl
  have htest (y : ι → K) :
      P (∑ i, y i • g i) = tests eq ne (fun v => w v + ∑ i, coeff v i * y i) := by
    have hrow (v : V) (hv : v ∈ T) : L v (∑ i, y i • g i) = ∑ i, coeff v i * y i := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, hL v hv, smul_eq_mul, mul_comm]
    unfold P tests
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl ?_) (Finset.prod_congr rfl ?_)
    · intro v hv
      simp only [hrow v (Finset.mem_union.mpr (Or.inl hv))]
    · intro v hv
      simp only [hrow v (Finset.mem_union.mpr (Or.inr hv))]
  have hw : ∃ x ∈ cols Finset.univ g, t x = total a (Finset.univ : Finset ι).card ∧ P x ≠ 0 := by
    refine ⟨∑ i, ξ i • g i, ?_, ?_, ?_⟩
    · exact (cols Finset.univ g).sum_mem fun i hi =>
        (cols Finset.univ g).smul_mem _ (mem_cols g hi)
    · rw [map_sum, Finset.card_univ]
      refine Eq.trans (Finset.sum_congr rfl ?_) hs
      intro i _
      rw [map_smul, show t (g i) = 1 by rfl, smul_eq_mul, mul_one]
    · rw [htest, tests_ne]
      exact ⟨he, hn⟩
  have hr : Module.finrank K (cols Finset.univ g) ≤ eq.card + ne.card + 1 := by
    have hh := (cols Finset.univ g).finrank_le
    change Module.finrank K (cols Finset.univ g) ≤ Module.finrank K ((↥T → K) × K) at hh
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Module.finrank_self] at hh
    have hT : T.card ≤ eq.card + ne.card := Finset.card_union_le eq ne
    omega
  have hfind : ∃ l, lab a Finset.univ l ∧ P (wt Finset.univ g l) ≠ 0 := by
    apply find_lab (t := t) (fun _ _ => rfl) (tests_deg eq ne L w) hw
    · rw [Finset.card_univ]
      omega
    · rw [Finset.card_univ]
      intro hbd hd hz
      obtain ⟨v, hv, hv'⟩ := ht (by omega) ((ZMod.natCast_eq_zero_iff _ 3).mp hd)
      have hsum : L v (∑ i, g i) = ∑ i, coeff v i := by
        rw [map_sum]
        exact Finset.sum_congr rfl (fun i _ => hL v hv i)
      exact hv' (hsum.symm.trans (by rw [hz, map_zero]))
  obtain ⟨l, hl, hgood⟩ := hfind
  refine ⟨l, by simpa only [lab, Finset.coe_univ, Finset.card_univ] using hl, ?_⟩
  unfold wt at hgood
  rw [htest, tests_ne] at hgood
  exact hgood

end WAM
