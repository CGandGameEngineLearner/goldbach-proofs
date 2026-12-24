import Mathlib
import Conjectures.Erdos.P585.RegularSubgraphs

/-!
# Alon-Friedland-Kalai (1984) Regular Subgraph Extractor via Chevalley-Warning & Konig Line-Coloring

This module formalizes the algebraic regular-subgraph extraction engine needed for Track E4
(CJMM Theorem 1.13) in `L-erdos-p585`:

1. **Chevalley-Warning Theorem over `ZMod p`**:
   `sum_monomial_eval_eq_zero`, `sum_mvPolynomial_eval_eq_zero`, `chevalley_warning`, and
   `chevalley_warning_exists_ne_zero`.
2. **Alon-Friedland-Kalai (1984) `p`-Divisible and `p`-Regular Subgraph Theorems**:
   `exists_nonempty_p_divisible_subgraph` and `exists_p_regular_subgraph_of_maxDeg_le`.
3. **Konig's Line-Coloring Theorem (Proper `Δ`-Edge-Coloring / Matching Partition of Bipartite Graphs)**:
   Explicit `Δ`-regular bipartite padding gadget + `konig_matching_decomposition` from
   `RegularSubgraphs.lean`, yielding `bipartite_edge_partition_matchings` (both for
   `BipartiteParts G L R` and for disjoint `Finset` parts `A, B`).
4. **AFK Near-Regular Bipartite Extractors**:
   - `afk_bipartite_regular_of_near_regular`: prime `p`-regular bipartite subgraph by taking the
     `2p - 1` largest matchings (averaging via `Finset.powersetCard` double counting) and
     applying AFK.
   - `afk_bipartite_j_regular_of_near_regular` and `afk_bipartite_j_regular_of_additive_gap`:
     arbitrary `j`-regular bipartite subgraph via Bertrand's postulate + AFK + Konig `j`-factor
     extraction.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators
open SimpleGraph

/-! ### 1. Chevalley-Warning Theorem over `ZMod p` -/

section ChevalleyWarning

/-- Over `ZMod p` (`p` prime), the sum of a monomial `∏ k, (x k)^(d k)` over all `x : κ → ZMod p`
vanishes whenever its total degree `∑ k, d k` is strictly less than `(p - 1) * |κ|`. -/
theorem sum_monomial_eval_eq_zero {p : ℕ} [Fact p.Prime]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (d : κ → ℕ)
    (hdeg : ∑ k : κ, d k < (p - 1) * Fintype.card κ) :
    (∑ x : κ → ZMod p, ∏ k : κ, (x k) ^ (d k)) = 0 := by
  have hex : ∃ k₀ : κ, d k₀ < p - 1 := by
    by_contra hno
    have hge : ∀ k : κ, p - 1 ≤ d k := fun k => not_lt.1 fun hk => hno ⟨k, hk⟩
    have hsum : (p - 1) * Fintype.card κ ≤ ∑ k : κ, d k := by
      calc
        (p - 1) * Fintype.card κ = ∑ _k : κ, (p - 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
        _ ≤ ∑ k : κ, d k := Finset.sum_le_sum fun k _ => hge k
    omega
  rcases hex with ⟨k₀, hk₀⟩
  rw [← Fintype.prod_sum (fun (k : κ) (c : ZMod p) => c ^ (d k))]
  refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
  have hlt : d k₀ < Fintype.card (ZMod p) - 1 := by
    simpa [ZMod.card p] using hk₀
  exact FiniteField.sum_pow_lt_card_sub_one (ZMod p) (d k₀) hlt

/-- Over `ZMod p` (`p` prime), the sum of `MvPolynomial.eval x Q` over all `x : κ → ZMod p`
vanishes whenever `Q.totalDegree < (p - 1) * |κ|`. -/
theorem sum_mvPolynomial_eval_eq_zero {p : ℕ} [Fact p.Prime]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (Q : MvPolynomial κ (ZMod p))
    (hdeg : Q.totalDegree < (p - 1) * Fintype.card κ) :
    (∑ x : κ → ZMod p, MvPolynomial.eval x Q) = 0 := by
  have heval : ∀ x : κ → ZMod p,
      MvPolynomial.eval x Q =
        ∑ d ∈ Q.support, Q.coeff d * ∏ k : κ, (x k) ^ (d k) := fun x =>
    MvPolynomial.eval_eq' x Q
  simp_rw [heval]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [← Finset.mul_sum]
  have hd_le : ∑ k : κ, d k ≤ Q.totalDegree := by
    have h1 : d.sum (fun _ e => e) ≤ Q.totalDegree := MvPolynomial.le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
  rw [sum_monomial_eval_eq_zero (fun k => d k) (lt_of_le_of_lt hd_le hdeg), mul_zero]

/-- **Chevalley-Warning Theorem over `ZMod p`**: if `P : ι → MvPolynomial κ (ZMod p)` satisfies
`∑ i, (P i).totalDegree < |κ|`, then `p` divides the number of common zeros in `κ → ZMod p`. -/
theorem chevalley_warning {p : ℕ} [Fact p.Prime]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (P : ι → MvPolynomial κ (ZMod p))
    (hdeg : ∑ i : ι, (P i).totalDegree < Fintype.card κ) :
    p ∣ (Finset.univ.filter (fun x : κ → ZMod p => ∀ i : ι, MvPolynomial.eval x (P i) = 0)).card := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1_pos : 0 < p - 1 := by omega
  let Q : MvPolynomial κ (ZMod p) := ∏ i : ι, (1 - (P i) ^ (p - 1))
  have hQdeg : Q.totalDegree < (p - 1) * Fintype.card κ := by
    have hprod : Q.totalDegree ≤ ∑ i : ι, (1 - (P i) ^ (p - 1)).totalDegree :=
      MvPolynomial.totalDegree_finsetProd Finset.univ (fun i => 1 - (P i) ^ (p - 1))
    have hterm : ∀ i : ι, (1 - (P i) ^ (p - 1)).totalDegree ≤ (p - 1) * (P i).totalDegree := by
      intro i
      calc
        (1 - (P i) ^ (p - 1)).totalDegree
            ≤ max (1 : MvPolynomial κ (ZMod p)).totalDegree ((P i) ^ (p - 1)).totalDegree :=
              MvPolynomial.totalDegree_sub _ _
        _ = ((P i) ^ (p - 1)).totalDegree := by
              rw [MvPolynomial.totalDegree_one, Nat.zero_max]
        _ ≤ (p - 1) * (P i).totalDegree := MvPolynomial.totalDegree_pow _ _
    have hsum_le : Q.totalDegree ≤ (p - 1) * ∑ i : ι, (P i).totalDegree := by
      calc
        Q.totalDegree ≤ ∑ i : ι, (1 - (P i) ^ (p - 1)).totalDegree := hprod
        _ ≤ ∑ i : ι, (p - 1) * (P i).totalDegree := Finset.sum_le_sum fun i _ => hterm i
        _ = (p - 1) * ∑ i : ι, (P i).totalDegree := (Finset.mul_sum _ _ _).symm
    exact lt_of_le_of_lt hsum_le (Nat.mul_lt_mul_of_pos_left hdeg hp1_pos)
  have hsumQ : (∑ x : κ → ZMod p, MvPolynomial.eval x Q) = 0 :=
    sum_mvPolynomial_eval_eq_zero Q hQdeg
  have hind : ∀ x : κ → ZMod p,
      MvPolynomial.eval x Q =
        if ∀ i : ι, MvPolynomial.eval x (P i) = 0 then (1 : ZMod p) else 0 := by
    intro x
    have hmap : MvPolynomial.eval x Q =
        ∏ i : ι, (1 - (MvPolynomial.eval x (P i)) ^ (p - 1)) := by
      simp [Q, map_prod, map_sub, map_one, map_pow]
    rw [hmap]
    split_ifs with hall
    · refine Finset.prod_eq_one fun i _ => ?_
      rw [hall i, zero_pow hp1_pos.ne', sub_zero]
    · have hex : ∃ i₀ : ι, MvPolynomial.eval x (P i₀) ≠ 0 := by
        by_contra hno
        exact hall fun i => by
          by_contra hne
          exact hno ⟨i, hne⟩
      rcases hex with ⟨i₀, hi₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [ZMod.pow_card_sub_one_eq_one hi₀, sub_self]
  have hcount :
      ((Finset.univ.filter (fun x : κ → ZMod p => ∀ i : ι, MvPolynomial.eval x (P i) = 0)).card :
          ZMod p) = 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    calc
      (∑ x : κ → ZMod p, ((if ∀ i : ι, MvPolynomial.eval x (P i) = 0 then 1 else 0 : ℕ) : ZMod p))
          = ∑ x : κ → ZMod p, MvPolynomial.eval x Q := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [hind x]
            by_cases hall : ∀ i : ι, MvPolynomial.eval x (P i) = 0 <;> simp [hall]
      _ = 0 := hsumQ
  exact (ZMod.natCast_eq_zero_iff _ p).1 hcount

/-- Chevalley-Warning existence of a nonzero common zero when `0` is a common zero. -/
theorem chevalley_warning_exists_ne_zero {p : ℕ} [Fact p.Prime]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (P : ι → MvPolynomial κ (ZMod p))
    (hdeg : ∑ i : ι, (P i).totalDegree < Fintype.card κ)
    (hzero : ∀ i : ι, MvPolynomial.eval (0 : κ → ZMod p) (P i) = 0) :
    ∃ x : κ → ZMod p, x ≠ 0 ∧ ∀ i : ι, MvPolynomial.eval x (P i) = 0 := by
  let Z : Finset (κ → ZMod p) :=
    Finset.univ.filter (fun x : κ → ZMod p => ∀ i : ι, MvPolynomial.eval x (P i) = 0)
  have hdvd : p ∣ Z.card := chevalley_warning P hdeg
  have h0mem : (0 : κ → ZMod p) ∈ Z := Finset.mem_filter.2 ⟨Finset.mem_univ _, hzero⟩
  have hpos : 0 < Z.card := Finset.card_pos.2 ⟨0, h0mem⟩
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hge2 : 2 ≤ Z.card := le_trans hp2 (Nat.le_of_dvd hpos hdvd)
  have hlt : 1 < Z.card := by omega
  rcases Finset.one_lt_card.1 hlt with ⟨x, hx, y, hy, hxy⟩
  by_cases hx0 : x = 0
  · refine ⟨y, ?_, (Finset.mem_filter.1 hy).2⟩
    intro hy0
    exact hxy (hx0.trans hy0.symm)
  · exact ⟨x, hx0, (Finset.mem_filter.1 hx).2⟩

end ChevalleyWarning

/-! ### 2. Alon-Friedland-Kalai (1984) `p`-Divisible and `p`-Regular Subgraphs -/

section AFKDivisibleAndRegular

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Alon-Friedland-Kalai (1984)**: if `p` is prime and `(p - 1) * |V| < |E(G)|`, then `G`
contains a nonempty spanning subgraph `F ≤ G` whose vertex degrees are all divisible by `p`. -/
theorem exists_nonempty_p_divisible_subgraph
    {p : ℕ} [Fact p.Prime] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hedges : (p - 1) * Fintype.card V < G.edgeFinset.card) :
    ∃ F : SimpleGraph V, ∃ (_ : DecidableRel F.Adj),
      F ≤ G ∧ F.edgeFinset.Nonempty ∧ ∀ v : V, p ∣ F.degree v := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1_pos : 0 < p - 1 := by omega
  let P : V → MvPolynomial G.edgeFinset (ZMod p) := fun v =>
    ∑ e ∈ Finset.univ.filter (fun e : G.edgeFinset => v ∈ e.1),
      (MvPolynomial.X e) ^ (p - 1)
  have hPv_deg : ∀ v : V, (P v).totalDegree ≤ p - 1 := by
    intro v
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    refine Finset.sup_le fun e _ => ?_
    rw [MvPolynomial.totalDegree_X_pow]
  have hsum_deg : ∑ v : V, (P v).totalDegree < Fintype.card G.edgeFinset := by
    calc
      ∑ v : V, (P v).totalDegree ≤ ∑ _v : V, (p - 1) :=
        Finset.sum_le_sum fun v _ => hPv_deg v
      _ = (p - 1) * Fintype.card V := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ < G.edgeFinset.card := hedges
      _ = Fintype.card G.edgeFinset := (Fintype.card_coe G.edgeFinset).symm
  have hzero : ∀ v : V, MvPolynomial.eval (0 : G.edgeFinset → ZMod p) (P v) = 0 := by
    intro v
    simp [P, map_sum, map_pow, zero_pow hp1_pos.ne']
  rcases chevalley_warning_exists_ne_zero P hsum_deg hzero with ⟨x, hx_ne, hx_root⟩
  let F : SimpleGraph V :=
    { Adj := fun u v => ∃ h : G.Adj u v, x ⟨s(u, v), G.mem_edgeFinset.2 h⟩ ≠ 0
      symm := ⟨fun u v ⟨h, hx⟩ => by
        refine ⟨h.symm, ?_⟩
        have hsub : (⟨s(v, u), G.mem_edgeFinset.2 h.symm⟩ : G.edgeFinset) =
            ⟨s(u, v), G.mem_edgeFinset.2 h⟩ := Subtype.ext Sym2.eq_swap
        rwa [hsub]⟩
      loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩ }
  refine ⟨F, inferInstance, fun _ _ ⟨h, _⟩ => h, ?_, ?_⟩
  · have hex : ∃ e : G.edgeFinset, x e ≠ 0 := by
      by_contra hno
      apply hx_ne
      funext e
      by_contra hne
      exact hno ⟨e, hne⟩
    rcases hex with ⟨⟨e, he⟩, hxe⟩
    refine ⟨e, ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.1 he
      exact SimpleGraph.mem_edgeFinset.2 ⟨huv, hxe⟩
  · intro v
    have hcard :
        F.degree v =
          (Finset.univ.filter (fun e : G.edgeFinset => v ∈ e.1 ∧ x e ≠ 0)).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      let φ : {u : V // u ∈ F.neighborFinset v} → G.edgeFinset :=
        fun u => ⟨s(v, u.1), G.mem_edgeFinset.2 ((SimpleGraph.mem_neighborFinset F v u.1).1 u.2).1⟩
      have hφ_inj : Function.Injective φ := by
        intro a b hab
        have hval : s(v, a.1) = s(v, b.1) := congrArg Subtype.val hab
        rw [Sym2.eq_iff] at hval
        rcases hval with ⟨_, hEq⟩ | ⟨h1, h2⟩
        · exact Subtype.ext hEq
        · exact Subtype.ext (h2.trans h1)
      have himg : (F.neighborFinset v).attach.image φ =
          Finset.univ.filter (fun e : G.edgeFinset => v ∈ e.1 ∧ x e ≠ 0) := by
        ext e
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
          Finset.mem_filter, Finset.mem_univ]
        constructor
        · rintro ⟨u, hu, rfl⟩
          have hu' : F.Adj v u := (SimpleGraph.mem_neighborFinset F v u).1 hu
          exact ⟨Sym2.mem_mk_left v u, hu'.2⟩
        · rintro ⟨hve, hxe⟩
          rcases e with ⟨e₀, he₀⟩
          induction e₀ using Sym2.ind with
          | _ a b =>
            have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.1 he₀
            rcases Sym2.mem_iff.1 hve with rfl | rfl
            · refine ⟨b, (SimpleGraph.mem_neighborFinset F v b).2 ⟨hab, hxe⟩, ?_⟩
              exact Subtype.ext rfl
            · have hxe' : x ⟨s(v, a), G.mem_edgeFinset.2 hab.symm⟩ ≠ 0 := by
                have hsub : (⟨s(v, a), G.mem_edgeFinset.2 hab.symm⟩ : G.edgeFinset) =
                    ⟨s(a, v), he₀⟩ := Subtype.ext Sym2.eq_swap
                rwa [hsub]
              refine ⟨a, (SimpleGraph.mem_neighborFinset F v a).2 ⟨hab.symm, hxe'⟩, ?_⟩
              exact Subtype.ext Sym2.eq_swap
      rw [← himg, Finset.card_image_of_injective _ hφ_inj, Finset.card_attach]
    have hcast : (F.degree v : ZMod p) = 0 := by
      rw [hcard]
      have hroot := hx_root v
      simp only [P, map_sum, map_pow, MvPolynomial.eval_X] at hroot
      have hterm :
          (∑ e ∈ Finset.univ.filter (fun e : G.edgeFinset => v ∈ e.1), (x e) ^ (p - 1)) =
            ((Finset.univ.filter (fun e : G.edgeFinset => v ∈ e.1 ∧ x e ≠ 0)).card : ZMod p) := by
        rw [Finset.card_filter, Nat.cast_sum]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset G.edgeFinset)
          (fun e : G.edgeFinset => v ∈ e.1)]
        have hright0 :
            (∑ e ∈ Finset.univ.filter (fun e : G.edgeFinset => ¬ v ∈ e.1),
              ((if v ∈ e.1 ∧ x e ≠ 0 then 1 else 0 : ℕ) : ZMod p)) = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          have hnot : ¬ v ∈ e.1 := (Finset.mem_filter.1 he).2
          simp [hnot]
        rw [hright0, add_zero]
        refine Finset.sum_congr rfl fun e he => ?_
        have hve : v ∈ e.1 := (Finset.mem_filter.1 he).2
        by_cases hxe : x e = 0
        · simp [hve, hxe, zero_pow hp1_pos.ne']
        · simp [hve, hxe, ZMod.pow_card_sub_one_eq_one hxe]
      rw [← hterm]
      exact hroot
    exact (ZMod.natCast_eq_zero_iff (F.degree v) p).1 hcast

/-- **Alon-Friedland-Kalai (1984) Theorem 2**: if `p` is prime, `(p - 1) * |V| < |E(G)|`, and
`∀ v, G.degree v ≤ 2 * p - 1`, then `G` contains a nonempty `p`-regular subgraph `F ≤ G`
supported on a nonempty vertex set `S : Finset V` (with `∀ v ∈ S, F.degree v = p`,
`∀ v ∉ S, F.degree v = 0`, and `(F.induce S).IsRegularOfDegree p`). -/
theorem exists_p_regular_subgraph_of_maxDeg_le
    {p : ℕ} [Fact p.Prime] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hedges : (p - 1) * Fintype.card V < G.edgeFinset.card)
    (hmax : ∀ v : V, G.degree v ≤ 2 * p - 1) :
    ∃ (S : Finset V) (F : SimpleGraph V) (_ : DecidableRel F.Adj),
      S.Nonempty ∧
      F ≤ G ∧
      (∀ u v : V, F.Adj u v → u ∈ S ∧ v ∈ S) ∧
      (∀ v ∈ S, F.degree v = p) ∧
      (∀ v ∉ S, F.degree v = 0) ∧
      (F.induce (S : Set V)).IsRegularOfDegree p := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases exists_nonempty_p_divisible_subgraph (p := p) G hedges with
    ⟨F, instF, hFle, hFne, hFdvd⟩
  have hdeg_dich : ∀ v : V, F.degree v = 0 ∨ F.degree v = p := by
    intro v
    have hle : F.degree v ≤ 2 * p - 1 := le_trans (SimpleGraph.degree_le_of_le hFle) (hmax v)
    rcases hFdvd v with ⟨k, hk⟩
    have hk_lt : k < 2 := by
      by_contra h2
      have h2k : 2 ≤ k := not_lt.1 h2
      have hmul : 2 * p ≤ p * k := by nlinarith
      omega
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · left; omega
    · right; omega
  let S : Finset V := Finset.univ.filter (fun v : V => F.degree v = p)
  have hSne : S.Nonempty := by
    rcases hFne with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : F.Adj u v := SimpleGraph.mem_edgeFinset.1 he
      have hpos : 0 < F.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.2 ⟨v, (SimpleGraph.mem_neighborFinset F u v).2 huv⟩
      have hup : F.degree u = p := (hdeg_dich u).resolve_left hpos.ne'
      exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hup⟩⟩
  have hS_adj : ∀ u v : V, F.Adj u v → u ∈ S ∧ v ∈ S := by
    intro u v huv
    have hu_pos : 0 < F.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.2 ⟨v, (SimpleGraph.mem_neighborFinset F u v).2 huv⟩
    have hv_pos : 0 < F.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.2 ⟨u, (SimpleGraph.mem_neighborFinset F v u).2 huv.symm⟩
    exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (hdeg_dich u).resolve_left hu_pos.ne'⟩,
           Finset.mem_filter.2 ⟨Finset.mem_univ _, (hdeg_dich v).resolve_left hv_pos.ne'⟩⟩
  refine ⟨S, F, instF, hSne, hFle, hS_adj, ?_, ?_, ?_⟩
  · intro v hv
    exact (Finset.mem_filter.1 hv).2
  · intro v hv
    have hnep : F.degree v ≠ p := fun h => hv (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    exact (hdeg_dich v).resolve_right hnep
  · rintro ⟨v, hv⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have himg : ((F.induce (S : Set V)).neighborFinset ⟨v, hv⟩).image Subtype.val =
        F.neighborFinset v := by
      ext u
      simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Subtype.exists]
      constructor
      · rintro ⟨w, _, hvw, rfl⟩
        exact hvw
      · intro hvu
        exact ⟨u, (hS_adj v u hvu).2, hvu, rfl⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
      SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.mem_filter.1 hv).2

end AFKDivisibleAndRegular

/-! ### 3. Konig Line-Coloring (Matching Partition of Bipartite Graphs of Max Degree `≤ Δ`) -/

section KonigLineColoring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A set of edges `M : Finset (Sym2 V)` is a matching if no two distinct edges share a vertex. -/
def IsEdgeMatching (M : Finset (Sym2 V)) : Prop :=
  ∀ v : V, (M.filter (fun e : Sym2 V => v ∈ e)).card ≤ 1

/-- Vertex type for the explicit `Δ`-regular bipartite padding gadget:
two opposite-oriented copies of `V` plus a modified `K_{Δ, Δ}` gadget per vertex of `V`. -/
private abbrev PadV (V : Type*) (Δ : ℕ) : Type _ :=
  (V ⊕ V) ⊕ ((V × Fin Δ) ⊕ (V × Fin Δ))

private abbrev padC1 {Δ : ℕ} (x : V) : PadV V Δ := Sum.inl (Sum.inl x)
private abbrev padC2 {Δ : ℕ} (x : V) : PadV V Δ := Sum.inl (Sum.inr x)
private abbrev padGL {Δ : ℕ} (x : V) (i : Fin Δ) : PadV V Δ := Sum.inr (Sum.inl (x, i))
private abbrev padGR {Δ : ℕ} (x : V) (j : Fin Δ) : PadV V Δ := Sum.inr (Sum.inr (x, j))

/-- Adjacency relation of the `Δ`-regular bipartite padding graph of `G`. -/
private def padAdj (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Set V) [DecidablePred (· ∈ L)] (Δ : ℕ) : PadV V Δ → PadV V Δ → Prop
  | Sum.inl (Sum.inl u), Sum.inl (Sum.inl v) => G.Adj u v
  | Sum.inl (Sum.inr u), Sum.inl (Sum.inr v) => G.Adj u v
  | Sum.inr (Sum.inl (x, i)), Sum.inr (Sum.inr (y, j)) =>
      x = y ∧ ¬ (i = j ∧ i.1 < Δ - G.degree x)
  | Sum.inr (Sum.inr (y, j)), Sum.inr (Sum.inl (x, i)) =>
      x = y ∧ ¬ (i = j ∧ i.1 < Δ - G.degree x)
  | Sum.inl (Sum.inl x), Sum.inr (Sum.inr (y, j)) =>
      x = y ∧ x ∈ L ∧ j.1 < Δ - G.degree x
  | Sum.inr (Sum.inr (y, j)), Sum.inl (Sum.inl x) =>
      x = y ∧ x ∈ L ∧ j.1 < Δ - G.degree x
  | Sum.inl (Sum.inr x), Sum.inr (Sum.inr (y, j)) =>
      x = y ∧ x ∉ L ∧ j.1 < Δ - G.degree x
  | Sum.inr (Sum.inr (y, j)), Sum.inl (Sum.inr x) =>
      x = y ∧ x ∉ L ∧ j.1 < Δ - G.degree x
  | Sum.inl (Sum.inl x), Sum.inr (Sum.inl (y, i)) =>
      x = y ∧ x ∉ L ∧ i.1 < Δ - G.degree x
  | Sum.inr (Sum.inl (y, i)), Sum.inl (Sum.inl x) =>
      x = y ∧ x ∉ L ∧ i.1 < Δ - G.degree x
  | Sum.inl (Sum.inr x), Sum.inr (Sum.inl (y, i)) =>
      x = y ∧ x ∈ L ∧ i.1 < Δ - G.degree x
  | Sum.inr (Sum.inl (y, i)), Sum.inl (Sum.inr x) =>
      x = y ∧ x ∈ L ∧ i.1 < Δ - G.degree x
  | _, _ => False

private def padGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Set V) [DecidablePred (· ∈ L)] (Δ : ℕ) : SimpleGraph (PadV V Δ) where
  Adj := padAdj G L Δ
  symm := ⟨fun u v h => by
    rcases u with (u | u) | (⟨x, i⟩ | ⟨x, i⟩) <;>
    rcases v with (v | v) | (⟨y, j⟩ | ⟨y, j⟩) <;>
    simp only [padAdj] at h ⊢
    all_goals first | exact h.symm | exact h⟩
  loopless := ⟨fun u h => by
    rcases u with (u | u) | (⟨x, i⟩ | ⟨x, i⟩) <;>
    simp only [padAdj] at h
    all_goals exact G.loopless.irrefl u h⟩

private def padL (L : Set V) (Δ : ℕ) : Set (PadV V Δ) :=
  {w : PadV V Δ | match w with
    | Sum.inl (Sum.inl x) => x ∈ L
    | Sum.inl (Sum.inr x) => x ∉ L
    | Sum.inr (Sum.inl _) => True
    | Sum.inr (Sum.inr _) => False}

private def padR (L : Set V) (Δ : ℕ) : Set (PadV V Δ) :=
  {w : PadV V Δ | match w with
    | Sum.inl (Sum.inl x) => x ∉ L
    | Sum.inl (Sum.inr x) => x ∈ L
    | Sum.inr (Sum.inl _) => False
    | Sum.inr (Sum.inr _) => True}

omit [DecidableEq V] in
private lemma padGraph_bipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)]
    (hbip : BipartiteParts G L R) (Δ : ℕ) :
    BipartiteParts (padGraph G L Δ) (padL L Δ) (padR L Δ) where
  disjoint := by
    rw [Set.disjoint_left]
    intro w hwL hwR
    rcases w with (x | x) | (⟨x, i⟩ | ⟨x, i⟩) <;>
    simp [padL, padR] at hwL hwR
    · exact hwR hwL
    · exact hwL hwR
  cover := by
    ext w
    rcases w with (x | x) | (⟨x, i⟩ | ⟨x, i⟩) <;>
    simp [padL, padR] <;> tauto
  edges_between := by
    intro u v huv
    rcases u with (u | u) | (⟨x, i⟩ | ⟨x, i⟩) <;>
    rcases v with (v | v) | (⟨y, j⟩ | ⟨y, j⟩) <;>
    simp only [padGraph, padAdj] at huv
    · rcases hbip.edges_between huv with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
      · exact Or.inl ⟨huL, hbip.not_mem_left_of_mem_right hvR⟩
      · exact Or.inr ⟨hbip.not_mem_left_of_mem_right huR, hvL⟩
    · exact Or.inr ⟨huv.2.1, trivial⟩
    · exact Or.inl ⟨huv.2.1, trivial⟩
    · rcases hbip.edges_between huv with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
      · exact Or.inr ⟨huL, hbip.not_mem_left_of_mem_right hvR⟩
      · exact Or.inl ⟨hbip.not_mem_left_of_mem_right huR, hvL⟩
    · exact Or.inr ⟨huv.2.1, trivial⟩
    · exact Or.inl ⟨huv.2.1, trivial⟩
    · exact Or.inl ⟨trivial, huv.2.1⟩
    · exact Or.inl ⟨trivial, huv.2.1⟩
    · exact Or.inl ⟨trivial, trivial⟩
    · exact Or.inr ⟨trivial, huv.2.1⟩
    · exact Or.inr ⟨trivial, huv.2.1⟩
    · exact Or.inr ⟨trivial, trivial⟩

private lemma card_fin_lt (Δ k : ℕ) (hk : k ≤ Δ) :
    (Finset.univ.filter (fun i : Fin Δ => i.1 < k)).card = k := by
  have himg :
      (Finset.range k).attach.image
        (fun a => (⟨a.1, lt_of_lt_of_le (Finset.mem_range.1 a.2) hk⟩ : Fin Δ)) =
        Finset.univ.filter (fun i : Fin Δ => i.1 < k) := by
    ext i
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact Finset.mem_range.1 ha
    · intro hi
      exact ⟨i.1, Finset.mem_range.2 hi, Fin.ext rfl⟩
  rw [← himg, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_range]
  · intro a b hab
    exact Subtype.ext (congrArg Fin.val hab)

private lemma padGraph_isRegular {G : SimpleGraph V} [DecidableRel G.Adj]
    (L : Set V) [DecidablePred (· ∈ L)] {Δ : ℕ} (hmax : ∀ v : V, G.degree v ≤ Δ) :
    ∃ (_ : DecidableRel (padGraph G L Δ).Adj), (padGraph G L Δ).IsRegularOfDegree Δ := by
  classical
  refine ⟨inferInstance, ?_⟩
  intro w
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases w with (x | x) | (⟨x, i⟩ | ⟨x, i⟩)
  · by_cases hxL : x ∈ L
    · let A : Finset (PadV V Δ) := (G.neighborFinset x).image padC1
      let B : Finset (PadV V Δ) :=
        (Finset.univ.filter (fun j : Fin Δ => j.1 < Δ - G.degree x)).image (padGR x)
      have hnb : (padGraph G L Δ).neighborFinset (padC1 x) = A ∪ B := by
        ext z
        rw [SimpleGraph.mem_neighborFinset]
        rcases z with (y | y) | (⟨y, j⟩ | ⟨y, j⟩) <;>
        simp [A, B, padC1, padGR, padGraph, padAdj, hxL, eq_comm]
        exact and_comm
      have hdj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro z hzA hzB
        rcases Finset.mem_image.1 hzA with ⟨_, _, rfl⟩
        rcases Finset.mem_image.1 hzB with ⟨_, _, hEq⟩
        cases hEq
      have hA : A.card = G.degree x := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inl.inj h)),
          SimpleGraph.card_neighborFinset_eq_degree]
      have hB : B.card = Δ - G.degree x := by
        rw [Finset.card_image_of_injective _ (fun a b h => by
          have := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h)); exact this.2)]
        exact card_fin_lt Δ (Δ - G.degree x) (Nat.sub_le Δ _)
      rw [hnb, Finset.card_union_of_disjoint hdj, hA, hB]
      have := hmax x
      omega
    · let A : Finset (PadV V Δ) := (G.neighborFinset x).image padC1
      let B : Finset (PadV V Δ) :=
        (Finset.univ.filter (fun j : Fin Δ => j.1 < Δ - G.degree x)).image (padGL x)
      have hnb : (padGraph G L Δ).neighborFinset (padC1 x) = A ∪ B := by
        ext z
        rw [SimpleGraph.mem_neighborFinset]
        rcases z with (y | y) | (⟨y, j⟩ | ⟨y, j⟩) <;>
        simp [A, B, padC1, padGL, padGraph, padAdj, hxL, eq_comm]
        exact and_comm
      have hdj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro z hzA hzB
        rcases Finset.mem_image.1 hzA with ⟨_, _, rfl⟩
        rcases Finset.mem_image.1 hzB with ⟨_, _, hEq⟩
        cases hEq
      have hA : A.card = G.degree x := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inl.inj h)),
          SimpleGraph.card_neighborFinset_eq_degree]
      have hB : B.card = Δ - G.degree x := by
        rw [Finset.card_image_of_injective _ (fun a b h => by
          have := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h)); exact this.2)]
        exact card_fin_lt Δ (Δ - G.degree x) (Nat.sub_le Δ _)
      rw [hnb, Finset.card_union_of_disjoint hdj, hA, hB]
      have := hmax x
      omega
  · by_cases hxL : x ∈ L
    · let A : Finset (PadV V Δ) := (G.neighborFinset x).image padC2
      let B : Finset (PadV V Δ) :=
        (Finset.univ.filter (fun j : Fin Δ => j.1 < Δ - G.degree x)).image (padGL x)
      have hnb : (padGraph G L Δ).neighborFinset (padC2 x) = A ∪ B := by
        ext z
        rw [SimpleGraph.mem_neighborFinset]
        rcases z with (y | y) | (⟨y, j⟩ | ⟨y, j⟩) <;>
        simp [A, B, padC2, padGL, padGraph, padAdj, hxL, eq_comm]
        exact and_comm
      have hdj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro z hzA hzB
        rcases Finset.mem_image.1 hzA with ⟨_, _, rfl⟩
        rcases Finset.mem_image.1 hzB with ⟨_, _, hEq⟩
        cases hEq
      have hA : A.card = G.degree x := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inl.inj h)),
          SimpleGraph.card_neighborFinset_eq_degree]
      have hB : B.card = Δ - G.degree x := by
        rw [Finset.card_image_of_injective _ (fun a b h => by
          have := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h)); exact this.2)]
        exact card_fin_lt Δ (Δ - G.degree x) (Nat.sub_le Δ _)
      rw [hnb, Finset.card_union_of_disjoint hdj, hA, hB]
      have := hmax x
      omega
    · let A : Finset (PadV V Δ) := (G.neighborFinset x).image padC2
      let B : Finset (PadV V Δ) :=
        (Finset.univ.filter (fun j : Fin Δ => j.1 < Δ - G.degree x)).image (padGR x)
      have hnb : (padGraph G L Δ).neighborFinset (padC2 x) = A ∪ B := by
        ext z
        rw [SimpleGraph.mem_neighborFinset]
        rcases z with (y | y) | (⟨y, j⟩ | ⟨y, j⟩) <;>
        simp [A, B, padC2, padGR, padGraph, padAdj, hxL, eq_comm]
        exact and_comm
      have hdj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro z hzA hzB
        rcases Finset.mem_image.1 hzA with ⟨_, _, rfl⟩
        rcases Finset.mem_image.1 hzB with ⟨_, _, hEq⟩
        cases hEq
      have hA : A.card = G.degree x := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inl.inj h)),
          SimpleGraph.card_neighborFinset_eq_degree]
      have hB : B.card = Δ - G.degree x := by
        rw [Finset.card_image_of_injective _ (fun a b h => by
          have := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h)); exact this.2)]
        exact card_fin_lt Δ (Δ - G.degree x) (Nat.sub_le Δ _)
      rw [hnb, Finset.card_union_of_disjoint hdj, hA, hB]
      have := hmax x
      omega
  · by_cases hi : i.1 < Δ - G.degree x
    · let att : PadV V Δ := if x ∈ L then padC2 x else padC1 x
      let B : Finset (PadV V Δ) := (Finset.univ.erase i).image (padGR x)
      have hnb : (padGraph G L Δ).neighborFinset (padGL x i) = insert att B := by
        ext z
        rw [SimpleGraph.mem_neighborFinset]
        rcases z with (y | y) | (⟨y, j⟩ | ⟨y, j⟩)
        · by_cases hxL : x ∈ L
          · simp [att, B, padC2, padGL, padGR, padGraph, padAdj, hxL]
            rintro rfl h; exact (h hxL).elim
          · simp [att, B, padC1, padGL, padGR, padGraph, padAdj, hxL, eq_comm]
            rintro rfl; exact ⟨hxL, hi⟩
        · by_cases hxL : x ∈ L
          · simp [att, B, padC2, padGL, padGR, padGraph, padAdj, hxL, eq_comm]
            rintro rfl; exact ⟨hxL, hi⟩
          · simp [att, B, padC1, padGL, padGR, padGraph, padAdj, hxL]
            rintro rfl h; exact (hxL h).elim
        · by_cases hxL : x ∈ L <;>
          simp [att, B, padC1, padC2, padGL, padGR, padGraph, padAdj, hxL]
        · by_cases hxL : x ∈ L <;>
          (simp [att, B, padC1, padC2, padGL, padGR, padGraph, padAdj, hxL, eq_comm];
           constructor
           · rintro ⟨rfl, h⟩
             exact ⟨fun hij => by subst hij; omega, rfl⟩
           · rintro ⟨hne, rfl⟩
             exact ⟨rfl, fun hij => (hne hij).elim⟩)
      have hnotmem : att ∉ B := by
        intro hmem
        rcases Finset.mem_image.1 hmem with ⟨_, _, hEq⟩
        by_cases hxL : x ∈ L <;> simp [att, hxL] at hEq
      have hB : B.card = Δ - 1 := by
        rw [Finset.card_image_of_injective _ (fun a b h => by
          have := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h)); exact this.2),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [hnb, Finset.card_insert_of_notMem hnotmem, hB]
      have hΔpos : 1 ≤ Δ := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
      omega
    · let B : Finset (PadV V Δ) := Finset.univ.image (padGR x)
      have hnb : (padGraph G L Δ).neighborFinset (padGL x i) = B := by
        ext z
        rw [SimpleGraph.mem_neighborFinset]
        rcases z with (y | y) | (⟨y, j⟩ | ⟨y, j⟩)
        · simp [B, padGL, padGR, padGraph, padAdj]
          rintro rfl _; omega
        · simp [B, padGL, padGR, padGraph, padAdj]
          rintro rfl _; omega
        · simp [B, padGL, padGR, padGraph, padAdj]
        · simp [B, padGL, padGR, padGraph, padAdj]
          rintro rfl rfl; omega
      rw [hnb, Finset.card_image_of_injective _ (fun a b h => by
        have := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h)); exact this.2),
        Finset.card_univ, Fintype.card_fin]
  · by_cases hi : i.1 < Δ - G.degree x
    · let att : PadV V Δ := if x ∈ L then padC1 x else padC2 x
      let B : Finset (PadV V Δ) := (Finset.univ.erase i).image (padGL x)
      have hnb : (padGraph G L Δ).neighborFinset (padGR x i) = insert att B := by
        ext z
        rw [SimpleGraph.mem_neighborFinset]
        rcases z with (y | y) | (⟨y, j⟩ | ⟨y, j⟩)
        · by_cases hxL : x ∈ L
          · simp [att, B, padC1, padGL, padGR, padGraph, padAdj, hxL, eq_comm]
            rintro rfl; exact ⟨hxL, hi⟩
          · simp [att, B, padC2, padGL, padGR, padGraph, padAdj, hxL]
            rintro rfl h; exact (hxL h).elim
        · by_cases hxL : x ∈ L
          · simp [att, B, padC1, padGL, padGR, padGraph, padAdj, hxL]
            rintro rfl h; exact (h hxL).elim
          · simp [att, B, padC2, padGL, padGR, padGraph, padAdj, hxL, eq_comm]
            rintro rfl; exact ⟨hxL, hi⟩
        · by_cases hxL : x ∈ L <;>
          (simp [att, B, padC1, padC2, padGL, padGR, padGraph, padAdj, hxL, eq_comm];
           constructor
           · rintro ⟨rfl, h⟩
             exact ⟨fun hij => by subst hij; omega, rfl⟩
           · rintro ⟨hne, rfl⟩
             exact ⟨rfl, fun hij => (hne hij).elim⟩)
        · by_cases hxL : x ∈ L <;>
          simp [att, B, padC1, padC2, padGL, padGR, padGraph, padAdj, hxL]
      have hnotmem : att ∉ B := by
        intro hmem
        rcases Finset.mem_image.1 hmem with ⟨_, _, hEq⟩
        by_cases hxL : x ∈ L <;> simp [att, hxL] at hEq
      have hB : B.card = Δ - 1 := by
        rw [Finset.card_image_of_injective _ (fun a b h => by
          have := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h)); exact this.2),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [hnb, Finset.card_insert_of_notMem hnotmem, hB]
      have hΔpos : 1 ≤ Δ := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
      omega
    · let B : Finset (PadV V Δ) := Finset.univ.image (padGL x)
      have hnb : (padGraph G L Δ).neighborFinset (padGR x i) = B := by
        ext z
        rw [SimpleGraph.mem_neighborFinset]
        rcases z with (y | y) | (⟨y, j⟩ | ⟨y, j⟩)
        · simp [B, padGL, padGR, padGraph, padAdj]
          rintro rfl _; omega
        · simp [B, padGL, padGR, padGraph, padAdj]
          rintro rfl _; omega
        · simp [B, padGL, padGR, padGraph, padAdj]
          constructor
          · rintro ⟨rfl, _⟩; rfl
          · rintro rfl; exact ⟨rfl, fun hji => by subst hji; omega⟩
        · simp [B, padGL, padGR, padGraph, padAdj]
      rw [hnb, Finset.card_image_of_injective _ (fun a b h => by
        have := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h)); exact this.2),
        Finset.card_univ, Fintype.card_fin]

/-- **Konig's Line-Coloring Theorem (Bipartite Matching Partition)**:
every finite bipartite graph `G` with `BipartiteParts G L R` and maximum degree at most `Δ`
has its edge set partitioned into `Δ` pairwise disjoint matchings `M : Fin Δ → Finset (Sym2 V)`. -/
theorem bipartite_edge_partition_matchings_of_bipartiteParts
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)]
    (hbip : BipartiteParts G L R) {Δ : ℕ} (hmax : ∀ v : V, G.degree v ≤ Δ) :
    ∃ M : Fin Δ → Finset (Sym2 V),
      (∀ i : Fin Δ, M i ⊆ G.edgeFinset) ∧
      (∀ i : Fin Δ, IsEdgeMatching (M i)) ∧
      (∀ i j : Fin Δ, i ≠ j → Disjoint (M i) (M j)) ∧
      Finset.univ.biUnion M = G.edgeFinset := by
  classical
  rcases padGraph_isRegular (G := G) L hmax with ⟨instPad, hPadReg⟩
  have hPadBip := padGraph_bipartite hbip Δ
  rcases konig_matching_decomposition Δ (padGraph G L Δ) hPadBip hPadReg with
    ⟨P, hPreg, hPdisj, hPpart⟩
  let M : Fin Δ → Finset (Sym2 V) := fun i =>
    G.edgeFinset.filter (fun e => Sym2.map (padC1 (Δ := Δ)) e ∈ (P i).edgeSet)
  refine ⟨M, fun _ => Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro i v
    have hcard1 : ((P i).neighborFinset (padC1 v)).card = 1 := by
      rcases hPreg i with ⟨instPi, hPireg⟩
      have h1 : @SimpleGraph.degree (PadV V Δ) (P i) (padC1 v)
          (@Subtype.fintype _ _ (fun _ => instPi _ _) inferInstance) = 1 :=
        hPireg.degree_eq (padC1 v)
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      convert h1
    have hle : ((M i).filter (fun e : Sym2 V => v ∈ e)).card ≤
        ((P i).neighborFinset (padC1 v)).card := by
      let S_v : Finset (Sym2 V) := (M i).filter (fun e : Sym2 V => v ∈ e)
      have hsub : S_v ⊆ ((P i).neighborFinset (padC1 v)).image (fun w =>
          match w with
          | Sum.inl (Sum.inl u) => s(v, u)
          | _ => s(v, v)) := by
        intro e he
        rcases Finset.mem_filter.1 he with ⟨heM, hve⟩
        rcases Finset.mem_filter.1 heM with ⟨_, heP⟩
        induction e using Sym2.ind with
        | _ a b =>
          have habP : (P i).Adj (padC1 a) (padC1 b) := heP
          rcases Sym2.mem_iff.1 hve with rfl | rfl
          · exact Finset.mem_image.2
              ⟨padC1 b, (SimpleGraph.mem_neighborFinset (P i) _ _).2 habP, rfl⟩
          · exact Finset.mem_image.2
              ⟨padC1 a, (SimpleGraph.mem_neighborFinset (P i) _ _).2 habP.symm, Sym2.eq_swap⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    omega
  · intro i j hij
    rw [Finset.disjoint_left]
    intro e hei hej
    have hPi := (Finset.mem_filter.1 hei).2
    have hPj := (Finset.mem_filter.1 hej).2
    induction e using Sym2.ind with
    | _ u v =>
      have h1 : (P i).Adj (padC1 u) (padC1 v) := hPi
      have h2 : (P j).Adj (padC1 u) (padC1 v) := hPj
      have hinf : (P i ⊓ P j).Adj (padC1 u) (padC1 v) := ⟨h1, h2⟩
      have hbot : P i ⊓ P j = ⊥ := disjoint_iff.1 (hPdisj i j hij)
      rw [hbot] at hinf
      exact hinf
  · ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, M, Finset.mem_filter]
    constructor
    · rintro ⟨_, heG, _⟩
      exact heG
    · intro heG
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.1 heG
        have hpad : (padGraph G L Δ).Adj (padC1 u) (padC1 v) := huv
        rcases (hPpart (padC1 u) (padC1 v)).1 hpad with ⟨i, hi⟩
        exact ⟨i, heG, hi⟩

omit [Fintype V] [DecidableEq V] in
/-- Helper converting a disjoint `Finset` bipartition `(A, B)` into `BipartiteParts G A Aᶜ`. -/
lemma bipartiteParts_of_finset_parts {G : SimpleGraph V}
    {A B : Finset V} (hdisj : Disjoint A B)
    (hAB : ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :
    BipartiteParts G (A : Set V) ((A : Set V)ᶜ) where
  disjoint := disjoint_compl_right
  cover := Set.union_compl_self _
  edges_between := fun _ _ huv => by
    rcases hAB huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
    · exact Or.inl ⟨huA, fun hvA => Finset.disjoint_left.1 hdisj hvA hvB⟩
    · exact Or.inr ⟨fun huA => Finset.disjoint_left.1 hdisj huA huB, hvA⟩

/-- **Konig's Line-Coloring Theorem** phrased with disjoint `Finset` parts `A, B`:
every bipartite graph of maximum degree at most `Δ` partitions into `Δ` pairwise disjoint
matchings. -/
theorem bipartite_edge_partition_matchings
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B)
    (hAB : ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    {Δ : ℕ} (hmax : ∀ v : V, G.degree v ≤ Δ) :
    ∃ M : Fin Δ → Finset (Sym2 V),
      (∀ i : Fin Δ, M i ⊆ G.edgeFinset) ∧
      (∀ i : Fin Δ, IsEdgeMatching (M i)) ∧
      (∀ i j : Fin Δ, i ≠ j → Disjoint (M i) (M j)) ∧
      Finset.univ.biUnion M = G.edgeFinset :=
  bipartite_edge_partition_matchings_of_bipartiteParts
    (bipartiteParts_of_finset_parts hdisj hAB) hmax

end KonigLineColoring

/-! ### 4. AFK Near-Regular Bipartite Extractors (Prime `p` and Arbitrary `j`) -/

section AFKNearRegular

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Averaging over `k`-element subsets: given `w : Fin Δ → ℕ` and `1 ≤ k ≤ Δ`, some `k`-element
subset `I : Finset (Fin Δ)` has sum at least `(k / Δ) * ∑ i, w i`. -/
private lemma exists_subset_card_sum_ge
    {Δ k : ℕ} (hk1 : 1 ≤ k) (hkΔ : k ≤ Δ) (w : Fin Δ → ℕ) :
    ∃ I : Finset (Fin Δ), I.card = k ∧ k * (∑ i : Fin Δ, w i) ≤ Δ * (∑ i ∈ I, w i) := by
  let ℱ : Finset (Finset (Fin Δ)) := (Finset.univ : Finset (Fin Δ)).powersetCard k
  have hℱ_card : ℱ.card = Nat.choose Δ k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hℱ_ne : ℱ.Nonempty := by
    rw [← Finset.card_pos, hℱ_card]
    exact Nat.choose_pos hkΔ
  have hdouble :
      (∑ I ∈ ℱ, ∑ i ∈ I, w i) = Nat.choose (Δ - 1) (k - 1) * ∑ i : Fin Δ, w i := by
    have hswap : (∑ I ∈ ℱ, ∑ i ∈ I, w i) =
        ∑ i : Fin Δ, ∑ I ∈ ℱ.filter (fun I => i ∈ I), w i := by
      calc
        (∑ I ∈ ℱ, ∑ i ∈ I, w i)
            = ∑ I ∈ ℱ, ∑ i : Fin Δ, if i ∈ I then w i else 0 := by
              refine Finset.sum_congr rfl fun I _ => ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext i
              simp
        _ = ∑ i : Fin Δ, ∑ I ∈ ℱ, if i ∈ I then w i else 0 := Finset.sum_comm
        _ = ∑ i : Fin Δ, ∑ I ∈ ℱ.filter (fun I => i ∈ I), w i := by
              refine Finset.sum_congr rfl fun i _ => (Finset.sum_filter _ _).symm
    have hcnt : ∀ i : Fin Δ, (ℱ.filter (fun I => i ∈ I)).card = Nat.choose (Δ - 1) (k - 1) := by
      intro i
      let 𝒢 : Finset (Finset (Fin Δ)) := (Finset.univ.erase i).powersetCard (k - 1)
      have himg : 𝒢.image (insert i) = ℱ.filter (fun I => i ∈ I) := by
        ext I
        simp only [Finset.mem_image, 𝒢, ℱ, Finset.mem_powersetCard, Finset.mem_filter,
          Finset.subset_univ, true_and]
        constructor
        · rintro ⟨J, ⟨hJsub, hJcard⟩, rfl⟩
          have hiJ : i ∉ J := fun h => (Finset.mem_erase.1 (hJsub h)).1 rfl
          refine ⟨?_, Finset.mem_insert_self i J⟩
          rw [Finset.card_insert_of_notMem hiJ, hJcard]
          omega
        · rintro ⟨hIcard, hiI⟩
          refine ⟨I.erase i, ⟨?_, ?_⟩, Finset.insert_erase hiI⟩
          · intro j hj
            exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hj).1, Finset.mem_univ _⟩
          · rw [Finset.card_erase_of_mem hiI, hIcard]
      have hinj : Set.InjOn (insert i) (𝒢 : Set (Finset (Fin Δ))) := by
        intro J₁ hJ₁ J₂ hJ₂ hEq
        have h1 : i ∉ J₁ := fun h =>
          (Finset.mem_erase.1 ((Finset.mem_powersetCard.1 hJ₁).1 h)).1 rfl
        have h2 : i ∉ J₂ := fun h =>
          (Finset.mem_erase.1 ((Finset.mem_powersetCard.1 hJ₂).1 h)).1 rfl
        have hEr := congrArg (fun S : Finset (Fin Δ) => S.erase i) hEq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using hEr
      rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_const, hcnt i, smul_eq_mul]
  rcases Finset.exists_max_image ℱ (fun I => ∑ i ∈ I, w i) hℱ_ne with ⟨I₀, hI₀, hmax⟩
  refine ⟨I₀, (Finset.mem_powersetCard.1 hI₀).2, ?_⟩
  have hle_sum : Nat.choose (Δ - 1) (k - 1) * ∑ i : Fin Δ, w i ≤
      Nat.choose Δ k * ∑ i ∈ I₀, w i := by
    rw [← hdouble, ← hℱ_card]
    calc
      ∑ I ∈ ℱ, ∑ i ∈ I, w i ≤ ∑ _I ∈ ℱ, ∑ i ∈ I₀, w i :=
        Finset.sum_le_sum fun I hI => hmax I hI
      _ = ℱ.card * ∑ i ∈ I₀, w i := by rw [Finset.sum_const, smul_eq_mul]
  have hchoose_id : Δ * Nat.choose (Δ - 1) (k - 1) = Nat.choose Δ k * k := by
    have h1 : Δ = (Δ - 1) + 1 := by omega
    have h2 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [h1]
    conv_rhs => rw [h1, h2]
    exact Nat.add_one_mul_choose_eq (Δ - 1) (k - 1)
  have hchoose_pos : 0 < Nat.choose (Δ - 1) (k - 1) := Nat.choose_pos (by omega)
  have hmul :
      Nat.choose (Δ - 1) (k - 1) * (k * ∑ i : Fin Δ, w i) ≤
        Nat.choose (Δ - 1) (k - 1) * (Δ * ∑ i ∈ I₀, w i) := by
    calc
      Nat.choose (Δ - 1) (k - 1) * (k * ∑ i : Fin Δ, w i)
          = k * (Nat.choose (Δ - 1) (k - 1) * ∑ i : Fin Δ, w i) := by ring
      _ ≤ k * (Nat.choose Δ k * ∑ i ∈ I₀, w i) := Nat.mul_le_mul_left k hle_sum
      _ = (Nat.choose Δ k * k) * ∑ i ∈ I₀, w i := by ring
      _ = (Δ * Nat.choose (Δ - 1) (k - 1)) * ∑ i ∈ I₀, w i := by rw [← hchoose_id]
      _ = Nat.choose (Δ - 1) (k - 1) * (Δ * ∑ i ∈ I₀, w i) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hchoose_pos

/-- **AFK Prime Regular Subgraph Extractor for Near-Regular Bipartite Graphs**:
given a bipartite graph `G` (with disjoint `Finset` parts `A, B`) of maximum degree `≤ Δ`,
and a prime `p` with `2 * p - 1 ≤ Δ` and
`((2 * p - 2) / (2 * p - 1)) * Δ < (2 * |E(G)|) / |V|`,
`G` contains a nonempty `p`-regular bipartite subgraph `F ≤ G` supported on a nonempty
vertex set `S : Finset V`. -/
theorem afk_bipartite_regular_of_near_regular
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B)
    (hAB : ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    {Δ p : ℕ} (hp : p.Prime)
    (hmax : ∀ v : V, G.degree v ≤ Δ)
    (h2p : 2 * p - 1 ≤ Δ)
    (hdens : ((2 * (p : ℝ) - 2) / (2 * (p : ℝ) - 1)) * (Δ : ℝ) <
      (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ)) :
    ∃ (S : Finset V) (F : SimpleGraph V) (_ : DecidableRel F.Adj),
      S.Nonempty ∧
      F ≤ G ∧
      (∀ u v : V, F.Adj u v → u ∈ S ∧ v ∈ S) ∧
      (∀ v ∈ S, F.degree v = p) ∧
      (∀ v ∉ S, F.degree v = 0) ∧
      (F.induce (S : Set V)).IsRegularOfDegree p ∧
      BipartiteParts (F.induce (S : Set V))
        ((Subtype.val : {x : V // x ∈ (S : Set V)} → V) ⁻¹' (A : Set V))
        ((Subtype.val : {x : V // x ∈ (S : Set V)} → V) ⁻¹' ((A : Set V)ᶜ)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hk1 : 1 ≤ 2 * p - 1 := by omega
  have hΔpos : 0 < Δ := by omega
  have hΔR_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.2 hΔpos
  have h2p_pos : (0 : ℝ) < 2 * (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hlhs_pos : (0 : ℝ) < ((2 * (p : ℝ) - 2) / (2 * (p : ℝ) - 1)) * (Δ : ℝ) := by
    have hnum : (0 : ℝ) < 2 * (p : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      linarith
    exact mul_pos (div_pos hnum h2p_pos) hΔR_pos
  have hV_pos : 0 < Fintype.card V := by
    by_contra h0
    have hV0 : Fintype.card V = 0 := Nat.eq_zero_of_not_pos h0
    rw [hV0, Nat.cast_zero, div_zero] at hdens
    linarith
  have hVR_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.2 hV_pos
  rcases bipartite_edge_partition_matchings hdisj hAB hmax with
    ⟨M, hMsub, hMmatch, hMdisj, hMunion⟩
  have hsumM : ∑ i : Fin Δ, (M i).card = G.edgeFinset.card := by
    rw [← hMunion, Finset.card_biUnion]
    intro i _ j _ hij
    exact hMdisj i j hij
  rcases exists_subset_card_sum_ge hk1 h2p (fun i => (M i).card) with ⟨I, hIcard, hIsum⟩
  rw [hsumM] at hIsum
  let E_H : Finset (Sym2 V) := I.biUnion M
  have hEH_sub : E_H ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_biUnion.1 he with ⟨i, _, hi⟩
    exact hMsub i hi
  have hEH_card : E_H.card = ∑ i ∈ I, (M i).card := by
    rw [Finset.card_biUnion]
    intro i _ j _ hij
    exact hMdisj i j hij
  let H : SimpleGraph V :=
    { Adj := fun u v => s(u, v) ∈ E_H
      symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩
      loopless := ⟨fun u h => G.loopless.irrefl u (SimpleGraph.mem_edgeFinset.1 (hEH_sub h))⟩ }
  have hHle : H ≤ G := fun _ _ h => SimpleGraph.mem_edgeFinset.1 (hEH_sub h)
  have hH_edges : H.edgeFinset = E_H := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp [H]
  have hH_max : ∀ v : V, H.degree v ≤ 2 * p - 1 := by
    intro v
    have hdeg_eq : H.degree v = (E_H.filter (fun e : Sym2 V => v ∈ e)).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      let φ : V → Sym2 V := fun u => s(v, u)
      have hφ_inj : Function.Injective φ := by
        intro a b hab
        rw [Sym2.eq_iff] at hab
        rcases hab with ⟨_, hEq⟩ | ⟨h1, h2⟩
        · exact hEq
        · exact h2.trans h1
      have himg : (H.neighborFinset v).image φ = E_H.filter (fun e : Sym2 V => v ∈ e) := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_filter, φ]
          constructor
          · rintro ⟨u, hu, hEq⟩
            rw [← hEq]
            exact ⟨hu, Sym2.mem_mk_left v u⟩
          · rintro ⟨hab, hve⟩
            rcases Sym2.mem_iff.1 hve with rfl | rfl
            · exact ⟨b, hab, rfl⟩
            · exact ⟨a, by simpa [Sym2.eq_swap] using hab, Sym2.eq_swap⟩
      rw [← himg, Finset.card_image_of_injective _ hφ_inj]
    rw [hdeg_eq]
    have hfilt : E_H.filter (fun e : Sym2 V => v ∈ e) =
        I.biUnion (fun i => (M i).filter (fun e : Sym2 V => v ∈ e)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_biUnion, E_H]
      exact ⟨fun ⟨⟨i, hi, he⟩, hv⟩ => ⟨i, hi, he, hv⟩, fun ⟨i, hi, he, hv⟩ => ⟨⟨i, hi, he⟩, hv⟩⟩
    rw [hfilt]
    calc
      (I.biUnion (fun i => (M i).filter (fun e : Sym2 V => v ∈ e))).card
          ≤ ∑ i ∈ I, ((M i).filter (fun e : Sym2 V => v ∈ e)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ I, 1 := Finset.sum_le_sum fun i _ => hMmatch i v
      _ = I.card := by simp
      _ = 2 * p - 1 := hIcard
  have hH_edges_gt : (p - 1) * Fintype.card V < H.edgeFinset.card := by
    rw [hH_edges, hEH_card]
    have h1 : (2 * (p : ℝ) - 2) * (Δ : ℝ) * (Fintype.card V : ℝ) <
        2 * (G.edgeFinset.card : ℝ) * (2 * (p : ℝ) - 1) := by
      have hmul := (lt_div_iff₀ hVR_pos).1 hdens
      have hmul2 : ((2 * (p : ℝ) - 2) / (2 * (p : ℝ) - 1)) * (Δ : ℝ) * (Fintype.card V : ℝ) *
          (2 * (p : ℝ) - 1) < 2 * (G.edgeFinset.card : ℝ) * (2 * (p : ℝ) - 1) :=
        mul_lt_mul_of_pos_right hmul h2p_pos
      have hsimp :
          ((2 * (p : ℝ) - 2) / (2 * (p : ℝ) - 1)) * (Δ : ℝ) * (Fintype.card V : ℝ) *
            (2 * (p : ℝ) - 1) =
            (2 * (p : ℝ) - 2) * (Δ : ℝ) * (Fintype.card V : ℝ) := by
        field_simp [h2p_pos.ne']
      rwa [hsimp] at hmul2
    have hIsumR : ((2 * p - 1 : ℕ) : ℝ) * (G.edgeFinset.card : ℝ) ≤
        (Δ : ℝ) * ((∑ i ∈ I, (M i).card : ℕ) : ℝ) := by
      exact_mod_cast hIsum
    have hcast2p : ((2 * p - 1 : ℕ) : ℝ) = 2 * (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast2p] at hIsumR
    have hcastp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hR : ((p - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) <
        ((∑ i ∈ I, (M i).card : ℕ) : ℝ) := by
      rw [hcastp1]
      nlinarith
    exact_mod_cast hR
  rcases exists_p_regular_subgraph_of_maxDeg_le (p := p) H hH_edges_gt hH_max with
    ⟨S, F, instF, hSne, hFleH, hSadj, hSdeg, hnotSdeg, hFreg⟩
  have hFleG : F ≤ G := le_trans hFleH hHle
  have hFbip : BipartiteParts (F.induce (S : Set V))
      ((Subtype.val : {x : V // x ∈ (S : Set V)} → V) ⁻¹' (A : Set V))
      ((Subtype.val : {x : V // x ∈ (S : Set V)} → V) ⁻¹' ((A : Set V)ᶜ)) :=
    ((bipartiteParts_of_finset_parts hdisj hAB).mono hFleG).induce (S : Set V)
  exact ⟨S, F, instF, hSne, hFleG, hSadj, hSdeg, hnotSdeg, hFreg, hFbip⟩

/-- **AFK Arbitrary `j`-Regular Bipartite Subgraph Extractor via Bertrand + Konig**:
if `G` is bipartite on `(A, B)` with maximum degree `≤ Δ`, `1 ≤ j`,
`4 * j ≤ d_avg` (where `d_avg = (2 * |E(G)|) / |V|`), and `Δ ≤ (1 + 1 / (4 * j)) * d_avg`,
then `G` contains a nonempty `j`-regular bipartite subgraph `F ≤ G` on some nonempty `S : Finset V`. -/
theorem afk_bipartite_j_regular_of_near_regular
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B)
    (hAB : ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    {Δ j : ℕ} (hj : 1 ≤ j)
    (hmax : ∀ v : V, G.degree v ≤ Δ)
    (havg_ge : 4 * (j : ℝ) ≤ (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ))
    (hnear : (Δ : ℝ) ≤
      (1 + 1 / (4 * (j : ℝ))) * ((2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ))) :
    ∃ (S : Finset V) (F : SimpleGraph V) (_ : DecidableRel F.Adj),
      S.Nonempty ∧
      F ≤ G ∧
      (∀ u v : V, F.Adj u v → u ∈ S ∧ v ∈ S) ∧
      (∀ v ∈ S, F.degree v = j) ∧
      (∀ v ∉ S, F.degree v = 0) ∧
      (F.induce (S : Set V)).IsRegularOfDegree j ∧
      BipartiteParts (F.induce (S : Set V))
        ((Subtype.val : {x : V // x ∈ (S : Set V)} → V) ⁻¹' (A : Set V))
        ((Subtype.val : {x : V // x ∈ (S : Set V)} → V) ⁻¹' ((A : Set V)ᶜ)) := by
  classical
  have hj_ne : j ≠ 0 := by omega
  rcases Nat.exists_prime_lt_and_le_two_mul j hj_ne with ⟨p, hp, hjp, hp2j⟩
  have hV_pos : 0 < Fintype.card V := by
    by_contra h0
    have hV0 : Fintype.card V = 0 := Nat.eq_zero_of_not_pos h0
    rw [hV0, Nat.cast_zero, div_zero] at havg_ge
    have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hVR_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.2 hV_pos
  have hdavg_le_Δ : (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) ≤ (Δ : ℝ) := by
    rw [div_le_iff₀ hVR_pos]
    have hnat : 2 * G.edgeFinset.card ≤ Δ * Fintype.card V := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      calc
        ∑ v : V, G.degree v ≤ ∑ _v : V, Δ := Finset.sum_le_sum fun v _ => hmax v
        _ = Δ * Fintype.card V := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    have hR : 2 * (G.edgeFinset.card : ℝ) ≤ (Δ : ℝ) * (Fintype.card V : ℝ) := by
      exact_mod_cast hnat
    exact hR
  have h4j_le_Δ : 4 * j ≤ Δ := by
    have : (4 * j : ℝ) ≤ (Δ : ℝ) := le_trans havg_ge hdavg_le_Δ
    exact_mod_cast this
  have h2p_le_Δ : 2 * p - 1 ≤ Δ := by omega
  have hdens_p : ((2 * (p : ℝ) - 2) / (2 * (p : ℝ) - 1)) * (Δ : ℝ) <
      (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) := by
    let davg : ℝ := (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ)
    have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hpR_ge : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hpR_le : (p : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast hp2j
    have h2p_pos : (0 : ℝ) < 2 * (p : ℝ) - 1 := by linarith
    have h4j_pos : (0 : ℝ) < 4 * (j : ℝ) := by linarith
    have hdavg_pos : (0 : ℝ) < davg := by
      dsimp only [davg]
      linarith
    have hfrac_lt : ((2 * (p : ℝ) - 2) / (2 * (p : ℝ) - 1)) * (1 + 1 / (4 * (j : ℝ))) < 1 := by
      have h1 : (2 * (p : ℝ) - 2) / (2 * (p : ℝ) - 1) < (4 * (j : ℝ) - 1) / (4 * (j : ℝ)) := by
        rw [div_lt_div_iff₀ h2p_pos h4j_pos]
        nlinarith
      have hprod : ((4 * (j : ℝ) - 1) / (4 * (j : ℝ))) * (1 + 1 / (4 * (j : ℝ))) < 1 := by
        have hpos1 : (0 : ℝ) < 16 * (j : ℝ) ^ 2 := by positivity
        field_simp [h4j_pos.ne']
        nlinarith
      have hpos2 : (0 : ℝ) < 1 + 1 / (4 * (j : ℝ)) := by positivity
      exact lt_trans (mul_lt_mul_of_pos_right h1 hpos2) hprod
    have hcoeff_nonneg : (0 : ℝ) ≤ (2 * (p : ℝ) - 2) / (2 * (p : ℝ) - 1) :=
      div_nonneg (by linarith) h2p_pos.le
    calc
      ((2 * (p : ℝ) - 2) / (2 * (p : ℝ) - 1)) * (Δ : ℝ)
          ≤ ((2 * (p : ℝ) - 2) / (2 * (p : ℝ) - 1)) * ((1 + 1 / (4 * (j : ℝ))) * davg) :=
            mul_le_mul_of_nonneg_left hnear hcoeff_nonneg
      _ = (((2 * (p : ℝ) - 2) / (2 * (p : ℝ) - 1)) * (1 + 1 / (4 * (j : ℝ)))) * davg := by ring
      _ < 1 * davg := mul_lt_mul_of_pos_right hfrac_lt hdavg_pos
      _ = davg := one_mul davg
  rcases afk_bipartite_regular_of_near_regular hdisj hAB hp hmax h2p_le_Δ hdens_p with
    ⟨S, F₀, instF₀, hSne, hF₀le, hSadj₀, _, _, hF₀reg, hF₀bip⟩
  rcases bipartite_regular_subgraph_of_balanced_degrees hF₀bip (le_of_lt hjp) hF₀reg with
    ⟨Hj, instHj, hHjle, hHjreg⟩
  let F : SimpleGraph V :=
    { Adj := fun u v => ∃ hu : u ∈ S, ∃ hv : v ∈ S, Hj.Adj ⟨u, hu⟩ ⟨v, hv⟩
      symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ => ⟨hv, hu, hadj.symm⟩⟩
      loopless := ⟨fun u ⟨hu, _, hadj⟩ => Hj.loopless.irrefl ⟨u, hu⟩ hadj⟩ }
  have hFle : F ≤ G := fun u v ⟨hu, hv, hadj⟩ => hF₀le (hHjle hadj)
  have hSadj : ∀ u v : V, F.Adj u v → u ∈ S ∧ v ∈ S := fun _ _ ⟨hu, hv, _⟩ => ⟨hu, hv⟩
  refine ⟨S, F, inferInstance, hSne, hFle, hSadj, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have himg : (Hj.neighborFinset ⟨v, hv⟩).image Subtype.val = F.neighborFinset v := by
      ext u
      simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Subtype.exists, F]
      constructor
      · rintro ⟨w, hw, hadj, rfl⟩
        exact ⟨hv, hw, hadj⟩
      · rintro ⟨_, hu, hadj⟩
        exact ⟨u, hu, hadj, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective,
      SimpleGraph.card_neighborFinset_eq_degree, hHjreg.degree_eq ⟨v, hv⟩]
  · intro v hv
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rcases (SimpleGraph.mem_neighborFinset F v u).1 hu with ⟨hv', _, _⟩
    exact hv hv'
  · intro x
    have hdeg_eq : (F.induce (S : Set V)).degree x = Hj.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext y
      simp [F]
    rw [hdeg_eq, hHjreg.degree_eq x]
  · exact ((bipartiteParts_of_finset_parts hdisj hAB).mono hFle).induce (S : Set V)

/-- Additive-gap corollary of `afk_bipartite_j_regular_of_near_regular`:
if `Δ ≤ d_avg + C_add`, `1 ≤ j`, `4 * j ≤ d_avg`, and `4 * j * C_add ≤ d_avg`,
then `G` contains a nonempty `j`-regular bipartite subgraph on some nonempty `S : Finset V`. -/
theorem afk_bipartite_j_regular_of_additive_gap
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B)
    (hAB : ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    {Δ j : ℕ} {Cadd : ℝ} (hj : 1 ≤ j)
    (hmax : ∀ v : V, G.degree v ≤ Δ)
    (havg_ge : 4 * (j : ℝ) ≤ (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ))
    (hgap : (Δ : ℝ) ≤ (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) + Cadd)
    (hCadd : 4 * (j : ℝ) * Cadd ≤ (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ)) :
    ∃ (S : Finset V) (F : SimpleGraph V) (_ : DecidableRel F.Adj),
      S.Nonempty ∧
      F ≤ G ∧
      (∀ u v : V, F.Adj u v → u ∈ S ∧ v ∈ S) ∧
      (∀ v ∈ S, F.degree v = j) ∧
      (∀ v ∉ S, F.degree v = 0) ∧
      (F.induce (S : Set V)).IsRegularOfDegree j ∧
      BipartiteParts (F.induce (S : Set V))
        ((Subtype.val : {x : V // x ∈ (S : Set V)} → V) ⁻¹' (A : Set V))
        ((Subtype.val : {x : V // x ∈ (S : Set V)} → V) ⁻¹' ((A : Set V)ᶜ)) := by
  have hj_pos : (0 : ℝ) < 4 * (j : ℝ) := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hnear : (Δ : ℝ) ≤
      (1 + 1 / (4 * (j : ℝ))) * ((2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ)) := by
    have hC : Cadd ≤ ((2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ)) / (4 * (j : ℝ)) :=
      (le_div_iff₀ hj_pos).2 (by linarith)
    linarith [show (1 + 1 / (4 * (j : ℝ))) * ((2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ)) =
      (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) +
        ((2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ)) / (4 * (j : ℝ)) by ring]
  exact afk_bipartite_j_regular_of_near_regular hdisj hAB hj hmax havg_ge hnear

end AFKNearRegular

end Conjectures.Erdos.P585
