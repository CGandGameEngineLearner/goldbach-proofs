import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.WordsBlockCount
import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.WordsConcatCore
import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.WordsExpansion
import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.WordsAssemble

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Luo–Wu, arXiv:2612.38255 (2026).
-/

/-!
# Kriesell degree-two counterexample: assembling the word family (Lemma 2.2)

This file connects the designated cliques (`WordsCliques`), connector blocks
(`WordsConnectors`, `WordsBlockCount`), concatenation engine (`WordsConcatCore`), and
expansion proof (`WordsExpansion`, `WordsAssemble`) to prove `exists_wordFamily`.
-/

namespace Conjectures.Mathoverflow.KriesellDegreeTwo

noncomputable section

open Classical

private theorem ctr_eq (P : Params) (i : ZMod P.q) : ConcatCore.ctr P i = P.ctr i :=
  mul_comm i (2 : ZMod P.q)⁻¹

private theorem hits_of_mem_adjPairs {α : Type*} [DecidableEq α] {u v : α} {l : List α}
    (h : s(u, v) ∈ adjPairs l) : Hits {u, v} l := by
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 h
  have hlen : idx + 1 < l.length := by
    rw [length_adjPairs] at hidx
    omega
  rw [getElem_adjPairs l idx hlen] at hget
  rcases Sym2.eq_iff.1 hget with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨idx, hlen, by simp [h1], by simp [h2]⟩
  · exact ⟨idx, hlen, by simp [h1], by simp [h2]⟩

private theorem getElem_mem_adjPairs {α : Type*} {l : List α} {s : ℕ} (hs : s + 1 < l.length) :
    s(l[s], l[s + 1]) ∈ adjPairs l := by
  rw [← getElem_adjPairs l s hs]
  exact List.getElem_mem (by rw [length_adjPairs]; omega)

private theorem hits_of_subword {α : Type*} {L : Finset α} {b l : List α}
    (hsub : b <:+: l) (h : Hits L b) : Hits L l := by
  obtain ⟨pre, suf, rfl⟩ := hsub
  obtain ⟨s, hs, h1, h2⟩ := h
  have hlen : pre.length + s + 1 < (pre ++ b ++ suf).length := by
    simp only [List.length_append]
    omega
  refine ⟨pre.length + s, hlen, ?_, ?_⟩
  · have hlt : pre.length + s < (pre ++ b).length := by
      simp only [List.length_append]
      omega
    rw [List.getElem_append_left hlt, List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    exact h1
  · have hlt : pre.length + s + 1 < (pre ++ b).length := by
      simp only [List.length_append]
      omega
    rw [List.getElem_append_left hlt, List.getElem_append_right (by omega)]
    have heq : pre.length + s + 1 - pre.length = s + 1 := by omega
    simp only [heq]
    exact h2

private theorem realize_four_eq_connBlockOf (P : Params) (i : ZMod P.q) {d k : ℕ}
    (hle : d ≤ sConn d k) :
    ConcatCore.realize (ConcatCore.ctr P i) (.four (sConn d k) d) true =
      P.connBlockOf i (d, k) := by
  rw [P.connBlockOf_eq i hle, ctr_eq]
  rfl

private def presSet {P : Params} (C : CliqueSystem P) : Finset (Sym2 (ZMod P.q)) :=
  Finset.univ.filter fun e => ∃ y z, e = s(y, z) ∧ C.Adj y z

private theorem mem_presSet {P : Params} {C : CliqueSystem P} {x y : ZMod P.q} :
    s(x, y) ∈ presSet C ↔ C.Adj x y := by
  simp only [presSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, b, he, hab⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact C.adj_symm hab
  · exact fun h => ⟨x, y, rfl, h⟩

private theorem connSet_finite {P : Params} (C : CliqueSystem P) (i : ZMod P.q) :
    ({sd : ℕ × ℕ | ∃ d k, C.IsConn i d k ∧ sd = (sConn d k, d)}).Finite := by
  refine (((Set.finite_Icc 1 constH).prod (Set.finite_Icc 1 (20 * constH))).image
    fun dk : ℕ × ℕ => (sConn dk.1 dk.2, dk.1)).subset ?_
  rintro sd ⟨d, k, hdk, rfl⟩
  exact ⟨(d, k), ⟨hdk.1, hdk.2.1⟩, rfl⟩

private def connFinset {P : Params} (C : CliqueSystem P) (i : ZMod P.q) : Finset (ℕ × ℕ) :=
  (connSet_finite C i).toFinset

private theorem mem_connFinset {P : Params} {C : CliqueSystem P} {i : ZMod P.q} {sd : ℕ × ℕ} :
    sd ∈ connFinset C i ↔ ∃ d k, C.IsConn i d k ∧ sd = (sConn d k, d) :=
  Set.Finite.mem_toFinset _

/-- Build the `ConcatCore.ConcatInput P` from a `CliqueSystem P` and the connector blocks. -/
def concatInputOf {P : Params} (C : CliqueSystem P) : ConcatCore.ConcatInput P where
  F := presSet C
  lab := C.lbl
  conn := connFinset C
  F_ne := fun _ _ h => (mem_presSet.1 h).1
  F_Yset := fun _ _ h => by
    obtain ⟨-, u, j, hj, hx, -⟩ := mem_presSet.1 h
    exact C.Lc_subset u j hj hx
  F_close := fun _ _ h => C.cdist_lt_of_adj (mem_presSet.1 h)
  F_far := fun _ _ h => by
    obtain ⟨hne, u, j, hj, hx, hy⟩ := mem_presSet.1 h
    exact (C.far_two_lbl hj hx hy hne).1
  F_deg := fun x => by
    apply C.card_nbr_le x
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨hne, u, j, hj, hx, hz'⟩ := mem_presSet.1 hz.2
    exact ⟨hne.symm, u, j, hj, hx, hz'⟩
  F_lab := fun i => by
    apply C.card_lbl_le i
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨hF, hl⟩ := he
    rw [presSet, Finset.mem_filter] at hF
    obtain ⟨-, y, z, rfl, hne, u, j, hj, hy, hz⟩ := hF
    exact ⟨⟨u, j, hj, y, hy, z, hz, hne, rfl⟩, hl⟩
  conn_d := fun _ _ hsd => by
    obtain ⟨d, k, hdk, rfl⟩ := mem_connFinset.1 hsd
    exact hdk.1
  conn_lo := fun _ _ hsd => by
    obtain ⟨d, k, ⟨⟨_, hdH⟩, ⟨hk1, _⟩, -⟩, rfl⟩ := mem_connFinset.1 hsd
    have hs := sConn_ge (d := d) hk1
    omega
  conn_hi := fun _ _ hsd => by
    obtain ⟨d, k, ⟨⟨_, hdH⟩, ⟨_, hk⟩, -⟩, rfl⟩ := mem_connFinset.1 hsd
    have hs := sConn_le hdH hk
    have hq := P.large_lit
    omega
  conn_Yset := fun i _ hsd y hy => by
    obtain ⟨d, k, hdk, rfl⟩ := mem_connFinset.1 hsd
    have hle := (P.conn_ranges hdk.1.1 hdk.1.2 hdk.2.1.1 hdk.2.1.2).1
    rw [realize_four_eq_connBlockOf P i hle] at hy
    exact (C.connBlock_ok hdk).1 y hy
  conn_sep := fun _ _ hsd _ hsd' hne => by
    obtain ⟨d, k, hdk, rfl⟩ := mem_connFinset.1 hsd
    obtain ⟨d', k', hdk', rfl⟩ := mem_connFinset.1 hsd'
    have hdk_ne : (d, k) ≠ (d', k') := fun he => by
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hne rfl
    exact sConn_sep hdk.1.1 hdk.1.2 hdk'.1.1 hdk'.1.2
      hdk.2.1.1 hdk.2.1.2 hdk'.2.1.1 hdk'.2.1.2 hdk_ne
  conn_mid := fun i _ hsd => by
    obtain ⟨d, k, hdk, rfl⟩ := mem_connFinset.1 hsd
    have hle := (P.conn_ranges hdk.1.1 hdk.1.2 hdk.2.1.1 hdk.2.1.2).1
    have h1 : ConcatCore.pt (ConcatCore.ctr P i) false (sConn d k) = P.connU i d k := by
      simp only [ConcatCore.pt_false, ctr_eq]
      rfl
    have h2 : ConcatCore.pt (ConcatCore.ctr P i) false (sConn d k - d) =
        P.connU i d k + (d : ZMod P.q) := by
      simp only [ConcatCore.pt_false, ctr_eq, Nat.cast_sub hle]
      unfold Params.connU
      ring
    rw [h1, h2, mem_presSet]
    exact (C.mid_connector hdk).2

/-- Build the `WordConstruction P` from a `CliqueSystem P` via `ConcatCore.ConcatInput.output`. -/
def wordConstructionOf {P : Params} (C : CliqueSystem P) : WordConstruction P :=
  let D := concatInputOf C
  let O := D.output
  { w := O.w
    mem_Yset := O.mem_Yset
    two_le_length := O.two_le_length
    ne_succ := O.ne_succ
    priv := O.priv
    Ldes := C.Lc
    Ldes_subset := C.Lc_subset
    card_Ldes := C.card_Lc
    adjSet_Ldes := fun x i hi => by
      ext j
      constructor
      · intro hj
        rw [mem_adjSet] at hj
        obtain ⟨s, hs, hu, hv⟩ := hj
        have huv : (O.w j)[s] ≠ (O.w j)[s + 1] := O.ne_succ j s hs
        have hmem : s((O.w j)[s], (O.w j)[s + 1]) ∈ adjPairs (O.w j) := getElem_mem_adjPairs hs
        have hF : s((O.w j)[s], (O.w j)[s + 1]) ∈ D.F :=
          mem_presSet.2 ⟨huv, x, i, hi, hu, hv⟩
        have hdist : cdist (O.w j)[s] (O.w j)[s + 1] < constB :=
          C.cdist_lt_constB hi hu hv
        have hB := constB_eq
        have hH := constH_eq
        rcases O.classify j (O.w j)[s] (O.w j)[s + 1] hmem with
            ⟨hfar, -⟩ | ⟨-, hlab⟩ | ⟨-, -, hnotF⟩
        · omega
        · have hlab' : C.lbl s((O.w j)[s], (O.w j)[s + 1]) = j := hlab
          rw [← hlab']
          exact C.lbl_mem x i hi _ hu _ hv huv
        · exact absurd hF hnotF
      · intro hj
        rw [← C.labels_Lc hi] at hj
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.1 hj
        rw [Finset.mem_offDiag] at huv
        have hF : s(u, v) ∈ D.F := mem_presSet.2 ⟨huv.2.2, x, i, hi, huv.1, huv.2.1⟩
        have hp : s(u, v) ∈ adjPairs (O.w (C.lbl s(u, v))) := O.pres s(u, v) hF
        rw [mem_adjSet]
        exact (hits_of_mem_adjPairs hp).mono
          (Finset.insert_subset huv.1 (Finset.singleton_subset_iff.2 huv.2.1))
    card_adjSet_of_subset_Ldes := fun x i hi S hS => by
      by_cases hne : S.Nonempty
      · rw [← C.card_labels x i hi S hS hne]
        apply card_image_labels_le_card_adjSet (w := O.w) (S := S) (fun u v => C.lbl s(u, v))
        intro u hu v hv huv
        have hF : s(u, v) ∈ D.F := mem_presSet.2 ⟨huv, x, i, hi, hS hu, hS hv⟩
        exact hits_of_mem_adjPairs (O.pres s(u, v) hF)
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
        exact Nat.zero_le _
    F :=
      { Adj := C.Adj
        symm := ⟨fun _ _ h => C.adj_symm h⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    cdist_le_of_adj := fun _ _ _ _ h => (C.cdist_lt_of_adj h).le
    exists_Ldes_of_clique := fun S _ h2 hclq =>
      C.clique_closed S h2 (fun y hy z hz hyz => (hclq y hy z hz hyz).2)
    hits_distant := fun u hu v hv hd => hits_of_mem_adjPairs (O.distant u v hu hv hd)
    card_adjSet_connector := fun u hu v hv huv hH hA => by
      refine (C.card_connLabels hu hv huv hH hA).trans (Finset.card_le_card ?_)
      intro i hi
      obtain ⟨d, k, hdk, hhit⟩ := (Finset.mem_filter.1 hi).2
      have hsd : (sConn d k, d) ∈ D.conn i := mem_connFinset.2 ⟨d, k, hdk, rfl⟩
      have hsub := O.four i (sConn d k, d) hsd
      have hle := (P.conn_ranges hdk.1.1 hdk.1.2 hdk.2.1.1 hdk.2.1.2).1
      rw [realize_four_eq_connBlockOf P i hle] at hsub
      rw [mem_adjSet]
      exact hits_of_subword hsub hhit }

/-- **Lemma 2.2** of Luo–Wu: for every parameter pack `P`, a word family exists. -/
theorem exists_wordFamily (P : Params) : Nonempty (WordFamily P) :=
  (exists_cliqueSystem P).elim fun C =>
    exists_wordFamily_of_construction ⟨wordConstructionOf C⟩

end

end Conjectures.Mathoverflow.KriesellDegreeTwo
