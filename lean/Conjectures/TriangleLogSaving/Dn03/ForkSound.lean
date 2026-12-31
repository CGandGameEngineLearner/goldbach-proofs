import Conjectures.TriangleLogSaving.Dn03.ForkCertA
import Conjectures.TriangleLogSaving.Dn03.ForkCertB
import Conjectures.TriangleLogSaving.Dn03.ForkCertC
import Conjectures.TriangleLogSaving.Dn03.ForkCore

namespace DN03.Fork


set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private def tiny : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private lemma enum_ok :
    (List.range' 4363 4659).filter (fun v => tiny.all fun p => v % p != 0) = vs := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private lemma prime_mem {v : ℕ} (hv : 4363 ≤ v) (hv' : v ≤ 9021) (hvp : v.Prime) :
    v ∈ vs := by
  rw [← enum_ok, List.mem_filter, List.mem_range', List.all_eq_true]
  refine ⟨⟨v-4363,by omega,by omega⟩,?_⟩
  intro p hp
  have hbd : (tiny.all fun p => decide (2 ≤ p ∧ p < 4363)) = true := by decide
  have h := of_decide_eq_true (List.all_eq_true.mp hbd p hp)
  simp only [bne_iff_ne]
  intro he
  have hle := Nat.minFac_le_of_dvd h.1 (Nat.dvd_of_mod_eq_zero he)
  rw [hvp.minFac_eq] at hle
  omega

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private def chain : ℕ → List ℕ → Bool
  | _, [] => true
  | n, v::tail => decide (n ≤ v) && chain v tail

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private lemma vs_chain : chain 0 vs = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private lemma chain_le {n v : ℕ} {xs : List ℕ} (hs : chain n xs = true) (hv : v ∈ xs) :
    n ≤ v := by
  induction xs generalizing n with
  | nil => simp at hv
  | cons w ws ih =>
    rw [chain, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases List.mem_cons.mp hv with h|h
    · exact h ▸ hs.1
    · exact hs.1.trans (ih hs.2 h)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private lemma cell_num (l i : ℕ) :
    cell l i = 20747636911 + 2*l + 6973568802*i := by
  change 20747636911+2*(l+3486784401*i) = _
  ring

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private lemma cell_base {l : ℕ} (hl : l ∈ A) (s : ℕ) :
    first (cell l s) = cell l 0 := by
  have lt : l < 3486784401 := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
  unfold first
  rw [cell_num,cell_num]
  omega

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private lemma cell_clear {l i : ℕ} (hl : l ∈ A) (hi : i < 3) :
    2*cell l i < N ∧
    (∀ d : ℕ, 2 ≤ d → d < 4362 → cell l i % d ≠ 0) ∧
    ∀ d : ℕ, 2 ≤ d → d < 262144 → (N-cell l i) % d ≠ 0 := by
  have hm : cell l i ∈ col l :=
    Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  obtain ⟨_, hlt, hprime, hcube, _⟩ := (Finset.mem_filter.mp hl).2 _ hm
  refine ⟨hlt,?_,?_⟩
  · intro d hd hb hz
    have hmin := Nat.minFac_le_of_dvd hd (Nat.dvd_of_mod_eq_zero hz)
    exact hcube.not_ge ((Nat.pow_le_pow_left (show (cell l i).minFac ≤ 4361 by omega) 3).trans
      (by decide : 4361^3 ≤ N))
  · intro d hd hb hz
    have hmin := Nat.minFac_le_of_dvd hd (Nat.dvd_of_mod_eq_zero hz)
    rw [hprime.minFac_eq] at hmin
    have hN : N = 82990547640 := rfl
    omega

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private lemma rows (l : ℕ) :
    cell l 0 + 6973568802 = cell l 1 ∧
    cell l 1 + 6973568802 = cell l 2 ∧
    (cell l 0 - 20747636911) / 2 = l := by
  rw [cell_num l 0,cell_num l 1,cell_num l 2]
  refine ⟨?_,?_,?_⟩
  · ring
  · ring
  · rw [mul_zero,add_zero,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private lemma clear_product {l : ℕ} (hl : l ∈ A) (p : ℕ) (hp : p.Prime) (hb : p < 4362) :
    (cell l 0*(N-cell l 0)*cell l 1*(N-cell l 1)*cell l 2*(N-cell l 2)) % p ≠ 0 := by
  have h (i : ℕ) (hi : i < 3) : ¬p ∣ cell l i ∧ ¬p ∣ N-cell l i := by
    obtain ⟨_, hx, hy⟩ := cell_clear hl hi
    exact ⟨fun hd => hx p hp.two_le hb (Nat.mod_eq_zero_of_dvd hd),
      fun hd => hy p hp.two_le (by omega) (Nat.mod_eq_zero_of_dvd hd)⟩
  intro hz
  have hd := Nat.dvd_of_mod_eq_zero hz
  simp only [hp.dvd_mul, (h 0 (by decide)).1, (h 0 (by decide)).2,
    (h 1 (by decide)).1, (h 1 (by decide)).2, (h 2 (by decide)).1,
    (h 2 (by decide)).2, or_self] at hd

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private lemma early_clear {l : ℕ} (hl : l ∈ A) (s : ℕ) :
    early (cell l s) = false := by
  obtain ⟨r0,r1,_⟩ := rows l
  have hmin : ¬cell l s < 20747636911 := by rw [cell_num]; omega
  have hmax := not_le_of_gt (cell_clear hl (show 2 < 3 by decide)).1
  simp only [early,cell_base hl,r0,r1,hmin,hmax,decide_false,Bool.false_or,
    Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨⟨⟨⟨⟨clear_product hl 5 (by decide) (by decide),clear_product hl 7 (by decide) (by decide)⟩,
    clear_product hl 11 (by decide) (by decide)⟩,clear_product hl 13 (by decide) (by decide)⟩,
    clear_product hl 17 (by decide) (by decide)⟩,clear_product hl 19 (by decide) (by decide)⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private lemma seen {p r l s w : ℕ} (hl : l ∈ A) (hw : w < 262144)
    (he : explain p r (cell l s) w = true) : forkKey p r l ∈ forkList := by
  obtain ⟨r0,r1,r2⟩ := rows l
  simp only [explain,cell_base hl,r0,r1,r2] at he
  split at he
  · exact List.contains_iff_mem.mp he
  · simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at he
    obtain ⟨h2,h⟩ := he
    obtain ⟨_,x0,y0⟩ := cell_clear hl (show 0 < 3 by decide)
    obtain ⟨_,x1,y1⟩ := cell_clear hl (show 1 < 3 by decide)
    obtain ⟨_,x2,y2⟩ := cell_clear hl (show 2 < 3 by decide)
    rcases h with (((⟨hsmall,h⟩|h)|h)|h)
    · rcases h with (h|h)|h
      · exact (x0 w h2 hsmall h).elim
      · exact (x1 w h2 hsmall h).elim
      · exact (x2 w h2 hsmall h).elim
    · exact (y0 w h2 hw h).elim
    · exact (y1 w h2 hw h).elim
    · exact (y2 w h2 hw h).elim


set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private lemma run_sound {p q r l s v n code : ℕ} {xs : List ℕ}
    (hl : l ∈ A) (hs : s < 3) (he : cell l s = q*v) (hne : v ≠ p)
    (hchain : chain n xs = true) (hv : v ∈ xs)
    (ht : run p q r xs code = true) : forkKey p r l ∈ forkList := by
  induction xs generalizing n code with
  | nil => simp at hv
  | cons w ws ih =>
    rw [chain, Bool.and_eq_true] at hchain
    have hwv : w ≤ v := by
      rcases List.mem_cons.mp hv with h|h
      · exact h.ge
      · exact chain_le hchain.2 h
    have hlt : q*w < 41495273820 := by
      have hq := Nat.mul_le_mul_left q hwv
      have hh := (cell_clear hl hs).1
      have hN : N = 82990547640 := rfl
      omega
    rw [run,ite_eq_right (not_le.mpr hlt)] at ht
    rcases List.mem_cons.mp hv with h|h
    · subst w
      simp only [← he,early_clear hl, Bool.or_false,beq_eq_false_iff_ne.mpr hne,
        Bool.false_eq_true,ite_false,Bool.and_eq_true] at ht
      exact seen hl (Nat.mod_lt _ (by decide : 0 < 262144)) ht.1
    · split at ht
      · exact ih hchain.2 h ht
      · rw [Bool.and_eq_true] at ht
        exact ih hchain.2 h ht.2

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
theorem from_valid (valid : Valid nearList) {p q r l s v : ℕ}
    (hnear : nearKey p q r ∈ nearList) (hpq : p ≤ 4501 ∧ q ≤ D) (hr : r < k)
    (hl : l ∈ A) (hs : s < 3) (he : cell l s = q*v) (hv : 4363 ≤ v)
    (hv' : v ≤ 9021) (hvp : v.Prime) (hne : v ≠ p) :
    forkKey p r l ∈ forkList := by
  have hq := hpq.2
  obtain ⟨code,ht⟩ := valid _ hnear
  have hD : D = 9218586 := rfl
  have hk : k = 3486784401 := rfl
  have h0 : nearKey p q r / 4294967296 / 4294967296 = p := by unfold nearKey; omega
  have h1 : nearKey p q r / 4294967296 % 4294967296 = q := by unfold nearKey; omega
  have h2 : nearKey p q r % 4294967296 = r := by unfold nearKey; omega
  rw [gate,h0,h1,h2] at ht
  exact run_sound hl hs he hne vs_chain (prime_mem hv hv' hvp) ht

end DN03.Fork

namespace DN03

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private lemma forks_all : Fork.Valid nearList := by
  have hz : nearList.drop 1702 = [] := by decide +kernel
  have he : Fork.Valid (nearList.drop 1702) := by rw [hz]; simp [Fork.Valid]
  have h := Fork.passCertA (Fork.passCertB (Fork.passCertC he))
  simpa only [List.drop_zero] using h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
lemma fork_sound {p q r l s v : ℕ} (hnear : nearKey p q r ∈ nearList) (hp : p ≤ 4501)
    (hq : q ≤ D) (hr : r < k) (hl : l ∈ A) (hs : s < 3) (he : cell l s = q*v)
    (hv : 4363 ≤ v) (hv' : v ≤ 9021) (hvp : v.Prime) (hne : v ≠ p) :
    forkKey p r l ∈ forkList := by
  exact Fork.from_valid forks_all hnear ⟨hp,hq⟩ hr hl hs he hv hv' hvp hne

end DN03
