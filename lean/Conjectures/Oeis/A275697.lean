import Conjectures.Oeis.A275697.MultiScaleBlocks
import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.Maynard2015MultidimensionalSieveAdmissibleClusters.BlockCounting

/- To impose a congruence on the translating integer, use a factorial
modulus in the multi-scale sieve. Keep the support condition when
extracting two hits, then use auxiliary primes to exclude every
unlisted intervening shift. The block argument adapts lapluma86,
goldbach-proofs a1b7eb651b, with the supported measure replacing
the unrestricted one. -/
namespace O275
open Finset
open Classical in
lemma cluster_of_measure (k : ℕ → ℕ)
    (hm : ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℕ, 1 ≤ R →
      ∀ h : (Σ r : Fin R, Fin (k r.val)) → ℕ,
        Function.Injective h →
        (∀ p : ℕ, p.Prime → ∃ z : ℕ, ∀ i : Fin (Fintype.card (Σ r : Fin R, Fin (k r.val))),
          ¬ p ∣ z + (h ∘ (Fintype.equivFin _).symm) i) →
        ∀ M a : ℕ, 0 < M → (∀ i, Nat.Coprime (a + h i) M) →
        ∀ B : ℕ, ∃ X : ℕ, B ≤ X ∧ ∃ w : ℕ → ℝ,
          (∀ n, 0 ≤ w n) ∧ (∑ n ∈ Finset.Icc X (2*X), w n) = 1 ∧
          (∀ n, w n ≠ 0 → n ≡ a [MOD M]) ∧
          ∀ r : Fin R, δ ≤ ∑ n ∈ (Finset.Icc X (2*X)).filter
            (fun n => ∃ j : Fin (k r.val), (n + h ⟨r,j⟩).Prime), w n) :
    ∃ k₀ : ℕ, ∀ (H : Finset ℕ) (M a : ℕ), k₀ ≤ H.card → 0 < M →
      (∀ h ∈ H, Nat.Coprime (a+h) M) →
      (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ h ∈ H, ¬ p ∣ r+h) →
      ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ n ≡ a [MOD M] ∧
        2 ≤ (H.filter (fun h => (n+h).Prime)).card := by
  classical
  obtain ⟨δ,hδ,hb⟩ := hm
  obtain ⟨R,hR⟩ := exists_nat_gt (1/δ)
  have hgap : (1 : ℝ) < (R : ℝ) * δ := (div_lt_iff₀ hδ).mp hR
  have hRp : 1 ≤ R := by
    by_contra! h
    rw [show R = 0 by omega] at hgap
    norm_num at hgap
  let I := Σ r : Fin R, Fin (k r.val)
  refine ⟨Fintype.card I, ?_⟩
  intro H M a hs hM hc ha B
  obtain ⟨emb,hem⟩ := Function.Embedding.exists_of_card_le_finset hs
  have hmem (s : I) : emb s ∈ H := hem ⟨s,rfl⟩
  specialize hb R hRp emb emb.injective (by
    intro p hp
    obtain ⟨z,hz⟩ := ha p hp
    exact ⟨z,fun i => hz _ (hmem _)⟩) M a hM (fun i => hc _ (hmem i)) B
  obtain ⟨X,hBX,w,hw,ht,hmod,hδr⟩ := hb
  let P (r : Fin R) (n : ℕ) := ∃ j : Fin (k r.val), (n + emb ⟨r,j⟩).Prime
  let T := Finset.Icc X (2*X)
  let S := T.filter (fun n => w n ≠ 0)
  have hS : ∑ n ∈ S, w n = 1 := by
    refine Eq.trans (sum_subset (filter_subset _ _) ?_) ht
    exact fun n hn hx => Classical.byContradiction (fun h => hx (mem_filter.mpr ⟨hn,h⟩))
  have hP (r : Fin R) : δ ≤ ∑ n ∈ S.filter (P r), w n := by
    have e : ∑ n ∈ S.filter (P r), w n = ∑ n ∈ T.filter (P r), w n := by
      apply sum_subset
      · intro n hn
        obtain ⟨hns,hp⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨(mem_filter.mp hns).1,hp⟩
      · intro n hn hx
        obtain ⟨hnt,hp⟩ := mem_filter.mp hn
        exact Classical.byContradiction fun h => hx (mem_filter.mpr ⟨mem_filter.mpr ⟨hnt,h⟩,hp⟩)
    rw [e]
    exact hδr r
  obtain ⟨n,hn,hmany⟩ := MaynardClusters.exists_many_hits R 1 S w hw hS P δ (by convert hP using 0 <;> congr!) (by simpa using hgap)
  obtain ⟨hnt,hne⟩ := mem_filter.mp hn
  refine ⟨n,hBX.trans (mem_Icc.mp hnt).1,hmod n hne,hmany.trans ?_⟩
  dsimp [P]
  convert MaynardClusters.hit_count_le R (fun r => k r.val) H emb emb.injective hmem n using 0 <;> congr!
end O275


namespace O275
open Finset

/-- Translating by a common multiple of the positive differences lets us
adjoin zero while keeping each difference a divisor of the smaller endpoint. -/
private lemma shifts (k : ℕ) :
    ∃ T : Finset ℕ, T.card = k ∧ ∀ x ∈ T, ∀ y ∈ T, x < y → y - x ∣ x := by
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨T, hT, ht⟩ := ih
    let d := (T.sup id).factorial
    have hd : 0 < d := Nat.factorial_pos _
    have hn : 0 ∉ T.image (fun t => d + t) := by
      rintro he
      obtain ⟨t, -, he⟩ := mem_image.mp he
      omega
    refine ⟨insert 0 (T.image fun t => d + t), ?_, ?_⟩
    · rw [card_insert_of_notMem hn, card_image_of_injective _ (add_right_injective d), hT]
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hx
    · exact dvd_zero _
    rcases mem_insert.mp hy with rfl | hy
    · omega
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    have huv : u < v := by omega
    have hv' : v ≤ T.sup id := le_sup (f := id) hv
    rw [show d + v - (d + u) = v - u by omega]
    exact dvd_add (Nat.dvd_factorial (by omega) (by omega)) (ht u hu v hv huv)

/-- Assign a different large prime divisor to each excluded shift. -/
private lemma blockOthers (H : Finset ℕ) (L : ℕ) (hL : 0 < L)
    (hc : ∀ h ∈ H, Nat.Coprime (1 + h) L) (S : Finset ℕ)
    (hs : ∀ j ∈ S, j ∉ H) :
    ∃ M a B : ℕ, 0 < M ∧ (∀ h ∈ H, Nat.Coprime (a+h) M) ∧
      ∀ n : ℕ, B ≤ n → n ≡ a [MOD M] →
        n ≡ 1 [MOD L] ∧ ∀ j ∈ S, ¬ (n + j).Prime := by
  induction S using Finset.induction_on with
  | empty => exact ⟨L, 1, 1, hL, hc, fun _ _ h => ⟨h, by simp⟩⟩
  | @insert j S _ ih =>
    obtain ⟨M, a, B, hM, hcop, hold⟩ := ih fun i hi => hs i (mem_insert_of_mem hi)
    obtain ⟨p, hbound, hp⟩ := Nat.exists_infinite_primes (M + j + H.sup id + 1)
    have hMp : M.Coprime p :=
      (hp.coprime_iff_not_dvd.mpr fun hd => (by have := Nat.le_of_dvd hM hd; omega)).symm
    obtain ⟨b, hb, hbp⟩ := Nat.chineseRemainder hMp a (p - j)
    have hj : b + j ≡ 0 [MOD p] := by
      have h := hbp.add_right j
      rw [Nat.sub_add_cancel (by omega : j ≤ p)] at h
      exact h.trans Nat.modulus_modEq_zero
    refine ⟨M*p, b, B+p+1, Nat.mul_pos hM hp.pos, ?_, ?_⟩
    · intro x hx
      apply Nat.Coprime.mul_right
      · exact Nat.coprime_iff_gcd_eq_one.mpr (((hb.add_right x).gcd_eq).trans (hcop x hx).gcd_eq_one)
      apply Nat.Coprime.symm
      apply hp.coprime_iff_not_dvd.mpr
      intro hpx
      have hxe : b+x ≡ b+j [MOD p] := hpx.modEq_zero_nat.trans hj.symm
      have hx' : x ≤ H.sup id := le_sup (f := id) hx
      have he := (Nat.ModEq.add_left_cancel' b hxe).eq_of_lt_of_lt (by omega) (by omega)
      exact hs j (mem_insert_self _ _) (he ▸ hx)
    intro n hn hnb
    have hna := (hnb.of_dvd (dvd_mul_right M p)).trans hb
    obtain ⟨hnL, hnS⟩ := hold n (by omega) hna
    refine ⟨hnL, ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · intro hprime
      have hdiv : p ∣ n+i :=
        Nat.modEq_zero_iff_dvd.mp (((hnb.of_dvd (dvd_mul_left p M)).add_right i).trans hj)
      have := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hdiv
      omega
    · exact hnS i hi

private lemma admissible {H : Finset ℕ} {D : ℕ} (hc : H.card ≤ D)
    (hd : ∀ x ∈ H, D.factorial ∣ x) (p : ℕ) (hp : p.Prime) :
    ∃ r : ℕ, ∀ h ∈ H, ¬ p ∣ r+h := by
  by_cases h : p ≤ D
  · refine ⟨1, fun x hx hpx => hp.not_dvd_one ?_⟩
    exact (Nat.dvd_add_iff_left ((Nat.dvd_factorial hp.pos h).trans (hd x hx))).mpr hpx
  have hlt : (H.image (fun x => x % p)).card < (range p).card := by
    rw [card_range]
    exact lt_of_le_of_lt (card_image_le.trans hc) (by omega)
  obtain ⟨z, hz, hnz⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hzp := mem_range.mp hz
  refine ⟨p-z, ?_⟩
  intro x hx he
  have hz0 : p-z+z ≡ 0 [MOD p] := by
    rw [Nat.sub_add_cancel hzp.le]
    exact Nat.modulus_modEq_zero
  have heq := Nat.ModEq.add_left_cancel' (p-z) (he.modEq_zero_nat.trans hz0.symm)
  exact hnz (mem_image.mpr ⟨x, hx, (show x % p = z % p from heq).trans (Nat.mod_eq_of_lt hzp)⟩)

lemma makeH (k : ℕ) :
    ∃ (H : Finset ℕ) (M a B : ℕ), k ≤ H.card ∧ 0 < M ∧
      (∀ h ∈ H, Nat.Coprime (a+h) M) ∧
      (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ h ∈ H, ¬ p ∣ r+h) ∧
      (∀ n : ℕ, B ≤ n → n ≡ a [MOD M] → ∀ x ∈ H, ∀ y ∈ H, x < y →
        (y-x ∣ n+x-1) ∧ ∀ j : ℕ, x < j → j < y → (n+j).Prime → j ∈ H) := by
  obtain ⟨T, hcard, hdiff⟩ := shifts k
  let D := k + T.sup id
  let F := D.factorial
  let H := T.image (fun x => F*x)
  have hF : 0 < F := Nat.factorial_pos _
  have hH : H.card = k :=
    (card_image_of_injective T (fun _ _ h => Nat.eq_of_mul_eq_mul_left hF h)).trans hcard
  have hdiv (x : ℕ) (hx : x ∈ H) : F ∣ x := by
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    exact dvd_mul_right F u
  have hcop (x : ℕ) (hx : x ∈ H) : Nat.Coprime (1+x) (F*F) := by
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    have hc : Nat.Coprime (1+F*u) F := (Nat.coprime_add_mul_left_left _ _ _).mpr (by simp)
    exact hc.mul_right hc
  obtain ⟨M,a,B,hM,hc,hb⟩ := blockOthers H (F*F) (Nat.mul_pos hF hF) hcop
    (range (H.sup id) \ H) (fun _ hj => (mem_sdiff.mp hj).2)
  refine ⟨H,M,a,B,hH.ge,hM,hc,admissible (D := D) (by unfold D; omega) hdiv,?_⟩
  intro n hn hna x hx y hy hxy
  obtain ⟨hnF, hblock⟩ := hb n hn hna
  constructor
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    have huv : u < v := lt_of_mul_lt_mul_left hxy (Nat.zero_le _)
    have hv' : v ≤ T.sup id := le_sup (f := id) hv
    have hd : v - u ∣ F := Nat.dvd_factorial (by omega) (by unfold D; omega)
    rw [← Nat.mul_sub]
    have h1 : n ≡ 1 [MOD F*(v-u)] := hnF.of_dvd (mul_dvd_mul_left F hd)
    have h2 : F*u ≡ 0 [MOD F*(v-u)] :=
      (mul_dvd_mul_left F (hdiff u hu v hv huv)).modEq_zero_nat
    exact (h1.add h2).symm.dvd'
  · intro j _ hj hp
    by_contra hjH
    have hy' : y ≤ H.sup id := le_sup (f := id) hy
    exact hblock j (mem_sdiff.mpr ⟨mem_range.mpr (by omega), hjH⟩) hp

end O275


namespace O275
open Finset

lemma finish
    (makeH : ∀ k : ℕ, ∃ (H : Finset ℕ) (M a B : ℕ), k ≤ H.card ∧ 0 < M ∧
      (∀ h ∈ H, Nat.Coprime (a+h) M) ∧
      (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ h ∈ H, ¬ p ∣ r+h) ∧
      (∀ n : ℕ, B ≤ n → n ≡ a [MOD M] → ∀ x ∈ H, ∀ y ∈ H, x < y →
        (y-x ∣ n+x-1) ∧ ∀ j : ℕ, x < j → j < y → (n+j).Prime → j ∈ H))
    (cluster : ∃ k : ℕ, ∀ (H : Finset ℕ) (M a : ℕ), k ≤ H.card → 0 < M →
      (∀ h ∈ H, Nat.Coprime (a+h) M) →
      (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ h ∈ H, ¬ p ∣ r+h) →
      ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ n ≡ a [MOD M] ∧
        2 ≤ (H.filter (fun h => (n+h).Prime)).card) :
    Set.Infinite {p : ℕ | ∃ k : ℕ, p = Nat.nth Nat.Prime k ∧ Nat.gcd (p - 1) (Nat.nth Nat.Prime (k + 1) - 1) = Nat.nth Nat.Prime (k + 1) - p} := by
  intro hfin
  obtain ⟨b, hb⟩ := hfin.bddAbove
  obtain ⟨k, hk⟩ := cluster
  obtain ⟨H, M, a, B, hsize, hM, hcop, hadm, hgood⟩ := makeH k
  obtain ⟨n, hn, hmod, htwo⟩ := hk H M a hsize hM hcop hadm (max B (b+1))
  let T := H.filter fun h => (n+h).Prime
  change 2 ≤ T.card at htwo
  have hT : T.Nonempty := card_pos.mp (by omega)
  let x := T.min' hT
  have hx : x ∈ T := T.min'_mem hT
  have hE : (T.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx]; omega)
  let y := (T.erase x).min' hE
  have hy : y ∈ T.erase x := (T.erase x).min'_mem hE
  obtain ⟨hne, hyT⟩ := mem_erase.mp hy
  have hxy : x < y := lt_of_le_of_ne (T.min'_le y hyT) (Ne.symm hne)
  obtain ⟨hxH, hxP⟩ := mem_filter.mp hx
  obtain ⟨hyH, hyP⟩ := mem_filter.mp hyT
  obtain ⟨hd, hbetween⟩ := hgood n (by omega) hmod x hxH y hyH hxy
  let i := Nat.count Nat.Prime (n+x)
  let q := Nat.nth Nat.Prime (i+1)
  have hi : Nat.nth Nat.Prime i = n+x := Nat.nth_count hxP
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hq : n+x < q := hi ▸ hmono (Nat.lt_succ_self i)
  have hq' : q ≤ n+y := by
    have hidx : i < Nat.count Nat.Prime (n+y) := by
      apply hmono.lt_iff_lt.mp
      rw [hi, Nat.nth_count hyP]
      omega
    exact (hmono.monotone hidx).trans_eq (Nat.nth_count hyP)
  have hnext : Nat.nth Nat.Prime (i+1) = n+y := by
    refine hq'.antisymm ?_
    by_contra! he
    change q < n+y at he
    let j := q-n
    have hj : x < j := by unfold j; omega
    have hj' : j < y := by unfold j; omega
    have hjp : (n+j).Prime := by
      rw [show n+j = q by unfold j; omega]
      exact Nat.prime_nth_prime _
    have hjT : j ∈ T := mem_filter.mpr ⟨hbetween j hj hj' hjp,hjp⟩
    exact hj'.not_ge ((T.erase x).min'_le j (mem_erase.mpr ⟨ne_of_gt hj,hjT⟩))
  have hgt : b < n+x := by omega
  apply hgt.not_ge
  apply hb
  refine ⟨i,hi.symm,?_⟩
  rw [hnext, show n+y-1 = (y-x)+(n+x-1) by omega,
    show n+y-(n+x) = y-x by omega, Nat.gcd_add_self_right, Nat.gcd_eq_right hd]

end O275



theorem Conjectures.Oeis.A275697 : (Set.Infinite {p : ℕ | ∃ k : ℕ, p = Nat.nth Nat.Prime k ∧ Nat.gcd (p - 1) (Nat.nth Nat.Prime (k + 1) - 1) = Nat.nth Nat.Prime (k + 1) - p}) := by

  refine O275.finish O275.makeH ?_
  apply O275.cluster_of_measure O275Sieve.blockK
  exact O275Sieve.exists_uniform_block_measure
    (Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re)
