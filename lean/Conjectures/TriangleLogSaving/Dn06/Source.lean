import Conjectures.TriangleLogSaving.Dn06.Base

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

namespace ForkCert

lemma active {S T : Finset ℕ} (hs : S ⊆ A) (ht : T ⊆ A)
    {j : ℕ} (hj : j ∈ U S T) : j ∈ A := by
  rcases mem_union.mp hj with h | h
  · exact hs (mem_sdiff.mp h).1
  · exact ht (mem_sdiff.mp h).1

lemma limits {j i : ℕ} (hj : j ∈ A) (hi : i < 3) :
    20747636910 ≤ cell j i ∧ cell j i < 41495273820 ∧
    82990547640 < (cell j i).minFac^3 := by
  obtain ⟨hl,hu,_,hc,_⟩ :=
    (mem_filter.mp hj).2 (cell j i) (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
  change 82990547640 ≤ 4*cell j i at hl
  change 2*cell j i < 82990547640 at hu
  exact ⟨by omega,by omega,hc⟩

-- The minimum-factor argument and numerical thresholds are adapted from
-- Conjectures.TriangleLogSaving.Dn03.Reduction (visible_factor, start_of_chain).
lemma second {l s q v : ℕ} (hl : l ∈ A) (hs : s < 3)
    (hq : 4600000 < q) (hq' : q ≤ D) (hy : cell l s = q*v) :
    4363 ≤ v ∧ v ≤ 9021 ∧ v.Prime := by
  obtain ⟨hlo,hhi,hcube⟩ := limits hl hs
  have hv : 2 ≤ v := by
    change q ≤ 9218586 at hq'
    by_contra! h
    have := Nat.mul_le_mul hq' (show v ≤ 1 by omega)
    omega
  have hv' : v ≤ 9021 := by
    by_contra! h
    have := Nat.mul_le_mul (show 4600000 ≤ q by omega) (show 9022 ≤ v by omega)
    omega
  have hm : 4363 ≤ (cell l s).minFac := by
    have hn : 4361 < (cell l s).minFac := by
      by_contra! hu
      have := Nat.pow_le_pow_left hu 3
      omega
    have hp := Nat.minFac_prime (show cell l s ≠ 1 by omega)
    rcases hp.eq_two_or_odd with h | h <;> omega
  have hvd : v ∣ cell l s := ⟨q, hy.trans (mul_comm _ _)⟩
  refine ⟨hm.trans (Nat.minFac_le_of_dvd hv hvd),hv',?_⟩
  by_contra hn
  have hmn : 4363 ≤ v.minFac :=
    hm.trans (Nat.minFac_le_of_dvd (Nat.minFac_prime (show v ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd _).trans hvd))
  have hh := (Nat.pow_le_pow_left hmn 2).trans (Nat.minFac_sq_le_self (by omega) hn)
  omega

lemma different {j i l s : ℕ} (hj : j ∈ A) (hl : l ∈ A) (hne : l ≠ j) :
    cell j i ≠ cell l s := by
  have h1 : j < 3486784401 := mem_range.mp (mem_filter.mp hj).1
  have h2 : l < 3486784401 := mem_range.mp (mem_filter.mp hl).1
  change 20747636910 + 1 + 2*(j + 3486784401*i) ≠ 20747636910 + 1 + 2*(l + 3486784401*s)
  omega

lemma cellCost {j : ℕ} (hc : cost j ≠ 0) : ∃ i < 3, unitCost (cell j i) ≠ 0 := by
  by_contra! h
  exact hc (by rw [cost,h 0 (by decide),h 1 (by decide),h 2 (by decide)]; norm_num)

lemma reason {x : ℕ} (hx : unitCost x ≠ 0) :
    hidden x = true ∨ (∃ p, pcs p = true ∧ p ∣ x) ∨ 6038129 ∣ x := by
  by_cases hh : hidden x = true
  · exact Or.inl hh
  right
  by_cases h1 : x % 4363 = 0
  · exact Or.inl ⟨4363,by decide,Nat.dvd_of_mod_eq_zero h1⟩
  by_cases h2 : x % 4373 = 0
  · exact Or.inl ⟨4373,by decide,Nat.dvd_of_mod_eq_zero h2⟩
  by_cases h3 : x % 4451 = 0
  · exact Or.inl ⟨4451,by decide,Nat.dvd_of_mod_eq_zero h3⟩
  right
  by_contra hn
  have h4 : x % 6038129 ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
  exact hx (by simp [unitCost,hh,h1,h2,h3,h4])

lemma pr4363 : Nat.Prime 4363 := by norm_num
lemma pr4373 : Nat.Prime 4373 := by norm_num
lemma pr4391 : Nat.Prime 4391 := by norm_num
lemma pr4397 : Nat.Prime 4397 := by norm_num
lemma pr4409 : Nat.Prime 4409 := by norm_num
lemma pr4421 : Nat.Prime 4421 := by norm_num
lemma pr4423 : Nat.Prime 4423 := by norm_num
lemma pr4441 : Nat.Prime 4441 := by norm_num
lemma pr4447 : Nat.Prime 4447 := by norm_num
lemma pr4451 : Nat.Prime 4451 := by norm_num
lemma pr4457 : Nat.Prime 4457 := by norm_num
lemma pr4463 : Nat.Prime 4463 := by norm_num
lemma pr4481 : Nat.Prime 4481 := by norm_num
lemma pr4483 : Nat.Prime 4483 := by norm_num
lemma pr4493 : Nat.Prime 4493 := by norm_num

lemma certified {x : ℕ} (hh : hidden x = true) :
    ∃ p, 4363 ≤ p ∧ p ≤ 4501 ∧ p.Prime ∧ p ∣ x ∧ D < x/p := by
  obtain ⟨p,hp,hd⟩ := List.any_eq_true.mp hh
  obtain ⟨hz,hq⟩ := Bool.and_eq_true_iff.mp hd
  have hall : 4363 ≤ p ∧ p ≤ 4501 ∧ p.Prime := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨by decide,by decide,pr4363⟩
    · exact ⟨by decide,by decide,pr4373⟩
    · exact ⟨by decide,by decide,pr4391⟩
    · exact ⟨by decide,by decide,pr4397⟩
    · exact ⟨by decide,by decide,pr4409⟩
    · exact ⟨by decide,by decide,pr4421⟩
    · exact ⟨by decide,by decide,pr4423⟩
    · exact ⟨by decide,by decide,pr4441⟩
    · exact ⟨by decide,by decide,pr4447⟩
    · exact ⟨by decide,by decide,pr4451⟩
    · exact ⟨by decide,by decide,pr4457⟩
    · exact ⟨by decide,by decide,pr4463⟩
    · exact ⟨by decide,by decide,pr4481⟩
    · exact ⟨by decide,by decide,pr4483⟩
    · exact ⟨by decide,by decide,pr4493⟩
  exact ⟨p,hall.1,hall.2.1,hall.2.2,Nat.dvd_of_mod_eq_zero (eq_of_beq hz),of_decide_eq_true hq⟩

lemma short {p : ℕ} (h : pcs p = true) : 4363 ≤ p ∧ p ≤ 4501 ∧ p.Prime := by
  simp only [pcs, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl|rfl)|rfl
  · exact ⟨by decide,by decide,pr4363⟩
  · exact ⟨by decide,by decide,pr4373⟩
  · exact ⟨by decide,by decide,pr4451⟩

end ForkCert

lemma ForkCert.record {j : ℕ} {F : Rows} (rowsOK : GoodBlock lowOK 0 15015 F) (hja : j ∈ A) :
    ∃ cert, lowOK (j % 15015) cert = true :=
  ⟨_,(readBits rowsOK hja).2.2⟩

lemma ForkCert.qlarge {j i p q : ℕ} (hj : j ∈ A) (hi : i < 3)
    (h1 : p ≤ 4501) (hq : cell j i = p*q) : 4600000 < q := by
  by_contra! hb
  have hb' := Nat.mul_le_mul h1 hb
  have hmin := (ForkCert.limits hj hi).1
  omega

lemma source
    (mate : ∀ {S T : Finset ℕ}, S ⊆ A → T ⊆ A → same S T → ∀ {j i d : ℕ},
      j ∈ U S T → i < 3 → d ∈ Icc 1 D → d ∣ cell j i →
      ∃ l ∈ U S T, l ≠ j ∧ ∃ s < 3, d ∣ cell l s)
    (checkedRows : GoodBlock lowOK 0 15015 allRows)
    (fork_sound : ∀ {p q r l s v : ℕ}, nearKey p q r ∈ nearList → p ≤ 4501 →
      q ≤ D → r < k → l ∈ A → s < 3 → cell l s = q*v →
      4363 ≤ v → v ≤ 9021 → v.Prime → v ≠ p → forkKey p r l ∈ forkList)
    {S T : Finset ℕ} (hs : S ⊆ A) (ht : T ⊆ A) (h : same S T)
    {j : ℕ} (hj : j ∈ U S T) (hc : cost j ≠ 0) :
    (∃ p ≤ 4501, endKey p j ∈ endList) ∨
    (∃ p, pcs p = true ∧ ∃ l < k, forkKey p j l ∈ forkList) ∨
    ∃ i < 3, 6038129 ∣ cell j i := by
  have hja := ForkCert.active hs ht hj
  obtain ⟨cert,hcert⟩ := ForkCert.record checkedRows hja
  obtain ⟨i,hi,hx⟩ := ForkCert.cellCost hc
  rcases ForkCert.reason hx with hh | ⟨p,pc,pd⟩ | h6
  · obtain ⟨p,h0,h1,hp,hpd,hq⟩ := ForkCert.certified hh
    have he := (Nat.mul_div_cancel' hpd).symm
    exact Or.inl ⟨p,h1,(low_sound hja h0 h1 hp hi he hcert).1 hq⟩
  · obtain ⟨h0,h1,hp⟩ := ForkCert.short pc
    let q := cell j i / p
    have hq : cell j i = p*q := (Nat.mul_div_cancel' pd).symm
    have hsnd := low_sound hja h0 h1 hp hi hq hcert
    by_cases hq' : D < q
    · exact Or.inl ⟨p,h1,hsnd.1 hq'⟩
    have hu : q ≤ D := le_of_not_gt hq'
    have hl := ForkCert.qlarge hja hi h1 hq
    have hqd : q ∣ cell j i := ⟨p,hq.trans (mul_comm _ _)⟩
    obtain ⟨l,hlU,hne,s,hs',v,hv⟩ :=
      mate hs ht h hj hi (mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 4600000) hl.le,hu⟩) hqd
    have hla := ForkCert.active hs ht hlU
    obtain ⟨hv0,hv1,hvp⟩ := ForkCert.second hla hs' hl hu hv
    have hnp : v ≠ p := by
      rintro rfl
      exact ForkCert.different hja hla hne (hq.trans ((mul_comm _ _).trans hv.symm))
    have hjk : j < k := mem_range.mp (mem_filter.mp hja).1
    have hlk : l < k := mem_range.mp (mem_filter.mp hla).1
    exact Or.inr (Or.inl ⟨p,pc,l,hlk,
      fork_sound (hsnd.2 hu) h1 hu hjk hla hs' hv hv0 hv1 hvp hnp⟩)
  · exact Or.inr (Or.inr ⟨i,hi,h6⟩)

end JDN
end
