import Conjectures.TriangleLogSaving.Dn04.Base

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

-- Specialize the low-divisor branch of DN06.Source to an arbitrary
-- prime in the certified range. The second coordinate records the column.
lemma small_degree {d : ℕ} {ks : List ℕ} (hd : 4363 ≤ d) (hD : d ≤ 4501) (hp : d.Prime)
    (he : endList.all (fun z => !(z / 4294967296 == d) || ks.contains (z % 4294967296)) = true)
    (hf : forkList.all (fun z => !(z / 4294967296 / 4294967296 == d) ||
      ks.contains (z / 4294967296 % 4294967296)) = true) : tracked d ks := by
  intro S T H j hj i hi hdiv
  have hja := ForkCert.active H.hs H.ht hj
  have hjk : j < k := mem_range.mp (mem_filter.mp hja).1
  have hjb : j < 4294967296 := hjk.trans (by decide : k < 4294967296)
  obtain ⟨cert,hcert⟩ := ForkCert.record checkedRows hja
  let q := cell j i / d
  have hq : cell j i = d*q := (Nat.mul_div_cancel' hdiv).symm
  have hsnd := low_sound hja hd hD hp hi hq hcert
  by_cases hbig : D < q
  · have ht := List.all_eq_true.mp he _ (hsnd.1 hbig)
    have h1 : endKey d j / 4294967296 = d := by unfold endKey; omega
    have h2 : endKey d j % 4294967296 = j := by unfold endKey; omega
    simpa only [h1,h2,beq_self_eq_true,Bool.not_true,Bool.false_or,List.contains_iff_mem] using ht
  have hu : q ≤ D := le_of_not_gt hbig
  have hl := ForkCert.qlarge hja hi hD hq
  have hqd : q ∣ cell j i := ⟨d,hq.trans (mul_comm _ _)⟩
  obtain ⟨l,hlU,hne,s,hs,v,hv⟩ :=
    mate H.hs H.ht H.hd hj hi (mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 4600000) hl.le,hu⟩) hqd
  have hla := ForkCert.active H.hs H.ht hlU
  obtain ⟨hv0,hv1,hvp⟩ := ForkCert.second hla hs hl hu hv
  have hnp : v ≠ d := by
    rintro rfl
    exact ForkCert.different hja hla hne (hq.trans ((mul_comm _ _).trans hv.symm))
  have ht := List.all_eq_true.mp hf _
    (fork_sound (hsnd.2 hu) hD hu hjk hla hs hv hv0 hv1 hvp hnp)
  have hlk : l < k := mem_range.mp (mem_filter.mp hla).1
  have hlb : l < 4294967296 := hlk.trans (by decide : k < 4294967296)
  have h1 : forkKey d j l / 4294967296 / 4294967296 = d := by unfold forkKey; omega
  have h2 : forkKey d j l / 4294967296 % 4294967296 = j := by unfold forkKey; omega
  simpa only [h1,h2,beq_self_eq_true,Bool.not_true,Bool.false_or,List.contains_iff_mem] using ht

end JD4
end
