import Conjectures.TriangleLogSaving.Lp01.FPack

namespace LP01

private lemma group12 {s0 t0 : Finset ℕ} {s1 t1 : Finset ℕ} {s2 t2 : Finset ℕ} {s3 t3 : Finset ℕ} {s4 t4 : Finset ℕ} {s5 t5 : Finset ℕ} {s6 t6 : Finset ℕ} {s7 t7 : Finset ℕ} {s8 t8 : Finset ℕ} {s9 t9 : Finset ℕ} {s10 t10 : Finset ℕ} {s11 t11 : Finset ℕ}
    (e0 : s0 ⊆ A ∧ t0 ⊆ A ∧ same s0 t0 ∧ G s0 = G t0 + 1)
    (e1 : s1 ⊆ A ∧ t1 ⊆ A ∧ same s1 t1 ∧ G s1 = G t1 + 1)
    (e2 : s2 ⊆ A ∧ t2 ⊆ A ∧ same s2 t2 ∧ G s2 = G t2 + 1)
    (e3 : s3 ⊆ A ∧ t3 ⊆ A ∧ same s3 t3 ∧ G s3 = G t3 + 1)
    (e4 : s4 ⊆ A ∧ t4 ⊆ A ∧ same s4 t4 ∧ G s4 = G t4 + 1)
    (e5 : s5 ⊆ A ∧ t5 ⊆ A ∧ same s5 t5 ∧ G s5 = G t5 + 1)
    (e6 : s6 ⊆ A ∧ t6 ⊆ A ∧ same s6 t6 ∧ G s6 = G t6 + 1)
    (e7 : s7 ⊆ A ∧ t7 ⊆ A ∧ same s7 t7 ∧ G s7 = G t7 + 1)
    (e8 : s8 ⊆ A ∧ t8 ⊆ A ∧ same s8 t8 ∧ G s8 = G t8 + 1)
    (e9 : s9 ⊆ A ∧ t9 ⊆ A ∧ same s9 t9 ∧ G s9 = G t9 + 1)
    (e10 : s10 ⊆ A ∧ t10 ⊆ A ∧ same s10 t10 ∧ G s10 = G t10 + 1)
    (e11 : s11 ⊆ A ∧ t11 ⊆ A ∧ same s11 t11 ∧ G s11 = G t11 + 1) :
    ∀ i : Fin 12,
      let s := if i.val = 0 then s0 else if i.val = 1 then s1 else if i.val = 2 then s2 else if i.val = 3 then s3 else if i.val = 4 then s4 else if i.val = 5 then s5 else if i.val = 6 then s6 else if i.val = 7 then s7 else if i.val = 8 then s8 else if i.val = 9 then s9 else if i.val = 10 then s10 else s11
      let t := if i.val = 0 then t0 else if i.val = 1 then t1 else if i.val = 2 then t2 else if i.val = 3 then t3 else if i.val = 4 then t4 else if i.val = 5 then t5 else if i.val = 6 then t6 else if i.val = 7 then t7 else if i.val = 8 then t8 else if i.val = 9 then t9 else if i.val = 10 then t10 else t11
      s ⊆ A ∧ t ⊆ A ∧ same s t ∧ G s = G t + 1 := by
  intro i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6
  · exact e7
  · exact e8
  · exact e9
  · exact e10
  · exact e11

private lemma group4 {s0 t0 : Finset ℕ} {s1 t1 : Finset ℕ} {s2 t2 : Finset ℕ} {s3 t3 : Finset ℕ}
    (e0 : s0 ⊆ A ∧ t0 ⊆ A ∧ same s0 t0 ∧ G s0 = G t0 + 1)
    (e1 : s1 ⊆ A ∧ t1 ⊆ A ∧ same s1 t1 ∧ G s1 = G t1 + 1)
    (e2 : s2 ⊆ A ∧ t2 ⊆ A ∧ same s2 t2 ∧ G s2 = G t2 + 1)
    (e3 : s3 ⊆ A ∧ t3 ⊆ A ∧ same s3 t3 ∧ G s3 = G t3 + 1) :
    ∀ i : Fin 4,
      let s := if i.val = 0 then s0 else if i.val = 1 then s1 else if i.val = 2 then s2 else s3
      let t := if i.val = 0 then t0 else if i.val = 1 then t1 else if i.val = 2 then t2 else t3
      s ⊆ A ∧ t ⊆ A ∧ same s t ∧ G s = G t + 1 := by
  intro i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3

theorem buildFAux
    (he : ∀ i, ∀ B Y : Finset ℕ, B ⊆ A → Y ⊆ A → same B Y →
      (b B (w i) = b Y (w i) ↔ p B (probe i) = p Y (probe i)))
    (hpair0 : S0 ⊆ A ∧ T0 ⊆ A ∧ same S0 T0 ∧ G S0 = G T0 + 1)
    (hpair1 : S1 ⊆ A ∧ T1 ⊆ A ∧ same S1 T1 ∧ G S1 = G T1 + 1)
    (hpair2 : S2 ⊆ A ∧ T2 ⊆ A ∧ same S2 T2 ∧ G S2 = G T2 + 1)
    (hpair3 : S3 ⊆ A ∧ T3 ⊆ A ∧ same S3 T3 ∧ G S3 = G T3 + 1)
    (hpair4 : S4 ⊆ A ∧ T4 ⊆ A ∧ same S4 T4 ∧ G S4 = G T4 + 1)
    (hpair5 : S5 ⊆ A ∧ T5 ⊆ A ∧ same S5 T5 ∧ G S5 = G T5 + 1)
    (hpair6 : S6 ⊆ A ∧ T6 ⊆ A ∧ same S6 T6 ∧ G S6 = G T6 + 1)
    (hpair7 : S7 ⊆ A ∧ T7 ⊆ A ∧ same S7 T7 ∧ G S7 = G T7 + 1)
    (hpair8 : S8 ⊆ A ∧ T8 ⊆ A ∧ same S8 T8 ∧ G S8 = G T8 + 1)
    (hpair9 : S9 ⊆ A ∧ T9 ⊆ A ∧ same S9 T9 ∧ G S9 = G T9 + 1)
    (hpair10 : S10 ⊆ A ∧ T10 ⊆ A ∧ same S10 T10 ∧ G S10 = G T10 + 1)
    (hpair11 : S11 ⊆ A ∧ T11 ⊆ A ∧ same S11 T11 ∧ G S11 = G T11 + 1)
    (hcross0 : CS0 ⊆ A ∧ CT0 ⊆ A ∧ same CS0 CT0 ∧ G CS0 = G CT0 + 1)
    (hcross1 : CS1 ⊆ A ∧ CT1 ⊆ A ∧ same CS1 CT1 ∧ G CS1 = G CT1 + 1)
    (hcross2 : CS2 ⊆ A ∧ CT2 ⊆ A ∧ same CS2 CT2 ∧ G CS2 = G CT2 + 1)
    (hcross3 : CS3 ⊆ A ∧ CT3 ⊆ A ∧ same CS3 CT3 ∧ G CS3 = G CT3 + 1)
    (hescapePair : ES ⊆ A ∧ ET ⊆ A ∧ same ES ET ∧ G ES = G ET + 2) :
    ∃ F : Finset (Finset ℕ), F.card ≤ 4692 ∧ (∀ Y ∈ F, Y ⊆ A) ∧
      (∀ J : Finset ℕ, J ⊆ A → J.card ≤ 12 →
        ∃ Y ∈ F, ∃ B ∈ F, same Y B ∧ Y ∩ J = B ∩ J ∧ G Y ≠ G B) ∧
      (∀ U : Finset ℕ, U ⊆ I → ok F U → 12 ≤ U.card) ∧
      ok F probes ∧
      ∃ B Y : Finset ℕ, B ⊆ A ∧ Y ⊆ A ∧ B ∉ F ∧ Y ∉ F ∧ same B Y ∧
        (∀ i, p B (probe i) = p Y (probe i)) ∧ G B = G Y + 2 := by
  exact pack he (group12 hpair0 hpair1 hpair2 hpair3 hpair4 hpair5 hpair6 hpair7
    hpair8 hpair9 hpair10 hpair11) (group4 hcross0 hcross1 hcross2 hcross3) hescapePair

end LP01
