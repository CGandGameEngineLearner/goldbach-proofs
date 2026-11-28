import Mathlib

private theorem interval_equiv (L U d c k : ℕ) (hd : 0 < d) :
    k ∈ Finset.Ico (CeilDiv.ceilDiv (L-c) d) (CeilDiv.ceilDiv (U+1-c) d) ↔ d*k+c ∈ Finset.Icc L U := by
  rw [Finset.mem_Ico, Finset.mem_Icc, ceilDiv_le_iff_le_mul hd, lt_iff_not_ge,
    ceilDiv_le_iff_le_mul hd]
  omega

theorem Conjectures.Cuts.Task395ba02c0b7383d46aab4a6b : (by
  classical
  exact ∀ (L U d c : ℕ) (P : ℕ → Bool), 0<d → c<d →
    ((Finset.Icc L U).filter (fun n => n % d=c ∧ P (n/d)=true)).card =
      ((Finset.Ico (CeilDiv.ceilDiv (L-c) d) (CeilDiv.ceilDiv (U+1-c) d)).filter (fun k => P k=true)).card) := by
  classical
  intro L U d c P hd hc
  have recov (k : ℕ) : (d*k+c)/d = k := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt hc,zero_add]
  have rem (k : ℕ) : (d*k+c)%d = c := by simp [Nat.add_mod,Nat.mod_eq_of_lt hc]
  apply Finset.card_bij (fun n _ => n/d)
  · intro n hn
    obtain ⟨hI,hr,hp⟩ := Finset.mem_filter.mp hn
    have he := Nat.div_add_mod n d
    rw [hr] at he
    exact Finset.mem_filter.mpr ⟨(interval_equiv L U d c _ hd).mpr (by rwa [he]),hp⟩
  · intro a ha b hb he
    have h1 := Nat.div_add_mod a d
    have h2 := Nat.div_add_mod b d
    rw [(Finset.mem_filter.mp ha).2.1,he] at h1
    rw [(Finset.mem_filter.mp hb).2.1] at h2
    omega
  · intro k hk
    obtain ⟨hI,hp⟩ := Finset.mem_filter.mp hk
    exact ⟨d*k+c,Finset.mem_filter.mpr ⟨(interval_equiv L U d c k hd).mp hI,rem k,by rwa [recov]⟩,recov k⟩
