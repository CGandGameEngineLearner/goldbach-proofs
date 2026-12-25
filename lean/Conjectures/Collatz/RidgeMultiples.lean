import Mathlib
import Conjectures.Collatz.RidgeTruncation

namespace RidgeMultiplesAux

open scoped BigOperators

private def T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t
private def O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1)
private def W : ℕ → ℕ → ℕ := fun t x => (O t x).card
private def C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x
private noncomputable def a : ℝ := Real.log 3 / Real.log 2
private noncomputable def D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ)
private def Btm : ℕ → ℕ → Prop := fun x A => C x A ∧ ∀ i < A, x ≤ X i x
private def Cy : ℕ × ℕ → Prop := fun z => Btm z.1 z.2
private def K : ℕ × ℕ → ℕ := fun z => W z.2 z.1
private noncomputable def d : ℕ × ℕ → ℝ := fun z => D z.2 z.1
private def g : ℕ × ℕ → ℕ := fun z => Nat.gcd z.2 (K z)
private noncomputable def q : ℝ := 46583 / 50000
private def H : Prop := ∃ U : ℝ, 0 < U ∧ ∀ u Y t : ℕ, 2 ≤ Y → (241 / 20 : ℝ) * (Real.log (2 * (Y : ℝ)) / Real.log 2) ≤ (t : ℝ) → (((Finset.Ico u (u + Y)).image (fun z => (X t z, W t z))).card : ℝ) ≤ U * (Y : ℝ) ^ q

private lemma trunc_apply (hH : H) :
    ∃ V : ℝ, 0 < V ∧ ∀ t : ℝ, 0 < t → ∀ S : Finset (ℕ × ℕ),
      (∀ z ∈ S, Cy z) → (∑ z ∈ S, min t (d z)) ≤ V * t ^ (1 - q) := by
  exact Conjectures.Collatz.RidgeTruncation hH

private lemma gcd_pos_of_cy {z : ℕ × ℕ} (hz : Cy z) : 0 < g z := by
  unfold g
  exact Nat.gcd_pos_of_pos_left _ hz.1.2.1

private lemma d_eq_g_mul {b k : ℕ} (hk : 0 < k) (hcop : Nat.Coprime b k)
    {z : ℕ × ℕ} (hAK : z.2 * k = b * K z) :
    d z = (g z : ℝ) * ((b : ℝ) - a * (k : ℝ)) := by
  have hkdvd : k ∣ K z := by
    have h1 : k ∣ b * K z := by
      rw [← hAK]
      exact ⟨z.2, by ring⟩
    exact (hcop.symm).dvd_of_dvd_mul_left h1
  obtain ⟨m, hm⟩ := hkdvd
  have hAk : z.2 * k = b * (k * m) := by rw [hAK, hm]
  have hAcancel : z.2 * k = (b * m) * k := by rw [hAk]; ring
  have hA : z.2 = b * m := Nat.eq_of_mul_eq_mul_right hk hAcancel
  have hg : g z = m := by
    unfold g
    rw [hA, hm, Nat.gcd_mul_right, hcop.gcd_eq_one]
    ring
  have hW : W z.2 z.1 = k * m := hm
  have hd : d z = (z.2 : ℝ) - a * ((k * m : ℕ) : ℝ) := by
    unfold d D
    rw [hW]
  rw [hd, hA, hg]
  push_cast
  ring

private lemma card_real_le_of_lt {G : Finset ℕ} {T : ℝ} (hT : 0 ≤ T)
    (hpos : ∀ m ∈ G, 1 ≤ m) (hlt : ∀ m ∈ G, (m : ℝ) < T) : (G.card : ℝ) ≤ T := by
  rcases G.eq_empty_or_nonempty with he | hne
  · subst he
    simp
    exact hT
  · let M := G.max' hne
    have hMmem : M ∈ G := Finset.max'_mem G hne
    have hMlt : (M : ℝ) < T := hlt M hMmem
    have hsub : G ⊆ Finset.Icc 1 M := by
      intro m hm
      exact Finset.mem_Icc.mpr ⟨hpos m hm, Finset.le_max' G m hm⟩
    have hcard : G.card ≤ M := by
      have h := Finset.card_le_card hsub
      simpa using h
    have hcast : (G.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcard
    linarith

private theorem main (hH : H) : ∃ V : ℝ, 0 < V ∧
    ∀ b k : ℕ, 0 < k → Nat.Coprime b k → 0 < (b : ℝ) - a * (k : ℝ) →
    ∀ S : Finset (ℕ × ℕ), (∀ z ∈ S, Cy z) → (∀ z ∈ S, z.2 * k = b * K z) →
    ((S.image g).card : ℝ) ≤ V * ((b : ℝ) - a * (k : ℝ)) ^ (-(q / (1 + q))) := by
  classical
  obtain ⟨V0, hV0pos, hcap⟩ := trunc_apply hH
  refine ⟨1 + V0, by linarith, ?_⟩
  intro b k hk hcop hdpos S hCy hAK
  set delta : ℝ := (b : ℝ) - a * (k : ℝ) with hdelta
  set xq : ℝ := q / (1 + q) with hxq
  have hq0 : 0 < q := by unfold q; norm_num
  have hq1 : q < 1 := by unfold q; norm_num
  have hden : 0 < 1 + q := by linarith
  have hxqpos : 0 < xq := by rw [hxq]; exact div_pos hq0 hden
  have hdelta_pos : 0 < delta := hdpos
  set T : ℝ := delta ^ (-xq) with hTdef
  set lam : ℝ := delta ^ (1 - xq) with hlamdef
  have hTpos : 0 < T := Real.rpow_pos_of_pos hdelta_pos _
  have hlampos : 0 < lam := Real.rpow_pos_of_pos hdelta_pos _
  have hlam_mul : lam = delta * T := by
    rw [hlamdef, hTdef]
    have h1 : (1 : ℝ) - xq = 1 + (-xq) := by ring
    rw [h1, Real.rpow_add hdelta_pos, Real.rpow_one]
  have hlam_pow : lam ^ (-q) = T := by
    rw [hlamdef, hTdef, ← Real.rpow_mul hdelta_pos.le]
    congr 1
    rw [hxq]
    field_simp [hden.ne']
    ring
  set G : Finset ℕ := S.image g with hG
  set Gs : Finset ℕ := G.filter (fun m => (m : ℝ) < T) with hGs
  set Gl : Finset ℕ := G.filter (fun m => ¬ ((m : ℝ) < T)) with hGl
  have hsplit : G.card = Gs.card + Gl.card := by
    rw [hGs, hGl]
    have h := Finset.card_filter_add_card_filter_not (s := G) (p := fun m : ℕ => (m : ℝ) < T)
    omega
  have hGs_bound : (Gs.card : ℝ) ≤ T := by
    apply card_real_le_of_lt hTpos.le
    · intro m hm
      have hmG : m ∈ G := (Finset.mem_filter.mp hm).1
      obtain ⟨z, hzS, hzg⟩ := Finset.mem_image.mp hmG
      have hgp : 0 < g z := gcd_pos_of_cy (hCy z hzS)
      rw [← hzg]
      omega
    · intro m hm; exact (Finset.mem_filter.mp hm).2
  set Sbig : Finset (ℕ × ℕ) := S.filter (fun z => lam ≤ d z) with hSbig
  have hSbigCy : ∀ z ∈ Sbig, Cy z := by
    intro z hz
    exact hCy z (Finset.mem_filter.mp hz).1
  have hcapS := hcap lam hlampos Sbig hSbigCy
  have hsum : (∑ z ∈ Sbig, min lam (d z)) = lam * (Sbig.card : ℝ) := by
    have h1 : (∑ z ∈ Sbig, min lam (d z)) = ∑ z ∈ Sbig, lam := by
      apply Finset.sum_congr rfl
      intro z hz
      exact min_eq_left (Finset.mem_filter.mp hz).2
    rw [h1, Finset.sum_const]
    simp [nsmul_eq_mul, mul_comm]
  rw [hsum] at hcapS
  have hpow : lam ^ (1 - q) = lam * (lam ^ (-q)) := by
    have h := Real.rpow_add hlampos 1 (-q)
    rw [Real.rpow_one] at h
    have h1 : (1 : ℝ) + (-q) = 1 - q := by ring
    rw [h1] at h
    exact h
  rw [hpow] at hcapS
  have hSbigbound : (Sbig.card : ℝ) ≤ V0 * T := by
    have h2 : lam * (Sbig.card : ℝ) ≤ lam * (V0 * lam ^ (-q)) := by
      calc lam * (Sbig.card : ℝ) ≤ V0 * (lam * lam ^ (-q)) := hcapS
        _ = lam * (V0 * lam ^ (-q)) := by ring
    have h3 : (Sbig.card : ℝ) ≤ V0 * lam ^ (-q) := by
      exact (mul_le_mul_iff_of_pos_left hlampos).mp h2
    rw [hlam_pow] at h3
    exact h3
  have hGl_sub : Gl ⊆ Sbig.image g := by
    intro m hm
    have hmG : m ∈ G := (Finset.mem_filter.mp hm).1
    have hnotlt : ¬ ((m : ℝ) < T) := (Finset.mem_filter.mp hm).2
    have hmT : T ≤ (m : ℝ) := le_of_not_gt hnotlt
    obtain ⟨z, hzS, hzg⟩ := Finset.mem_image.mp hmG
    have hd_eq : d z = (g z : ℝ) * delta := d_eq_g_mul hk hcop (hAK z hzS)
    have hlam_le : lam ≤ d z := by
      rw [hd_eq, hzg]
      calc lam = delta * T := hlam_mul
        _ ≤ delta * (m : ℝ) := by
            exact mul_le_mul_of_nonneg_left hmT hdelta_pos.le
        _ = (m : ℝ) * delta := by ring
    exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzS, hlam_le⟩, hzg⟩
  have hGl_bound : (Gl.card : ℝ) ≤ V0 * T := by
    have h1 : Gl.card ≤ Sbig.card := le_trans (Finset.card_le_card hGl_sub) Finset.card_image_le
    have h2 : (Gl.card : ℝ) ≤ (Sbig.card : ℝ) := by exact_mod_cast h1
    exact le_trans h2 hSbigbound
  have hGcard : (G.card : ℝ) = (Gs.card : ℝ) + (Gl.card : ℝ) := by
    have h : ((G.card : ℕ) : ℝ) = ((Gs.card + Gl.card : ℕ) : ℝ) := by rw [hsplit]
    push_cast at h ⊢
    exact h
  calc (G.card : ℝ) = (Gs.card : ℝ) + (Gl.card : ℝ) := hGcard
    _ ≤ T + V0 * T := add_le_add hGs_bound hGl_bound
    _ = (1 + V0) * T := by ring
    _ = (1 + V0) * delta ^ (-xq) := by rw [hTdef]

end RidgeMultiplesAux

theorem Conjectures.Collatz.RidgeMultiples : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x; let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ); let Btm : ℕ → ℕ → Prop := fun x A => C x A ∧ ∀ i < A, x ≤ X i x; let Cy : ℕ × ℕ → Prop := fun z => Btm z.1 z.2; let K : ℕ × ℕ → ℕ := fun z => W z.2 z.1; let d : ℕ × ℕ → ℝ := fun z => D z.2 z.1; let g : ℕ × ℕ → ℕ := fun z => Nat.gcd z.2 (K z); let q : ℝ := 46583 / 50000; let H : Prop := ∃ U : ℝ, 0 < U ∧ ∀ u Y t : ℕ, 2 ≤ Y → (241 / 20 : ℝ) * (Real.log (2 * (Y : ℝ)) / Real.log 2) ≤ (t : ℝ) → (((Finset.Ico u (u + Y)).image (fun z => (X t z, W t z))).card : ℝ) ≤ U * (Y : ℝ) ^ q; H → ∃ V : ℝ, 0 < V ∧ ∀ b k : ℕ, 0 < k → Nat.Coprime b k → 0 < (b : ℝ) - a * (k : ℝ) → ∀ S : Finset (ℕ × ℕ), (∀ z ∈ S, Cy z) → (∀ z ∈ S, z.2 * k = b * K z) → ((S.image g).card : ℝ) ≤ V * ((b : ℝ) - a * (k : ℝ)) ^ (-(q / (1 + q))))) := by
  classical
  exact RidgeMultiplesAux.main
