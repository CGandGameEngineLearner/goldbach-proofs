import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.PairCap
import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.LongDivisor.TowerSpectrum
import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.LongDivisor.GridOne

/-!
# From the coefficient transfer to the signed sieve

Only the summed sequence needs an archimedean estimate. Before summation
we charge the orbits inside that radius to the transfer for each divisor.
The charge is monotone in the dimension, even for a singleton residue.
-/

noncomputable section
open scoped Classical BigOperators
open Polynomial Finset GFG GFGStep TgfqtShortProof Dwork LongDivisor LongDivisor.TowerSpectrum

namespace RootTransfer

theorem mass_pos {c r : ℝ} (hc : 1 < c) (L n : ℕ) : 0 < mass c r L n := by
  have := stateBase_pos hc
  have := mask_pos hc
  unfold mass
  positivity

def bill (l j k : ℕ) (c r ρ : ℝ) := 2 * (r / (r - ρ)) * mass c r l (j+k)

theorem bill_nonneg {l j k : ℕ} {c r ρ : ℝ}
    (hc : 1 < c) (hρ : 0 ≤ ρ) (hlr : ρ < r) :
    0 ≤ bill l j k c r ρ := by
  have hr_pos : 0 < r := hρ.trans_lt hlr
  have hsub : 0 < r - ρ := sub_pos.mpr hlr
  have := mass_pos (r:=r) hc l (j+k)
  unfold bill
  positivity

/-- Full power sum with the mass restricted to small algebraic orbits. -/
theorem pair_expansion (b : ℕ) {p d : ℕ} [Fact p.Prime] [NeZero d] (ho : p ≠ 2)
    (hq : (10 : ℝ) ^ 12 ≤ (p : ℝ) ^ d) {L j k : ℕ} {c Q z B : (FExt p d 1)[X]}
    (hc : GFGStep.FormDegree L j c Q) (hz : GFGStep.FormDegree L k z B)
    {c_base r_p ρ : ℝ} (hc_gt : 1 < c_base)
    (hρ : 0 ≤ ρ) (hLr : ρ < r_p) (hjkr : ((j + k : ℕ) : ℝ) * (1/8) ≤ r_p) :
    OrbitTower b (fun s => (GFGStep.pairZ (GFGStep.formAt L c Q) (GFGStep.formAt L z B) s : ℝ))
      (((p : ℝ) ^ d) ^ ρ)
      (bill L j k c_base r_p ρ) := by
  have hY := GFGStep.form_monic hc
  have hZ := GFGStep.form_monic hz
  have hdefY := GFGStep.form_defined c Q L
  have hdefZ := GFGStep.form_defined z B L
  have hrat := pairZ_rat ho hq hY hZ hdefY hdefZ
  have hr_nn : 0 ≤ r_p := hρ.trans hLr.le
  have hcap := pair_cap _ _ ho hY hZ hc_gt hr_nn hjkr
  rw [Fintype.card_fin] at hcap
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hq_pos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos hp_pos d
  have hq_gt1 : 1 < (p : ℝ) ^ d := by linarith
  let A : ℝ := ((p : ℝ) ^ d) ^ ρ
  let R_p : ℝ := ((p : ℝ) ^ r_p) ^ d
  have hR_p_eq : R_p = ((p : ℝ) ^ d) ^ r_p := by
    unfold R_p; rw [← Real.rpow_natCast_mul hp_pos.le, ← Real.rpow_mul_natCast hp_pos.le]
    congr 1; ring
  have hA_ge1 : 1 ≤ A := Real.one_le_rpow hq_gt1.le hρ
  have hAR : A < R_p := by
    rw [hR_p_eq]
    exact Real.rpow_lt_rpow_of_exponent_lt hq_gt1 hLr
  let M := mass c_base r_p L (j+k)
  have hB_ge1 : 1 ≤ R_p ^ ⌊M⌋₊ := one_le_pow₀ (hA_ge1.trans hAR.le)
  have hexp := orbit_expansion_of_cap b hrat hA_ge1 hAR hB_ge1 hcap
  refine hexp.mono ?_
  have hlogq_pos : 0 < Real.log ((p : ℝ) ^ d) := Real.log_pos hq_gt1
  have hlogR : Real.log (R_p ^ ⌊M⌋₊) = (⌊M⌋₊ : ℝ) * (r_p * Real.log ((p : ℝ) ^ d)) := by
    rw [Real.log_pow, hR_p_eq, Real.log_rpow hq_pos]
  have hlogRA : Real.log (R_p / A) = (r_p - ρ) * Real.log ((p : ℝ) ^ d) := by
    rw [hR_p_eq, Real.log_div (by positivity) (by positivity),
      Real.log_rpow hq_pos]
    unfold A; rw [Real.log_rpow hq_pos]; ring
  rw [hlogR, hlogRA]
  have hdiv_eq : (⌊M⌋₊ : ℝ) * (r_p * Real.log ((p : ℝ) ^ d)) /
      ((r_p - ρ) * Real.log ((p : ℝ) ^ d)) = (⌊M⌋₊ : ℝ) * (r_p / (r_p - ρ)) := by
    field_simp [hlogq_pos.ne', (sub_pos.mpr hLr).ne']
  rw [hdiv_eq]
  have hM_nn : 0 ≤ M := (mass_pos hc_gt L (j+k)).le
  have hfl : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le hM_nn
  have hrp_div_nn : 0 ≤ r_p / (r_p - ρ) := div_nonneg hr_nn (sub_pos.mpr hLr).le
  unfold bill
  calc
    2 * ((⌊M⌋₊ : ℝ) * (r_p / (r_p - ρ)))
      ≤ 2 * (M * (r_p / (r_p - ρ))) := by nlinarith
    _ = 2 * (r_p / (r_p - ρ)) * mass c_base r_p L (j+k) := by unfold M; ring

variable {F : Type} [Field F] [Fintype F]

theorem term_mass {p e₀ : ℕ} [Fact p.Prime] [NeZero e₀]
    (e : F ≃+* FExt p e₀ 1) (b : ℕ) (ho : p ≠ 2) (hq : (10 : ℝ) ^ 12 ≤ (p : ℝ) ^ e₀)
    {l j k : ℕ} {D c Q z B : F[X]}
    (hc : GFGStep.FormDegree l j c Q) (hz : GFGStep.FormDegree l k z (-B))
    (hQ : Q.Monic) (hB : B.Monic) (hD : D.Monic) (hcop : IsCoprime D Q)
    {c_base r_p ρ : ℝ} (hc_gt : 1 < c_base) (hmask1 : 1 ≤ mask c_base)
    (hρ : 0 ≤ ρ) (hlr : ρ < r_p) (hjkr : ((j + k : ℕ) : ℝ) * (1/8) ≤ r_p) :
    OrbitTower b (Tower.term e l D c Q z B) (((p : ℝ) ^ e₀) ^ ρ)
      (bill l j k c_base r_p ρ) := by
  have hc0 : 0 < c_base := zero_lt_one.trans hc_gt
  by_cases hx : ∃ a ∈ GFG.box F l, D ∣ c + Q * a
  · obtain ⟨a, ha, he⟩ := hx
    let L := l - D.natDegree
    have hu : IsMonicOfDegree (c + Q * a) j := by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ha
      exact hc.stable t
    have hv : IsMonicOfDegree (z - B * a) k := by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ha
      rw [sub_eq_add_neg, ← neg_mul]
      exact hz.stable t
    have h₁ : GFGStep.FormDegree L j (c + Q * a) (if L = 0 then 0 else Q * D) := by
      apply Tower.clip_degree hu hc.1
      intro h
      rcases hc.2.2 with h0 | h0
      · exact (hQ.ne_zero h0).elim
      have hl := natDegree_mul_le (p := Q) (q := D)
      unfold L at *; omega
    have h₂ : GFGStep.FormDegree L k (z - B * a) (if L = 0 then 0 else -(B * D)) := by
      apply Tower.clip_degree hv hz.1
      intro h
      rcases hz.2.2 with h0 | h0
      · exact (hB.ne_zero (neg_eq_zero.mp h0)).elim
      rw [natDegree_neg] at h0 ⊢
      have hl := natDegree_mul_le (p := B) (q := D)
      unfold L at *; omega
    have hL_le : L ≤ l := Nat.sub_le l D.natDegree
    have hexp := pair_expansion b ho hq (h₁.transmit e.toRingHom) (h₂.transmit e.toRingHom)
      hc_gt hρ hlr hjkr
    have hmono : bill L j k c_base r_p ρ ≤
        bill l j k c_base r_p ρ := by
      unfold bill
      have hrp_pos : 0 < r_p := hρ.trans_lt hlr
      have hsub : 0 < r_p - ρ := sub_pos.mpr hlr
      have hmask_pos := mask_pos hc_gt
      have hstate := stateBase_pos hc_gt
      unfold mass
      gcongr
    refine (hexp.mono hmono).cong fun r => ?_
    unfold Tower.term Tower.draw
    rw [Tower.renormalize (Tower.lift e _) hD hcop ha he z B]
    rw [GFGStep.pairZ_forms, Polynomial.map_map, Polynomial.map_map,
      Polynomial.map_map, Polynomial.map_map]
    rfl
  · apply (OrbitTower.empty b (bill_nonneg hc_gt hρ hlr)).cong
    intro r
    unfold Tower.term GFGStep.signedClass
    rw [Finset.filter_eq_empty_iff.mpr (by
      intro a ha hv
      exact Tower.no_new_residue (Tower.lift e _) hD hcop hx ⟨a, ha, hv⟩), Finset.sum_empty]

set_option maxRecDepth 4096 in
theorem signed_mass {p e₀ d : ℕ} [Fact p.Prime] [NeZero e₀]
    (e : F ≃+* FExt p e₀ 1) (b : ℕ) (hb : d.factorial ∣ b)
    (ho : p ≠ 2) (hq : (10 : ℝ) ^ 12 ≤ (p : ℝ) ^ e₀)
    {l j k : ℕ} {N c Q z B : F[X]}
    (hc : GFGStep.FormDegree l j c Q) (hz : GFGStep.FormDegree l k z (-B))
    (hN : IsMonicOfDegree N d) (hg : GFG.Good N B Q) (hQ : Q.Monic) (hB : B.Monic)
    {c_base r_p ρ : ℝ} (hc_gt : 1 < c_base) (hmask1 : 1 ≤ mask c_base)
    (hρ : 0 ≤ ρ) (hlr : ρ < r_p) (hjkr : ((j + k : ℕ) : ℝ) * (1/8) ≤ r_p) :
    OrbitTower b (Tower.signed e l N c Q z B) (((p : ℝ) ^ e₀) ^ ρ)
      ((((GFG.monDiv d N).filter Squarefree).card : ℝ) *
        bill l j k c_base r_p ρ) := by
  let M_p := bill l j k c_base r_p ρ
  have ht (D : F[X]) (hD : D ∈ (GFG.monDiv d N).filter Squarefree) :
      OrbitTower b (fun s => GFG.mu D * Tower.term e l D c Q z B s) (((p : ℝ) ^ e₀) ^ ρ) M_p := by
    obtain ⟨hD', _⟩ := Finset.mem_filter.mp hD
    obtain ⟨hDmon, hv⟩ := (GFG.mem_monDiv hN).mp hD'
    have hcop := IsCoprime.of_isCoprime_of_dvd_left hg.2.2.symm hv
    have he := term_mass e b ho hq hc hz hQ hB hDmon hcop hc_gt hmask1 hρ hlr hjkr
    have hsign : |GFG.mu D| = 1 := by simp [GFG.mu,(Finset.mem_filter.mp hD).2,abs_pow]
    rcases (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).mp hsign with hp | hn
    · simpa only [hp,one_mul] using he
    · simpa only [hn,neg_one_mul] using he.neg
  have he := OrbitTower.collection b (W := fun D s => GFG.mu D * Tower.term e l D c Q z B s)
    ((GFG.monDiv d N).filter Squarefree) (B := fun _ => M_p) ht
  have hm : (∑ _ ∈ (GFG.monDiv d N).filter Squarefree, M_p) ≤
      (((GFG.monDiv d N).filter Squarefree).card : ℝ) * M_p := by
    rw [Finset.sum_const, nsmul_eq_mul]
  apply (he.mono hm).cong
  intro r
  have hs : Nat.card (FExt p e₀ (b * r + 1)) = Nat.card F ^ (b * r + 1) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Tower.field_size e _ (by omega)]
  have hs' : d.factorial.Coprime (b * r + 1) :=
    Nat.Coprime.of_dvd_left hb
      ((Nat.coprime_mul_left_add_right b 1 r).mpr (Nat.coprime_one_right _))
  unfold Tower.signed Tower.draw
  rw [Tower.lifted_expansion (Tower.lift e _) hs hs' hN]
  symm
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun D _ => ?_
  by_cases hsq : Squarefree D
  · rw [ite_eq_left hsq]
    rfl
  · simp [hsq, GFG.mu]

set_option maxRecDepth 4096 in
theorem through_tower (ho : Odd (Fintype.card F)) (hq : (10 : ℝ) ^ 12 ≤ GFG.q F)
    {d l j k : ℕ} {N c Q z B : F[X]}
    (hc : GFGStep.FormDegree l j c Q) (hz : GFGStep.FormDegree l k z (-B))
    (hN : IsMonicOfDegree N d) (hg : GFG.Good N B Q) (hQ : Q.Monic) (hB : B.Monic)
    (he : B * c + Q * z = N) {ρ : ℝ}
    (hext : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type) [Field E] [Fintype E] (ι : F →+* E),
      |GFGStep.jointProduct l (c.map ι) (Q.map ι) (z.map ι) (B.map ι)| ≤ C * (GFG.q E) ^ ρ)
    {c_base r_p : ℝ} (hc_gt : 1 < c_base) (hmask1 : 1 ≤ mask c_base)
    (hρ : 0 ≤ ρ) (hlr : ρ < r_p) (hjkr : ((j + k : ℕ) : ℝ) * (1/8) ≤ r_p) :
    |GFG.affineSum l N Q B c z true| ≤
      (((GFG.monDiv d N).filter Squarefree).card : ℝ) *
        bill l j k c_base r_p ρ *
        (GFG.q F) ^ ρ := by
  let p := ringChar F
  obtain ⟨e₀, hp, hd⟩ := FiniteField.card F p
  let _ : Fact p.Prime := ⟨hp⟩
  let d₀ : ℕ := e₀
  have hd₀ : 1 ≤ d₀ := e₀.pos
  let _ : NeZero d₀ := ⟨by omega⟩
  have he' : Fintype.card F = Fintype.card (FExt p d₀ 1) := by
    rw [Dwork.card_fqSubfield p d₀ 1 hd₀ le_rfl, mul_one]; exact hd
  have hq' : GFG.q F = (p : ℝ) ^ d₀ := by unfold GFG.q; rw [hd, Nat.cast_pow]
  have h₂ : p ≠ 2 := GFG.odd_char ho
  let e := FiniteField.ringEquivOfCardEq (K := F) (K' := FExt p d₀ 1) he'
  obtain ⟨C, hC, hbd⟩ := hext
  have ha := signed_mass e d.factorial dvd_rfl h₂ (hq'.symm ▸ hq) hc hz hN hg hQ hB
    hc_gt hmask1 hρ hlr hjkr
  rw [← hq'] at ha
  rw [← Tower.signed_first e (GFG.odd_char ho) h₂ hN.monic hc hz]
  have hp0 : 0 < GFG.q F := by unfold GFG.q; positivity
  apply ha.base (Nat.factorial_pos d) hC (Real.rpow_pos_of_pos hp0 ρ)
  intro r hr
  let s := d.factorial * r + 1
  have hs : 1 ≤ s := by unfold s; omega
  have hcard := Tower.field_size e s hs
  have hh := hbd (FExt p d₀ s) (Tower.lift e s)
  have hs' : GFG.q (FExt p d₀ s) = GFG.q F ^ s := by
    unfold GFG.q; rw [hcard, Nat.cast_pow]
  rw [hs', ← Real.rpow_natCast_mul hp0.le, mul_comm (s : ℝ) ρ,
    Real.rpow_mul_natCast hp0.le] at hh
  unfold Tower.signed Tower.draw
  rw [GFGStep.draw_signed (GFG.odd_char ho) hg he hc hz]
  exact hh

end RootTransfer
