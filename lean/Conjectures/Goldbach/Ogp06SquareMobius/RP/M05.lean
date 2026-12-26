import Conjectures.Goldbach.Ogp06SquareMobius.RP.M01
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M04

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.RP.M05.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Selected sources combined and proofs adapted to the verified Goldbach modules.

-- RamanujanPetersson.Gamma0.Modular.Level.HeckeInftyAux
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
def Lleft : Submodule ℚ HeckeAlg := LinearMap.range (LinearMap.mulLeft ℚ (1 - hk matT))
def Gm (A : ℕ) (c : ℤ) (D : ℕ) : HeckeAlg := hk !![(A : ℤ), c; 0, (D : ℤ)]
lemma Gm_mul (A : ℕ) (c : ℤ) (D : ℕ) (A' : ℕ) (c' : ℤ) (D' : ℕ) :
    Gm A c D * Gm A' c' D' = Gm (A * A') (A * c' + c * D') (D * D') := by
  unfold Gm
  rw [← map_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
lemma hk_matT : hk matT = Gm 1 1 1 := by
  unfold Gm matT; congr 1
lemma T_mul_Gm (A : ℕ) (c : ℤ) (D : ℕ) : hk matT * Gm A c D = Gm A (c + D) D := by
  rw [hk_matT, Gm_mul]; congr 1 <;> simp
lemma mem_Lleft_of {x etaVar : HeckeAlg} (h : x = (1 - hk matT) * etaVar) : x ∈ Lleft :=
  ⟨etaVar, h.symm⟩
lemma Gm_red (A : ℕ) (c : ℤ) (D : ℕ) : Gm A c D - Gm A (c + D) D ∈ Lleft := by
  refine mem_Lleft_of (etaVar := Gm A c D) ?_
  rw [sub_mul, one_mul, T_mul_Gm]
lemma Gm_shift (A : ℕ) (c : ℤ) (D : ℕ) (j : ℤ) :
    Lleft.mkQ (Gm A (c + j * D) D) = Lleft.mkQ (Gm A c D) := by
  have key : ∀ c : ℤ, Lleft.mkQ (Gm A (c + D) D) = Lleft.mkQ (Gm A c D) := by
    intro c
    have := Gm_red A c D
    simp only [Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    simpa using neg_mem this
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have := key (c + i * D)
    rw [show c + ((i : ℤ) + 1) * D = c + i * D + D by ring, this, ih]
  | pred i ih =>
    have := key (c + (-(i : ℤ) - 1) * D)
    rw [show c + (-(i : ℤ) - 1) * D + D = c + -(i : ℤ) * D by ring] at this
    rw [← this, ih]
lemma sum_range_shift {M : Type*} [AddCommMonoid M] (f : ℕ → M) (d s : ℕ) (hd : 0 < d) :
    ∑ b ∈ range d, f ((s + b) % d) = ∑ b ∈ range d, f b := by
  have hinj : Set.InjOn (fun b => (s + b) % d) (range d : Set ℕ) := by
    intro x hx y hy hxy
    simp only [coe_range, Set.mem_Iio] at hx hy
    have : (s + x) ≡ (s + y) [MOD d] := hxy
    have := Nat.ModEq.add_left_cancel' s this
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  have himg : (range d).image (fun b => (s + b) % d) = range d := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_image, mem_range] at hx ⊢
      obtain ⟨b, _, rfl⟩ := hx
      exact Nat.mod_lt _ hd
    · rw [card_image_of_injOn hinj]
  conv_rhs => rw [← himg]
  rw [sum_image hinj]
lemma Gm_mod (A q d : ℕ) (n : ℕ) :
    Lleft.mkQ (Gm A (q * n) (q * d)) = Lleft.mkQ (Gm A (q * (n % d : ℕ)) (q * d)) := by
  have h := Gm_shift A (q * (n % d : ℕ)) (q * d) (n / d : ℕ)
  rw [← h]
  congr 2
  have : (n % d : ℕ) + d * (n / d : ℕ) = n := Nat.mod_add_div n d
  have h2 : ((n % d : ℕ) : ℤ) + d * ((n / d : ℕ) : ℤ) = n := by exact_mod_cast this
  simp only [Nat.cast_mul]
  linear_combination (q : ℤ) * (-h2)
lemma sum_Gm_shift (A q d s : ℕ) (hd : 0 < d) :
    Lleft.mkQ (∑ b ∈ range d, Gm A (q * ((s + b : ℕ) : ℤ)) (q * d)) =
      Lleft.mkQ (∑ b ∈ range d, Gm A (q * (b : ℤ)) (q * d)) := by
  rw [map_sum, map_sum]
  have : ∀ b ∈ range d, Lleft.mkQ (Gm A (q * ((s + b : ℕ) : ℤ)) (q * d)) =
      Lleft.mkQ (Gm A (q * (((s + b) % d : ℕ) : ℤ)) (q * d)) := fun b _ => Gm_mod A q d (s + b)
  rw [sum_congr rfl this]
  exact sum_range_shift (fun b => Lleft.mkQ (Gm A (q * (b : ℤ)) (q * d))) d s hd
lemma heckeInfty_eq (n : ℕ) :
    heckeInfty n = ∑ a ∈ n.divisors, ∑ b ∈ range (n / a), Gm a b (n / a) := rfl
lemma heckeInfty_mul_T_class (n : ℕ) (hn : 1 ≤ n) :
    Lleft.mkQ (heckeInfty n * hk matT) = Lleft.mkQ (heckeInfty n) := by
  rw [heckeInfty_eq, Finset.sum_mul, map_sum, map_sum]
  refine sum_congr rfl fun a ha => ?_
  have hd : 0 < n / a := Nat.div_pos (Nat.divisor_le ha) (Nat.pos_of_mem_divisors ha)
  rw [Finset.sum_mul, hk_matT]
  have : ∀ b ∈ range (n / a), Gm a b (n / a) * Gm 1 1 1 =
      Gm a (((1 : ℕ) : ℤ) * ((a + b : ℕ) : ℤ)) (1 * (n / a)) := by
    intro b _
    rw [Gm_mul]; congr 1 <;> simp
  rw [sum_congr rfl this, sum_Gm_shift a 1 (n / a) a hd, map_sum]
  simp
lemma Yblock (p A d : ℕ) (hd : 0 < d) :
    Lleft.mkQ (∑ b ∈ range d, ∑ b' ∈ range p,
        Gm (p * A) (((p * A : ℕ) : ℤ) * b' + b * p) (d * p)) =
      Lleft.mkQ (p • ∑ c ∈ range d, Gm (p * A) (p * (c : ℤ)) (p * d)) := by
  rw [sum_comm, map_sum]
  have h1 : ∀ b' ∈ range p, Lleft.mkQ (∑ b ∈ range d,
      Gm (p * A) (((p * A : ℕ) : ℤ) * b' + b * p) (d * p)) =
      Lleft.mkQ (∑ c ∈ range d, Gm (p * A) (p * (c : ℤ)) (p * d)) := by
    intro b' _
    rw [← sum_Gm_shift (p * A) p d (A * b') hd]
    refine congrArg Lleft.mkQ (sum_congr rfl fun b _ => ?_)
    rw [mul_comm d p]
    congr 2
    push_cast; ring
  rw [sum_congr rfl h1, sum_const, card_range, map_nsmul]
lemma sum_range_mul_add {M : Type*} [AddCommMonoid M] (f : ℕ → M) (p N : ℕ) :
    ∑ b ∈ range N, ∑ b' ∈ range p, f (b' + p * b) = ∑ c ∈ range (p * N), f c := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, mul_add, mul_one, sum_range_add]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [add_comm]
lemma heckeInfty_pow (p : ℕ) (hp : p.Prime) (k : ℕ) :
    heckeInfty (p ^ k) = ∑ i ∈ range (k + 1), ∑ b ∈ range (p ^ (k - i)),
      Gm (p ^ i) b (p ^ (k - i)) := by
  rw [heckeInfty_eq, Nat.divisors_prime_pow hp, sum_map]
  refine sum_congr rfl fun i hi => ?_
  have : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
  simp [Nat.pow_div this hp.pos]
lemma heckeInfty_prime (p : ℕ) (hp : p.Prime) :
    heckeInfty p = (∑ b ∈ range p, Gm 1 b p) + Gm p 0 1 := by
  have := heckeInfty_pow p hp 1
  rw [pow_one] at this
  rw [this]
  simp [sum_range_succ]
def rowP (p m i : ℕ) : HeckeAlg :=
  ∑ b ∈ range (p ^ (m + 1 - i)), Gm (p ^ i) b (p ^ (m + 1 - i))
lemma rowP_mul_diag (p m i : ℕ) (hi : i ≤ m + 1) :
    rowP p m i * Gm p 0 1 =
      ∑ b ∈ range (p ^ (m + 2 - (i + 1))), Gm (p ^ (i + 1)) b (p ^ (m + 2 - (i + 1))) := by
  have h : m + 2 - (i + 1) = m + 1 - i := by omega
  rw [h, rowP, Finset.sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [Gm_mul]; congr 1 <;> simp [pow_succ]
lemma rowP_mul_off (p m i : ℕ) :
    rowP p m i * (∑ b' ∈ range p, Gm 1 b' p) =
      ∑ b ∈ range (p ^ (m + 1 - i)), ∑ b' ∈ range p,
        Gm (p ^ i) (((p ^ i : ℕ) : ℤ) * b' + b * p) (p ^ (m + 1 - i) * p) := by
  rw [rowP, Finset.sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun b' _ => ?_
  rw [Gm_mul]; congr 1 <;> simp
lemma rowP_succ_class (p m k : ℕ) (hp : 0 < p) (hk : k ≤ m) :
    Lleft.mkQ (rowP p m (k + 1) * (∑ b' ∈ range p, Gm 1 b' p)) =
      Lleft.mkQ ((p : ℚ) • (Gm p 0 p * ∑ c ∈ range (p ^ (m - k)), Gm (p ^ k) c (p ^ (m - k)))) := by
  have h : m + 1 - (k + 1) = m - k := by omega
  rw [rowP_mul_off, h]
  have := Yblock p (p ^ k) (p ^ (m - k)) (pow_pos hp _)
  rw [← pow_succ'] at this
  rw [this, Finset.mul_sum, Nat.cast_smul_eq_nsmul]
  congr 2
  refine sum_congr rfl fun c _ => ?_
  rw [Gm_mul]; congr 1 <;> simp [pow_succ']
lemma rowP_zero_class (p m : ℕ) (hp : 0 < p) :
    rowP p m 0 * (∑ b' ∈ range p, Gm 1 b' p) =
      ∑ c ∈ range (p ^ (m + 2 - 0)), Gm (p ^ 0) c (p ^ (m + 2 - 0)) := by
  rw [rowP_mul_off]
  simp only [Nat.sub_zero, pow_zero]
  have e2 : p ^ (m + 1) * p = p ^ (m + 2) := (pow_succ p (m + 1)).symm
  have := sum_range_mul_add (fun c : ℕ => Gm 1 (c : ℤ) (p ^ (m + 2))) p (p ^ (m + 1))
  rw [← pow_succ'] at this
  rw [e2, ← this]
  refine sum_congr rfl fun b _ => sum_congr rfl fun b' _ => ?_
  congr 1
  push_cast; ring
lemma prime_pow_class (p : ℕ) (hp : p.Prime) (m : ℕ) :
    Lleft.mkQ (heckeInfty (p ^ (m + 1)) * heckeInfty p) =
      Lleft.mkQ (heckeInfty (p ^ (m + 2)) +
        (p : ℚ) • (hk (pScal p) * heckeInfty (p ^ m))) := by
  have hLHS : heckeInfty (p ^ (m + 1)) * heckeInfty p =
      ∑ i ∈ range (m + 2), (rowP p m i * (∑ b' ∈ range p, Gm 1 b' p) + rowP p m i * Gm p 0 1) := by
    rw [heckeInfty_pow p hp (m + 1), heckeInfty_prime p hp, Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_add]; rfl
  have hhk : hk (pScal p) = Gm p 0 p := rfl
  have hB : ∑ i ∈ range (m + 2), rowP p m i * Gm p 0 1 =
      ∑ i ∈ range (m + 2), ∑ b ∈ range (p ^ (m + 2 - (i + 1))),
        Gm (p ^ (i + 1)) b (p ^ (m + 2 - (i + 1))) :=
    sum_congr rfl fun i hi => rowP_mul_diag p m i (by simpa [Nat.lt_succ_iff] using hi)
  have hC : Lleft.mkQ (∑ k ∈ range (m + 1), rowP p m (k + 1) * (∑ b' ∈ range p, Gm 1 b' p)) =
      Lleft.mkQ ((p : ℚ) • (Gm p 0 p *
        ∑ k ∈ range (m + 1), ∑ c ∈ range (p ^ (m - k)), Gm (p ^ k) c (p ^ (m - k)))) := by
    rw [Finset.mul_sum, Finset.smul_sum, map_sum, map_sum]
    exact sum_congr rfl fun k hk' =>
      rowP_succ_class p m k hp.pos (by simpa [Nat.lt_succ_iff] using hk')
  rw [hLHS, heckeInfty_pow p hp (m + 2), heckeInfty_pow p hp m, hhk, sum_add_distrib,
    sum_range_succ' (fun i => rowP p m i * (∑ b' ∈ range p, Gm 1 b' p)) (m + 1), hB,
    sum_range_succ' _ (m + 2), rowP_zero_class p m hp.pos, map_add, map_add, hC]
  simp only [map_add]
  abel
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.HeckeInfty
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem heckeInfty_mul_one_sub_T (n : ℕ) (hn : 1 ≤ n) :
    ∃ etaVar : HeckeAlg, PMEq (heckeInfty n * (1 - hk matT)) ((1 - hk matT) * etaVar) := by
  have h : heckeInfty n * (1 - hk matT) ∈ Lleft := by
    have := heckeInfty_mul_T_class n hn
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at this
    rw [mul_sub, mul_one]
    simpa using neg_mem this
  obtain ⟨etaVar, hη⟩ := h
  exact ⟨etaVar, by
    have : heckeInfty n * (1 - hk matT) - (1 - hk matT) * etaVar = 0 := by
      simp only [LinearMap.mulLeft_apply] at hη; rw [hη, sub_self]
    unfold PMEq; rw [this]; exact zero_mem _⟩
theorem heckeInfty_prime_pow_mul (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ∃ etaVar : HeckeAlg, PMEq (heckeInfty (p ^ (m + 1)) * heckeInfty p)
      (heckeInfty (p ^ (m + 2)) + (p : ℚ) • (hk (pScal p) * heckeInfty (p ^ m)) +
        (1 - hk matT) * etaVar) := by
  have h := prime_pow_class p (Fact.out) m
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at h
  obtain ⟨etaVar, hη⟩ := h
  refine ⟨etaVar, ?_⟩
  simp only [LinearMap.mulLeft_apply] at hη
  unfold PMEq
  rw [sub_add_eq_sub_sub, hη, sub_self]
  exact zero_mem _
theorem heckeInfty_one : heckeInfty 1 = 1 := by
  simp [heckeInfty]
  rw [MonoidAlgebra.one_def, Matrix.one_fin_two.symm]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Preserve
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem algActN_mem_WN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (m : ℕ) (hm : m.Coprime N)
    (ξ : HeckeAlg) (hS : SupportedDet m ξ) (hB : PropB ξ) :
    ∀ Φ ∈ WN N w, algActN N w ξ Φ ∈ WN N w := by
  intro Φ hΦ
  have hV : Φ ∈ VN N w := hΦ.1.1
  have k1 : algActN N w (1 + hk matS) Φ = 0 := hΦ.1.2
  have k2 : algActN N w (1 + hk matU + hk (matU * matU)) Φ = 0 := hΦ.2
  refine ⟨⟨algActN_mem_VN_of_supp N w hw m hm ξ hS Φ hV, ?_⟩, ?_⟩
  · show algActN N w (1 + hk matS) (algActN N w ξ Φ) = 0
    obtain ⟨etaVar, hη⟩ := hB.1
    rw [← algActN_mul N w ξ _ Φ hV, algActN_pmEq N w hw hη Φ hV, algActN_mul N w _ etaVar Φ hV, k2,
      map_zero]
  · show algActN N w (1 + hk matU + hk (matU * matU)) (algActN N w ξ Φ) = 0
    obtain ⟨etaVar, hη⟩ := hB.2
    rw [← algActN_mul N w ξ _ Φ hV, algActN_pmEq N w hw hη Φ hV, algActN_mul N w _ etaVar Φ hV, k1,
      map_zero]
theorem CN_le_WN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) : CN N w ≤ WN N w := by
  rintro _ ⟨Q, hQ, rfl⟩
  have hV : Q ∈ VN N w := hQ.1
  have hT : actN N w matT Q = Q := sub_eq_zero.mp hQ.2
  have hT' : actN N w matTinv Q = Q := by
    have := actN_mul N w matT matTinv Q
    rw [matT_mul_matTinv, actN_one_apply N w Q hV, hT] at this
    exact this.symm
  have hSV : algActN N w (hk matS - 1) Q ∈ VN N w := by
    rw [algActN_sub_apply, algActN_hk, algActN_one N w Q hV]
    exact sub_mem (actN_mem_VN N w hw _ (by simp [matS]) Q hV) hV
  refine ⟨⟨hSV, ?_⟩, ?_⟩
  · show algActN N w (1 + hk matS) (algActN N w (hk matS - 1) Q) = 0
    rw [← algActN_mul N w _ _ Q hV]
    have : (hk matS - 1) * (1 + hk matS) = hk (matS * matS) - 1 := by
      rw [← hk_mul_hk]; noncomm_ring
    rw [this, algActN_sub_apply, algActN_hk, algActN_one N w Q hV, matS_mul_matS]
    rw [actN_neg_mat N w hw 1 Q (fun v => (hV v).2.2), actN_one_apply N w Q hV, sub_self]
  · show algActN N w (1 + hk matU + hk (matU * matU)) (algActN N w (hk matS - 1) Q) = 0
    rw [← algActN_mul N w _ _ Q hV]
    have h1 : PMEq ((hk matS - 1) * (1 + hk matU + hk (matU * matU)))
        ((hk matTinv - 1) * (1 + hk matU + hk (matU * matU))) := by
      unfold PMEq
      rw [← sub_mul, sub_sub_sub_cancel_right]
      have : (hk matS - hk matTinv) * (1 + hk matU + hk (matU * matU)) =
          hk (-matTinv) - hk matTinv := by
        rw [sub_mul]
        simp only [mul_add, mul_one, hk_mul_hk]
        rw [matS_mul_UU, matS_mul_matU, matS_eq]
        abel
      rw [this, show hk (-matTinv) - hk matTinv = -(hk matTinv - hk (-matTinv)) by abel]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨matTinv, rfl⟩)
    rw [algActN_pmEq N w hw h1 Q hV, algActN_mul N w _ _ Q hV, algActN_sub_apply, algActN_hk,
      algActN_one N w Q hV, hT', sub_self, map_zero]
theorem algActN_mem_CN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (m : ℕ) (hm1 : 1 ≤ m)
    (hm : m.Coprime N) (ξ : HeckeAlg) (hS : SupportedDet m ξ) (hA : PropA m ξ) :
    ∀ Φ ∈ CN N w, algActN N w ξ Φ ∈ CN N w := by
  intro Φ hΦ
  obtain ⟨Q0, hQ0, rfl⟩ := Submodule.mem_map.mp hΦ
  have hV : Q0 ∈ VN N w := hQ0.1
  have hT : actN N w matT Q0 = Q0 := sub_eq_zero.mp hQ0.2
  obtain ⟨etaVar, hη⟩ := hA
  have hkill : ∀ θ : HeckeAlg, algActN N w ((1 - hk matT) * θ) Q0 = 0 := by
    intro θ
    rw [algActN_mul N w _ _ Q0 hV, algActN_sub_apply, algActN_hk, algActN_one N w Q0 hV, hT,
      sub_self, map_zero]
  set Q1 := algActN N w (heckeInfty m) Q0 with hQ1
  have hQ1V : Q1 ∈ VN N w := algActN_heckeInfty_mem_VN N w hw m hm Q0 hV
  refine ⟨Q1, ⟨hQ1V, ?_⟩, ?_⟩
  · show actN N w matT Q1 - Q1 = 0
    obtain ⟨θ, hθ⟩ := heckeInfty_mul_one_sub_T m hm1
    have h1 := algActN_pmEq N w hw hθ Q0 hV
    rw [hkill θ, algActN_mul N w _ _ Q0 hV, algActN_sub_apply, algActN_hk,
      algActN_one N w _ hQ1V] at h1
    exact sub_eq_zero.mpr (sub_eq_zero.mp h1).symm
  · have hPE : PMEq ((hk matS - 1) * ξ) (heckeInfty m * (hk matS - 1) - (1 - hk matT) * etaVar) := by
      unfold PMEq
      unfold PMEq at hη
      have e : (hk matS - 1) * ξ - (heckeInfty m * (hk matS - 1) - (1 - hk matT) * etaVar) =
          -((1 - hk matS) * ξ - heckeInfty m * (1 - hk matS) - (1 - hk matT) * etaVar) := by
        noncomm_ring
      rw [e]; exact Submodule.neg_mem _ hη
    rw [show algActN N w (hk matS - 1) Q1 = algActN N w (heckeInfty m * (hk matS - 1)) Q0 from
      (algActN_mul N w _ _ Q0 hV).symm,
      show algActN N w ξ (algActN N w (hk matS - 1) Q0) = algActN N w ((hk matS - 1) * ξ) Q0 from
      (algActN_mul N w _ _ Q0 hV).symm, algActN_pmEq N w hw hPE Q0 hV, algActN_sub_apply, hkill,
      sub_zero]
theorem algActN_pScal_mem_WN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (s : ℕ) (hs : s.Coprime N) :
    ∀ Φ ∈ WN N w, algActN N w (hk (pScal s)) Φ ∈ WN N w := by
  intro Φ hΦ
  have hV : Φ ∈ VN N w := hΦ.1.1
  have k1 : algActN N w (1 + hk matS) Φ = 0 := hΦ.1.2
  have k2 : algActN N w (1 + hk matU + hk (matU * matU)) Φ = 0 := hΦ.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [algActN_hk]
    exact actN_mem_VN N w hw _ (pScal_det_unit N s hs) Φ hV
  · show algActN N w (1 + hk matS) (algActN N w (hk (pScal s)) Φ) = 0
    rw [← algActN_comm_pScal N w s _ Φ hV, k1, map_zero]
  · show algActN N w (1 + hk matU + hk (matU * matU)) (algActN N w (hk (pScal s)) Φ) = 0
    rw [← algActN_comm_pScal N w s _ Φ hV, k2, map_zero]
theorem algActN_pScal_mem_CN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (s : ℕ) (hs : s.Coprime N) :
    ∀ Φ ∈ CN N w, algActN N w (hk (pScal s)) Φ ∈ CN N w := by
  intro Φ hΦ
  obtain ⟨Q0, hQ0, rfl⟩ := Submodule.mem_map.mp hΦ
  have hV : Q0 ∈ VN N w := hQ0.1
  have hT : actN N w matT Q0 = Q0 := sub_eq_zero.mp hQ0.2
  have hQ1V : algActN N w (hk (pScal s)) Q0 ∈ VN N w := by
    rw [algActN_hk]; exact actN_mem_VN N w hw _ (pScal_det_unit N s hs) Q0 hV
  refine ⟨algActN N w (hk (pScal s)) Q0, ⟨hQ1V, ?_⟩, ?_⟩
  · show actN N w matT (algActN N w (hk (pScal s)) Q0) - algActN N w (hk (pScal s)) Q0 = 0
    have : actN N w matT (algActN N w (hk (pScal s)) Q0) = algActN N w (hk (pScal s)) Q0 := by
      calc actN N w matT (algActN N w (hk (pScal s)) Q0)
          = algActN N w (hk matT) (algActN N w (hk (pScal s)) Q0) := by rw [algActN_hk N w matT]
        _ = algActN N w (hk (pScal s)) (algActN N w (hk matT) Q0) :=
            (algActN_comm_pScal N w s _ Q0 hV).symm
        _ = _ := by rw [algActN_hk N w matT, hT]
    rw [this, sub_self]
  · exact (algActN_comm_pScal N w s _ Q0 hV).symm
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Nebentypus.ParityPreserve
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral
theorem algActN_one_parity (N : ℕ) [NeZero N] (w : ℕ) (Φ : FunN N)
    (hΦ : Φ ∈ VNParity N w) : algActN N w 1 Φ = Φ := by
  have h1 : (1 : HeckeAlg) = hk 1 :=
    (map_one (MonoidAlgebra.of ℚ Mat2)).symm
  rw [h1, algActN_hk]
  ext1 y
  rw [actN_apply]
  simp [rowAct_one, Finset.filter_eq', polyActW_one w _ (hΦ y).1]
theorem algActN_mul_parity (N : ℕ) [NeZero N] (w : ℕ)
    (ξ etaVar : HeckeAlg) (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    algActN N w (ξ * etaVar) Φ = algActN N w etaVar (algActN N w ξ Φ) := by
  induction ξ using MonoidAlgebra.induction_on with
  | of M =>
    induction etaVar using MonoidAlgebra.induction_on with
    | of M' =>
      have he : hk M * hk M' = hk (M * M') :=
        (map_mul (MonoidAlgebra.of ℚ Mat2) M M').symm
      rw [he, algActN_hk, algActN_hk, algActN_hk, actN_mul]
    | add x y hx hy =>
      rw [mul_add, algActN_add, algActN_add, LinearMap.add_apply,
        LinearMap.add_apply, hx, hy]
    | smul r x hx =>
      rw [mul_smul_comm, algActN_smul, algActN_smul,
        LinearMap.smul_apply, LinearMap.smul_apply, hx]
  | add x y hx hy =>
    rw [add_mul, algActN_add, algActN_add, LinearMap.add_apply,
      LinearMap.add_apply, map_add, hx, hy]
  | smul r x hx =>
    rw [smul_mul_assoc, algActN_smul, algActN_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hx]
theorem algActN_mem_VNParity_of_supp (N : ℕ) [NeZero N] (w m : ℕ)
    (hm : m.Coprime N) (ξ : HeckeAlg) (hS : SupportedDet m ξ)
    (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    algActN N w ξ Φ ∈ VNParity N w := by
  rw [algActN_eq_sum N w ξ ξ.coeff.support le_rfl,
    LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun M hM => ?_
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _
    (actN_mem_VNParity N w M
      (det_unit_of_coprime N m hm M (hS M hM)) Φ hΦ)
theorem algActN_heckeInfty_mem_VNParity (N : ℕ) [NeZero N]
    (w m : ℕ) (hm : m.Coprime N) (Φ : FunN N)
    (hΦ : Φ ∈ VNParity N w) :
    algActN N w (heckeInfty m) Φ ∈ VNParity N w := by
  unfold heckeInfty
  rw [algActN_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [algActN_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [algActN_hk]
  refine actN_mem_VNParity N w _ ?_ Φ hΦ
  rw [Nat.mem_divisors] at ha
  have hd : (!![(a : ℤ), (b : ℤ); 0, ((m / a : ℕ) : ℤ)] : Mat2).det =
      (m : ℤ) := by
    rw [Matrix.det_fin_two_of]
    have he := Nat.mul_div_cancel' ha.1
    simp only [mul_zero, sub_zero]
    exact_mod_cast he
  exact det_unit_of_coprime N m hm _ hd
theorem algActN_comm_pScal_parity (N : ℕ) [NeZero N] (w s : ℕ)
    (ξ : HeckeAlg) (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    algActN N w (hk (pScal s)) (algActN N w ξ Φ) =
      algActN N w ξ (algActN N w (hk (pScal s)) Φ) := by
  rw [← algActN_mul_parity N w ξ _ Φ hΦ,
    ← algActN_mul_parity N w _ ξ Φ hΦ, pScal_commute]
theorem algActN_mem_WNParity (N : ℕ) [NeZero N] (w m : ℕ)
    (hm : m.Coprime N) (ξ : HeckeAlg) (hS : SupportedDet m ξ)
    (hB : PropB ξ) :
    ∀ Φ ∈ WNParity N w, algActN N w ξ Φ ∈ WNParity N w := by
  intro Φ hΦ
  have hV : Φ ∈ VNParity N w := hΦ.1.1
  have k1 : algActN N w (1 + hk matS) Φ = 0 := hΦ.1.2
  have k2 : algActN N w (1 + hk matU + hk (matU * matU)) Φ = 0 := hΦ.2
  refine ⟨⟨algActN_mem_VNParity_of_supp N w m hm ξ hS Φ hV, ?_⟩, ?_⟩
  · obtain ⟨etaVar, hη⟩ := hB.1
    change algActN N w (1 + hk matS) (algActN N w ξ Φ) = 0
    rw [← algActN_mul_parity N w ξ _ Φ hV,
      algActN_pmEq_parity N w hη Φ hV,
      algActN_mul_parity N w _ etaVar Φ hV, k2, map_zero]
  · obtain ⟨etaVar, hη⟩ := hB.2
    change algActN N w (1 + hk matU + hk (matU * matU))
      (algActN N w ξ Φ) = 0
    rw [← algActN_mul_parity N w ξ _ Φ hV,
      algActN_pmEq_parity N w hη Φ hV,
      algActN_mul_parity N w _ etaVar Φ hV, k1, map_zero]
theorem CNParity_le_WNParity (N : ℕ) [NeZero N] (w : ℕ) :
    CNParity N w ≤ WNParity N w := by
  rintro _ ⟨Q, hQ, rfl⟩
  have hV : Q ∈ VNParity N w := hQ.1
  have hT : actN N w matT Q = Q := sub_eq_zero.mp hQ.2
  have hT' : actN N w RamanujanPeterssonGeneral.matTinv Q = Q := by
    have he := actN_mul N w matT RamanujanPeterssonGeneral.matTinv Q
    rw [matT_mul_matTinv] at he
    have hone : actN N w 1 Q = Q := by
      rw [← algActN_hk, ← hk_one_eq]
      exact algActN_one_parity N w Q hV
    rw [hone, hT] at he
    exact he.symm
  have hSV : algActN N w (hk matS - 1) Q ∈ VNParity N w := by
    rw [algActN_sub_apply, algActN_hk, algActN_one_parity N w Q hV]
    exact sub_mem
      (actN_mem_VNParity N w _ (by simp [matS]) Q hV) hV
  refine ⟨⟨hSV, ?_⟩, ?_⟩
  · change algActN N w (1 + hk matS)
      (algActN N w (hk matS - 1) Q) = 0
    rw [← algActN_mul_parity N w _ _ Q hV]
    have he : (hk matS - 1) * (1 + hk matS) =
        hk (matS * matS) - 1 := by
      rw [← hk_mul_hk]
      noncomm_ring
    rw [he, algActN_sub_apply, algActN_hk,
      algActN_one_parity N w Q hV, RamanujanPeterssonGeneral.matS_mul_matS,
      actN_neg_mat_parity N w 1 Q (fun v => (hV v).2.2)]
    have hone : actN N w 1 Q = Q := by
      rw [← algActN_hk, ← hk_one_eq]
      exact algActN_one_parity N w Q hV
    rw [hone, sub_self]
  · change algActN N w (1 + hk matU + hk (matU * matU))
      (algActN N w (hk matS - 1) Q) = 0
    rw [← algActN_mul_parity N w _ _ Q hV]
    have h1 : PMEq
        ((hk matS - 1) * (1 + hk matU + hk (matU * matU)))
        ((hk RamanujanPeterssonGeneral.matTinv - 1) *
          (1 + hk matU + hk (matU * matU))) := by
      unfold PMEq
      rw [← sub_mul, sub_sub_sub_cancel_right]
      have he : (hk matS - hk RamanujanPeterssonGeneral.matTinv) *
          (1 + hk matU + hk (matU * matU)) =
          hk (-RamanujanPeterssonGeneral.matTinv) -
            hk RamanujanPeterssonGeneral.matTinv := by
        rw [sub_mul]
        simp only [mul_add, mul_one, hk_mul_hk]
        rw [matS_mul_UU, matS_mul_matU, matS_eq]
        abel
      rw [he, show
          hk (-RamanujanPeterssonGeneral.matTinv) -
              hk RamanujanPeterssonGeneral.matTinv =
            -(hk RamanujanPeterssonGeneral.matTinv -
              hk (-RamanujanPeterssonGeneral.matTinv)) by abel]
      exact Submodule.neg_mem _
        (Submodule.subset_span
          ⟨RamanujanPeterssonGeneral.matTinv, rfl⟩)
    rw [algActN_pmEq_parity N w h1 Q hV,
      algActN_mul_parity N w _ _ Q hV, algActN_sub_apply,
      algActN_hk, algActN_one_parity N w Q hV, hT', sub_self,
      map_zero]
theorem algActN_mem_CNParity (N : ℕ) [NeZero N] (w m : ℕ)
    (hm1 : 1 ≤ m) (hm : m.Coprime N) (ξ : HeckeAlg)
    (hS : SupportedDet m ξ) (hA : PropA m ξ) :
    ∀ Φ ∈ CNParity N w, algActN N w ξ Φ ∈ CNParity N w := by
  intro Φ hΦ
  obtain ⟨Q0, hQ0, rfl⟩ := Submodule.mem_map.mp hΦ
  have hV : Q0 ∈ VNParity N w := hQ0.1
  have hT : actN N w matT Q0 = Q0 := sub_eq_zero.mp hQ0.2
  obtain ⟨etaVar, hη⟩ := hA
  have hkill : ∀ θ : HeckeAlg,
      algActN N w ((1 - hk matT) * θ) Q0 = 0 := by
    intro θ
    rw [algActN_mul_parity N w _ _ Q0 hV, algActN_sub_apply,
      algActN_hk, algActN_one_parity N w Q0 hV, hT, sub_self,
      map_zero]
  set Q1 := algActN N w (heckeInfty m) Q0 with hQ1
  have hQ1V : Q1 ∈ VNParity N w :=
    algActN_heckeInfty_mem_VNParity N w m hm Q0 hV
  refine ⟨Q1, ⟨hQ1V, ?_⟩, ?_⟩
  · obtain ⟨θ, hθ⟩ := heckeInfty_mul_one_sub_T m hm1
    have h1 := algActN_pmEq_parity N w hθ Q0 hV
    rw [hkill θ, algActN_mul_parity N w _ _ Q0 hV,
      algActN_sub_apply, algActN_hk,
      algActN_one_parity N w _ hQ1V] at h1
    exact sub_eq_zero.mpr (sub_eq_zero.mp h1).symm
  · have hPE : PMEq ((hk matS - 1) * ξ)
        (heckeInfty m * (hk matS - 1) - (1 - hk matT) * etaVar) := by
      unfold PMEq
      unfold PMEq at hη
      have he : (hk matS - 1) * ξ -
            (heckeInfty m * (hk matS - 1) - (1 - hk matT) * etaVar) =
          -((1 - hk matS) * ξ - heckeInfty m * (1 - hk matS) -
            (1 - hk matT) * etaVar) := by
        noncomm_ring
      rw [he]
      exact Submodule.neg_mem _ hη
    rw [show algActN N w (hk matS - 1) Q1 =
          algActN N w (heckeInfty m * (hk matS - 1)) Q0 from
        (algActN_mul_parity N w _ _ Q0 hV).symm,
      show algActN N w ξ (algActN N w (hk matS - 1) Q0) =
          algActN N w ((hk matS - 1) * ξ) Q0 from
        (algActN_mul_parity N w _ _ Q0 hV).symm,
      algActN_pmEq_parity N w hPE Q0 hV, algActN_sub_apply,
      hkill, sub_zero]
theorem algActN_pScal_mem_WNParity (N : ℕ) [NeZero N] (w s : ℕ)
    (hs : s.Coprime N) :
    ∀ Φ ∈ WNParity N w,
      algActN N w (hk (pScal s)) Φ ∈ WNParity N w := by
  intro Φ hΦ
  have hV : Φ ∈ VNParity N w := hΦ.1.1
  have k1 : algActN N w (1 + hk matS) Φ = 0 := hΦ.1.2
  have k2 : algActN N w (1 + hk matU + hk (matU * matU)) Φ = 0 := hΦ.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [algActN_hk]
    exact actN_mem_VNParity N w _ (pScal_det_unit N s hs) Φ hV
  · change algActN N w (1 + hk matS)
      (algActN N w (hk (pScal s)) Φ) = 0
    rw [← algActN_comm_pScal_parity N w s _ Φ hV, k1, map_zero]
  · change algActN N w (1 + hk matU + hk (matU * matU))
      (algActN N w (hk (pScal s)) Φ) = 0
    rw [← algActN_comm_pScal_parity N w s _ Φ hV, k2, map_zero]
theorem algActN_pScal_mem_CNParity (N : ℕ) [NeZero N] (w s : ℕ)
    (hs : s.Coprime N) :
    ∀ Φ ∈ CNParity N w,
      algActN N w (hk (pScal s)) Φ ∈ CNParity N w := by
  intro Φ hΦ
  obtain ⟨Q0, hQ0, rfl⟩ := Submodule.mem_map.mp hΦ
  have hV : Q0 ∈ VNParity N w := hQ0.1
  have hT : actN N w matT Q0 = Q0 := sub_eq_zero.mp hQ0.2
  have hQ1V : algActN N w (hk (pScal s)) Q0 ∈ VNParity N w := by
    rw [algActN_hk]
    exact actN_mem_VNParity N w _ (pScal_det_unit N s hs) Q0 hV
  refine ⟨algActN N w (hk (pScal s)) Q0, ⟨hQ1V, ?_⟩, ?_⟩
  · have he : actN N w matT
        (algActN N w (hk (pScal s)) Q0) =
        algActN N w (hk (pScal s)) Q0 := by
      calc
        actN N w matT (algActN N w (hk (pScal s)) Q0) =
            algActN N w (hk matT)
              (algActN N w (hk (pScal s)) Q0) := by
                rw [algActN_hk N w matT]
        _ = algActN N w (hk (pScal s))
              (algActN N w (hk matT) Q0) :=
            (algActN_comm_pScal_parity N w s _ Q0 hV).symm
        _ = _ := by rw [algActN_hk N w matT, hT]
    change actN N w matT (algActN N w (hk (pScal s)) Q0) -
      algActN N w (hk (pScal s)) Q0 = 0
    rw [he, sub_self]
  · exact (algActN_comm_pScal_parity N w s _ Q0 hV).symm
open Classical in
def opVParity (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg) :
    VModParity N w →ₗ[ℂ] VModParity N w :=
  if h : CNWParity N w ≤
      (CNWParity N w).comap
        (restrictOp (WNParity N w) (algActN N w ξ)) then
    (CNWParity N w).mapQ (CNWParity N w)
      (restrictOp (WNParity N w) (algActN N w ξ)) h
  else 0
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.PMQuot
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
theorem hk_mul' (A B : Mat2) : hk A * hk B = hk (A * B) :=
  (map_mul (MonoidAlgebra.of ℚ Mat2) A B).symm
theorem single_eq_smul_hk (g : Mat2) (c : ℚ) : (MonoidAlgebra.single g c : HeckeAlg) = c • hk g := by
  simp [MonoidAlgebra.of_apply]
theorem pmSpan_mul_left (x : HeckeAlg) {a : HeckeAlg} (h : a ∈ pmSpan) : x * a ∈ pmSpan := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨M, rfl⟩ := hy
    refine MonoidAlgebra.induction_on (motive := fun x => x * (hk M - hk (-M)) ∈ pmSpan) x ?_ ?_ ?_
    · intro g
      rw [mul_sub, hk_mul', hk_mul', Matrix.mul_neg]
      exact Submodule.subset_span ⟨g * M, rfl⟩
    · intro f g hf hg; rw [add_mul]; exact add_mem hf hg
    · intro r f hf; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hf
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
theorem pmSpan_mul_right (x : HeckeAlg) {a : HeckeAlg} (h : a ∈ pmSpan) : a * x ∈ pmSpan := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨M, rfl⟩ := hy
    refine MonoidAlgebra.induction_on (motive := fun x => (hk M - hk (-M)) * x ∈ pmSpan) x ?_ ?_ ?_
    · intro g
      rw [sub_mul, hk_mul', hk_mul', Matrix.neg_mul]
      exact Submodule.subset_span ⟨M * g, rfl⟩
    · intro f g hf hg; rw [mul_add]; exact add_mem hf hg
    · intro r f hf; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hf
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
def pmCon : RingCon HeckeAlg where
  r := PMEq
  iseqv := ⟨fun a => by unfold PMEq; simp, fun {a b} h => by
      unfold PMEq at *; rw [← neg_sub]; exact neg_mem h,
    fun {a b c} h1 h2 => by
      unfold PMEq at *; rw [← sub_add_sub_cancel a b c]; exact add_mem h1 h2⟩
  mul' {a b c d} h1 h2 := by
    unfold PMEq at *
    have : a * c - b * d = (a - b) * c + b * (c - d) := by noncomm_ring
    rw [this]; exact add_mem (pmSpan_mul_right _ h1) (pmSpan_mul_left _ h2)
  add' {a b c d} h1 h2 := by
    unfold PMEq at *
    have : a + c - (b + d) = (a - b) + (c - d) := by abel
    rw [this]; exact add_mem h1 h2
abbrev PMQ := pmCon.Quotient
def pmπ : HeckeAlg →+* PMQ := pmCon.mk'
theorem pmπ_eq_iff {a b : HeckeAlg} : pmπ a = pmπ b ↔ PMEq a b := Quotient.eq (r := pmCon.toSetoid)
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.AcyclicCore
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
def matL : Mat2 := !![1, 0; 1, 1]
def entSum (g : Mat2) : ℤ := g 0 0 + g 0 1 + g 1 0 + g 1 1
theorem entSum_T_mul (g : Mat2) : entSum (matT * g) = entSum g + g 1 0 + g 1 1 := by
  simp [entSum, matT, Matrix.mul_apply, Fin.sum_univ_two]; ring
theorem entSum_L_mul (g : Mat2) : entSum (matL * g) = entSum g + g 0 0 + g 0 1 := by
  simp [entSum, matL, Matrix.mul_apply, Fin.sum_univ_two]; ring
theorem T_mul_nonneg {g : Mat2} (hg : ∀ i j, 0 ≤ g i j) : ∀ i j, 0 ≤ (matT * g) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [matT, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith [hg 0 0, hg 0 1, hg 1 0, hg 1 1]
theorem L_mul_nonneg {g : Mat2} (hg : ∀ i j, 0 ≤ g i j) : ∀ i j, 0 ≤ (matL * g) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [matL, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith [hg 0 0, hg 0 1, hg 1 0, hg 1 1]
theorem det_matL : matL.det = 1 := by simp [matL, Matrix.det_fin_two]
theorem mul_right_inj_of_det_ne {M0 : Mat2} {m : ℤ} (hM0 : M0.det = m) (hm : m ≠ 0)
    {g1 g2 : Mat2} (h : g1 * M0 = g2 * M0) : g1 = g2 := by
  have h1 : (g1 * M0) * M0.adjugate = (g2 * M0) * M0.adjugate := by rw [h]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_adjugate, hM0] at h1
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one] at h1
  exact smul_right_injective _ hm h1
theorem descent (m : ℤ) (hm : m ≠ 0) (a : Mat2 → ℚ)
    (hfin : {M : Mat2 | M.det = m ∧ a M ≠ 0}.Finite)
    (hsplit : ∀ M : Mat2, M.det = m → a M = a (matT * M) + a (matL * M)) :
    ∀ M : Mat2, M.det = m → a M = 0 := by
  intro M0 hM0
  by_contra hne
  set K := {M : Mat2 | M.det = m ∧ a M ≠ 0} with hK
  have key : ∀ n : ℕ, ∃ g : Mat2, (∀ i j, 0 ≤ g i j) ∧ g.det = 1 ∧ (n : ℤ) ≤ entSum g ∧
      g * M0 ∈ K := by
    intro n
    induction n with
    | zero =>
      exact ⟨1, by intro i j; fin_cases i <;> fin_cases j <;> simp, by simp,
        by simp [entSum], by simpa [hK] using ⟨hM0, hne⟩⟩
    | succ n ih =>
      obtain ⟨g, hg0, hgd, hgn, hd, hne'⟩ := ih
      have hs := hsplit _ hd
      have hp1 : 1 ≤ g 1 0 + g 1 1 := by
        by_contra hc
        have h10 : g 1 0 = 0 := by linarith [hg0 1 0, hg0 1 1]
        have h11 : g 1 1 = 0 := by linarith [hg0 1 0, hg0 1 1]
        rw [Matrix.det_fin_two, h10, h11] at hgd; simp at hgd
      have hp2 : 1 ≤ g 0 0 + g 0 1 := by
        by_contra hc
        have h10 : g 0 0 = 0 := by linarith [hg0 0 0, hg0 0 1]
        have h11 : g 0 1 = 0 := by linarith [hg0 0 0, hg0 0 1]
        rw [Matrix.det_fin_two, h10, h11] at hgd; simp at hgd
      by_cases hT : a (matT * (g * M0)) = 0
      · have hL : a (matL * (g * M0)) ≠ 0 := by
          intro h; apply hne'; rw [hs, hT, h]; simp
        refine ⟨matL * g, L_mul_nonneg hg0, ?_, ?_, ?_⟩
        · rw [Matrix.det_mul, det_matL, hgd]; simp
        · rw [entSum_L_mul]; push_cast; linarith
        · refine ⟨?_, ?_⟩
          · rw [Matrix.mul_assoc, Matrix.det_mul, det_matL, hd]; simp
          · rw [Matrix.mul_assoc]; exact hL
      · refine ⟨matT * g, T_mul_nonneg hg0, ?_, ?_, ?_⟩
        · rw [Matrix.det_mul, det_matT, hgd]; simp
        · rw [entSum_T_mul]; push_cast; linarith
        · refine ⟨?_, ?_⟩
          · rw [Matrix.mul_assoc, Matrix.det_mul, det_matT, hd]; simp
          · rw [Matrix.mul_assoc]; exact hT
  have hfinG : {g : Mat2 | g * M0 ∈ K}.Finite :=
    Set.Finite.preimage (f := fun g : Mat2 => g * M0) (fun g1 _ g2 _ h => mul_right_inj_of_det_ne hM0 hm h) hfin
  obtain ⟨B, hB⟩ := (hfinG.image entSum).bddAbove
  obtain ⟨g, -, -, hgn, hgK⟩ := key (B.toNat + 1)
  have := hB ⟨g, hgK, rfl⟩
  omega
theorem hcFun_zero (M : Mat2) : hcFun 0 M = 0 := by simp [hcFun]
theorem det_of_hcFun_ne' {n : ℕ} {ζ : HeckeAlg} (hζ : SupportedDet n ζ) {N : Mat2}
    (h : hcFun ζ N ≠ 0) : N.det = n := by
  unfold hcFun at h
  by_cases h1 : ζ.coeff N = 0
  · rw [h1, zero_add] at h
    have := hζ (-N) (Finsupp.mem_support_iff.2 h)
    rwa [Matrix.det_neg, show (-1 : ℤ) ^ Fintype.card (Fin 2) = 1 by simp, one_mul] at this
  · exact hζ N (Finsupp.mem_support_iff.2 h1)
theorem det_matUU : (matU * matU).det = 1 := by rw [Matrix.det_mul, det_matU]; norm_num
theorem acyc_aux (m : ℕ) (hm : 1 ≤ m) (z : HeckeAlg) (hz : SupportedDet m z)
    (h1 : PMEq ((1 + hk matS) * z) 0)
    (h2 : PMEq ((1 + hk matU + hk (matU * matU)) * z) 0) : PMEq z 0 := by
  rw [pmEq_iff] at h1 h2 ⊢
  have hS : ∀ M, hcFun z M + hcFun z (matS.adjugate * M) = 0 := by
    intro M
    have := h1 M
    rwa [add_mul, one_mul, hcFun_add, hcFun_hk_mul _ det_matS, hcFun_zero] at this
  have hU : ∀ M, hcFun z M + hcFun z (matU.adjugate * M) +
      hcFun z ((matU * matU).adjugate * M) = 0 := by
    intro M
    have := h2 M
    rwa [add_mul, add_mul, one_mul, hcFun_add, hcFun_add, hcFun_hk_mul _ det_matU,
      hcFun_hk_mul _ det_matUU, hcFun_zero] at this
  have e1 : ∀ M, matS.adjugate * M = -(matS * M) := by
    intro M
    have : matS.adjugate = -matS := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [matS, Matrix.adjugate_fin_two]
    rw [this, Matrix.neg_mul]
  have e2 : matU.adjugate * matS = matL := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matU, matS, matL, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  have e3 : (matU * matU).adjugate * matS = matT := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matU, matS, matT, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hsplit : ∀ M : Mat2, hcFun z M = hcFun z (matT * M) + hcFun z (matL * M) := by
    intro M
    have a1 := hS M
    rw [e1, hcFun_neg] at a1
    have a2 := hU (matS * M)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e2, e3] at a2
    linarith
  have hfin : {M : Mat2 | M.det = (m : ℤ) ∧ hcFun z M ≠ 0}.Finite := by
    refine Set.Finite.subset (Finset.finite_toSet (z.coeff.support ∪ z.coeff.support.image Neg.neg)) ?_
    rintro M ⟨-, hM⟩
    simp only [hcFun] at hM
    by_cases h : z.coeff M = 0
    · rw [h, zero_add] at hM
      simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
        Finset.mem_coe, Finsupp.mem_support_iff]
      exact Or.inr ⟨-M, hM, neg_neg M⟩
    · simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
        Finset.mem_coe, Finsupp.mem_support_iff]
      exact Or.inl h
  intro M
  rw [hcFun_zero]
  by_cases hdet : M.det = (m : ℤ)
  · exact descent (m : ℤ) (by exact_mod_cast (by omega : m ≠ 0)) (hcFun z) hfin (fun M _ => hsplit M) M hdet
  · by_contra hne
    exact hdet (by exact_mod_cast det_of_hcFun_ne' hz hne)
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.AcyclicAlg
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
theorem pmπ_smul (c : ℚ) (y : HeckeAlg) : pmπ (c • y) = c • pmπ y := by
  rfl
theorem pmπ_hk_neg (M : Mat2) : pmπ (hk (-M)) = pmπ (hk M) := by
  rw [pmπ_eq_iff]
  unfold PMEq
  rw [← neg_sub]
  exact neg_mem (Submodule.subset_span ⟨M, rfl⟩)
theorem hk_one' : hk (1 : Mat2) = 1 := map_one (MonoidAlgebra.of ℚ Mat2)
theorem pmπ_hk_neg_one : pmπ (hk (-1)) = 1 := by
  rw [pmπ_hk_neg, hk_one', map_one]
theorem matS_sq : matS * matS = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matS, Matrix.mul_apply, Fin.sum_univ_two]
theorem matU_cube : matU * matU * matU = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matU, Matrix.mul_apply, Fin.sum_univ_two]
theorem matU_S : matU * matS = -matT := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matU, matS, matT, Matrix.mul_apply, Fin.sum_univ_two]
theorem pmπ_S_sq : pmπ (hk matS) * pmπ (hk matS) = 1 := by
  rw [← map_mul, hk_mul', matS_sq, pmπ_hk_neg_one]
theorem pmπ_U_cube : pmπ (hk matU) * pmπ (hk matU) * pmπ (hk matU) = 1 := by
  rw [← map_mul, ← map_mul, hk_mul', hk_mul', matU_cube, pmπ_hk_neg_one]
theorem pmπ_T : pmπ (hk matT) = pmπ (hk matU) * pmπ (hk matS) := by
  rw [← map_mul, hk_mul', matU_S, pmπ_hk_neg]
theorem criterion_Q (s u X E : PMQ) (hs : s * s = 1) (hu : u * u * u = 1)
    (E1 : (1 - s) * (X - E) = 0) (E2 : (1 - u) * (s * E) = 0) :
    X = (1 + s) * ((1 / 2 : ℚ) • (X - E) + E) + (1 + u + u * u) * ((-(1 / 3) : ℚ) • (s * E)) := by
  have e1 : s * (X - E) = X - E := by
    rw [sub_mul, one_mul, sub_eq_zero] at E1; exact E1.symm
  have e2 : u * (s * E) = s * E := by
    rw [sub_mul, one_mul, sub_eq_zero] at E2; exact E2.symm
  have a1 : (1 + s) * (X - E) = (2 : ℚ) • (X - E) := by
    rw [add_mul, one_mul, e1, two_smul]
  have a2 : (1 + u + u * u) * (s * E) = (3 : ℚ) • (s * E) := by
    have e3 : u * u * (s * E) = s * E := by rw [mul_assoc, e2, e2]
    rw [add_mul, add_mul, one_mul, e2, e3]
    module
  rw [mul_add, mul_smul_comm, a1, mul_smul_comm, a2, add_mul, one_mul]
  module
def detProj (m : ℕ) (etaVar : HeckeAlg) : HeckeAlg :=
  MonoidAlgebra.ofCoeff (Finsupp.filter (fun M : Mat2 => M.det = (m : ℤ)) etaVar.coeff)
theorem det_neg2 (M : Mat2) : (-M).det = M.det := by simp [Matrix.det_fin_two]
theorem coeff_detProj (m : ℕ) (etaVar : HeckeAlg) (M : Mat2) :
    (detProj m etaVar).coeff M = if M.det = (m : ℤ) then etaVar.coeff M else 0 := by
  unfold detProj
  rw [MonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]
theorem supportedDet_detProj (m : ℕ) (etaVar : HeckeAlg) : SupportedDet m (detProj m etaVar) := by
  intro M hM
  have := Finsupp.mem_support_iff.1 hM
  rw [coeff_detProj] at this
  by_contra hne
  exact this (ite_eq_right hne)
theorem hcFun_detProj (m : ℕ) (etaVar : HeckeAlg) (N : Mat2) :
    hcFun (detProj m etaVar) N = if N.det = (m : ℤ) then hcFun etaVar N else 0 := by
  unfold hcFun
  rw [coeff_detProj, coeff_detProj, det_neg2]
  split_ifs <;> simp
theorem hcFun_eq_zero_of_det {m : ℕ} {ζ : HeckeAlg} (hζ : SupportedDet m ζ) {N : Mat2}
    (h : N.det ≠ (m : ℤ)) : hcFun ζ N = 0 :=
  by_contra fun hne => h (det_of_hcFun_ne' hζ hne)
theorem det_adj_mul {P : Mat2} (hP : P.det = 1) (M : Mat2) : (P.adjugate * M).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_adjugate, hP]; simp
theorem supportedDet_hk_mul {P : Mat2} (hP : P.det = 1) {m : ℕ} {x : HeckeAlg}
    (hx : SupportedDet m x) : SupportedDet m (hk P * x) := by
  intro M hM
  have h1 := Finsupp.mem_support_iff.1 hM
  rw [coeff_hk_mul P hP] at h1
  have := hx _ (Finsupp.mem_support_iff.2 h1)
  rwa [det_adj_mul hP] at this
theorem supportedDet_sub {m : ℕ} {x y : HeckeAlg} (hx : SupportedDet m x) (hy : SupportedDet m y) :
    SupportedDet m (x - y) := by
  intro M hM
  have h1 := Finsupp.mem_support_iff.1 hM
  by_cases hxM : x.coeff M = 0
  · by_cases hyM : y.coeff M = 0
    · exfalso; apply h1; simp [MonoidAlgebra.coeff_sub, hxM, hyM]
    · exact hy M (Finsupp.mem_support_iff.2 hyM)
  · exact hx M (Finsupp.mem_support_iff.2 hxM)
theorem exists_mem_ideal (m : ℕ) (hm1 : 1 ≤ m) (ξ : HeckeAlg) (hS : SupportedDet m ξ)
    (h : ∃ etaVar : HeckeAlg, PMEq ((1 - hk matS) * ξ) ((1 - hk matT) * etaVar)) :
    ∃ η1 η2 : HeckeAlg,
      PMEq ξ ((1 + hk matS) * η1 + (1 + hk matU + hk (matU * matU)) * η2) := by
  obtain ⟨etaVar, hη⟩ := h
  have hη'S : SupportedDet m (detProj m etaVar) := supportedDet_detProj m etaVar
  have hη' : PMEq ((1 - hk matS) * ξ) ((1 - hk matT) * detProj m etaVar) := by
    rw [pmEq_iff] at hη ⊢
    intro M
    simp only [sub_mul, one_mul, hcFun_sub, hcFun_hk_mul _ det_matS, hcFun_hk_mul _ det_matT]
      at hη ⊢
    by_cases hd : M.det = (m : ℤ)
    · rw [hcFun_detProj, hcFun_detProj, ite_eq_left hd, ite_eq_left (by rw [det_adj_mul det_matT]; exact hd)]
      exact hη M
    · have h1 : (matS.adjugate * M).det ≠ (m : ℤ) := by rwa [det_adj_mul det_matS]
      have h2 : (matT.adjugate * M).det ≠ (m : ℤ) := by rwa [det_adj_mul det_matT]
      rw [hcFun_eq_zero_of_det hS hd, hcFun_eq_zero_of_det hS h1, hcFun_detProj, hcFun_detProj,
        ite_eq_right hd, ite_eq_right h2]
  set etaVar' := detProj m etaVar with hη'def
  set z : HeckeAlg := (ξ - etaVar') - hk matS * (ξ - etaVar') with hzdef
  have hz : SupportedDet m z :=
    supportedDet_sub (supportedDet_sub hS hη'S) (supportedDet_hk_mul det_matS
      (supportedDet_sub hS hη'S))
  set s := pmπ (hk matS) with hsdef
  set u := pmπ (hk matU) with hudef
  set X := pmπ ξ with hXdef
  set E := pmπ etaVar' with hEdef
  have hs := pmπ_S_sq
  have hu := pmπ_U_cube
  have hE : (1 - s) * X = (1 - u * s) * E := by
    have := (pmπ_eq_iff.2 hη')
    rw [map_mul, map_mul, map_sub, map_sub, map_one, pmπ_T] at this
    exact this
  have hzq : pmπ z = (1 - s) * (X - E) := by
    rw [hzdef,map_sub,map_mul,map_sub,sub_mul,one_mul]
  have hzq' : (1 - s) * (X - E) = (1 - u) * (s * E) := by
    rw [mul_sub,hE,sub_mul,one_mul,sub_mul,one_mul,sub_mul,one_mul,mul_assoc]; abel
  have h1 : PMEq ((1 + hk matS) * z) 0 := by
    rw [← pmπ_eq_iff, map_mul, map_add, map_one, hzq, map_zero]
    have : (1 + s) * ((1 - s) * (X - E)) = (1 - s * s) * (X - E) := by
      rw [← mul_assoc,add_mul,one_mul,mul_sub s,mul_one]; congr 1; abel
    rw [this, hs]; simp
  have h2 : PMEq ((1 + hk matU + hk (matU * matU)) * z) 0 := by
    rw [← pmπ_eq_iff, map_mul, map_add, map_add, map_one, ← hk_mul', map_mul, hzq, hzq', map_zero]
    have : (1 + u + u * u) * ((1 - u) * (s * E)) = (1 - u * u * u) * (s * E) := by
      rw [← mul_assoc,mul_sub,mul_one,add_mul,add_mul,one_mul]
      congr 1
      abel
    rw [this, hu]; simp
  have hz0 := pmπ_eq_iff.2 (acyc_aux m hm1 z hz h1 h2)
  rw [hzq, map_zero] at hz0
  have hz0' : (1 - u) * (s * E) = 0 := by rw [← hzq']; exact hz0
  refine ⟨(1 / 2 : ℚ) • (ξ - etaVar') + etaVar', (-(1 / 3) : ℚ) • (hk matS * etaVar'), ?_⟩
  rw [← pmπ_eq_iff]
  simp only [map_add, map_mul, map_one, pmπ_smul, map_sub]
  exact criterion_Q s u X E hs hu hz0 hz0'
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Acyclic
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem algActN_eq_zero_of_one_sub_S (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (m : ℕ)
    (hm1 : 1 ≤ m) (hm : m.Coprime N) (ξ : HeckeAlg) (hS : SupportedDet m ξ)
    (h : ∃ etaVar : HeckeAlg, PMEq ((1 - hk matS) * ξ) ((1 - hk matT) * etaVar)) :
    ∀ Φ ∈ WN N w, algActN N w ξ Φ = 0 := by
  intro Φ hΦ
  obtain ⟨η1, η2, hη⟩ := exists_mem_ideal m hm1 ξ hS h
  have hV : Φ ∈ VN N w := hΦ.1.1
  have hA : algActN N w (1 + hk matS) Φ = 0 := hΦ.1.2
  have hB : algActN N w (1 + hk matU + hk (matU * matU)) Φ = 0 := hΦ.2
  rw [algActN_pmEq N w hw hη Φ hV, algActN_add, LinearMap.add_apply, algActN_mul N w _ _ Φ hV,
    algActN_mul N w _ _ Φ hV, hA, hB]
  simp
end RamanujanPeterssonGeneral
end
end
