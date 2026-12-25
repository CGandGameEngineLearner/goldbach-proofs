import Mathlib

namespace PrimeInputUniversality

open scoped BigOperators

def IsSNum (S : Set ℕ) (d : ℕ) : Prop :=
  0 < d ∧ ∀ p : ℕ, Nat.Prime p → p ∣ d → p ∈ S

lemma isSNum_one (S : Set ℕ) : IsSNum S 1 :=
  ⟨Nat.one_pos, fun _ hp hd => absurd (Nat.eq_one_of_dvd_one hd) hp.ne_one⟩

lemma isSNum_mul {S : Set ℕ} {a b : ℕ} (ha : IsSNum S a) (hb : IsSNum S b) :
    IsSNum S (a * b) := by
  refine ⟨Nat.mul_pos ha.1 hb.1, fun p hp hd => ?_⟩
  rcases hp.dvd_mul.mp hd with h | h
  · exact ha.2 p hp h
  · exact hb.2 p hp h

lemma isSNum_pow {S : Set ℕ} {a : ℕ} (ha : IsSNum S a) (k : ℕ) : IsSNum S (a ^ k) := by
  induction k with
  | zero => simpa using isSNum_one S
  | succ k ih => simpa [pow_succ] using isSNum_mul ih ha

lemma isSNum_of_dvd {S : Set ℕ} {a b : ℕ} (hb : IsSNum S b) (ha : 0 < a) (hd : a ∣ b) :
    IsSNum S a :=
  ⟨ha, fun p hp hpa => hb.2 p hp (dvd_trans hpa hd)⟩

lemma isSNum_singleton {S : Set ℕ} {q : ℕ} (hq : q ∈ S) (hqp : Nat.Prime q) : IsSNum S q := by
  refine ⟨hqp.pos, fun p hp hd => ?_⟩
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hd
  rwa [heq]

lemma inv_nat_mem_adjoin_of_isSNum {K : Type*} [Field K] {O : Subalgebra ℤ K} {S : Set ℕ}
    {d : ℕ} (hd : IsSNum S d) :
    (d : K)⁻¹ ∈ Algebra.adjoin ℤ ((O : Set K) ∪ (fun q : ℕ => (q : K)⁻¹) '' S) := by
  induction d using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      simp
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn1
      obtain ⟨k, rfl⟩ := hpd
      have hkpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · exfalso
          exact Nat.lt_irrefl 0 (by simpa [IsSNum] using hd.1)
        · exact h
      have hklt : k < p * k := lt_mul_of_one_lt_left hkpos hp.one_lt
      have hkS : IsSNum S k := isSNum_of_dvd hd hkpos (dvd_mul_left k p)
      have hpS : p ∈ S := hd.2 p hp (dvd_mul_right p k)
      have hpinv : (p : K)⁻¹ ∈ Algebra.adjoin ℤ ((O : Set K) ∪ (fun q : ℕ => (q : K)⁻¹) '' S) :=
        Algebra.subset_adjoin (Or.inr ⟨p, hpS, rfl⟩)
      have hkinv := ih k hklt hkS
      rw [Nat.cast_mul, mul_inv]
      exact Subalgebra.mul_mem _ hpinv hkinv

lemma mem_L_iff_exists_den {K : Type*} [Field K] [CharZero K]
    (O : Subalgebra ℤ K) (S : Set ℕ) (hS : ∀ q ∈ S, Nat.Prime q) (x : K) :
    x ∈ Algebra.adjoin ℤ ((O : Set K) ∪ (fun q : ℕ => (q : K)⁻¹) '' S) ↔
      ∃ a ∈ O, ∃ d : ℕ, IsSNum S d ∧ (d : K) * x = a := by
  let L := Algebra.adjoin ℤ ((O : Set K) ∪ (fun q : ℕ => (q : K)⁻¹) '' S)
  constructor
  · intro hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with hyO | ⟨q, hqS, rfl⟩
      · exact ⟨y, hyO, 1, isSNum_one S, by simp⟩
      · have hqp : Nat.Prime q := hS q hqS
        have hq0 : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hqp.ne_zero
        exact ⟨1, O.one_mem, q, isSNum_singleton hqS hqp, mul_inv_cancel₀ hq0⟩
    · intro r
      exact ⟨(r : K), O.intCast_mem r, 1, isSNum_one S, by simp⟩
    · rintro y z _ _ ⟨a, haO, d₁, hd₁, h1⟩ ⟨b, hbO, d₂, hd₂, h2⟩
      refine ⟨(d₂ : K) * a + (d₁ : K) * b,
        O.add_mem (O.mul_mem (O.natCast_mem d₂) haO) (O.mul_mem (O.natCast_mem d₁) hbO),
        d₁ * d₂, isSNum_mul hd₁ hd₂, ?_⟩
      rw [Nat.cast_mul, mul_add]
      calc
        (d₁ : K) * (d₂ : K) * y + (d₁ : K) * (d₂ : K) * z
            = (d₂ : K) * ((d₁ : K) * y) + (d₁ : K) * ((d₂ : K) * z) := by ring
        _ = (d₂ : K) * a + (d₁ : K) * b := by rw [h1, h2]
    · rintro y z _ _ ⟨a, haO, d₁, hd₁, h1⟩ ⟨b, hbO, d₂, hd₂, h2⟩
      refine ⟨a * b, O.mul_mem haO hbO, d₁ * d₂, isSNum_mul hd₁ hd₂, ?_⟩
      rw [Nat.cast_mul]
      calc
        (d₁ : K) * (d₂ : K) * (y * z) = ((d₁ : K) * y) * ((d₂ : K) * z) := by ring
        _ = a * b := by rw [h1, h2]
  · rintro ⟨a, haO, d, hdS, hdx⟩
    have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdS.1)
    have hx_eq : x = a * (d : K)⁻¹ := by
      rw [← hdx]
      field_simp [hd0]
    rw [hx_eq]
    exact L.mul_mem (Algebra.subset_adjoin (Or.inl haO)) (inv_nat_mem_adjoin_of_isSNum hdS)

lemma arity_reduction {K : Type*} [Field K] (L : Subalgebra ℤ K) (n m : ℕ) :
    let Q := fun z : Fin (n + 1) → K =>
      if n = 0 then z 0
      else z 0 * z (Fin.ofNat (n + 1) 1) + ∑ i : Fin (n + 1), if i.val ≥ 2 then z i ^ 2 else 0
    (∃ (z : Fin (n + 1) → K) (y : K), (∀ i, z i ∈ L) ∧ y ∈ L ∧ (2 + (m : K) * Q z) * y = 1) ↔
      (∃ x ∈ L, ∃ y ∈ L, (2 + (m : K) * x) * y = 1) := by
  intro Q
  constructor
  · rintro ⟨z, y, hz, hy, heq⟩
    have hQ : Q z ∈ L := by
      dsimp only [Q]
      split_ifs with hn
      · exact hz 0
      · refine L.add_mem (L.mul_mem (hz 0) (hz (Fin.ofNat (n + 1) 1))) ?_
        refine L.sum_mem fun i _ => ?_
        split_ifs
        · exact L.pow_mem (hz i) 2
        · exact L.zero_mem
    exact ⟨Q z, hQ, y, hy, heq⟩
  · rintro ⟨x, hx, y, hy, heq⟩
    by_cases hn : n = 0
    · refine ⟨fun _ => x, y, fun _ => hx, hy, ?_⟩
      simpa [Q, hn] using heq
    · let z : Fin (n + 1) → K := fun i =>
        if i.val = 0 then x else if i.val = 1 then 1 else 0
      have hzL : ∀ i, z i ∈ L := by
        intro i
        dsimp only [z]
        split_ifs
        · exact hx
        · exact L.one_mem
        · exact L.zero_mem
      have hz0 : z 0 = x := by simp [z]
      have h1lt : 1 < n + 1 := by omega
      have hof1 : (Fin.ofNat (n + 1) 1).val = 1 := by
        simp [Fin.ofNat, Nat.mod_eq_of_lt h1lt]
      have hz1 : z (Fin.ofNat (n + 1) 1) = 1 := by
        dsimp only [z]
        rw [hof1]
        simp
      have hsum : ∑ i : Fin (n + 1), (if i.val ≥ 2 then z i ^ 2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with hi
        · have hzi : z i = 0 := by
            dsimp only [z]
            have h0 : i.val ≠ 0 := by omega
            have h1 : i.val ≠ 1 := by omega
            rw [if_neg h0, if_neg h1]
          rw [hzi, zero_pow (by norm_num)]
        · rfl
      have hQz : Q z = x := by
        dsimp only [Q]
        rw [if_neg hn, hz0, hz1, hsum, mul_one, add_zero]
      exact ⟨z, y, hzL, hy, by rwa [hQz]⟩

lemma order_has_fin_basis {K : Type*} [Field K] [NumberField K]
    (O : Subalgebra ℤ K) (hfin : Module.Finite ℤ O)
    (hden : ∀ x : K, ∃ d : ℕ, 0 < d ∧ (d : K) * x ∈ O) :
    Nonempty (Module.Basis (Fin (Module.finrank ℚ K)) ℤ O) := by
  have : Module.Finite ℤ O := hfin
  have : Module.IsTorsionFree ℤ O := inferInstance
  have : Module.Free ℤ O := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ O
  have : Fintype (Module.Free.ChooseBasisIndex ℤ O) := Module.Free.ChooseBasisIndex.fintype ℤ O
  let ι := Module.Free.ChooseBasisIndex ℤ O
  have hli : LinearIndependent ℚ (fun i : ι => (b i : K)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    let D : ℕ := ∏ j ∈ s, (g j).den
    have hDpos : 0 < D := Finset.prod_pos fun j _ => (g j).pos
    have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDpos)
    have hrat : ∀ j ∈ s, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * g j := by
      intro j hj
      have hdvd : (g j).den ∣ D := Finset.dvd_prod_of_mem _ hj
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨(g j).num * (k : ℤ), ?_⟩
      have hden0 : ((g j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (g j).pos)
      calc
        (((g j).num * (k : ℤ) : ℤ) : ℚ) = ((g j).num : ℚ) * (k : ℚ) := by push_cast; ring
        _ = ((g j).den : ℚ) * (k : ℚ) * (((g j).num : ℚ) / ((g j).den : ℚ)) := by
          field_simp [hden0]
        _ = (D : ℚ) * g j := by
          rw [Rat.num_div_den]
          have hDk : (D : ℚ) = ((g j).den : ℚ) * (k : ℚ) := by exact_mod_cast hk
          rw [hDk]
    choose z hz using hrat
    have hsumK : ∑ j ∈ s, (if h : j ∈ s then z j h else 0) • (b j : K) = 0 := by
      have h1 : (D : K) * ∑ j ∈ s, g j • (b j : K) = 0 := by rw [hg, mul_zero]
      rw [Finset.mul_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [dif_pos hj, zsmul_eq_mul, Algebra.smul_def]
      have hcast : ((z j hj : ℤ) : K) = (D : K) * (algebraMap ℚ K (g j)) := by
        have := congrArg (algebraMap ℚ K) (hz j hj)
        simpa using this
      rw [hcast]
      ring
    have hsumO : ∑ j ∈ s, (if h : j ∈ s then z j h else 0) • b j = 0 := by
      apply Subtype.ext
      have hcoe : ((∑ j ∈ s, (if h : j ∈ s then z j h else 0) • b j : O) : K) =
          ∑ j ∈ s, (if h : j ∈ s then z j h else 0) • (b j : K) := by
        change O.val (∑ j ∈ s, (if h : j ∈ s then z j h else 0) • b j) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [dif_pos hj]
        exact map_zsmul O.val (z j hj) (b j)
      rw [hcoe, hsumK]
      rfl
    have hz0 : (if h : i ∈ s then z i h else 0) = 0 :=
      (linearIndependent_iff'.mp b.linearIndependent) s _ hsumO i hi
    rw [dif_pos hi] at hz0
    have hDg0 : (D : ℚ) * g i = 0 := by
      rw [← hz i hi, hz0]
      simp
    exact (mul_eq_zero.mp hDg0).resolve_left hDne
  have hspan : ⊤ ≤ Submodule.span ℚ (Set.range (fun i : ι => (b i : K))) := by
    intro x _
    obtain ⟨d, hdpos, hdx⟩ := hden x
    let y : O := ⟨(d : K) * x, hdx⟩
    have hy : y = ∑ i : ι, b.repr y i • b i := (b.sum_repr y).symm
    have hdx_eq : (d : K) * x = ∑ i : ι, ((b.repr y i : ℤ) : ℚ) • (b i : K) := by
      have := congrArg (fun o : O => (o : K)) hy
      simpa [y, Algebra.smul_def] using this
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdpos)
    have hx_eq : x = ∑ i : ι, ((b.repr y i : ℚ) / (d : ℚ)) • (b i : K) := by
      have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdpos)
      apply mul_left_cancel₀ hdK
      rw [hdx_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def]
      have hmul : (d : K) * algebraMap ℚ K ((b.repr y i : ℚ) / (d : ℚ)) =
          algebraMap ℚ K ((b.repr y i : ℤ) : ℚ) := by
        have hq : (d : ℚ) * ((b.repr y i : ℚ) / (d : ℚ)) = ((b.repr y i : ℤ) : ℚ) := by
          rw [mul_div_cancel₀ _ hd0]
        have := congrArg (algebraMap ℚ K) hq
        simpa using this
      calc
        algebraMap ℚ K ((b.repr y i : ℤ) : ℚ) * (b i : K)
            = ((d : K) * algebraMap ℚ K ((b.repr y i : ℚ) / (d : ℚ))) * (b i : K) := by rw [hmul]
        _ = (d : K) * (algebraMap ℚ K ((b.repr y i : ℚ) / (d : ℚ)) * (b i : K)) := by ring
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bK : Module.Basis ι ℚ K := Module.Basis.mk hli hspan
  have hcard : Fintype.card ι = Module.finrank ℚ K := (Module.finrank_eq_card_basis bK).symm
  exact ⟨b.reindex ((Fintype.equivFin ι).trans (finCongr hcard))⟩

lemma not_sol_of_power_nonresidue {K : Type*} [Field K] [NumberField K]
    (O : Subalgebra ℤ K) (hfin : Module.Finite ℤ O)
    (hden : ∀ x : K, ∃ d : ℕ, 0 < d ∧ (d : K) * x ∈ O)
    (S : Set ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (p l : ℕ) (hp : Nat.Prime p) (hl : Nat.Prime l) (hl_odd : Odd l)
    (hpS : p ∉ S) (hD : ¬ l ∣ Module.finrank ℚ K)
    (h2 : ¬ ∃ x : ZMod p, x ^ l = 2)
    (hSq : ∀ q ∈ S, ∃ x : ZMod p, x ^ l = q) :
    let L := Algebra.adjoin ℤ ((O : Set K) ∪ (fun q : ℕ => (q : K)⁻¹) '' S)
    ¬ ∃ x ∈ L, ∃ y ∈ L, (2 + (p : K) * x) * y = 1 := by
  intro L hsol
  obtain ⟨x, hxL, y, hyL, hxy⟩ := hsol
  obtain ⟨a, haO, d₁, hd₁, hx_eq⟩ := (mem_L_iff_exists_den O S hS x).mp hxL
  obtain ⟨b, hbO, d₂, hd₂, hy_eq⟩ := (mem_L_iff_exists_den O S hS y).mp hyL
  have hOeq : ((2 * (d₁ : K) + (p : K) * a) * b) = (d₁ : K) * (d₂ : K) := by
    calc
      (2 * (d₁ : K) + (p : K) * a) * b
          = (2 * (d₁ : K) + (p : K) * ((d₁ : K) * x)) * ((d₂ : K) * y) := by rw [hx_eq, hy_eq]
      _ = (d₁ : K) * (d₂ : K) * ((2 + (p : K) * x) * y) := by ring
      _ = (d₁ : K) * (d₂ : K) := by rw [hxy, mul_one]
  set D := Module.finrank ℚ K
  obtain ⟨bas⟩ := order_has_fin_basis O hfin hden
  have h2mem : (2 : K) ∈ O := by simp
  let uO : O := ⟨2 * (d₁ : K) + (p : K) * a,
    O.add_mem (O.mul_mem h2mem (O.natCast_mem d₁)) (O.mul_mem (O.natCast_mem p) haO)⟩
  let bO : O := ⟨b, hbO⟩
  let aO : O := ⟨a, haO⟩
  have huO_eq : uO = ((2 * d₁ : ℕ) : O) + (p : O) * aO := by
    apply Subtype.ext
    change 2 * (d₁ : K) + (p : K) * a = ((2 * d₁ : ℕ) : K) + (p : K) * a
    rw [Nat.cast_mul, Nat.cast_ofNat]
  have hmulO : uO * bO = ((d₁ * d₂ : ℕ) : O) := by
    apply Subtype.ext
    simpa [uO, bO] using hOeq
  let normO : O →* ℤ :=
    (LinearMap.det : (O →ₗ[ℤ] O) →* ℤ).comp (Algebra.lmul ℤ O).toMonoidHom
  have hnorm_nat : ∀ k : ℕ, normO (k : O) = (k : ℤ) ^ D := by
    intro k
    change LinearMap.det (Algebra.lmul ℤ O (k : O)) = (k : ℤ) ^ D
    rw [← LinearMap.det_toMatrix bas]
    have hmat : LinearMap.toMatrix bas bas (Algebra.lmul ℤ O (k : O)) =
        Matrix.diagonal (fun _ : Fin D => (k : ℤ)) := by
      ext i j
      rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
      change bas.repr ((k : O) * bas j) i = if i = j then (k : ℤ) else 0
      have hsmul : (k : O) * bas j = (k : ℤ) • bas j := by simp [zsmul_eq_mul]
      rw [hsmul, map_smul, bas.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases heq : i = j
      · subst heq; simp
      · simp [heq, Ne.symm heq]
    rw [hmat, Matrix.det_diagonal, Finset.prod_const, Finset.card_fin]
  have hdet_mul : normO uO * normO bO = ((d₁ * d₂ : ℕ) : ℤ) ^ D := by
    rw [← map_mul, hmulO, hnorm_nat]
  have hN1_ne : normO uO ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdet_mul
    have hpos : (0 : ℤ) < ((d₁ * d₂ : ℕ) : ℤ) ^ D :=
      pow_pos (Nat.cast_pos.mpr (Nat.mul_pos hd₁.1 hd₂.1)) D
    linarith
  have hdvd_nat : (normO uO).natAbs ∣ (d₁ * d₂) ^ D := by
    have h1 : normO uO ∣ ((d₁ * d₂ : ℕ) : ℤ) ^ D := ⟨normO bO, hdet_mul.symm⟩
    have h2 : ((normO uO).natAbs : ℤ) ∣ (((d₁ * d₂) ^ D : ℕ) : ℤ) := by
      simpa using Int.natAbs_dvd.mpr h1
    exact Int.ofNat_dvd.mp h2
  have hN1_S : IsSNum S (normO uO).natAbs :=
    isSNum_of_dvd (isSNum_pow (isSNum_mul hd₁ hd₂) D) (Int.natAbs_pos.mpr hN1_ne) hdvd_nat
  have hcong : ((normO uO : ℤ) : ZMod p) = ((2 * d₁ : ℕ) : ZMod p) ^ D := by
    have hmat : LinearMap.toMatrix bas bas (Algebra.lmul ℤ O uO) =
        Matrix.diagonal (fun _ : Fin D => ((2 * d₁ : ℕ) : ℤ)) +
          (p : ℤ) • LinearMap.toMatrix bas bas (Algebra.lmul ℤ O aO) := by
      ext i j
      rw [LinearMap.toMatrix_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
        LinearMap.toMatrix_apply, smul_eq_mul]
      change bas.repr (uO * bas j) i =
        (if i = j then ((2 * d₁ : ℕ) : ℤ) else 0) + (p : ℤ) * bas.repr (aO * bas j) i
      rw [huO_eq, add_mul, map_add, Finsupp.add_apply]
      have h1 : bas.repr (((2 * d₁ : ℕ) : O) * bas j) i =
          if i = j then ((2 * d₁ : ℕ) : ℤ) else 0 := by
        have : ((2 * d₁ : ℕ) : O) * bas j = ((2 * d₁ : ℕ) : ℤ) • bas j := by
          simp [zsmul_eq_mul]
        rw [this, map_smul, bas.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        by_cases heq : i = j
        · subst heq; simp
        · simp [heq, Ne.symm heq]
      have h2 : bas.repr ((p : O) * aO * bas j) i = (p : ℤ) * bas.repr (aO * bas j) i := by
        have : (p : O) * aO * bas j = (p : ℤ) • (aO * bas j) := by
          rw [mul_assoc]; simp [zsmul_eq_mul]
        rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [h1, h2]
    have hdet_eq : normO uO =
        (Matrix.diagonal (fun _ : Fin D => ((2 * d₁ : ℕ) : ℤ)) +
          (p : ℤ) • LinearMap.toMatrix bas bas (Algebra.lmul ℤ O aO)).det := by
      change LinearMap.det (Algebra.lmul ℤ O uO) = _
      rw [← LinearMap.det_toMatrix bas, hmat]
    rw [hdet_eq]
    have hmap := RingHom.map_det (Int.castRingHom (ZMod p))
      (Matrix.diagonal (fun _ : Fin D => ((2 * d₁ : ℕ) : ℤ)) +
        (p : ℤ) • LinearMap.toMatrix bas bas (Algebra.lmul ℤ O aO))
    change (Int.castRingHom (ZMod p)) _ = _
    rw [hmap]
    have hMmod : (Int.castRingHom (ZMod p)).mapMatrix
        (Matrix.diagonal (fun _ : Fin D => ((2 * d₁ : ℕ) : ℤ)) +
          (p : ℤ) • LinearMap.toMatrix bas bas (Algebra.lmul ℤ O aO)) =
        Matrix.diagonal (fun _ : Fin D => ((2 * d₁ : ℕ) : ZMod p)) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.diagonal_apply,
        Matrix.smul_apply, smul_eq_mul, map_add, map_mul, eq_intCast, Int.cast_natCast,
        ZMod.natCast_self, zero_mul, add_zero]
      split_ifs <;> simp
    rw [hMmod, Matrix.det_diagonal, Finset.prod_const, Finset.card_fin]
  have hpow_of_isSNum : ∀ k : ℕ, IsSNum S k → ∃ r : ZMod p, r ^ l = (k : ZMod p) := by
    intro k hk
    induction k using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn1 : n = 1
      · subst hn1
        exact ⟨1, by simp⟩
      · obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hn1
        obtain ⟨m, rfl⟩ := hqd
        have hmpos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with rfl | h
          · exfalso
            exact Nat.lt_irrefl 0 (by simpa [IsSNum] using hk.1)
          · exact h
        have hmlt : m < q * m := lt_mul_of_one_lt_left hmpos hqp.one_lt
        obtain ⟨r1, hr1⟩ := hSq q (hk.2 q hqp (dvd_mul_right q m))
        obtain ⟨r2, hr2⟩ := ih m hmlt (isSNum_of_dvd hk hmpos (dvd_mul_left m q))
        refine ⟨r1 * r2, ?_⟩
        rw [mul_pow, hr1, hr2, Nat.cast_mul]
  obtain ⟨r₁, hr₁⟩ := hpow_of_isSNum d₁ hd₁
  obtain ⟨r₂, hr₂⟩ := hpow_of_isSNum (normO uO).natAbs hN1_S
  have hN1_pow : ∃ r : ZMod p, r ^ l = ((normO uO : ℤ) : ZMod p) := by
    rcases Int.natAbs_eq (normO uO) with hpos | hneg
    · refine ⟨r₂, ?_⟩
      rw [hr₂]
      have := congrArg (Int.cast : ℤ → ZMod p) hpos.symm
      simpa using this
    · refine ⟨-r₂, ?_⟩
      rw [hl_odd.neg_pow, hr₂]
      have := congrArg (Int.cast : ℤ → ZMod p) hneg
      simpa using this.symm
  obtain ⟨rN, hrN⟩ := hN1_pow
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hd₁_ne : (d₁ : ZMod p) ≠ 0 := by
    intro h0
    have hpd₁ : p ∣ d₁ := (ZMod.natCast_eq_zero_iff d₁ p).mp h0
    exact hpS (hd₁.2 p hp hpd₁)
  have h2D_pow : ∃ w : ZMod p, w ^ l = (2 : ZMod p) ^ D := by
    refine ⟨rN * (r₁ ^ D)⁻¹, ?_⟩
    rw [mul_pow, inv_pow, ← pow_mul, mul_comm D l, pow_mul, hr₁, hrN, hcong]
    rw [Nat.cast_mul, mul_pow, Nat.cast_ofNat]
    have hd₁D_ne : ((d₁ : ZMod p) ^ D) ≠ 0 := pow_ne_zero D hd₁_ne
    rw [mul_assoc, mul_inv_cancel₀ hd₁D_ne, mul_one]
  obtain ⟨w, hw⟩ := h2D_pow
  have hcop : Nat.Coprime l D := (hl.coprime_iff_not_dvd).mpr hD
  have hbez := Nat.gcd_eq_gcd_ab l D
  rw [hcop.gcd_eq_one] at hbez
  set α : ℤ := Nat.gcdA l D
  set β : ℤ := Nat.gcdB l D
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hpeq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    subst hpeq
    exact h2 ⟨0, by rw [zero_pow hl.ne_zero]; rfl⟩
  refine h2 ⟨(2 : ZMod p) ^ α * w ^ β, ?_⟩
  have hexp : α * (l : ℤ) + (D : ℤ) * β = 1 := by
    have : (1 : ℤ) = (l : ℤ) * α + (D : ℤ) * β := by simpa [α, β] using hbez
    linarith
  calc
    ((2 : ZMod p) ^ α * w ^ β) ^ l
        = ((2 : ZMod p) ^ α) ^ (l : ℤ) * (w ^ β) ^ (l : ℤ) := by
          rw [mul_pow, zpow_natCast, zpow_natCast]
    _ = (2 : ZMod p) ^ (α * (l : ℤ)) * (w ^ (l : ℤ)) ^ β := by
          rw [← zpow_mul, ← zpow_mul, mul_comm β (l : ℤ), zpow_mul w]
    _ = (2 : ZMod p) ^ (α * (l : ℤ)) * ((2 : ZMod p) ^ D) ^ β := by
          rw [zpow_natCast, hw]
    _ = (2 : ZMod p) ^ (α * (l : ℤ)) * (2 : ZMod p) ^ ((D : ℤ) * β) := by
          rw [← zpow_natCast (2 : ZMod p) D, ← zpow_mul]
    _ = (2 : ZMod p) ^ (α * (l : ℤ) + (D : ℤ) * β) := by
          rw [← zpow_add₀ h2ne]
    _ = (2 : ZMod p) := by
          rw [hexp, zpow_one]

private lemma primrec_isPrimeBool :
    Primrec (fun p : ℕ => decide (2 ≤ p) && (List.range p).all
      (fun d => decide (d < 2) || !(Nat.mod p d == 0))) := by
  refine Primrec.and.comp (Primrec.nat_le.decide.comp (Primrec.const 2) Primrec.id) ?_
  refine Primrec.list_all Primrec.list_range ?_
  refine (Primrec.or.comp (Primrec.nat_lt.decide.comp Primrec.snd (Primrec.const 2))
    (Primrec.not.comp (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.fst Primrec.snd)
      (Primrec.const 0)))).to₂

private lemma isPrimeBool_iff (p : ℕ) :
    (decide (2 ≤ p) && (List.range p).all
      (fun d => decide (d < 2) || !(Nat.mod p d == 0))) = true ↔ Nat.Prime p := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
  rw [Nat.prime_def_lt']
  constructor
  · rintro ⟨hp2, hall⟩
    refine ⟨hp2, fun m hm2 hmp hdvd => ?_⟩
    rcases hall m hmp with hlt | hne
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨hp2, hmin⟩
    refine ⟨hp2, fun d hdp => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · exact Or.inr fun hmod => hmin d (by omega) hdp (Nat.dvd_of_mod_eq_zero hmod)

private lemma computable_isSNumBool {S : Set ℕ} (hScomp : ComputablePred (fun q => q ∈ S)) :
    ∃ g : ℕ → Bool, Computable g ∧ ∀ d : ℕ, g d = true ↔ IsSNum S d := by
  classical
  have hfS_comp : Computable (fun q : ℕ => decide (q ∈ S)) :=
    computablePred_iff_computable_decide.mp hScomp
  let checkDiv : ℕ × ℕ → Bool := fun dp =>
    !(decide (2 ≤ dp.2) && (List.range dp.2).all
      (fun k => decide (k < 2) || !(Nat.mod dp.2 k == 0)) &&
      (Nat.mod dp.1 dp.2 == 0)) || decide (dp.2 ∈ S)
  have hcheckDiv : Computable checkDiv := by
    have ha : Computable (fun dp : ℕ × ℕ =>
        decide (2 ≤ dp.2) && (List.range dp.2).all
          (fun k => decide (k < 2) || !(Nat.mod dp.2 k == 0))) :=
      (primrec_isPrimeBool.comp Primrec.snd).to_comp
    have hb : Computable (fun dp : ℕ × ℕ => Nat.mod dp.1 dp.2 == 0) :=
      (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.fst Primrec.snd) (Primrec.const 0)).to_comp
    have hc : Computable (fun dp : ℕ × ℕ => decide (dp.2 ∈ S)) := hfS_comp.comp Computable.snd
    have hab : Computable (fun dp : ℕ × ℕ =>
        (decide (2 ≤ dp.2) && (List.range dp.2).all
          (fun k => decide (k < 2) || !(Nat.mod dp.2 k == 0))) && (Nat.mod dp.1 dp.2 == 0)) :=
      Primrec.and.to_comp.comp ha hb
    have hnot : Computable (fun dp : ℕ × ℕ =>
        !((decide (2 ≤ dp.2) && (List.range dp.2).all
          (fun k => decide (k < 2) || !(Nat.mod dp.2 k == 0))) && (Nat.mod dp.1 dp.2 == 0))) :=
      Primrec.not.to_comp.comp hab
    exact Primrec.or.to_comp.comp hnot hc
  let allBelow : ℕ → ℕ → Bool := fun d n =>
    Nat.rec true (fun k ih => ih && checkDiv (d, k)) n
  have hallBelow_comp : Computable (fun dn : ℕ × ℕ => allBelow dn.1 dn.2) := by
    have h1 : Computable (fun x : (ℕ × ℕ) × ℕ × Bool => x.2.2) :=
      Computable.snd.comp (Computable.snd (α := ℕ × ℕ) (β := ℕ × Bool))
    have h2 : Computable (fun x : (ℕ × ℕ) × ℕ × Bool => checkDiv (x.1.1, x.2.1)) :=
      hcheckDiv.comp ((Computable.fst.comp (Computable.fst (α := ℕ × ℕ) (β := ℕ × Bool))).pair
        (Computable.fst.comp (Computable.snd (α := ℕ × ℕ) (β := ℕ × Bool))))
    have hstep : Computable (fun x : (ℕ × ℕ) × ℕ × Bool => x.2.2 && checkDiv (x.1.1, x.2.1)) :=
      Primrec.and.to_comp.comp h1 h2
    exact (Computable.nat_rec (Computable.snd (α := ℕ) (β := ℕ)) (Computable.const true)
      hstep.to₂).of_eq fun dn => rfl
  have hallBelow_iff : ∀ d n : ℕ, allBelow d n = true ↔ ∀ p < n, checkDiv (d, p) = true := by
    intro d n
    induction n with
    | zero => simp [allBelow]
    | succ k ih =>
      simp only [allBelow, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h1, h2⟩ p hp
        rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
        · exact h1 p hlt
        · exact h2
      · intro h
        exact ⟨fun p hp => h p (Nat.lt_succ_of_lt hp), h k (Nat.lt_succ_self k)⟩
  let g : ℕ → Bool := fun d => decide (0 < d) && allBelow d (d + 1)
  refine ⟨g, ?_, ?_⟩
  · have h1 : Computable (fun d : ℕ => decide (0 < d)) :=
      (Primrec.nat_lt.decide.comp (Primrec.const 0) Primrec.id).to_comp
    have h2 : Computable (fun d : ℕ => allBelow d (d + 1)) :=
      hallBelow_comp.comp (Computable.id.pair Primrec.succ.to_comp)
    exact Primrec.and.to_comp.comp h1 h2
  · intro d
    simp only [g, Bool.and_eq_true, decide_eq_true_eq, hallBelow_iff]
    constructor
    · rintro ⟨hd0, hall⟩
      refine ⟨hd0, fun p hp hpd => ?_⟩
      have hple : p < d + 1 := Nat.lt_succ_of_le (Nat.le_of_dvd hd0 hpd)
      have hchk := hall p hple
      dsimp only [checkDiv] at hchk
      have hpr : (decide (2 ≤ p) && (List.range p).all
          (fun k => decide (k < 2) || !(Nat.mod p k == 0))) = true := (isPrimeBool_iff p).mpr hp
      have hdv : (Nat.mod d p == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hpd)
      rw [hpr, hdv] at hchk
      simpa using hchk
    · rintro ⟨hd0, hall⟩
      refine ⟨hd0, fun p _ => ?_⟩
      dsimp only [checkDiv]
      by_cases hpr : (decide (2 ≤ p) && (List.range p).all
          (fun k => decide (k < 2) || !(Nat.mod p k == 0))) = true
      · by_cases hdv : (Nat.mod d p == 0) = true
        · have hp : Nat.Prime p := (isPrimeBool_iff p).mp hpr
          have hpd : p ∣ d := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdv)
          have hmem : p ∈ S := hall p hp hpd
          simp [hmem]
        · have hf : (Nat.mod d p == 0) = false := Bool.eq_false_iff.mpr hdv
          simp [hf]
      · have hf : (decide (2 ≤ p) && (List.range p).all
            (fun k => decide (k < 2) || !(Nat.mod p k == 0))) = false := Bool.eq_false_iff.mpr hpr
        rw [hf]
        rfl

private def decodeNat (code : ℕ) (idx : ℕ) : ℕ :=
  (Encodable.decode (α := List ℕ) code).getD [] |>.getD idx 0

private lemma primrec_decodeNat (idx : ℕ) : Primrec (fun code : ℕ => decodeNat code idx) := by
  unfold decodeNat
  exact Primrec.option_getD.comp
    (Primrec.list_getElem?.comp
      (Primrec.option_getD.comp Primrec.decode (Primrec.const []))
      (Primrec.const idx))
    (Primrec.const 0)

private def decodeInt (code : ℕ) (idx : ℕ) : ℤ :=
  (decodeNat code (2 * idx) : ℤ) - (decodeNat code (2 * idx + 1) : ℤ)

private lemma exists_code_for_int_vec (D : ℕ) (v : Fin D → ℤ) :
    ∃ code : ℕ, ∀ i : Fin D, decodeInt code i.val = v i := by
  let f : Fin (2 * D) → ℕ := fun j =>
    if Nat.mod j.val 2 = 0 then (v ⟨j.val / 2, by omega⟩).toNat
    else (-(v ⟨j.val / 2, by omega⟩)).toNat
  let l : List ℕ := List.ofFn f
  refine ⟨Encodable.encode l, fun i => ?_⟩
  have h0 : 2 * i.val < 2 * D := by omega
  have h1 : 2 * i.val + 1 < 2 * D := by omega
  have hd0 : decodeNat (Encodable.encode l) (2 * i.val) = (v i).toNat := by
    have hmod0 : Nat.mod (2 * i.val) 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right 2 i.val)
    simp [decodeNat, l, h0, f, hmod0]
  have hd1 : decodeNat (Encodable.encode l) (2 * i.val + 1) = (-(v i)).toNat := by
    have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
    have hmod1 : Nat.mod (2 * i.val + 1) 2 = 1 := by
      have h : 2 * ((2 * i.val + 1) / 2) + Nat.mod (2 * i.val + 1) 2 = 2 * i.val + 1 :=
        Nat.div_add_mod (2 * i.val + 1) 2
      rw [hdiv] at h
      omega
    have hne0 : Nat.mod (2 * i.val + 1) 2 ≠ 0 := by rw [hmod1]; decide
    simp only [decodeNat, l, Encodable.encodek, Option.getD_some, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, h1, ↓reduceDIte, f, hne0, ↓reduceIte]
    have hfin_eq : (⟨(2 * i.val + 1) / 2, by rw [hdiv]; exact i.isLt⟩ : Fin D) = i := Fin.ext hdiv
    rw [hfin_eq]
  unfold decodeInt
  rw [hd0, hd1]
  cases v i with
  | ofNat k => simp
  | negSucc k =>
    have h1 : (Int.negSucc k).toNat = 0 := rfl
    have h2 : (-Int.negSucc k).toNat = k + 1 := rfl
    rw [h1, h2]
    omega

theorem rePred_W {K : Type*} [Field K] [NumberField K]
    (O : Subalgebra ℤ K) (hfin : Module.Finite ℤ O)
    (hden : ∀ x : K, ∃ d : ℕ, 0 < d ∧ (d : K) * x ∈ O)
    (S : Set ℕ) (hS : ∀ q ∈ S, Nat.Prime q) (hScomp : ComputablePred (fun q => q ∈ S))
    (n : ℕ) :
    let L := Algebra.adjoin ℤ ((O : Set K) ∪ (fun q : ℕ => (q : K)⁻¹) '' S)
    let Q := fun z : Fin (n + 1) → K =>
      if n = 0 then z 0
      else z 0 * z (Fin.ofNat (n + 1) 1) + ∑ i : Fin (n + 1), if i.val ≥ 2 then z i ^ 2 else 0
    let W := fun m : ℕ =>
      Nat.Prime m ∧ ∃ (z : Fin (n + 1) → K) (y : K), (∀ i, z i ∈ L) ∧ y ∈ L ∧ (2 + (m : K) * Q z) * y = 1
    REPred W := by
  intro L Q W
  set D := Module.finrank ℚ K
  obtain ⟨bas⟩ := order_has_fin_basis O hfin hden
  let c : Fin D → Fin D → Fin D → ℤ := fun i j k => bas.repr (bas i * bas j) k
  let u : Fin D → ℤ := fun k => bas.repr 1 k
  let posPart (z : ℤ) : ℕ := z.toNat
  let negPart (z : ℤ) : ℕ := (-z).toNat
  have hsplit : ∀ z : ℤ, z = (posPart z : ℤ) - (negPart z : ℤ) := fun z => by
    dsimp only [posPart, negPart]
    omega
  let lhsNat (m d₁ d₂ ca cb : ℕ) (k : Fin D) : ℕ :=
    2 * d₁ * decodeNat cb (2 * k.val) +
      m * (∑ i : Fin D, ∑ j : Fin D,
        ((decodeNat ca (2 * i.val) * decodeNat cb (2 * j.val) +
          decodeNat ca (2 * i.val + 1) * decodeNat cb (2 * j.val + 1)) * posPart (c i j k) +
        (decodeNat ca (2 * i.val) * decodeNat cb (2 * j.val + 1) +
          decodeNat ca (2 * i.val + 1) * decodeNat cb (2 * j.val)) * negPart (c i j k))) +
      d₁ * d₂ * negPart (u k)
  let rhsNat (m d₁ d₂ ca cb : ℕ) (k : Fin D) : ℕ :=
    2 * d₁ * decodeNat cb (2 * k.val + 1) +
      m * (∑ i : Fin D, ∑ j : Fin D,
        ((decodeNat ca (2 * i.val) * decodeNat cb (2 * j.val) +
          decodeNat ca (2 * i.val + 1) * decodeNat cb (2 * j.val + 1)) * negPart (c i j k) +
        (decodeNat ca (2 * i.val) * decodeNat cb (2 * j.val + 1) +
          decodeNat ca (2 * i.val + 1) * decodeNat cb (2 * j.val)) * posPart (c i j k))) +
      d₁ * d₂ * posPart (u k)
  have hlhs_rhs : ∀ m d₁ d₂ ca cb k,
      (lhsNat m d₁ d₂ ca cb k : ℤ) - (rhsNat m d₁ d₂ ca cb k : ℤ) =
        (2 * (d₁ : ℤ)) * decodeInt cb k.val +
          (m : ℤ) * (∑ i : Fin D, ∑ j : Fin D, decodeInt ca i.val * decodeInt cb j.val * c i j k) -
          ((d₁ * d₂ : ℕ) : ℤ) * u k := by
    intro m d₁ d₂ ca cb k
    have hinner :
        (∑ i : Fin D, ∑ j : Fin D,
          ((((decodeNat ca (2 * i.val) * decodeNat cb (2 * j.val) +
              decodeNat ca (2 * i.val + 1) * decodeNat cb (2 * j.val + 1)) * posPart (c i j k) +
            (decodeNat ca (2 * i.val) * decodeNat cb (2 * j.val + 1) +
              decodeNat ca (2 * i.val + 1) * decodeNat cb (2 * j.val)) * negPart (c i j k) : ℕ) : ℤ) -
          (((decodeNat ca (2 * i.val) * decodeNat cb (2 * j.val) +
              decodeNat ca (2 * i.val + 1) * decodeNat cb (2 * j.val + 1)) * negPart (c i j k) +
            (decodeNat ca (2 * i.val) * decodeNat cb (2 * j.val + 1) +
              decodeNat ca (2 * i.val + 1) * decodeNat cb (2 * j.val)) * posPart (c i j k) : ℕ) : ℤ))) =
        ∑ i : Fin D, ∑ j : Fin D, decodeInt ca i.val * decodeInt cb j.val * c i j k := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      conv_rhs => rw [hsplit (c i j k)]
      unfold decodeInt
      push_cast
      ring
    simp only [lhsNat, rhsNat]
    rw [← hinner]
    conv_rhs => rw [hsplit (u k)]
    simp only [decodeInt, Finset.sum_sub_distrib, Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
    ring
  obtain ⟨gS, hgS_comp, hgS_iff⟩ := computable_isSNumBool hScomp
  let checkBool : ℕ × ℕ → Bool := fun mc =>
    let m := mc.1
    let w := mc.2
    let d₁ := w.unpair.1
    let r1 := w.unpair.2
    let d₂ := r1.unpair.1
    let r2 := r1.unpair.2
    let ca := r2.unpair.1
    let cb := r2.unpair.2
    (decide (2 ≤ m) && (List.range m).all
      (fun d => decide (d < 2) || !(Nat.mod m d == 0))) &&
      gS d₁ && gS d₂ &&
      (List.finRange D).all (fun k => lhsNat m d₁ d₂ ca cb k == rhsNat m d₁ d₂ ca cb k)
  have hcheck_comp : Computable checkBool := by
    have hprime : Computable (fun mc : ℕ × ℕ =>
        decide (2 ≤ mc.1) && (List.range mc.1).all
          (fun d => decide (d < 2) || !(Nat.mod mc.1 d == 0))) :=
      (primrec_isPrimeBool.comp Primrec.fst).to_comp
    have hd1 : Computable (fun mc : ℕ × ℕ => mc.2.unpair.1) :=
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to_comp
    have hd2 : Computable (fun mc : ℕ × ℕ => mc.2.unpair.2.unpair.1) :=
      (Primrec.fst.comp (Primrec.unpair.comp
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))).to_comp
    have hca : Computable (fun mc : ℕ × ℕ => mc.2.unpair.2.unpair.2.unpair.1) :=
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))))).to_comp
    have hcb : Computable (fun mc : ℕ × ℕ => mc.2.unpair.2.unpair.2.unpair.2) :=
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))))).to_comp
    have hsum_comp : ∀ (s : Finset (Fin D)) (f : Fin D → ℕ × ℕ → ℕ),
        (∀ i ∈ s, Computable (f i)) → Computable (fun mc => ∑ i ∈ s, f i mc) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _ _
        simpa using (Computable.const 0)
      | insert a s ha ih =>
        intro f hf
        have h1 := hf a (Finset.mem_insert_self a s)
        have h2 := ih f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        exact (Primrec.nat_add.to_comp.comp h1 h2).of_eq fun mc =>
          (Finset.sum_insert (f := fun i => f i mc) ha).symm
    have hnat_mul : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g →
        Computable (fun mc => f mc * g mc) :=
      fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
    have hnat_add : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g →
        Computable (fun mc => f mc + g mc) :=
      fun hf hg => Primrec.nat_add.to_comp.comp hf hg
    have hcoord_eq : ∀ k : Fin D, Computable (fun mc : ℕ × ℕ =>
        lhsNat mc.1 mc.2.unpair.1 mc.2.unpair.2.unpair.1
          mc.2.unpair.2.unpair.2.unpair.1 mc.2.unpair.2.unpair.2.unpair.2 k ==
        rhsNat mc.1 mc.2.unpair.1 mc.2.unpair.2.unpair.1
          mc.2.unpair.2.unpair.2.unpair.1 mc.2.unpair.2.unpair.2.unpair.2 k) := by
      intro k
      have hlhs : Computable (fun mc : ℕ × ℕ =>
          lhsNat mc.1 mc.2.unpair.1 mc.2.unpair.2.unpair.1
            mc.2.unpair.2.unpair.2.unpair.1 mc.2.unpair.2.unpair.2.unpair.2 k) := by
        refine hnat_add (hnat_add ?_ ?_) ?_
        · exact hnat_mul (hnat_mul (Computable.const 2) hd1)
            ((primrec_decodeNat (2 * k.val)).to_comp.comp hcb)
        · refine hnat_mul Computable.fst (hsum_comp Finset.univ _ fun i _ =>
            hsum_comp Finset.univ _ fun j _ => ?_)
          exact hnat_add
            (hnat_mul (hnat_add
              (hnat_mul ((primrec_decodeNat (2 * i.val)).to_comp.comp hca)
                ((primrec_decodeNat (2 * j.val)).to_comp.comp hcb))
              (hnat_mul ((primrec_decodeNat (2 * i.val + 1)).to_comp.comp hca)
                ((primrec_decodeNat (2 * j.val + 1)).to_comp.comp hcb)))
              (Computable.const (posPart (c i j k))))
            (hnat_mul (hnat_add
              (hnat_mul ((primrec_decodeNat (2 * i.val)).to_comp.comp hca)
                ((primrec_decodeNat (2 * j.val + 1)).to_comp.comp hcb))
              (hnat_mul ((primrec_decodeNat (2 * i.val + 1)).to_comp.comp hca)
                ((primrec_decodeNat (2 * j.val)).to_comp.comp hcb)))
              (Computable.const (negPart (c i j k))))
        · exact hnat_mul (hnat_mul hd1 hd2) (Computable.const (negPart (u k)))
      have hrhs : Computable (fun mc : ℕ × ℕ =>
          rhsNat mc.1 mc.2.unpair.1 mc.2.unpair.2.unpair.1
            mc.2.unpair.2.unpair.2.unpair.1 mc.2.unpair.2.unpair.2.unpair.2 k) := by
        refine hnat_add (hnat_add ?_ ?_) ?_
        · exact hnat_mul (hnat_mul (Computable.const 2) hd1)
            ((primrec_decodeNat (2 * k.val + 1)).to_comp.comp hcb)
        · refine hnat_mul Computable.fst (hsum_comp Finset.univ _ fun i _ =>
            hsum_comp Finset.univ _ fun j _ => ?_)
          exact hnat_add
            (hnat_mul (hnat_add
              (hnat_mul ((primrec_decodeNat (2 * i.val)).to_comp.comp hca)
                ((primrec_decodeNat (2 * j.val)).to_comp.comp hcb))
              (hnat_mul ((primrec_decodeNat (2 * i.val + 1)).to_comp.comp hca)
                ((primrec_decodeNat (2 * j.val + 1)).to_comp.comp hcb)))
              (Computable.const (negPart (c i j k))))
            (hnat_mul (hnat_add
              (hnat_mul ((primrec_decodeNat (2 * i.val)).to_comp.comp hca)
                ((primrec_decodeNat (2 * j.val + 1)).to_comp.comp hcb))
              (hnat_mul ((primrec_decodeNat (2 * i.val + 1)).to_comp.comp hca)
                ((primrec_decodeNat (2 * j.val)).to_comp.comp hcb)))
              (Computable.const (posPart (c i j k))))
        · exact hnat_mul (hnat_mul hd1 hd2) (Computable.const (posPart (u k)))
      exact Primrec.beq.to_comp.comp hlhs hrhs
    have hall : Computable (fun mc : ℕ × ℕ =>
        (List.finRange D).all (fun k =>
          lhsNat mc.1 mc.2.unpair.1 mc.2.unpair.2.unpair.1
            mc.2.unpair.2.unpair.2.unpair.1 mc.2.unpair.2.unpair.2.unpair.2 k ==
          rhsNat mc.1 mc.2.unpair.1 mc.2.unpair.2.unpair.1
            mc.2.unpair.2.unpair.2.unpair.1 mc.2.unpair.2.unpair.2.unpair.2 k)) := by
      have hrec : ∀ l : List (Fin D), Computable (fun mc : ℕ × ℕ =>
          l.all (fun k =>
            lhsNat mc.1 mc.2.unpair.1 mc.2.unpair.2.unpair.1
              mc.2.unpair.2.unpair.2.unpair.1 mc.2.unpair.2.unpair.2.unpair.2 k ==
            rhsNat mc.1 mc.2.unpair.1 mc.2.unpair.2.unpair.1
              mc.2.unpair.2.unpair.2.unpair.1 mc.2.unpair.2.unpair.2.unpair.2 k)) := by
        intro l
        induction l with
        | nil => simpa using Computable.const true
        | cons k tl ih =>
          exact (Primrec.and.to_comp.comp (hcoord_eq k) ih).of_eq fun mc => by simp
      exact hrec (List.finRange D)
    have h1 := Primrec.and.to_comp.comp hprime (hgS_comp.comp hd1)
    have h2 := Primrec.and.to_comp.comp h1 (hgS_comp.comp hd2)
    exact Primrec.and.to_comp.comp h2 hall
  have hcheck_iff : ∀ m : ℕ, W m ↔ ∃ w : ℕ, checkBool (m, w) = true := by
    intro m
    constructor
    · rintro ⟨hm, hsol⟩
      obtain ⟨x, hxL, y, hyL, hxy⟩ := (arity_reduction L n m).mp hsol
      obtain ⟨a, haO, d₁, hd₁, hx_eq⟩ := (mem_L_iff_exists_den O S hS x).mp hxL
      obtain ⟨b, hbO, d₂, hd₂, hy_eq⟩ := (mem_L_iff_exists_den O S hS y).mp hyL
      let aO : O := ⟨a, haO⟩
      let bO : O := ⟨b, hbO⟩
      obtain ⟨ca, hca⟩ := exists_code_for_int_vec D (fun i => bas.repr aO i)
      obtain ⟨cb, hcb⟩ := exists_code_for_int_vec D (fun i => bas.repr bO i)
      refine ⟨Nat.pair d₁ (Nat.pair d₂ (Nat.pair ca cb)), ?_⟩
      dsimp only [checkBool]
      simp only [Nat.unpair_pair]
      refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨(isPrimeBool_iff m).mpr hm, (hgS_iff d₁).mpr hd₁⟩, (hgS_iff d₂).mpr hd₂⟩,
        List.all_eq_true.mpr fun k _ => beq_iff_eq.mpr ?_⟩
      have hOeq : ((2 * d₁ : ℕ) : O) * bO + (m : O) * (aO * bO) = ((d₁ * d₂ : ℕ) : O) := by
        apply Subtype.ext
        calc
          ((2 * d₁ : ℕ) : K) * b + (m : K) * (a * b)
              = (2 * (d₁ : K) + (m : K) * ((d₁ : K) * x)) * ((d₂ : K) * y) := by
                rw [hx_eq, hy_eq]; push_cast; ring
          _ = (d₁ : K) * (d₂ : K) * ((2 + (m : K) * x) * y) := by ring
          _ = ((d₁ * d₂ : ℕ) : K) := by rw [hxy, mul_one, Nat.cast_mul]
      have hrepr := congrArg (fun o : O => bas.repr o k) hOeq
      have hsum_apply : ∀ (f : Fin D → Fin D →₀ ℤ) (k : Fin D),
          (∑ i : Fin D, f i) k = ∑ i : Fin D, f i k := fun f k => by
        simpa using map_sum (Finsupp.applyAddHom (α := Fin D) (M := ℤ) k) f Finset.univ
      have hmul_repr : bas.repr (aO * bO) k =
          ∑ i : Fin D, ∑ j : Fin D, bas.repr aO i * bas.repr bO j * c i j k := by
        conv_lhs => rw [← bas.sum_repr aO, ← bas.sum_repr bO]
        rw [Finset.sum_mul, map_sum, hsum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, map_sum, hsum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul]
      have h1 : bas.repr (((2 * d₁ : ℕ) : O) * bO) k = (2 * (d₁ : ℤ)) * bas.repr bO k := by
        have : ((2 * d₁ : ℕ) : O) * bO = (2 * (d₁ : ℤ)) • bO := by simp [zsmul_eq_mul]
        rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]
      have h2 : bas.repr ((m : O) * (aO * bO)) k = (m : ℤ) * bas.repr (aO * bO) k := by
        have : (m : O) * (aO * bO) = (m : ℤ) • (aO * bO) := by simp [zsmul_eq_mul]
        rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]
      have h3 : bas.repr ((d₁ * d₂ : ℕ) : O) k = ((d₁ * d₂ : ℕ) : ℤ) * u k := by
        have : ((d₁ * d₂ : ℕ) : O) = ((d₁ * d₂ : ℕ) : ℤ) • (1 : O) := by simp [zsmul_eq_mul]
        rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [map_add, Finsupp.add_apply, h1, h2, h3, hmul_repr] at hrepr
      have hdiff := hlhs_rhs m d₁ d₂ ca cb k
      have hca' : ∀ i : Fin D, decodeInt ca i.val = bas.repr aO i := hca
      have hcb' : ∀ j : Fin D, decodeInt cb j.val = bas.repr bO j := hcb
      simp only [hca', hcb'] at hdiff
      omega
    · rintro ⟨w, hw⟩
      dsimp only [checkBool] at hw
      rcases Bool.and_eq_true_iff.mp hw with ⟨hw3, heqB⟩
      rcases Bool.and_eq_true_iff.mp hw3 with ⟨hw2, hd2B⟩
      rcases Bool.and_eq_true_iff.mp hw2 with ⟨hmB, hd1B⟩
      have heq : ∀ k : Fin D,
          lhsNat m w.unpair.1 w.unpair.2.unpair.1
            w.unpair.2.unpair.2.unpair.1 w.unpair.2.unpair.2.unpair.2 k =
          rhsNat m w.unpair.1 w.unpair.2.unpair.1
            w.unpair.2.unpair.2.unpair.1 w.unpair.2.unpair.2.unpair.2 k := by
        intro k
        have := List.all_eq_true.mp heqB k (List.mem_finRange k)
        exact beq_iff_eq.mp this
      have hm : Nat.Prime m := (isPrimeBool_iff m).mp hmB
      let d₁ := w.unpair.1
      let d₂ := w.unpair.2.unpair.1
      let ca := w.unpair.2.unpair.2.unpair.1
      let cb := w.unpair.2.unpair.2.unpair.2
      have hd₁ : IsSNum S d₁ := (hgS_iff d₁).mp hd1B
      have hd₂ : IsSNum S d₂ := (hgS_iff d₂).mp hd2B
      let aO : O := ∑ i : Fin D, decodeInt ca i.val • bas i
      let bO : O := ∑ j : Fin D, decodeInt cb j.val • bas j
      have hsum_apply : ∀ (f : Fin D → Fin D →₀ ℤ) (k : Fin D),
          (∑ i : Fin D, f i) k = ∑ i : Fin D, f i k := fun f k => by
        simpa using map_sum (Finsupp.applyAddHom (α := Fin D) (M := ℤ) k) f Finset.univ
      have ha_repr : ∀ i : Fin D, bas.repr aO i = decodeInt ca i.val := fun i => by
        simp only [aO, map_sum, hsum_apply, map_smul, bas.repr_self, Finsupp.smul_apply,
          Finsupp.single_apply, smul_eq_mul]
        simp
      have hb_repr : ∀ j : Fin D, bas.repr bO j = decodeInt cb j.val := fun j => by
        simp only [bO, map_sum, hsum_apply, map_smul, bas.repr_self, Finsupp.smul_apply,
          Finsupp.single_apply, smul_eq_mul]
        simp
      have hOeq : ((2 * d₁ : ℕ) : O) * bO + (m : O) * (aO * bO) = ((d₁ * d₂ : ℕ) : O) := by
        apply bas.repr.injective
        ext k
        have hmul_repr : bas.repr (aO * bO) k =
            ∑ i : Fin D, ∑ j : Fin D, decodeInt ca i.val * decodeInt cb j.val * c i j k := by
          conv_lhs => rw [← bas.sum_repr aO, ← bas.sum_repr bO]
          rw [Finset.sum_mul, map_sum, hsum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, map_sum, hsum_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ha_repr, hb_repr, smul_mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul]
        have h1 : bas.repr (((2 * d₁ : ℕ) : O) * bO) k = (2 * (d₁ : ℤ)) * decodeInt cb k.val := by
          have : ((2 * d₁ : ℕ) : O) * bO = (2 * (d₁ : ℤ)) • bO := by simp [zsmul_eq_mul]
          rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul, hb_repr]
        have h2 : bas.repr ((m : O) * (aO * bO)) k = (m : ℤ) * bas.repr (aO * bO) k := by
          have : (m : O) * (aO * bO) = (m : ℤ) • (aO * bO) := by simp [zsmul_eq_mul]
          rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]
        have h3 : bas.repr ((d₁ * d₂ : ℕ) : O) k = ((d₁ * d₂ : ℕ) : ℤ) * u k := by
          have : ((d₁ * d₂ : ℕ) : O) = ((d₁ * d₂ : ℕ) : ℤ) • (1 : O) := by simp [zsmul_eq_mul]
          rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]
        rw [map_add, Finsupp.add_apply, h1, h2, h3, hmul_repr]
        have hdiff := hlhs_rhs m d₁ d₂ ca cb k
        have hkeq : lhsNat m d₁ d₂ ca cb k = rhsNat m d₁ d₂ ca cb k := heq k
        rw [hkeq, sub_self] at hdiff
        linarith
      refine ⟨hm, (arity_reduction L n m).mpr ?_⟩
      have hd₁0 : (d₁ : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd₁.1)
      have hd₂0 : (d₂ : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd₂.1)
      refine ⟨(aO : K) * (d₁ : K)⁻¹,
        L.mul_mem (Algebra.subset_adjoin (Or.inl aO.2)) (inv_nat_mem_adjoin_of_isSNum hd₁),
        (bO : K) * (d₂ : K)⁻¹,
        L.mul_mem (Algebra.subset_adjoin (Or.inl bO.2)) (inv_nat_mem_adjoin_of_isSNum hd₂), ?_⟩
      have hKeq : (2 * (d₁ : K) + (m : K) * (aO : K)) * (bO : K) = (d₁ : K) * (d₂ : K) := by
        have hcoe := congrArg (fun o : O => O.val o) hOeq
        have hcast : ((2 * d₁ : ℕ) : K) * (bO : K) + (m : K) * ((aO : K) * (bO : K)) =
            ((d₁ * d₂ : ℕ) : K) := by
          simpa only [map_add, map_mul, map_natCast, Subalgebra.coe_val] using hcoe
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hcast
        rw [← hcast]
        ring
      calc
        (2 + (m : K) * ((aO : K) * (d₁ : K)⁻¹)) * ((bO : K) * (d₂ : K)⁻¹)
            = ((2 * (d₁ : K) + (m : K) * (aO : K)) * (bO : K)) * ((d₁ : K) * (d₂ : K))⁻¹ := by
              field_simp [hd₁0, hd₂0]
        _ = ((d₁ : K) * (d₂ : K)) * ((d₁ : K) * (d₂ : K))⁻¹ := by rw [hKeq]
        _ = 1 := mul_inv_cancel₀ (mul_ne_zero hd₁0 hd₂0)
  have hpart : Partrec (fun m : ℕ => Nat.rfind (fun w : ℕ => (Part.some (checkBool (m, w)) : Part Bool))) :=
    Partrec.rfind (hcheck_comp.to₂)
  exact hpart.dom_re.of_eq fun m => by
    rw [hcheck_iff m]
    have hdom := @Nat.rfind_dom (fun w : ℕ => (Part.some (checkBool (m, w)) : Part Bool))
    rw [hdom]
    constructor
    · rintro ⟨w, hw, _⟩
      exact ⟨w, by simpa using hw⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, by simpa using hw, fun _ => trivial⟩

end PrimeInputUniversality
