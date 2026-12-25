import Mathlib
import Conjectures.CenterManuscripts.PrimeFiniteSetObstruction.SparseBase
import Conjectures.CenterManuscripts.PrimeFiniteSetObstruction.KummerDensity

open scoped BigOperators

namespace PrimeFSO

noncomputable section

private lemma order_free_basis {K : Type} [Field K] [NumberField K]
    (O : Subalgebra ℤ K) (hO_fin : Module.Finite ℤ O)
    (hO_full : ∀ x : K, ∃ d : ℕ, 0 < d ∧ (d : K) * x ∈ O) :
    ∃ (n : ℕ) (bO : Module.Basis (Fin n) ℤ O) (bK : Module.Basis (Fin n) ℚ K),
      n = Module.finrank ℚ K ∧ ∀ i : Fin n, bK i = (bO i : K) := by
  classical
  have hO_free : Module.Free ℤ O := Module.free_of_finite_type_torsion_free'
  let ι := Module.Free.ChooseBasisIndex ℤ O
  let b0 : Module.Basis ι ℤ O := Module.Free.chooseBasis ℤ O
  let n := Fintype.card ι
  let bO : Module.Basis (Fin n) ℤ O := b0.reindex (Fintype.equivFin ι)
  have hli : LinearIndependent ℚ (fun i : Fin n => (bO i : K)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let D : ℕ := ∏ i : Fin n, (g i).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ => (g i).pos
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    let c : Fin n → ℤ := fun i => (g i).num * ((D / (g i).den : ℕ) : ℤ)
    have hc_eq : ∀ i : Fin n, (c i : ℚ) = (D : ℚ) * g i := fun i => by
      have hdvd : (g i).den ∣ D := Finset.dvd_prod_of_mem (fun j => (g j).den) (Finset.mem_univ i)
      have hden_ne : ((g i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g i).pos.ne'
      have hmul : ((D / (g i).den : ℕ) : ℚ) * ((g i).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hq : ((g i).num : ℚ) / ((g i).den : ℚ) = g i := Rat.num_div_den (g i)
      calc (c i : ℚ) = ((g i).num : ℚ) * ((D / (g i).den : ℕ) : ℚ) := by dsimp [c]; push_cast; rfl
        _ = (D : ℚ) * (((g i).num : ℚ) / ((g i).den : ℚ)) := by
            field_simp [hden_ne]; linear_combination (g i).num * hmul
        _ = (D : ℚ) * g i := by rw [hq]
    have hsumO : ∑ i : Fin n, c i • bO i = 0 := by
      apply Subtype.ext
      change (O.val) (∑ i : Fin n, c i • bO i) = 0
      rw [map_sum]
      have h1 : (∑ i : Fin n, ((c i • bO i : O) : K)) = (D : K) * ∑ i : Fin n, g i • (bO i : K) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsmul : ((c i • bO i : O) : K) = (c i : K) * (bO i : K) := by
          change ((c i : ℤ) • (bO i : K)) = _; rw [zsmul_eq_mul]
        rw [hsmul, Algebra.smul_def]
        have hcast : (c i : K) = (D : K) * algebraMap ℚ K (g i) := by
          have := congrArg (algebraMap ℚ K) (hc_eq i); simpa using this
        rw [hcast, mul_assoc]
      change ∑ i : Fin n, ((c i • bO i : O) : K) = 0
      rw [h1, hg, mul_zero]
    have hc0 : ∀ i : Fin n, c i = 0 := Fintype.linearIndependent_iff.mp bO.linearIndependent c hsumO
    intro i
    have h0 : (D : ℚ) * g i = 0 := by rw [← hc_eq i, hc0 i, Int.cast_zero]
    exact (mul_eq_zero.mp h0).resolve_left hD_ne
  have hsp : ⊤ ≤ Submodule.span ℚ (Set.range (fun i : Fin n => (bO i : K))) := by
    intro x _
    obtain ⟨d, hd_pos, hdx⟩ := hO_full x
    have hrepr : (⟨(d : K) * x, hdx⟩ : O) = ∑ i : Fin n, bO.repr ⟨(d : K) * x, hdx⟩ i • bO i :=
      (bO.sum_repr _).symm
    have hx_eq : x = ∑ i : Fin n, ((bO.repr ⟨(d : K) * x, hdx⟩ i : ℚ) / (d : ℚ)) • (bO i : K) := by
      have hval := congrArg (O.val : O →+* K) hrepr
      rw [map_sum] at hval
      change (d : K) * x = ∑ i : Fin n, ((bO.repr ⟨(d : K) * x, hdx⟩ i • bO i : O) : K) at hval
      have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      apply mul_left_cancel₀ hdK
      refine hval.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ((bO.repr ⟨(d : K) * x, hdx⟩ i : ℤ) • (bO i : K)) = _
      rw [zsmul_eq_mul, Algebra.smul_def, map_div₀, map_intCast, map_natCast]
      field_simp [hdK]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bK : Module.Basis (Fin n) ℚ K := Module.Basis.mk hli hsp
  refine ⟨n, bO, bK, ?_, fun i => by simp [bK]⟩
  rw [Module.finrank_eq_card_basis bK, Fintype.card_fin]

private lemma norm_eq_int_det {K : Type} [Field K] [NumberField K]
    {O : Subalgebra ℤ K} {n : ℕ}
    (bO : Module.Basis (Fin n) ℤ O) (bK : Module.Basis (Fin n) ℚ K)
    (hbK : ∀ i : Fin n, bK i = (bO i : K))
    (α : O) :
    let M : Matrix (Fin n) (Fin n) ℤ := LinearMap.toMatrix bO bO (Algebra.lmul ℤ O α)
    Algebra.norm ℚ (α : K) = ((Matrix.det M : ℤ) : ℚ) := by
  intro M
  have hmat : LinearMap.toMatrix bK bK (Algebra.lmul ℚ K (α : K)) = M.map (Int.castRingHom ℚ) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
    have hmul : (α : K) * bK j = ∑ k : Fin n, (M k j : ℚ) • bK k := by
      rw [hbK j]
      have h1 : (α * bO j : O) = ∑ k : Fin n, (M k j) • bO k := by
        have h2 := (bO.sum_repr (Algebra.lmul ℤ O α (bO j))).symm
        simpa [M, LinearMap.toMatrix_apply] using h2
      have hval := congrArg (O.val : O →+* K) h1
      rw [map_sum] at hval
      change (α : K) * (bO j : K) = ∑ k : Fin n, ((M k j • bO k : O) : K) at hval
      rw [hval]
      refine Finset.sum_congr rfl fun k _ => ?_
      change ((M k j : ℤ) • (bO k : K)) = _
      rw [zsmul_eq_mul, hbK k, Algebra.smul_def, map_intCast]
    change bK.repr ((α : K) * bK j) i = (M i j : ℚ)
    rw [hmul, map_sum]
    have hsum : (∑ k : Fin n, bK.repr ((M k j : ℚ) • bK k)) i =
        ∑ k : Fin n, (bK.repr ((M k j : ℚ) • bK k)) i := by
      have hgen : ∀ (S : Finset (Fin n)) (f : Fin n → Fin n →₀ ℚ),
          (∑ k ∈ S, f k) i = ∑ k ∈ S, f k i := fun S f => by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha]
      exact hgen Finset.univ _
    rw [hsum, Finset.sum_eq_single i]
    · simp [map_smul, bK.repr_self]
    · intro k _ hki; simp [map_smul, bK.repr_self, hki]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  rw [Algebra.norm_eq_matrix_det bK (α : K)]
  have hlmul : Algebra.leftMulMatrix bK (α : K) = LinearMap.toMatrix bK bK (Algebra.lmul ℚ K (α : K)) := by
    ext i j; simp [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  rw [hlmul, hmat]
  change (((Int.castRingHom ℚ).mapMatrix M).det : ℚ) = ((Matrix.det M : ℤ) : ℚ)
  rw [← RingHom.map_det (Int.castRingHom ℚ) M, Int.coe_castRingHom]

private lemma order_norm_congr {K : Type} [Field K] [NumberField K]
    {O : Subalgebra ℤ K} {n : ℕ}
    (bO : Module.Basis (Fin n) ℤ O)
    (m : ℕ) (α β γ : O) (heq : (α : K) = (β : K) + (m : K) * (γ : K)) :
    let Mα : Matrix (Fin n) (Fin n) ℤ := LinearMap.toMatrix bO bO (Algebra.lmul ℤ O α)
    let Mβ : Matrix (Fin n) (Fin n) ℤ := LinearMap.toMatrix bO bO (Algebra.lmul ℤ O β)
    ((Matrix.det Mα : ℤ) : ZMod m) = ((Matrix.det Mβ : ℤ) : ZMod m) := by
  intro Mα Mβ
  have hO : α = β + (m : ℤ) • γ := by
    apply Subtype.ext
    change (α : K) = (β : K) + ((m : ℤ) • (γ : K))
    rw [zsmul_eq_mul, Int.cast_natCast]; exact heq
  have hmat : Mα.map (Int.castRingHom (ZMod m)) = Mβ.map (Int.castRingHom (ZMod m)) := by
    ext i j
    simp only [Matrix.map_apply, Int.coe_castRingHom, Mα, Mβ, hO, map_add, map_zsmul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Int.cast_add, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul, add_zero]
  have hdet : ((Int.castRingHom (ZMod m)).mapMatrix Mα).det =
      ((Int.castRingHom (ZMod m)).mapMatrix Mβ).det := congrArg Matrix.det hmat
  rw [← RingHom.map_det, ← RingHom.map_det] at hdet
  simpa using hdet

private lemma order_mul_inv_mem_of_norm {K : Type} [Field K] [NumberField K]
    (O : Subalgebra ℤ K) (hO_fin : Module.Finite ℤ O)
    (hO_full : ∀ x : K, ∃ d : ℕ, 0 < d ∧ (d : K) * x ∈ O)
    (α : O) (q : ℕ) (hq : q.Prime) (hnorm : Algebra.norm ℚ (α : K) = q) :
    (q : K) * (α : K)⁻¹ ∈ O := by
  obtain ⟨n, bO, bK, _, hbK⟩ := order_free_basis O hO_fin hO_full
  let M : Matrix (Fin n) (Fin n) ℤ := LinearMap.toMatrix bO bO (Algebra.lmul ℤ O α)
  have hdet_eq : Matrix.det M = (q : ℤ) := by
    have h1 := norm_eq_int_det bO bK hbK α
    rw [hnorm] at h1; exact_mod_cast h1.symm
  have hα_ne : (α : K) ≠ 0 := fun h0 => by
    rw [h0, Algebra.norm_zero] at hnorm; exact Nat.cast_ne_zero.mpr hq.ne_zero hnorm.symm
  let v1 : Fin n → ℤ := fun i => bO.repr 1 i
  let w : Fin n → ℤ := M.adjugate.mulVec v1
  let β : O := bO.repr.symm (Finsupp.equivFunOnFinite.symm w)
  have hrepr_β : (fun i => bO.repr β i) = w := by ext i; simp [β]
  have hmul_repr : M.mulVec (fun i => bO.repr β i) = (q : ℤ) • v1 := by
    rw [hrepr_β]; dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hdet_eq, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hmul_O : α * β = (q : O) := by
    apply bO.repr.injective; ext i
    have h1 := congrFun (LinearMap.toMatrix_mulVec_repr bO bO (Algebra.lmul ℤ O α) β) i
    change (M.mulVec (fun j => bO.repr β j)) i = bO.repr (α * β) i at h1
    rw [← h1, hmul_repr]
    have hqO : (q : O) = (q : ℤ) • (1 : O) := by simp
    rw [hqO, map_zsmul]; simp [v1]
  have hmul_K : (α : K) * (β : K) = (q : K) := by
    have := congrArg Subtype.val hmul_O; simpa using this
  have heq : (q : K) * (α : K)⁻¹ = (β : K) := by
    apply mul_left_cancel₀ hα_ne; rw [hmul_K]; field_simp [hα_ne]
  rw [heq]; exact β.2

private lemma clear_S_denom {K : Type} [Field K] [CharZero K]
    (O : Subalgebra ℤ K) (S : Set ℕ) (hS_prime : ∀ q ∈ S, Nat.Prime q)
    {x : K} (hx : x ∈ Algebra.adjoin ℤ ((O : Set K) ∪ (fun q : ℕ => (q : K)⁻¹) '' S)) :
    ∃ D : ℕ, 0 < D ∧ (∀ p : ℕ, p.Prime → p ∣ D → p ∈ S) ∧ (D : K) * x ∈ O := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hyO | ⟨q, hqS, rfl⟩
    · exact ⟨1, by decide, fun p hp hd => (hp.not_dvd_one hd).elim, by simpa using hyO⟩
    · have hq := hS_prime q hqS
      refine ⟨q, hq.pos, fun p hp hd => ?_, ?_⟩
      · rcases hq.eq_one_or_self_of_dvd p hd with h1 | hself
        · exact (hp.ne_one h1).elim
        · exact hself ▸ hqS
      · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq.ne_zero)]; exact O.one_mem
  | algebraMap r =>
    exact ⟨1, by decide, fun p hp hd => (hp.not_dvd_one hd).elim, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨D1, hD1, hS1, haO⟩ := ha
    obtain ⟨D2, hD2, hS2, hbO⟩ := hb
    refine ⟨D1 * D2, mul_pos hD1 hD2, fun p hp hd => (hp.dvd_mul.mp hd).elim (hS1 p hp) (hS2 p hp), ?_⟩
    rw [Nat.cast_mul, mul_add]
    have h1 : (D1 : K) * (D2 : K) * a = (D2 : K) * ((D1 : K) * a) := by ring
    have h2 : (D1 : K) * (D2 : K) * b = (D1 : K) * ((D2 : K) * b) := by ring
    rw [h1, h2]
    exact O.add_mem (O.mul_mem (O.natCast_mem D2) haO) (O.mul_mem (O.natCast_mem D1) hbO)
  | mul a b _ _ ha hb =>
    obtain ⟨D1, hD1, hS1, haO⟩ := ha
    obtain ⟨D2, hD2, hS2, hbO⟩ := hb
    refine ⟨D1 * D2, mul_pos hD1 hD2, fun p hp hd => (hp.dvd_mul.mp hd).elim (hS1 p hp) (hS2 p hp), ?_⟩
    rw [Nat.cast_mul]
    have h1 : (D1 : K) * (D2 : K) * (a * b) = ((D1 : K) * a) * ((D2 : K) * b) := by ring
    rw [h1]; exact O.mul_mem haO hbO

private lemma nat_pow_mod_of_prime_factors {b l : ℕ}
    (n : ℕ) (hn : 0 < n) (hf : ∀ p : ℕ, p.Prime → p ∣ n → ∃ x : ZMod b, x ^ l = p) :
    ∃ x : ZMod b, x ^ l = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨1, by simp⟩
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpd : p ∣ n := Nat.minFac_dvd n
      obtain ⟨x1, hx1⟩ := hf p hp hpd
      let m := n / p
      have hm_mul : p * m = n := Nat.mul_div_cancel' hpd
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hpd) hp.pos
      have hm_lt : m < n := Nat.div_lt_self hn hp.one_lt
      obtain ⟨x2, hx2⟩ := ih m hm_lt hm_pos (fun q hq hqm => hf q hq (dvd_trans hqm ⟨p, by rw [mul_comm, hm_mul]⟩))
      refine ⟨x1 * x2, ?_⟩
      rw [mul_pow, hx1, hx2, ← Nat.cast_mul, hm_mul]

private lemma int_pow_mod_of_dvd_S {b l : ℕ} (hl_odd : Odd l)
    (n : ℤ) (hn : n ≠ 0) (hf : ∀ p : ℕ, p.Prime → p ∣ n.natAbs → ∃ x : ZMod b, x ^ l = p) :
    ∃ x : ZMod b, x ^ l = n := by
  obtain ⟨x, hx⟩ := nat_pow_mod_of_prime_factors n.natAbs (Int.natAbs_pos.mpr hn) hf
  rcases Int.natAbs_eq n with hpos | hneg
  · refine ⟨x, ?_⟩; rw [hx, ← Int.cast_natCast, ← hpos]
  · refine ⟨-x, ?_⟩
    rw [hl_odd.neg_pow, hx]
    have h1 : (n : ZMod b) = -(n.natAbs : ZMod b) := by
      have := congrArg (Int.castRingHom (ZMod b)) hneg; simpa using this
    rw [h1]

private lemma obstruction_mod_prime {K : Type} [Field K] [NumberField K]
    (O : Subalgebra ℤ K) (hO_fin : Module.Finite ℤ O)
    (hO_full : ∀ x : K, ∃ d : ℕ, 0 < d ∧ (d : K) * x ∈ O)
    (S : Set ℕ) (hS_prime : ∀ q ∈ S, Nat.Prime q)
    (p r m : ℕ) (hp : p.Prime) (hr : r.Prime) (hr_odd : Odd r)
    (hp_mod : HMod.hMod p r = 1) (hp_notS : p ∉ S)
    (hp_no2 : ¬ ∃ t : ZMod p, t ^ r = 2)
    (hp_pow : ∀ q ∈ S, ∃ t : ZMod p, t ^ r = q)
    (hp_dvd : p ∣ m)
    {x y : K}
    (hx : x ∈ Algebra.adjoin ℤ ((O : Set K) ∪ (fun q : ℕ => (q : K)⁻¹) '' S))
    (hy : y ∈ Algebra.adjoin ℤ ((O : Set K) ∪ (fun q : ℕ => (q : K)⁻¹) '' S))
    (hsol : (2 + (m : K) * x) * y = 1) :
    r ∣ Module.finrank ℚ K := by
  obtain ⟨D1, hD1_pos, hD1_S, hxO1⟩ := clear_S_denom O S hS_prime hx
  obtain ⟨D2, hD2_pos, hD2_S, hyO2⟩ := clear_S_denom O S hS_prime hy
  let D : ℕ := D1 * D2
  have hD_pos : 0 < D := mul_pos hD1_pos hD2_pos
  have hD_S : ∀ q : ℕ, q.Prime → q ∣ D → q ∈ S := fun q hq hd =>
    (hq.dvd_mul.mp hd).elim (hD1_S q hq) (hD2_S q hq)
  have hx'O : (D : K) * x ∈ O := by
    have : (D : K) * x = (D2 : K) * ((D1 : K) * x) := by dsimp [D]; rw [Nat.cast_mul]; ring
    rw [this]; exact O.mul_mem (O.natCast_mem D2) hxO1
  have hy'O : (D : K) * y ∈ O := by
    have : (D : K) * y = (D1 : K) * ((D2 : K) * y) := by dsimp [D]; rw [Nat.cast_mul]; ring
    rw [this]; exact O.mul_mem (O.natCast_mem D1) hyO2
  let x' : O := ⟨(D : K) * x, hx'O⟩
  let y' : O := ⟨(D : K) * y, hy'O⟩
  let uO : O := ⟨((2 * D : ℕ) : K) + (m : K) * (x' : K),
    O.add_mem (O.natCast_mem (2 * D)) (O.mul_mem (O.natCast_mem m) x'.2)⟩
  have huy : (uO : K) * (y' : K) = ((D ^ 2 : ℕ) : K) := by
    change (((2 * D : ℕ) : K) + (m : K) * ((D : K) * x)) * ((D : K) * y) = ((D ^ 2 : ℕ) : K)
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    calc ((2 : K) * (D : K) + (m : K) * ((D : K) * x)) * ((D : K) * y)
        = (D : K) ^ 2 * ((2 + (m : K) * x) * y) := by ring
      _ = (D : K) ^ 2 := by rw [hsol, mul_one]
  obtain ⟨d, bO, bK, hd_eq, hbK⟩ := order_free_basis O hO_fin hO_full
  rw [← hd_eq]
  let Mu := LinearMap.toMatrix bO bO (Algebra.lmul ℤ O uO)
  let My := LinearMap.toMatrix bO bO (Algebra.lmul ℤ O y')
  have hnu : Algebra.norm ℚ (uO : K) = ((Matrix.det Mu : ℤ) : ℚ) := norm_eq_int_det bO bK hbK uO
  have hny : Algebra.norm ℚ (y' : K) = ((Matrix.det My : ℤ) : ℚ) := norm_eq_int_det bO bK hbK y'
  have hnorm_D2 : Algebra.norm ℚ (((D ^ 2 : ℕ) : K)) = ((D : ℚ) ^ 2) ^ d := by
    rw [show (((D ^ 2 : ℕ) : K)) = algebraMap ℚ K ((D : ℚ) ^ 2) by simp,
      Algebra.norm_algebraMap, ← hd_eq]
  have hprodZ : Matrix.det Mu * Matrix.det My = (D : ℤ) ^ (2 * d) := by
    have hQ : ((Matrix.det Mu : ℤ) : ℚ) * ((Matrix.det My : ℤ) : ℚ) = ((D : ℚ) ^ (2 * d)) := by
      rw [← hnu, ← hny, ← map_mul, huy, hnorm_D2, ← pow_mul]
    exact_mod_cast hQ
  have hnu_dvd : Matrix.det Mu ∣ (D : ℤ) ^ (2 * d) := ⟨Matrix.det My, hprodZ.symm⟩
  have hnu_ne : Matrix.det Mu ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hprodZ
    exact pow_ne_zero (2 * d) (Int.natCast_ne_zero.mpr hD_pos.ne') hprodZ.symm
  have hnu_S : ∀ q : ℕ, q.Prime → q ∣ (Matrix.det Mu).natAbs → q ∈ S := by
    intro q hq hqd
    have hqZ : (q : ℤ) ∣ Matrix.det Mu := Int.natCast_dvd.mpr hqd
    have hqD : q ∣ D ^ (2 * d) := Int.natCast_dvd_natCast.mp (dvd_trans hqZ (by simpa using hnu_dvd))
    exact hD_S q hq (hq.dvd_of_dvd_pow hqD)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m', hm'⟩ := hp_dvd
  let βO : O := ⟨((2 * D : ℕ) : K), O.natCast_mem (2 * D)⟩
  let γO : O := ⟨(m' : K) * (x' : K), O.mul_mem (O.natCast_mem m') x'.2⟩
  have hu_split : (uO : K) = (βO : K) + (p : K) * (γO : K) := by
    change ((2 * D : ℕ) : K) + (m : K) * (x' : K) = ((2 * D : ℕ) : K) + (p : K) * ((m' : K) * (x' : K))
    rw [hm']; push_cast; ring
  have hcong := order_norm_congr bO p uO βO γO hu_split
  dsimp only at hcong
  have hdet_β : Matrix.det (LinearMap.toMatrix bO bO (Algebra.lmul ℤ O βO)) = ((2 * D : ℕ) : ℤ) ^ d := by
    have h1 := norm_eq_int_det bO bK hbK βO
    have h2 : Algebra.norm ℚ (βO : K) = ((2 * D : ℕ) : ℚ) ^ d := by
      rw [show (βO : K) = algebraMap ℚ K ((2 * D : ℕ) : ℚ) by simp [βO],
        Algebra.norm_algebraMap, ← hd_eq]
    rw [h2] at h1; exact_mod_cast h1.symm
  rw [hdet_β] at hcong
  obtain ⟨r1, hr1⟩ := int_pow_mod_of_dvd_S (b := p) hr_odd (Matrix.det Mu) hnu_ne
    (fun q hq hqd => hp_pow q (hnu_S q hq hqd))
  obtain ⟨r2, hr2⟩ := nat_pow_mod_of_prime_factors (b := p) (l := r) D hD_pos
    (fun q hq hqd => hp_pow q (hD_S q hq hqd))
  have hD_ne0 : (D : ZMod p) ≠ 0 := fun h0 =>
    hp_notS (hD_S p hp ((ZMod.natCast_eq_zero_iff D p).mp h0))
  have h2d_pow : ∃ t : ZMod p, t ^ r = (2 : ZMod p) ^ d := by
    refine ⟨r1 * (r2 ^ d)⁻¹, ?_⟩
    rw [mul_pow, inv_pow, ← pow_mul, mul_comm d r, pow_mul, hr1, hr2, hcong]
    push_cast
    rw [mul_pow, mul_inv_cancel_right₀ (pow_ne_zero d hD_ne0)]
  obtain ⟨t, ht⟩ := h2d_pow
  by_contra hndvd
  have hcop : r.Coprime d := (hr.coprime_iff_not_dvd).mpr hndvd
  have hr_gt2 : 2 < r := by
    have := hr.two_le; obtain ⟨k, hk⟩ := hr_odd; omega
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    rcases Nat.prime_two.eq_one_or_self_of_dvd p h2dvd with h1 | h2
    · exact hp.ne_one h1
    · rw [h2, Nat.mod_eq_of_lt hr_gt2] at hp_mod; omega
  have hbez : (1 : ℤ) = (r : ℤ) * Nat.gcdA r d + (d : ℤ) * Nat.gcdB r d := by
    have h := Nat.gcd_eq_gcd_ab r d; rw [hcop.gcd_eq_one] at h; exact_mod_cast h
  apply hp_no2
  refine ⟨(2 : ZMod p) ^ Nat.gcdA r d * t ^ Nat.gcdB r d, ?_⟩
  rw [mul_pow, ← zpow_natCast ((2 : ZMod p) ^ _), ← zpow_natCast (t ^ _),
    ← zpow_mul, ← zpow_mul, mul_comm (Nat.gcdA r d), mul_comm (Nat.gcdB r d),
    zpow_mul t (r : ℤ) (Nat.gcdB r d), zpow_natCast t r, ht,
    ← zpow_natCast (2 : ZMod p) d, ← zpow_mul,
    ← zpow_add₀ h2_ne0, ← hbez, zpow_one]

private lemma binary_sol_iff {K : Type} [Field K] [NumberField K]
    (O : Subalgebra ℤ K) (hO_fin : Module.Finite ℤ O)
    (hO_full : ∀ x : K, ∃ d : ℕ, 0 < d ∧ (d : K) * x ∈ O)
    (b : ℕ → ℕ) (S : Set ℕ) (W : ℕ → Prop)
    (hb_prop : ∀ i, Nat.Prime (b i) ∧ HMod.hMod (b i) (Nat.nth Nat.Prime (i + 1)) = 1 ∧
      b i ∉ S ∧ ¬ ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = 2)
    (hS_prop : ∀ q ∈ S, Nat.Prime q ∧ Odd q ∧
      ∀ i, ¬ W i → ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = q)
    (hsupply : ∀ (m : ℕ), 0 < m → ∀ a : K, a ∈ O → (∃ u ∈ O, ∃ z ∈ O, a * u = 1 + m * z) →
      (∀ i, ¬ W i → b i ∣ m → ∃ v : ℤ, Algebra.norm ℚ a = v ∧ ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = v) →
      Set.Infinite {q : ℕ | q ∈ S ∧ ∃ z ∈ O, Algebra.norm ℚ (a + m * z) = q})
    {m : ℕ} (hm : 0 < m) :
    let L := Algebra.adjoin ℤ ((O : Set K) ∪ (fun q : ℕ => (q : K)⁻¹) '' S)
    (∃ x ∈ L, ∃ y ∈ L, (2 + (m : K) * x) * y = 1) ↔
      Odd m ∧ ∀ i, b i ∣ m → W i ∨ Nat.nth Nat.Prime (i + 1) ∣ Module.finrank ℚ K := by
  intro L
  constructor
  · rintro ⟨x, hx, y, hy, hsol⟩
    constructor
    · by_contra hnotOdd
      have h2m : 2 ∣ m := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnotOdd)
      obtain ⟨D1, hD1_pos, hD1_S, hxO1⟩ := clear_S_denom O S (fun q hq => (hS_prop q hq).1) hx
      obtain ⟨D2, hD2_pos, hD2_S, hyO2⟩ := clear_S_denom O S (fun q hq => (hS_prop q hq).1) hy
      let D : ℕ := D1 * D2
      have hD_pos : 0 < D := mul_pos hD1_pos hD2_pos
      have hD_S : ∀ q : ℕ, q.Prime → q ∣ D → q ∈ S := fun q hq hd =>
        (hq.dvd_mul.mp hd).elim (hD1_S q hq) (hD2_S q hq)
      have hx'O : (D : K) * x ∈ O := by
        have : (D : K) * x = (D2 : K) * ((D1 : K) * x) := by dsimp [D]; rw [Nat.cast_mul]; ring
        rw [this]; exact O.mul_mem (O.natCast_mem D2) hxO1
      have hy'O : (D : K) * y ∈ O := by
        have : (D : K) * y = (D1 : K) * ((D2 : K) * y) := by dsimp [D]; rw [Nat.cast_mul]; ring
        rw [this]; exact O.mul_mem (O.natCast_mem D1) hyO2
      obtain ⟨m', rfl⟩ := h2m
      let x' : O := ⟨(D : K) * x, hx'O⟩
      let y' : O := ⟨(D : K) * y, hy'O⟩
      let vO : O := ⟨(D : K) + (m' : K) * (x' : K),
        O.add_mem (O.natCast_mem D) (O.mul_mem (O.natCast_mem m') x'.2)⟩
      have hvy : (2 : K) * (vO : K) * (y' : K) = ((D ^ 2 : ℕ) : K) := by
        change (2 : K) * ((D : K) + (m' : K) * ((D : K) * x)) * ((D : K) * y) = ((D ^ 2 : ℕ) : K)
        rw [Nat.cast_pow]
        calc (2 : K) * ((D : K) + (m' : K) * ((D : K) * x)) * ((D : K) * y)
            = (D : K) ^ 2 * ((2 + ((2 * m' : ℕ) : K) * x) * y) := by push_cast; ring
          _ = (D : K) ^ 2 := by rw [hsol, mul_one]
      obtain ⟨d, bO, bK, hd_eq, hbK⟩ := order_free_basis O hO_fin hO_full
      have hd_pos : 0 < d := by rw [hd_eq]; exact Module.finrank_pos
      let Mv := LinearMap.toMatrix bO bO (Algebra.lmul ℤ O vO)
      let My := LinearMap.toMatrix bO bO (Algebra.lmul ℤ O y')
      have hnv := norm_eq_int_det bO bK hbK vO
      have hny := norm_eq_int_det bO bK hbK y'
      have hprodZ : (2 : ℤ) ^ d * Matrix.det Mv * Matrix.det My = (D : ℤ) ^ (2 * d) := by
        have hQ : (2 : ℚ) ^ d * ((Matrix.det Mv : ℤ) : ℚ) * ((Matrix.det My : ℤ) : ℚ) = (D : ℚ) ^ (2 * d) := by
          rw [← hnv, ← hny, show (2 : ℚ) ^ d = Algebra.norm ℚ (2 : K) by
            rw [show (2 : K) = algebraMap ℚ K 2 by simp, Algebra.norm_algebraMap, ← hd_eq],
            ← map_mul, ← map_mul, hvy, show (((D ^ 2 : ℕ) : K)) = algebraMap ℚ K ((D : ℚ) ^ 2) by simp,
            Algebra.norm_algebraMap, ← hd_eq, ← pow_mul]
        exact_mod_cast hQ
      have h2D : 2 ∣ D ^ (2 * d) := Int.natCast_dvd_natCast.mp
        (dvd_trans (dvd_pow_self (2 : ℤ) hd_pos.ne')
          ⟨Matrix.det Mv * Matrix.det My, by push_cast; linarith⟩)
      have h2S : 2 ∈ S := hD_S 2 Nat.prime_two (Nat.prime_two.dvd_of_dvd_pow h2D)
      exact (Nat.not_even_iff_odd.mpr (hS_prop 2 h2S).2.1) even_two
    · intro i hbi_dvd
      by_cases hWi : W i
      · exact Or.inl hWi
      · right
        let r := Nat.nth Nat.Prime (i + 1)
        have hr : r.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i + 1)
        have hr_gt2 : 2 < r := by
          rw [← Nat.nth_prime_zero_eq_two]
          exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.succ_pos i)
        have hr_odd : Odd r := hr.odd_of_ne_two (by omega)
        exact obstruction_mod_prime O hO_fin hO_full S (fun q hq => (hS_prop q hq).1)
          (b i) r m (hb_prop i).1 hr hr_odd (hb_prop i).2.1 (hb_prop i).2.2.1 (hb_prop i).2.2.2
          (fun q hq => (hS_prop q hq).2.2 i hWi) hbi_dvd hx hy hsol
  · rintro ⟨hm_odd, hcond⟩
    have h2_cop : ∃ u ∈ O, ∃ z ∈ O, (2 : K) * u = 1 + (m : K) * z := by
      obtain ⟨k, hk⟩ := hm_odd
      refine ⟨((k + 1 : ℕ) : K), O.natCast_mem _, 1, O.one_mem, ?_⟩
      have hN : 2 * (k + 1) = 1 + m := by omega
      have hK : (2 : K) * ((k + 1 : ℕ) : K) = 1 + (m : K) := by exact_mod_cast hN
      rw [mul_one]; exact hK
    have hres : ∀ i, ¬ W i → b i ∣ m →
        ∃ v : ℤ, Algebra.norm ℚ (2 : K) = v ∧ ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = v := by
      intro i hWi hbi_m
      obtain ⟨k, hk⟩ := (hcond i hbi_m).resolve_left hWi
      refine ⟨(2 : ℤ) ^ Module.finrank ℚ K, ?_, ((2 ^ k : ℕ) : ZMod (b i)), ?_⟩
      · rw [show (2 : K) = algebraMap ℚ K 2 by simp, Algebra.norm_algebraMap]; push_cast; rfl
      · rw [hk, ← Nat.cast_pow, ← pow_mul, mul_comm k _]; push_cast; rfl
    have hinf := hsupply m hm 2 (O.natCast_mem 2) h2_cop hres
    obtain ⟨q, hqS, z, hzO, hnorm⟩ := hinf.nonempty
    have hq_prime : q.Prime := (hS_prop q hqS).1
    let α : O := ⟨2 + (m : K) * z, O.add_mem (O.natCast_mem 2) (O.mul_mem (O.natCast_mem m) hzO)⟩
    have hα_ne : (α : K) ≠ 0 := fun h0 => by
      have h1 : Algebra.norm ℚ (α : K) = q := hnorm
      rw [h0, Algebra.norm_zero] at h1; exact Nat.cast_ne_zero.mpr hq_prime.ne_zero h1.symm
    have hqyO := order_mul_inv_mem_of_norm O hO_fin hO_full α q hq_prime hnorm
    have hO_sub_L : (O : Set K) ⊆ (L : Set K) := fun a ha => Algebra.subset_adjoin (Or.inl ha)
    have hq_inv_L : (q : K)⁻¹ ∈ L := Algebra.subset_adjoin (Or.inr ⟨q, hqS, rfl⟩)
    have hq0 : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
    have hyL : (α : K)⁻¹ ∈ L := by
      have hy_eq : (α : K)⁻¹ = (q : K)⁻¹ * ((q : K) * (α : K)⁻¹) := by
        rw [← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
      rw [hy_eq]; exact L.mul_mem hq_inv_L (hO_sub_L hqyO)
    exact ⟨z, hO_sub_L hzO, (α : K)⁻¹, hyL, mul_inv_cancel₀ hα_ne⟩

private def U0 (p : ℕ) : Prop :=
  ((Denumerable.ofNat Nat.Partrec.Code (Nat.unpair p).1).eval (Nat.unpair p).2).Dom

private def W0 (i : ℕ) : Prop := U0 (Nat.unpair i).1

private lemma partrec_W0 : Partrec (fun i : ℕ => Part.assert (W0 i) fun _ => Part.some ()) := by
  have hc : Computable (fun i : ℕ => Denumerable.ofNat Nat.Partrec.Code (Nat.unpair (Nat.unpair i).1).1) :=
    (Primrec.ofNat Nat.Partrec.Code).to_comp.comp
      ((Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).to_comp)
  have hx : Computable (fun i : ℕ => (Nat.unpair (Nat.unpair i).1).2) :=
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).to_comp
  have hev : Partrec (fun i : ℕ => (Denumerable.ofNat Nat.Partrec.Code (Nat.unpair (Nat.unpair i).1).1).eval
      (Nat.unpair (Nat.unpair i).1).2) :=
    Nat.Partrec.Code.eval_part.comp hc hx
  have hmap : Partrec (fun i : ℕ => ((Denumerable.ofNat Nat.Partrec.Code (Nat.unpair (Nat.unpair i).1).1).eval
      (Nat.unpair (Nat.unpair i).1).2).map fun _ => ()) :=
    hev.map (Computable.const ()).to₂
  refine hmap.of_eq fun i => ?_
  ext u
  simp only [Part.mem_map_iff, Part.mem_assert_iff, Part.mem_some_iff, exists_prop, and_true, W0, U0]
  exact Part.dom_iff_mem.symm

private lemma rePred_W0 : REPred W0 := partrec_W0

private lemma infinite_not_W0 : Set.Infinite {i | ¬ W0 i} := by
  obtain ⟨c0, hc0_eq⟩ := Nat.Partrec.Code.exists_code.mp Nat.Partrec.none
  have hc0 : ¬ (c0.eval 0).Dom := by rw [hc0_eq]; exact Part.not_none_dom
  let e0 : ℕ := Nat.pair (Encodable.encode c0) 0
  have hf_inj : Function.Injective (fun k : ℕ => Nat.pair e0 k) := fun k1 k2 h => by
    have := congrArg (fun x => (Nat.unpair x).2) h
    simpa only [Nat.unpair_pair] using this
  refine Set.infinite_of_injective_forall_mem hf_inj fun k => ?_
  show ¬ W0 (Nat.pair e0 k)
  simp only [W0, U0, e0, Nat.unpair_pair, Denumerable.ofNat_encode]
  exact hc0

private lemma exists_manyOne_U0 {V : ℕ → Prop} (hV : REPred V) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ x, V x ↔ U0 (f x) := by
  have hpart : Partrec (fun x : ℕ => (Part.assert (V x) fun _ => Part.some ()).map fun _ => (0 : ℕ)) :=
    hV.map (Computable.const (0 : ℕ)).to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hpart)
  have hpair_comp : Computable (fun x : ℕ => Nat.pair (Encodable.encode c) x) :=
    ((Primrec.encode (α := ℕ × ℕ)).to_comp.comp
      (Computable.pair (Computable.const (Encodable.encode c)) Computable.id)).of_eq fun _ => rfl
  refine ⟨fun x => Nat.pair (Encodable.encode c) x, hpair_comp, fun x => ?_⟩
  simp only [U0, Nat.unpair_pair, Denumerable.ofNat_encode, hc,
    Part.dom_iff_mem, Part.mem_map_iff, Part.mem_assert_iff, Part.mem_some_iff]
  exact ⟨fun h => ⟨0, (), ⟨h, trivial⟩, rfl⟩, fun ⟨_, _, ⟨h, _⟩, _⟩ => h⟩

private lemma arity_sol_iff {K : Type} [Field K] (L : Subalgebra ℤ K) (m n : ℕ) :
    let Q := fun z : Fin (n + 1) → K =>
      if n = 0 then z 0 else z 0 * z (Fin.ofNat (n + 1) 1) + ∑ i : Fin (n + 1), if i.val ≥ 2 then z i ^ 2 else 0
    (∃ (z : Fin (n + 1) → K) (y : K), (∀ i, z i ∈ L) ∧ y ∈ L ∧ (2 + (m : K) * Q z) * y = 1) ↔
      (∃ x ∈ L, ∃ y ∈ L, (2 + (m : K) * x) * y = 1) := by
  intro Q
  constructor
  · rintro ⟨z, y, hzL, hyL, hsol⟩
    have hQzL : Q z ∈ L := by
      dsimp only [Q]; split_ifs
      · exact hzL 0
      · refine L.add_mem (L.mul_mem (hzL 0) (hzL _)) (L.sum_mem fun i _ => ?_)
        split_ifs
        · exact L.pow_mem (hzL i) 2
        · exact L.zero_mem
    exact ⟨Q z, hQzL, y, hyL, hsol⟩
  · rintro ⟨x, hxL, y, hyL, hsol⟩
    let z : Fin (n + 1) → K := fun i => if i.val = 0 then x else if i.val = 1 then 1 else 0
    have hzL : ∀ i, z i ∈ L := fun i => by
      dsimp only [z]; split_ifs
      · exact hxL
      · exact L.one_mem
      · exact L.zero_mem
    have hQz : Q z = x := by
      dsimp only [Q]
      by_cases hn0 : n = 0
      · simp [hn0, z]
      · simp only [hn0, ↓reduceIte]
        have hz0 : z 0 = x := by simp [z]
        have h1val : (Fin.ofNat (n + 1) 1).val = 1 := by
          simp [Fin.ofNat, Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
        have hz1 : z (Fin.ofNat (n + 1) 1) = 1 := by dsimp only [z]; rw [h1val]; simp
        have hsum0 : (∑ i : Fin (n + 1), if i.val ≥ 2 then z i ^ 2 else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          split_ifs with hi2
          · have hzi : z i = 0 := by
              dsimp only [z]; simp [show i.val ≠ 0 by omega, show i.val ≠ 1 by omega]
            rw [hzi]; simp
          · rfl
        rw [hz0, hz1, mul_one, hsum0, add_zero]
    exact ⟨z, y, hzL, hyL, hQz.symm ▸ hsol⟩

private lemma primrec_isPrime : PrimrecPred Nat.Prime := by
  have h : ∀ n : ℕ, Nat.Prime n ↔ 2 ≤ n ∧ ∀ d ∈ List.range n, 2 ≤ d → HMod.hMod n d ≠ 0 := by
    intro n; constructor
    · intro hp; refine ⟨hp.two_le, fun d hd hd2 h0 => ?_⟩
      have hdlt : d < n := List.mem_range.mp hd
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h1 | hself <;> omega
    · rintro ⟨hn2, hnd⟩
      rw [Nat.prime_def_lt]
      refine ⟨hn2, fun d hdlt hdvd => ?_⟩
      by_contra h1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      exact hnd d (List.mem_range.mpr hdlt) (by omega) (Nat.mod_eq_zero_of_dvd hdvd)
  have hrange : Primrec List.range := by
    have hstep : Primrec₂ (fun (_ : Unit) (p : ℕ × List ℕ) => p.2 ++ [p.1]) :=
      Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))
    exact ((Primrec.nat_rec (Primrec.const ([] : List ℕ)) hstep).comp (Primrec.const ()) Primrec.id).of_eq fun n => by
      induction n with
      | zero => rfl
      | succ k ih => rw [List.range_succ, ← ih]; rfl
  have hbody : Primrec (fun p : ℕ × ℕ => decide (¬ (2 ≤ p.2) ∨ HMod.hMod p.1 p.2 ≠ 0)) :=
    ((Primrec.nat_le.comp (Primrec.const 2) Primrec.snd).not.or
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst Primrec.snd) (Primrec.const 0)).not).decide
  have hall : Primrec (fun n : ℕ => (List.range n).foldr (fun d acc => decide (¬ (2 ≤ d) ∨ HMod.hMod n d ≠ 0) && acc) true) :=
    Primrec.list_foldr hrange (Primrec.const true)
      (Primrec.and.comp (hbody.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp Primrec.snd)).to₂
  have hpred : PrimrecPred (fun n : ℕ => 2 ≤ n ∧ (List.range n).foldr (fun d acc => decide (¬ (2 ≤ d) ∨ HMod.hMod n d ≠ 0) && acc) true = true) :=
    (Primrec.nat_le.comp (Primrec.const 2) Primrec.id).and (Primrec.eq.comp hall (Primrec.const true))
  have hfold : ∀ (L : List ℕ) (f : ℕ → Bool), L.foldr (fun d acc => f d && acc) true = true ↔ ∀ d ∈ L, f d = true := by
    intro L f; induction L with
    | nil => simp
    | cons a t ih => simp [List.foldr_cons, ih]
  have heq : Nat.Prime = fun n => 2 ≤ n ∧ (List.range n).foldr (fun d acc => decide (¬ (2 ≤ d) ∨ HMod.hMod n d ≠ 0) && acc) true = true := by
    funext n; apply propext; rw [h n, hfold]
    constructor
    · rintro ⟨hn2, hnd⟩; refine ⟨hn2, fun d hd => ?_⟩
      simp only [decide_eq_true_eq]
      by_cases hd2 : 2 ≤ d
      · exact Or.inr (hnd d hd hd2)
      · exact Or.inl hd2
    · rintro ⟨hn2, hnd⟩; refine ⟨hn2, fun d hd hd2 => ?_⟩
      have := hnd d hd; simp only [decide_eq_true_eq] at this
      exact this.resolve_left (not_not.mpr hd2)
  exact heq ▸ hpred

private lemma rePred_prime_criterion {b : ℕ → ℕ} (hb_comp : Computable b) (hb_mono : StrictMono b)
    (d : ℕ) (hd_pos : 0 < d) :
    let l := fun i : ℕ => Nat.nth Nat.Prime (i + 1)
    REPred (fun m : ℕ => Nat.Prime m ∧ Odd m ∧ ∀ i, b i = m → W0 i ∨ l i ∣ d) := by
  intro l
  have hl_ge : ∀ i, i + 2 ≤ l i := fun i => by
    have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have h0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
    have hstep : ∀ k, k + 2 ≤ Nat.nth Nat.Prime (k + 1) := by
      intro k; induction k with
      | zero =>
        have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime 1 := hmono (by decide : 0 < 1)
        change 2 ≤ Nat.nth Nat.Prime 1; omega
      | succ j ih =>
        have hlt : Nat.nth Nat.Prime (j + 1) < Nat.nth Nat.Prime (j + 2) := hmono (by omega)
        change j + 1 + 2 ≤ Nat.nth Nat.Prime (j + 2); omega
    exact hstep i
  let divSet : List ℕ := (List.range d).filter (fun i => decide (l i ∣ d))
  have hdivSet_iff : ∀ i : ℕ, i ∈ divSet ↔ l i ∣ d := fun i => by
    simp only [divSet, List.mem_filter, List.mem_range, decide_eq_true_eq, and_iff_right_iff_imp]
    intro hdvd; have hle := Nat.le_of_dvd hd_pos hdvd; have := hl_ge i; omega
  let findBRec : ℕ → ℕ → Option ℕ := fun m k =>
    Nat.rec (motive := fun _ => Option ℕ) none
      (fun i acc => match acc with | some j => some j | none => if b i = m then some i else none) k
  let findBIdx : ℕ → Option ℕ := fun m => findBRec m (m + 1)
  have hfindBIdx_comp : Computable findBIdx := by
    have hstep : Computable₂ (fun (m : ℕ) (p : ℕ × Option ℕ) =>
        match p.2 with
        | some j => some j
        | none => if b p.1 = m then some p.1 else none) := by
      have heq_b : ComputablePred (fun q : ℕ × (ℕ × Option ℕ) => b q.2.1 = q.1) :=
        ⟨fun _ => inferInstance,
          ((PrimrecRel.decide Primrec.eq).to_comp.comp
            (hb_comp.comp (Computable.fst.comp Computable.snd)) Computable.fst).of_eq fun _ => rfl⟩
      have hnone : Computable (fun q : ℕ × (ℕ × Option ℕ) => if b q.2.1 = q.1 then some q.2.1 else none) := by
        have hcond : Primrec (fun t : Bool × Option ℕ × Option ℕ => if t.1 = true then t.2.1 else t.2.2) :=
          Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
            (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
        exact (hcond.to_comp.comp (Computable.pair heq_b.decide
          (Computable.pair (Primrec.option_some.to_comp.comp (Computable.fst.comp Computable.snd))
            (Computable.const none)))).of_eq fun q => by by_cases h : b q.2.1 = q.1 <;> simp [h]
      exact (Computable.option_casesOn (Computable.snd.comp Computable.snd) hnone
        (Primrec.option_some.to_comp.comp Computable.snd).to₂).of_eq fun q => by cases h : q.2.2 <;> simp [h]
    exact Computable.nat_rec Computable.succ (Computable.const none) hstep
  have hfindBIdx_spec : ∀ m, (∀ i, findBIdx m = some i → b i = m) ∧ (findBIdx m = none → ∀ i, b i ≠ m) := by
    intro m
    have haux : ∀ k, (∀ i, findBRec m k = some i → i < k ∧ b i = m) ∧
        (findBRec m k = none → ∀ i < k, b i ≠ m) := by
      intro k; induction k with
      | zero => simp [findBRec]
      | succ k ih =>
        have hrec : findBRec m (k + 1) =
            match findBRec m k with
            | some j => some j
            | none => if b k = m then some k else none := rfl
        rw [hrec]
        cases h : findBRec m k with
        | some j =>
          obtain ⟨hjk, hbj⟩ := ih.1 j h
          refine ⟨fun i hi => ?_, fun h0 => by simp at h0⟩
          have hij : j = i := Option.some.inj hi; subst hij; exact ⟨Nat.lt_succ_of_lt hjk, hbj⟩
        | none =>
          have hprev := ih.2 h
          by_cases hbk : b k = m
          · simp only [hbk, ↓reduceIte]
            refine ⟨fun i hi => ?_, fun h0 => by simp at h0⟩
            have hik : k = i := Option.some.inj hi; subst hik; exact ⟨Nat.lt_succ_self k, hbk⟩
          · simp only [hbk, ↓reduceIte]
            refine ⟨fun i hi => by simp at hi, fun _ i hi => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact hprev i hlt
            · exact hbk
    refine ⟨fun i hi => (haux (m + 1)).1 i hi |>.2, fun hnone i hbi => ?_⟩
    have hi_le : i ≤ m := by rw [← hbi]; exact hb_mono.id_le i
    exact (haux (m + 1)).2 hnone i (Nat.lt_succ_of_le hi_le) hbi
  have hodd_prim : PrimrecPred (Odd : ℕ → Prop) := by
    have h : Odd = fun n => HMod.hMod n 2 = 1 := by funext n; apply propext; rw [Nat.odd_iff]
    rw [h]; exact Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 1)
  have hpo : ComputablePred (fun m : ℕ => Nat.Prime m ∧ Odd m) :=
    ⟨fun _ => inferInstance, (primrec_isPrime.and hodd_prim).decide.to_comp⟩
  have hmem_div : ComputablePred (fun i : ℕ => i ∈ divSet) :=
    ⟨fun _ => inferInstance,
      (Primrec.list_foldr (Primrec.const divSet) (Primrec.const false)
        (Primrec.or.comp (Primrec.eq.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).decide
          (Primrec.snd.comp Primrec.snd)).to₂).to_comp.of_eq fun i => by
            change (divSet.foldr (fun a acc => decide (i = a) || acc) false) = decide (i ∈ divSet)
            have hgen : ∀ L : List ℕ, L.foldr (fun a acc => decide (i = a) || acc) false = decide (i ∈ L) := by
              intro L; induction L with
              | nil => rfl
              | cons a t ih =>
                simp only [List.foldr_cons, ih, List.mem_cons]
                by_cases h1 : i = a <;> by_cases h2 : i ∈ t <;> simp
            exact hgen divSet⟩
  let F : ℕ →. Unit := fun m =>
    if Nat.Prime m ∧ Odd m then
      match findBIdx m with
      | none => Part.some ()
      | some i => if i ∈ divSet then Part.some () else Part.assert (W0 i) fun _ => Part.some ()
    else Part.none
  have hF_part : Partrec F := by
    have hisSome : Computable (fun m => (findBIdx m).isSome) :=
      Primrec.option_isSome.to_comp.comp hfindBIdx_comp
    have hgetD : Computable (fun m => (findBIdx m).getD 0) :=
      (Primrec.option_getD.comp Primrec.id (Primrec.const 0)).to_comp.comp hfindBIdx_comp
    have hsome_m : Partrec (fun m : ℕ =>
        if (findBIdx m).getD 0 ∈ divSet then Part.some ()
        else Part.assert (W0 ((findBIdx m).getD 0)) fun _ => Part.some ()) :=
      (Partrec.cond (hmem_div.decide.comp hgetD) (Computable.const ()).partrec
        (partrec_W0.comp hgetD)).of_eq fun m => by by_cases h : (findBIdx m).getD 0 ∈ divSet <;> simp [h]
    have hinner : Partrec (fun m : ℕ => match findBIdx m with
        | none => Part.some ()
        | some i => if i ∈ divSet then Part.some () else Part.assert (W0 i) fun _ => Part.some ()) :=
      (Partrec.cond hisSome hsome_m (Computable.const ()).partrec).of_eq fun m => by
        cases findBIdx m <;> simp
    exact (Partrec.cond hpo.decide hinner Partrec.none).of_eq fun m => by
      dsimp only [F]; by_cases h : Nat.Prime m ∧ Odd m <;> simp [h]
  refine hF_part.of_eq fun m => ?_
  ext u
  simp only [Part.mem_assert_iff, Part.mem_some_iff, exists_prop, and_true]
  dsimp only [F]
  by_cases hpm : Nat.Prime m ∧ Odd m
  · simp only [hpm, ↓reduceIte, true_and]
    cases hf : findBIdx m with
    | none =>
      simp only [Part.mem_some_iff, true_iff]
      intro i hbi; exact ((hfindBIdx_spec m).2 hf i hbi).elim
    | some i =>
      have hbi : b i = m := (hfindBIdx_spec m).1 i hf
      by_cases hdiv : i ∈ divSet
      · simp only [hdiv, ↓reduceIte, Part.mem_some_iff, true_iff]
        intro j hbj
        have hji : j = i := hb_mono.injective (hbj.trans hbi.symm)
        subst hji; exact Or.inr ((hdivSet_iff j).mp hdiv)
      · simp only [hdiv, ↓reduceIte, Part.mem_assert_iff, Part.mem_some_iff, exists_prop, and_true]
        constructor
        · intro hWi j hbj
          have hji : j = i := hb_mono.injective (hbj.trans hbi.symm)
          subst hji; exact Or.inl hWi
        · intro hall
          exact (hall i hbi).resolve_right (fun hdvd => hdiv ((hdivSet_iff i).mpr hdvd))
  · simp only [hpm, ↓reduceIte]
    exact ⟨fun hu => (Part.not_none_dom hu.fst).elim, fun ⟨hp, ho, _⟩ => (hpm ⟨hp, ho⟩).elim⟩

end

end PrimeFSO

theorem Conjectures.CenterManuscripts.PrimeFiniteSetObstruction : (by
  classical
  exact ∃ S : Set ℕ, S.Infinite ∧ ComputablePred (fun q => q ∈ S) ∧ (∀ q ∈ S, Nat.Prime q ∧ Odd q) ∧ (∀ (K : Type) [Field K] [NumberField K] (O : Subalgebra ℤ K), Module.Finite ℤ O → (∀ x : K, ∃ d : ℕ, 0 < d ∧ (d:K)*x ∈ O) → let L := Algebra.adjoin ℤ ((O : Set K) ∪ (fun q : ℕ => (q : K)⁻¹) '' S); ∀ n : ℕ, let Q := fun z : Fin (n+1) → K => if n = 0 then z 0 else z 0*z (Fin.ofNat (n+1) 1) + ∑ i : Fin (n+1), if i.val ≥ 2 then z i ^ 2 else 0; let W := fun m : ℕ => Nat.Prime m ∧ ∃ (z : Fin (n+1) → K) (y : K), (∀ i, z i ∈ L) ∧ y ∈ L ∧ (2+m*Q z)*y=1; REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) ∧ ∀ (T : Finset ℕ) (d : ℕ), (∀ p ∈ T, Nat.Prime p ∧ Odd p) → 1 ≤ d → ∃ P : Set ℕ, (∀ p ∈ P, Nat.Prime p) ∧ let count := fun (P : Set ℕ) (n : ℕ) => Nat.card {i : ℕ // i ≤ n ∧ i ∈ P}; (∃ c : ℝ, 0 < c ∧ Filter.Tendsto (fun n => (count P n : ℝ)/count {i | Nat.Prime i} n) Filter.atTop (nhds c)) ∧ ∀ m ∈ P, ∀ (K : Type) [Field K] [NumberField K] (O : Subalgebra ℤ K), Module.Finite ℤ O → (∀ x : K, ∃ d : ℕ, 0 < d ∧ (d:K)*x ∈ O) → let L := Algebra.adjoin ℤ ((O : Set K) ∪ (fun q : ℕ => (q : K)⁻¹) '' S); ∀ n : ℕ, let Q := fun z : Fin (n+1) → K => if n = 0 then z 0 else z 0*z (Fin.ofNat (n+1) 1) + ∑ i : Fin (n+1), if i.val ≥ 2 then z i ^ 2 else 0; (∃ (z : Fin (n+1) → K) (y : K), (∀ i, z i ∈ L) ∧ y ∈ L ∧ (2+m*Q z)*y=1) ∧ (Module.finrank ℚ K ≤ d → let A := Algebra.adjoin ℤ ((O : Set K) ∪ (fun q : ℕ => (q : K)⁻¹) '' (T : Set ℕ)); ¬ (∃ (z : Fin (n+1) → K) (y : K), (∀ i, z i ∈ A) ∧ y ∈ A ∧ (2+m*Q z)*y=1))) := by
  classical
  obtain ⟨b, S, hb_comp, hb_mono, hS_comp, hS_inf, hb_exp, hb_prop, hS_prop, hsupply⟩ :=
    PrimeFSOSparse.sparse_supply_exp PrimeFSO.W0 PrimeFSO.rePred_W0 PrimeFSO.infinite_not_W0
  refine ⟨S, hS_inf, hS_comp, fun q hq => ⟨(hS_prop q hq).1, (hS_prop q hq).2.1⟩, ?_, ?_⟩
  · -- Part 1: PrimeInputUniversality
    intro K _ _ O hO_fin hO_full L n Q WK
    let d := Module.finrank ℚ K
    have hd_pos : 0 < d := Module.finrank_pos
    have hWK_iff : ∀ m : ℕ, WK m ↔
        Nat.Prime m ∧ Odd m ∧ ∀ i, b i = m → PrimeFSO.W0 i ∨ Nat.nth Nat.Prime (i + 1) ∣ d := by
      intro m; dsimp only [WK]; constructor
      · rintro ⟨hm_prime, hsolQ⟩
        have hsol2 := (PrimeFSO.arity_sol_iff L m n).mp hsolQ
        have hok := (PrimeFSO.binary_sol_iff O hO_fin hO_full b S PrimeFSO.W0
          hb_prop hS_prop (hsupply K O hO_fin hO_full) hm_prime.pos).mp hsol2
        exact ⟨hm_prime, hok.1, fun i hbi => hok.2 i (hbi ▸ dvd_rfl)⟩
      · rintro ⟨hm_prime, hm_odd, hcond⟩
        refine ⟨hm_prime, (PrimeFSO.arity_sol_iff L m n).mpr ?_⟩
        refine (PrimeFSO.binary_sol_iff O hO_fin hO_full b S PrimeFSO.W0
          hb_prop hS_prop (hsupply K O hO_fin hO_full) hm_prime.pos).mpr ⟨hm_odd, fun i hbi_dvd => ?_⟩
        rcases hm_prime.eq_one_or_self_of_dvd (b i) hbi_dvd with h1 | hself
        · exact ((hb_prop i).1.ne_one h1).elim
        · exact hcond i hself
    constructor
    · exact (PrimeFSO.rePred_prime_criterion hb_comp hb_mono d hd_pos).of_eq fun m => (hWK_iff m).symm
    · intro V hV
      obtain ⟨f, hf_comp, hf_iff⟩ := PrimeFSO.exists_manyOne_U0 hV
      have hg_comp : Computable (fun x => b (Nat.pair (f x) d)) :=
        hb_comp.comp (((Primrec.encode (α := ℕ × ℕ)).to_comp.comp
          (Computable.pair hf_comp (Computable.const d))).of_eq fun _ => rfl)
      refine ⟨fun x => b (Nat.pair (f x) d), hg_comp, fun x => ?_⟩
      let i0 := Nat.pair (f x) d
      have hi0_ge : d ≤ i0 := Nat.right_le_pair (f x) d
      have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
      have h0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
      have hstep : ∀ k, k + 2 ≤ Nat.nth Nat.Prime (k + 1) := by
        intro k; induction k with
        | zero =>
          have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime 1 := hmono (by decide : 0 < 1)
          change 2 ≤ Nat.nth Nat.Prime 1; omega
        | succ j ih =>
          have hlt : Nat.nth Nat.Prime (j + 1) < Nat.nth Nat.Prime (j + 2) := hmono (by omega)
          change j + 1 + 2 ≤ Nat.nth Nat.Prime (j + 2); omega
      have hli0_ge : i0 + 2 ≤ Nat.nth Nat.Prime (i0 + 1) := hstep i0
      have hli0_gt : d < Nat.nth Nat.Prime (i0 + 1) := by omega
      have hli0_ndvd : ¬ (Nat.nth Nat.Prime (i0 + 1) ∣ d) := fun hdvd =>
        not_lt_of_ge (Nat.le_of_dvd hd_pos hdvd) hli0_gt
      have hbi0_prime : (b i0).Prime := (hb_prop i0).1
      have hbi0_odd : Odd (b i0) := by
        apply hbi0_prime.odd_of_ne_two
        intro h2
        have hmod := (hb_prop i0).2.1
        have hli0_gt2 : 2 < Nat.nth Nat.Prime (i0 + 1) := by omega
        rw [h2, Nat.mod_eq_of_lt hli0_gt2] at hmod; omega
      rw [hWK_iff (b i0), hf_iff x]
      constructor
      · intro hU
        refine ⟨hbi0_prime, hbi0_odd, fun j hbj => ?_⟩
        have hji : j = i0 := hb_mono.injective hbj
        subst hji; exact Or.inl (by simpa [PrimeFSO.W0, i0] using hU)
      · rintro ⟨_, _, hall⟩
        have hW0 := (hall i0 rfl).resolve_right hli0_ndvd
        simpa [PrimeFSO.W0, i0] using hW0
  · -- Part 2: Finite-set obstruction with positive relative density
    intro T d hT hd1
    obtain ⟨r, hr_ge, hr_prime⟩ := Nat.exists_infinite_primes (max d 2 + 1)
    have hr_gt_d : d < r := by omega
    have hr_gt2 : 2 < r := by omega
    have hr_odd : Odd r := hr_prime.odd_of_ne_two (by omega)
    obtain ⟨P, hP_props, c, hc_pos, hP_tendsto⟩ :=
      PrimeFSODensity.exists_kummer_positive_density hr_prime hr_odd T hT b hb_exp
    refine ⟨P, fun p hp => (hP_props p hp).1, ⟨c, hc_pos, hP_tendsto⟩, ?_⟩
    intro m hmP K _ _ O hO_fin hO_full L n Q
    obtain ⟨hm_prime, hm_odd, hm_notb, hm_notT, hm_mod, hm_no2, hm_pow⟩ := hP_props m hmP
    constructor
    · -- Soluble over L = O[S⁻¹] for all K, O, n
      refine (PrimeFSO.arity_sol_iff L m n).mpr ?_
      refine (PrimeFSO.binary_sol_iff O hO_fin hO_full b S PrimeFSO.W0
        hb_prop hS_prop (hsupply K O hO_fin hO_full) hm_prime.pos).mpr ⟨hm_odd, fun i hbi_dvd => ?_⟩
      rcases hm_prime.eq_one_or_self_of_dvd (b i) hbi_dvd with h1 | hself
      · exact ((hb_prop i).1.ne_one h1).elim
      · exact (hm_notb ⟨i, hself⟩).elim
    · -- Insoluble over A = O[T⁻¹] when finrank ℚ K ≤ d
      intro hdeg A hsolQ
      obtain ⟨x, hxA, y, hyA, hsol2⟩ := (PrimeFSO.arity_sol_iff A m n).mp hsolQ
      have hr_dvd : r ∣ Module.finrank ℚ K :=
        PrimeFSO.obstruction_mod_prime O hO_fin hO_full (T : Set ℕ)
          (fun q hq => (hT q (Finset.mem_coe.mp hq)).1) m r m hm_prime hr_prime hr_odd
          hm_mod (fun hmem => hm_notT (Finset.mem_coe.mp hmem)) hm_no2
          (fun q hq => hm_pow q (Finset.mem_coe.mp hq)) dvd_rfl hxA hyA hsol2
      have hle : r ≤ Module.finrank ℚ K := Nat.le_of_dvd Module.finrank_pos hr_dvd
      omega
