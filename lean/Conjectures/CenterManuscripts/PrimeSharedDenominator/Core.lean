import Mathlib

namespace PSD
noncomputable section

def isSNum (S : Set ℕ) (d : ℕ) : Prop :=
  0 < d ∧ ∀ p : ℕ, Nat.Prime p → p ∣ d → p ∈ S

lemma isSNum_one (S : Set ℕ) : isSNum S 1 :=
  ⟨Nat.one_pos, fun _ hp hd => absurd (Nat.dvd_one.mp hd) hp.ne_one⟩

lemma isSNum_mul {S : Set ℕ} {d₁ d₂ : ℕ} (h₁ : isSNum S d₁) (h₂ : isSNum S d₂) :
    isSNum S (d₁ * d₂) :=
  ⟨Nat.mul_pos h₁.1 h₂.1, fun p hp hd =>
    (hp.dvd_mul.mp hd).elim (h₁.2 p hp) (h₂.2 p hp)⟩

lemma isSNum_pow {S : Set ℕ} {d : ℕ} (hd : isSNum S d) (n : ℕ) : isSNum S (d ^ n) := by
  induction n with
  | zero => exact isSNum_one S
  | succ n ih => rw [pow_succ]; exact isSNum_mul ih hd

lemma isSNum_of_dvd {S : Set ℕ} {d₁ d₂ : ℕ} (hpos : 0 < d₁) (hdvd : d₁ ∣ d₂)
    (h₂ : isSNum S d₂) : isSNum S d₁ :=
  ⟨hpos, fun p hp hpd => h₂.2 p hp (dvd_trans hpd hdvd)⟩

lemma mem_adjoin_clear_den {K : Type} [Field K] [CharZero K] (O : Subalgebra ℤ K) (S : Set ℕ)
    (hS : ∀ q ∈ S, Nat.Prime q) (z : K)
    (hz : z ∈ Algebra.adjoin ℤ ((O : Set K) ∪ (fun q : ℕ => (q : K)⁻¹) '' S)) :
    ∃ (u : K) (d : ℕ), u ∈ O ∧ isSNum S d ∧ (d : K) * z = u := by
  refine Algebra.adjoin_induction
    (p := fun t _ => ∃ (u : K) (d : ℕ), u ∈ O ∧ isSNum S d ∧ (d : K) * t = u)
    ?_ ?_ ?_ ?_ hz
  · rintro t (ht | ⟨q, hq, rfl⟩)
    · exact ⟨t, 1, ht, isSNum_one S, by simp⟩
    · have hq0 : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (hS q hq).ne_zero
      refine ⟨1, q, O.one_mem, ⟨(hS q hq).pos, fun p hp hpd => ?_⟩, mul_inv_cancel₀ hq0⟩
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hS q hq)).mp hpd
      rwa [heq]
  · intro r
    exact ⟨(r : K), 1, O.intCast_mem r, isSNum_one S, by simp⟩
  · rintro s t _ _ ⟨u₁, d₁, hu₁, hd₁, h₁⟩ ⟨u₂, d₂, hu₂, hd₂, h₂⟩
    refine ⟨(d₂ : K) * u₁ + (d₁ : K) * u₂, d₁ * d₂,
      O.add_mem (O.mul_mem (O.natCast_mem d₂) hu₁) (O.mul_mem (O.natCast_mem d₁) hu₂),
      isSNum_mul hd₁ hd₂, ?_⟩
    push_cast
    rw [mul_add, show (d₁ : K) * (d₂ : K) * s = (d₂ : K) * ((d₁ : K) * s) by ring, h₁,
      show (d₁ : K) * (d₂ : K) * t = (d₁ : K) * ((d₂ : K) * t) by ring, h₂]
  · rintro s t _ _ ⟨u₁, d₁, hu₁, hd₁, h₁⟩ ⟨u₂, d₂, hu₂, hd₂, h₂⟩
    refine ⟨u₁ * u₂, d₁ * d₂, O.mul_mem hu₁ hu₂, isSNum_mul hd₁ hd₂, ?_⟩
    push_cast
    rw [show (d₁ : K) * (d₂ : K) * (s * t) = ((d₁ : K) * s) * ((d₂ : K) * t) by ring, h₁, h₂]

lemma isSNum_odd {S : Set ℕ} (hOdd : ∀ q ∈ S, Odd q) {d : ℕ} (hd : isSNum S d) : Odd d := by
  by_contra hnot
  have h2 : 2 ∣ d := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
  have h2S : 2 ∈ S := hd.2 2 Nat.prime_two h2
  exact (by decide : ¬ Odd 2) (hOdd 2 h2S)

lemma isSNum_pow_residue {S : Set ℕ} {p l : ℕ}
    (hpow : ∀ q ∈ S, ∃ x : ZMod p, x ^ l = (q : ZMod p))
    {d : ℕ} (hd : isSNum S d) : ∃ x : ZMod p, x ^ l = (d : ZMod p) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases h1 : d = 1
    · subst h1; exact ⟨1, by simp⟩
    · have hge2 : 2 ≤ d := by have := hd.1; omega
      obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      obtain ⟨k, rfl⟩ := hq_dvd
      have hk_pos : 0 < k := Nat.pos_of_mul_pos_left hd.1
      have hk_lt : k < q * k := by nlinarith [hq_prime.two_le]
      have hk_S : isSNum S k := isSNum_of_dvd hk_pos ⟨q, mul_comm q k⟩ hd
      obtain ⟨x₁, hx₁⟩ := hpow q (hd.2 q hq_prime ⟨k, rfl⟩)
      obtain ⟨x₂, hx₂⟩ := ih k hk_lt hk_S
      refine ⟨x₁ * x₂, ?_⟩
      rw [mul_pow, hx₁, hx₂, Nat.cast_mul]

lemma isSNum_not_dvd {S : Set ℕ} {p : ℕ} (hp : Nat.Prime p) (hpS : p ∉ S)
    {d : ℕ} (hd : isSNum S d) : ¬ p ∣ d :=
  fun h => hpS (hd.2 p hp h)

/-- An order O in a number field K is a free ℤ-module of rank [K : ℚ], and the algebra norm
over ℚ of any element u ∈ O equals the determinant of left multiplication on O (an integer). -/
lemma norm_order_int_and_cofactor {K : Type} [Field K] [NumberField K]
    (O : Subalgebra ℤ K) (hfin : Module.Finite ℤ O)
    (hspan : ∀ x : K, ∃ d : ℕ, 0 < d ∧ (d : K) * x ∈ O) :
    (∀ u : O, ∃ N : ℤ, Algebra.norm ℚ (u : K) = (N : ℚ) ∧
      ∃ w : O, (u : K) * (w : K) = (N : K)) ∧
    (∀ (m : ℕ) (u v : O), (∃ z : O, (u : K) = (v : K) + (m : K) * (z : K)) →
      ∀ Nu Nv : ℤ, Algebra.norm ℚ (u : K) = (Nu : ℚ) → Algebra.norm ℚ (v : K) = (Nv : ℚ) →
      (m : ℤ) ∣ Nu - Nv) := by
  have : Module.Finite ℤ O := hfin
  have : Module.Free ℤ O := Module.free_of_finite_type_torsion_free'
  let bO : Module.Basis _ ℤ O := Module.Free.chooseBasis ℤ O
  let ι := Module.Free.ChooseBasisIndex ℤ O
  have : Fintype ι := Fintype.ofFinite ι
  let bK_fun : ι → K := fun i => (bO i : K)
  have hli : LinearIndependent ℚ bK_fun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let D : ℕ := ∏ i : ι, (c i).den
    have hD_pos : 0 < D := Finset.prod_pos (fun i _ => (c i).pos)
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hZ : ∀ i : ι, ∃ a : ℤ, (D : ℚ) * c i = (a : ℚ) := by
      intro i
      have hdvd : (c i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨(c i).num * k, ?_⟩
      push_cast
      rw [hk, Nat.cast_mul, mul_comm ((c i).den : ℚ), mul_assoc,
        mul_comm ((c i).den : ℚ) (c i), Rat.mul_den_eq_num]
      ring
    choose a ha using hZ
    have hsumO : ∑ i : ι, a i • bO i = 0 := by
      apply Subtype.ext
      change O.val (∑ i : ι, a i • bO i) = (0 : K)
      rw [map_sum]
      have h1 : (D : K) * (∑ i : ι, c i • bK_fun i) = 0 := by rw [hc, mul_zero]
      rw [Finset.mul_sum] at h1
      rw [← h1]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul, zsmul_eq_mul]
      dsimp only [bK_fun]
      rw [Algebra.smul_def, ← mul_assoc]
      congr 1
      have h2 := congrArg (algebraMap ℚ K) (ha i)
      simpa only [map_mul, map_natCast, map_intCast] using h2.symm
    have ha0 : ∀ i, a i = 0 := Fintype.linearIndependent_iff.mp bO.linearIndependent a hsumO
    intro i
    have h1 := ha i
    rw [ha0 i, Int.cast_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hD_ne
  have hsp : ⊤ ≤ Submodule.span ℚ (Set.range bK_fun) := by
    intro x _
    obtain ⟨d, hd_pos, hdx⟩ := hspan x
    let y : O := ⟨(d : K) * x, hdx⟩
    have hy : y = ∑ i : ι, (bO.repr y i) • bO i := (bO.sum_repr y).symm
    have hdx_eq : (d : K) * x = ∑ i : ι, ((bO.repr y i : ℚ)) • bK_fun i := by
      have h1 := congrArg O.val hy
      rw [map_sum] at h1
      change (d : K) * x = _ at h1
      rw [h1]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul, zsmul_eq_mul]
      dsimp only [bK_fun]
      rw [Algebra.smul_def, map_intCast]
      rfl
    have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hx_eq : x = ∑ i : ι, ((bO.repr y i : ℚ) / (d : ℚ)) • bK_fun i := by
      apply mul_left_cancel₀ hdK
      rw [hdx_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, map_div₀, map_natCast,
        mul_div_cancel₀ _ hdK]
    rw [hx_eq]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  let bK : Module.Basis ι ℚ K := Module.Basis.mk hli hsp
  have hbK_apply : ∀ i : ι, bK i = (bO i : K) := fun i => Module.Basis.mk_apply hli hsp i
  have hmat : ∀ u : O,
      LinearMap.toMatrix bK bK (Algebra.lmul ℚ K (u : K)) =
        (LinearMap.toMatrix bO bO (Algebra.lmul ℤ O u)).map (Int.castRingHom ℚ) := by
    intro u
    ext i j
    simp only [LinearMap.toMatrix_apply, Matrix.map_apply, eq_intCast]
    have h1 := bO.sum_repr (u * bO j)
    have h2 : (u : K) * bK j = ∑ k : ι, ((bO.repr (u * bO j) k : ℚ)) • bK k := by
      have hval := congrArg O.val h1
      rw [map_sum] at hval
      rw [hbK_apply j]
      change O.val (u * bO j) = _
      rw [← hval]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_zsmul, zsmul_eq_mul, hbK_apply k, Algebra.smul_def, map_intCast]
      rfl
    have h3 : Algebra.lmul ℚ K (u : K) (bK j) = ∑ k : ι, ((bO.repr (u * bO j) k : ℚ)) • bK k := h2
    rw [h3, map_sum]
    simp only [map_smul, bK.repr_self]
    change (Finsupp.applyAddHom i) (∑ k : ι, (bO.repr (u * bO j) k : ℚ) • Finsupp.single k 1) = _
    rw [map_sum]
    simp only [Finsupp.applyAddHom_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have hnorm_det : ∀ u : O,
      Algebra.norm ℚ (u : K) = ((LinearMap.toMatrix bO bO (Algebra.lmul ℤ O u)).det : ℚ) := by
    intro u
    rw [Algebra.norm_eq_matrix_det bK]
    change (LinearMap.toMatrix bK bK (Algebra.lmul ℚ K (u : K))).det = _
    rw [hmat u]
    exact (RingHom.map_det (Int.castRingHom ℚ) _).symm
  constructor
  · intro u
    set M := LinearMap.toMatrix bO bO (Algebra.lmul ℤ O u)
    refine ⟨M.det, hnorm_det u, ?_⟩
    let w : O := (Matrix.toLin bO bO M.adjugate) (1 : O)
    refine ⟨w, ?_⟩
    have h1 : u * w = (M.det : O) := by
      change (Algebra.lmul ℤ O u) ((Matrix.toLin bO bO M.adjugate) (1 : O)) = (M.det : O)
      have hcomp : (Algebra.lmul ℤ O u).comp (Matrix.toLin bO bO M.adjugate) =
          Matrix.toLin bO bO (M * M.adjugate) := by
        rw [Matrix.toLin_mul bO bO bO M M.adjugate, Matrix.toLin_toMatrix]
      have h2 := LinearMap.congr_fun hcomp (1 : O)
      simp only [LinearMap.comp_apply] at h2
      rw [h2, Matrix.mul_adjugate, map_smul, Matrix.toLin_one, LinearMap.smul_apply,
        LinearMap.id_apply, zsmul_eq_mul, mul_one]
    have h3 := congrArg O.val h1
    rw [map_mul, map_intCast] at h3
    exact h3
  · intro m u v ⟨z, hz⟩ Nu Nv hNu hNv
    have huv : u = v + (m : O) * z := by
      apply Subtype.ext
      change (u : K) = O.val (v + (m : O) * z)
      rw [map_add, map_mul, map_natCast]
      exact hz
    have hNu_eq : Nu = (LinearMap.toMatrix bO bO (Algebra.lmul ℤ O u)).det := by
      exact_mod_cast hNu.symm.trans (hnorm_det u)
    have hNv_eq : Nv = (LinearMap.toMatrix bO bO (Algebra.lmul ℤ O v)).det := by
      exact_mod_cast hNv.symm.trans (hnorm_det v)
    rw [hNu_eq, hNv_eq]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    change (Int.castRingHom (ZMod m)) (LinearMap.toMatrix bO bO (Algebra.lmul ℤ O u)).det =
      (Int.castRingHom (ZMod m)) (LinearMap.toMatrix bO bO (Algebra.lmul ℤ O v)).det
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    have hmz : u = v + (m : ℤ) • z := by rw [huv, zsmul_eq_mul]; norm_cast
    rw [hmz, map_add, map_smul, map_add, map_smul, map_add]
    have hsmul : (Int.castRingHom (ZMod m)).mapMatrix
        ((m : ℤ) • LinearMap.toMatrix bO bO (Algebra.lmul ℤ O z)) = 0 := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        eq_intCast, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, Matrix.zero_apply]
    rw [hsmul, add_zero]

/-- Main reduction: PrimeResidueSupply implies PrimeSharedDenominator. -/
theorem primeSharedDenominator_of_supply
    (W : ℕ → Prop)
    (b : ℕ → ℕ) (S : Set ℕ)
    (hb : ∀ i, Nat.Prime (b i) ∧ HMod.hMod (b i) (Nat.nth Nat.Prime (i + 1)) = 1 ∧ b i ∉ S ∧
      ¬ ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = 2)
    (hS : ∀ q ∈ S, Nat.Prime q ∧ Odd q ∧
      ∀ i, ¬ W i → ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = q)
    (hSupply : ∀ (K : Type) [Field K] [NumberField K] (O : Subalgebra ℤ K),
      Module.Finite ℤ O → (∀ x : K, ∃ d : ℕ, 0 < d ∧ (d : K) * x ∈ O) →
      ∀ (m : ℕ), 0 < m → ∀ a : K, a ∈ O → (∃ u ∈ O, ∃ z ∈ O, a * u = 1 + m * z) →
      (∀ i, ¬ W i → b i ∣ m → ∃ v : ℤ, Algebra.norm ℚ a = v ∧
        ∃ x : ZMod (b i), x ^ (Nat.nth Nat.Prime (i + 1)) = v) →
      Set.Infinite {q : ℕ | q ∈ S ∧ ∃ z ∈ O, Algebra.norm ℚ (a + m * z) = q})
    (K : Type) [Field K] [NumberField K] (O : Subalgebra ℤ K)
    (hfin : Module.Finite ℤ O) (hspan : ∀ x : K, ∃ d : ℕ, 0 < d ∧ (d : K) * x ∈ O) :
    let l := fun i : ℕ => Nat.nth Nat.Prime (i + 1)
    let ok := fun m : ℕ => Odd m ∧ ∀ i, b i ∣ m → W i ∨ l i ∣ Module.finrank ℚ K
    let L := Algebra.adjoin ℤ ((O : Set K) ∪ (fun q : ℕ => (q : K)⁻¹) '' S)
    (∀ m : ℕ, 0 < m → ((∃ x ∈ L, ∃ y ∈ L, (2 + m * x) * y = 1) ↔ ok m)) ∧
    ∀ F : Finset ℕ, F.Nonempty → (∀ m ∈ F, 0 < m ∧ ok m) →
      Set.Infinite {q : ℕ | q ∈ S ∧ ∀ m ∈ F, ∃ x ∈ O, ∃ y : K, y ∉ O ∧ (q : K) * y ∈ O ∧
        (2 + m * x) * y = 1} := by
  intro l ok L
  obtain ⟨hNorm_int, hNorm_cong⟩ := norm_order_int_and_cofactor O hfin hspan
  have hS_prime : ∀ q ∈ S, Nat.Prime q := fun q hq => (hS q hq).1
  have hS_odd : ∀ q ∈ S, Odd q := fun q hq => (hS q hq).2.1
  have hPartB : ∀ F : Finset ℕ, F.Nonempty → (∀ m ∈ F, 0 < m ∧ ok m) →
      Set.Infinite {q : ℕ | q ∈ S ∧ ∀ m ∈ F, ∃ x ∈ O, ∃ y : K, y ∉ O ∧ (q : K) * y ∈ O ∧
        (2 + m * x) * y = 1} := by
    intro F hFne hF
    let M : ℕ := ∏ m ∈ F, m
    have hM_pos : 0 < M := Finset.prod_pos (fun m hm => (hF m hm).1)
    have hM_odd : Odd M := by
      have aux : ∀ s : Finset ℕ, (∀ m ∈ s, Odd m) → Odd (∏ m ∈ s, m) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; rw [Finset.prod_empty]; exact odd_one
        | @insert a s ha ih =>
          intro hs
          rw [Finset.prod_insert ha]
          exact (hs a (Finset.mem_insert_self a s)).mul
            (ih (fun m hm => hs m (Finset.mem_insert_of_mem hm)))
      exact aux F (fun m hm => (hF m hm).2.1)
    have hM_inv2 : ∃ u ∈ O, ∃ z ∈ O, (2 : K) * u = 1 + (M : K) * z := by
      obtain ⟨k, hk⟩ := hM_odd
      refine ⟨-(k : K), O.neg_mem (O.natCast_mem k), (-1 : K), O.neg_mem O.one_mem, ?_⟩
      have hMk : (M : K) = 2 * (k : K) + 1 := by exact_mod_cast hk
      rw [hMk]; ring
    have hM_norm2 : ∀ i, ¬ W i → b i ∣ M →
        ∃ v : ℤ, Algebra.norm ℚ (2 : K) = v ∧ ∃ x : ZMod (b i), x ^ l i = v := by
      intro i hWi hbiM
      have hex : ∃ m ∈ F, b i ∣ m := by
        have aux : ∀ s : Finset ℕ, b i ∣ ∏ m ∈ s, m → ∃ m ∈ s, b i ∣ m := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            intro h1; rw [Finset.prod_empty] at h1
            exact absurd (Nat.dvd_one.mp h1) (hb i).1.ne_one
          | @insert a s ha ih =>
            intro h1; rw [Finset.prod_insert ha] at h1
            rcases (hb i).1.dvd_mul.mp h1 with hba | hbs
            · exact ⟨a, Finset.mem_insert_self a s, hba⟩
            · obtain ⟨m, hm, hbm⟩ := ih hbs
              exact ⟨m, Finset.mem_insert_of_mem hm, hbm⟩
        exact aux F hbiM
      obtain ⟨m, hmF, hbim⟩ := hex
      have hli_dvd : l i ∣ Module.finrank ℚ K := ((hF m hmF).2.2 i hbim).resolve_left hWi
      obtain ⟨r, hr⟩ := hli_dvd
      refine ⟨(2 : ℤ) ^ Module.finrank ℚ K, ?_, (2 : ZMod (b i)) ^ r, ?_⟩
      · have h2 : (2 : K) = algebraMap ℚ K 2 := by simp
        rw [h2, Algebra.norm_algebraMap]
        push_cast; rfl
      · rw [← pow_mul, mul_comm, ← hr]; push_cast; rfl
    have hInfQ := hSupply K O hfin hspan M hM_pos 2 (by simp) hM_inv2 hM_norm2
    refine hInfQ.mono ?_
    rintro q ⟨hqS, z, hzO, hnormz⟩
    refine ⟨hqS, fun m hmF => ?_⟩
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (f := id) hmF
    let x : K := (k : K) * z
    have hxO : x ∈ O := O.mul_mem (O.natCast_mem k) hzO
    have h2mx_eq : (2 : K) + (m : K) * x = 2 + (M : K) * z := by
      dsimp only [x]
      have hMk : (M : K) = (m : K) * (k : K) := by exact_mod_cast hk
      rw [hMk]; ring
    let u : O := ⟨2 + (m : K) * x, O.add_mem (O.natCast_mem 2) (O.mul_mem (O.natCast_mem m) hxO)⟩
    have hu_norm : Algebra.norm ℚ (u : K) = (q : ℚ) := by
      change Algebra.norm ℚ (2 + (m : K) * x) = (q : ℚ)
      rw [h2mx_eq]; exact hnormz
    have hu_ne : (u : K) ≠ 0 := by
      intro h0
      have hq0 : (q : ℚ) = 0 := by rw [← hu_norm, h0, Algebra.norm_zero]
      exact (hS_prime q hqS).ne_zero (by exact_mod_cast hq0)
    obtain ⟨N, hN_eq, w, huw⟩ := hNorm_int u
    have hNq : N = (q : ℤ) := by
      have : (N : ℚ) = (q : ℚ) := hN_eq.symm.trans hu_norm
      exact_mod_cast this
    rw [hNq, Int.cast_natCast] at huw
    let y : K := (u : K)⁻¹
    refine ⟨x, hxO, y, ?_, ?_, mul_inv_cancel₀ hu_ne⟩
    · intro hyO
      obtain ⟨Ny, hNy_eq, _, _⟩ := hNorm_int ⟨y, hyO⟩
      have h1 : Algebra.norm ℚ (u : K) * Algebra.norm ℚ y = 1 := by
        rw [← map_mul, show (u : K) * y = 1 from mul_inv_cancel₀ hu_ne, map_one]
      rw [hu_norm, hNy_eq] at h1
      have h2 : (q : ℤ) * Ny = 1 := by exact_mod_cast h1
      have hqdvd : (q : ℤ) ∣ 1 := ⟨Ny, h2.symm⟩
      have hq1 : q = 1 := by
        have h3 : (q : ℤ).natAbs ∣ (1 : ℤ).natAbs := Int.natAbs_dvd_natAbs.mpr hqdvd
        exact Nat.dvd_one.mp (by simpa using h3)
      exact (hS_prime q hqS).ne_one hq1
    · have hqy : (q : K) * y = (w : K) := by
        apply mul_left_cancel₀ hu_ne
        rw [← mul_assoc, mul_comm (u : K) (q : K), mul_assoc, mul_inv_cancel₀ hu_ne, mul_one, huw]
      rw [hqy]; exact w.2
  refine ⟨fun m hm_pos => ⟨?_, ?_⟩, hPartB⟩
  · rintro ⟨x, hxL, y, hyL, hxy⟩
    obtain ⟨x0, d1, hx0, hd1, hdx⟩ := mem_adjoin_clear_den O S hS_prime x hxL
    obtain ⟨y0, d2, hy0, hd2, hdy⟩ := mem_adjoin_clear_den O S hS_prime y hyL
    let u : O := ⟨2 * (d1 : K) + (m : K) * x0,
      O.add_mem (O.mul_mem (O.natCast_mem 2) (O.natCast_mem d1))
        (O.mul_mem (O.natCast_mem m) hx0)⟩
    let v : O := ⟨y0, hy0⟩
    have huv : (u : K) * (v : K) = ((d1 * d2 : ℕ) : K) := by
      dsimp only [u, v]
      have h1 : ((d1 : K) * (d2 : K)) * ((2 + (m : K) * x) * y) = (d1 : K) * (d2 : K) := by
        rw [hxy, mul_one]
      rw [show ((d1 : K) * (d2 : K)) * ((2 + (m : K) * x) * y) =
          (2 * (d1 : K) + (m : K) * ((d1 : K) * x)) * ((d2 : K) * y) by ring, hdx, hdy] at h1
      simpa only [Nat.cast_mul] using h1
    obtain ⟨Nu, hNu, _, _⟩ := hNorm_int u
    obtain ⟨Nv, hNv, _, _⟩ := hNorm_int v
    have hprod_norm : Nu * Nv = ((d1 * d2 : ℕ) : ℤ) ^ Module.finrank ℚ K := by
      have h1 : Algebra.norm ℚ ((u : K) * (v : K)) = Algebra.norm ℚ (((d1 * d2 : ℕ) : K)) :=
        congrArg (Algebra.norm ℚ) huv
      rw [map_mul, hNu, hNv,
        show (((d1 * d2 : ℕ) : K)) = algebraMap ℚ K ((d1 * d2 : ℕ) : ℚ) by simp,
        Algebra.norm_algebraMap] at h1
      exact_mod_cast h1
    have hNu_ne : Nu ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hprod_norm
      have : 0 < ((d1 * d2 : ℕ) : ℤ) ^ Module.finrank ℚ K :=
        pow_pos (by exact_mod_cast Nat.mul_pos hd1.1 hd2.1) _
      omega
    have hNu_S : isSNum S Nu.natAbs := by
      have hdvd : Nu.natAbs ∣ (d1 * d2) ^ Module.finrank ℚ K := by
        have h1 : Nu ∣ ((d1 * d2 : ℕ) : ℤ) ^ Module.finrank ℚ K := ⟨Nv, hprod_norm.symm⟩
        have h2 : Nu.natAbs ∣ (((d1 * d2 : ℕ) : ℤ) ^ Module.finrank ℚ K).natAbs :=
          Int.natAbs_dvd_natAbs.mpr h1
        simpa only [Int.natAbs_pow, Int.natAbs_natCast] using h2
      exact isSNum_of_dvd (Int.natAbs_pos.mpr hNu_ne) hdvd
        (isSNum_pow (isSNum_mul hd1 hd2) (Module.finrank ℚ K))
    constructor
    · by_contra hnot
      have h2m : 2 ∣ m := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
      obtain ⟨k, rfl⟩ := h2m
      have hcong := hNorm_cong 2 u ⟨0, O.zero_mem⟩
        ⟨⟨(d1 : K) + (k : K) * x0, O.add_mem (O.natCast_mem d1) (O.mul_mem (O.natCast_mem k) hx0)⟩,
          by dsimp only [u]; push_cast; ring⟩
        Nu 0 hNu (by simp)
      rw [sub_zero] at hcong
      have h2Nu : 2 ∣ Nu.natAbs := by
        have h3 : (2 : ℤ).natAbs ∣ Nu.natAbs := Int.natAbs_dvd_natAbs.mpr hcong
        simpa using h3
      exact (by decide : ¬ Odd 2) (hS_odd 2 (hNu_S.2 2 Nat.prime_two h2Nu))
    · intro i hbim
      by_cases hWi : W i
      · exact Or.inl hWi
      · right
        obtain ⟨k, hk⟩ := hbim
        let v1 : O := ⟨(2 * d1 : ℕ), O.natCast_mem (2 * d1)⟩
        have hv1_norm : Algebra.norm ℚ (v1 : K) = (((2 * d1 : ℕ) : ℤ) ^ Module.finrank ℚ K : ℚ) := by
          dsimp only [v1]
          rw [show ((2 * d1 : ℕ) : K) = algebraMap ℚ K ((2 * d1 : ℕ) : ℚ) by simp,
            Algebra.norm_algebraMap]
          push_cast; rfl
        have hcong := hNorm_cong (b i) u v1
          ⟨⟨(k : K) * x0, O.mul_mem (O.natCast_mem k) hx0⟩, by
            dsimp only [u, v1]
            have hmk : (m : K) = (b i : K) * (k : K) := by exact_mod_cast hk
            rw [hmk]; push_cast; ring⟩
          Nu (((2 * d1 : ℕ) : ℤ) ^ Module.finrank ℚ K) hNu (by simpa using hv1_norm)
        have hmod : (Nu : ZMod (b i)) = ((2 : ZMod (b i)) * (d1 : ZMod (b i))) ^ Module.finrank ℚ K := by
          have h1 : ((Nu - ((2 * d1 : ℕ) : ℤ) ^ Module.finrank ℚ K : ℤ) : ZMod (b i)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hcong
          rw [Int.cast_sub, sub_eq_zero] at h1
          simpa using h1
        have hli_prime : Nat.Prime (l i) := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i + 1)
        have hli_ge3 : 3 ≤ l i := by
          have h0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
          have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (i + 1) :=
            Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.succ_pos i)
          dsimp only [l]; omega
        have hli_odd : Odd (l i) := hli_prime.odd_of_ne_two (by omega)
        have hNu_pow : ∃ x : ZMod (b i), x ^ l i = (Nu : ZMod (b i)) := by
          obtain ⟨x0, hx0⟩ := isSNum_pow_residue (fun q hq => (hS q hq).2.2 i hWi) hNu_S
          rcases Int.natAbs_eq Nu with hpos | hneg
          · refine ⟨x0, ?_⟩
            rw [hx0]
            have h1 := congrArg (Int.cast (R := ZMod (b i))) hpos.symm
            simpa using h1
          · refine ⟨-x0, ?_⟩
            rw [hli_odd.neg_pow, hx0]
            have h1 := congrArg (Int.cast (R := ZMod (b i))) hneg
            simpa using h1.symm
        have hd1_pow : ∃ x : ZMod (b i), x ^ l i = (d1 : ZMod (b i)) :=
          isSNum_pow_residue (fun q hq => (hS q hq).2.2 i hWi) hd1
        have : Fact (Nat.Prime (b i)) := ⟨(hb i).1⟩
        have hd1_ne : (d1 : ZMod (b i)) ≠ 0 := by
          intro h0
          have hdvd := (ZMod.natCast_eq_zero_iff d1 (b i)).mp h0
          exact isSNum_not_dvd (hb i).1 (hb i).2.2.1 hd1 hdvd
        obtain ⟨xN, hxN⟩ := hNu_pow
        obtain ⟨xd, hxd⟩ := hd1_pow
        have h2d_pow : ∃ x : ZMod (b i), x ^ l i = (2 : ZMod (b i)) ^ Module.finrank ℚ K := by
          refine ⟨xN * (xd ^ Module.finrank ℚ K)⁻¹, ?_⟩
          rw [mul_pow, hxN, inv_pow, ← pow_mul, mul_comm (Module.finrank ℚ K), pow_mul, hxd,
            hmod, mul_pow, mul_inv_cancel_right₀ (pow_ne_zero _ hd1_ne)]
        obtain ⟨w, hw⟩ := h2d_pow
        by_contra hndvd
        have hcop : Nat.Coprime (l i) (Module.finrank ℚ K) :=
          (hli_prime.coprime_iff_not_dvd).mpr hndvd
        have hbez := Nat.gcd_eq_gcd_ab (l i) (Module.finrank ℚ K)
        rw [hcop.gcd_eq_one] at hbez
        have h2_ne : (2 : ZMod (b i)) ≠ 0 := by
          intro h0
          have h2dvd := (ZMod.natCast_eq_zero_iff 2 (b i)).mp (by simpa using h0)
          have hbi2 : b i = 2 := (Nat.prime_dvd_prime_iff_eq (hb i).1 Nat.prime_two).mp h2dvd
          have hmod1 := (hb i).2.1
          rw [hbi2] at hmod1
          rw [Nat.mod_eq_of_lt (by omega : 2 < l i)] at hmod1
          omega
        have hw_ne : w ≠ 0 := by
          intro h0
          rw [h0, zero_pow hli_prime.ne_zero] at hw
          exact pow_ne_zero _ h2_ne hw.symm
        let u2 : (ZMod (b i))ˣ := Units.mk0 (2 : ZMod (b i)) h2_ne
        let uw : (ZMod (b i))ˣ := Units.mk0 w hw_ne
        have hu_eq : uw ^ (l i : ℤ) = u2 ^ (Module.finrank ℚ K : ℤ) := by
          ext; simpa [u2, uw] using hw
        let x2 : (ZMod (b i))ˣ := u2 ^ (Nat.gcdA (l i) (Module.finrank ℚ K)) *
          uw ^ (Nat.gcdB (l i) (Module.finrank ℚ K))
        have hx2_pow : x2 ^ (l i : ℤ) = u2 := by
          have hexp : Nat.gcdA (l i) (Module.finrank ℚ K) * (l i : ℤ) +
              (Module.finrank ℚ K : ℤ) * Nat.gcdB (l i) (Module.finrank ℚ K) = 1 := by
            linear_combination -hbez
          calc x2 ^ (l i : ℤ)
              = u2 ^ (Nat.gcdA (l i) (Module.finrank ℚ K) * (l i : ℤ)) *
                  (uw ^ (l i : ℤ)) ^ (Nat.gcdB (l i) (Module.finrank ℚ K)) := by
                dsimp only [x2]
                rw [mul_zpow, ← zpow_mul u2, ← zpow_mul uw, mul_comm (Nat.gcdB _ _), zpow_mul uw]
            _ = u2 ^ (Nat.gcdA (l i) (Module.finrank ℚ K) * (l i : ℤ) +
                  (Module.finrank ℚ K : ℤ) * Nat.gcdB (l i) (Module.finrank ℚ K)) := by
                rw [hu_eq, ← zpow_mul, ← zpow_add]
            _ = u2 := by rw [hexp, zpow_one]
        apply (hb i).2.2.2
        refine ⟨(x2 : ZMod (b i)), ?_⟩
        have h1 := congrArg Units.val hx2_pow
        simpa [u2] using h1
  · intro hok
    have hInf := hPartB {m} (Finset.singleton_nonempty m) (by
      intro m' hm'
      rw [Finset.mem_singleton.mp hm']
      exact ⟨hm_pos, hok⟩)
    obtain ⟨q, hqS, hqAll⟩ := hInf.nonempty
    obtain ⟨x, hxO, y, -, hqyO, hxy⟩ := hqAll m (Finset.mem_singleton_self m)
    have hq_ne : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (hS_prime q hqS).ne_zero
    have hyL : y ∈ L := by
      have hy_eq : y = ((q : K) * y) * (q : K)⁻¹ := by
        rw [mul_comm (q : K) y, mul_assoc, mul_inv_cancel₀ hq_ne, mul_one]
      rw [hy_eq]
      exact L.mul_mem (Algebra.subset_adjoin (Or.inl hqyO))
        (Algebra.subset_adjoin (Or.inr ⟨q, hqS, rfl⟩))
    exact ⟨x, Algebra.subset_adjoin (Or.inl hxO), y, hyL, hxy⟩

end
end PSD
