import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_009
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_017
import Conjectures.CenterManuscripts.BaysDagger.B_017
import Conjectures.CenterManuscripts.BaysDagger.B_017
import Conjectures.CenterManuscripts.BaysDagger.B_014
import Conjectures.CenterManuscripts.BaysDagger.B_014

section BaysSec_169













 

open Height Real NumberField

namespace Matveev.Baker.AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}

 
theorem log_norm_f_box_ge (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {L T l : ℕ} {B X : ℝ} (hB : 1 ≤ B) (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, logHeight₁ (A.α r) ≤ B) (hαn : logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, logHeight₁ (A.β r) ≤ B) (hβ₀ : logHeight₁ A.β₀ ≤ B)
    (P : ℕ) (hP : 1 ≤ P) (p : Idx N → ℤ) (hp : ∀ j ∈ box N L, (p j).natAbs ≤ P)
    (hLX : (L : ℝ) + 1 ≤ X) (hTX : (T : ℝ) + 1 ≤ X) (hlX : (l : ℝ) + 1 ≤ X)
    {m₀ : ℕ} {m : Fin N → ℕ} (hm : m₀ + ∑ r, m r ≤ T)
    (hf : (A.toData σ ℓ).f (box N L) (fun j ↦ (p j : ℂ)) m₀ m l ≠ 0) :
    -(2 * T * B + Module.finrank ℚ K * ((N + 3 + 2 * T + L) * log (4 * B ^ 2 * X) + log P) +
        l * L * (N + 1) * B) ≤
      log ‖(A.toData σ ℓ).f (box N L) (fun j ↦ (p j : ℂ)) m₀ m l‖ := by
  have hB0 : 0 ≤ B := by linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hX1 : 1 ≤ X := by linarith
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  set E := 4 * B ^ 2 * X with hE
  have hE1 : 1 ≤ E := by nlinarith
  have hXE : X ≤ E := by nlinarith
  have hm₀T : (m₀ : ℝ) ≤ T := by exact_mod_cast (by omega : m₀ ≤ T)
  have h1 := log_norm_f_natCast_ge hℓ hℓn hrel (box N L) p m₀ m l hf
  have h2 := A.logHeight₁_ξ_le_places (box N L) p (l := l) (m₀ := m₀) m
    (fun j hj ↦ mem_box.mp hj) hp
  have hmT : ((m₀ : ℕ) : ℝ) + ∑ r, (m r : ℝ) ≤ T := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
  
  have h3 : -(T * B) ≤ ∑ r, (m r : ℝ) * log ‖ℓ r‖ := by
    have : ∑ r, (m r : ℝ) * (-B) ≤ ∑ r, (m r : ℝ) * log ‖ℓ r‖ :=
      Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
        (by linarith [neg_abs_le (log ‖ℓ r‖), hlogℓ r]) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul] at this
    nlinarith
  
  have h4 : ((l * L : ℕ) : ℝ) * (logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r)) ≤
      l * L * (N + 1) * B := by
    have hs : ∑ r, logHeight₁ (A.α r) ≤ N * B := by
      simpa using Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hα r
    push_cast
    have : (0 : ℝ) ≤ l * L := by positivity
    nlinarith
  
  have h5 : (m₀ : ℝ) * logHeight₁ A.β₀ + ∑ r, (m r : ℝ) * logHeight₁ (A.β r) ≤ T * B := by
    have hs : ∑ r, (m r : ℝ) * logHeight₁ (A.β r) ≤ (∑ r, (m r : ℝ)) * B := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hβ r) (Nat.cast_nonneg _)
    nlinarith
  
  have h6 : log (max ((((box N L).card * P * (m₀ + 1) * qBound L l m₀ *
      (2 * L) ^ (∑ r, m r) : ℕ)) : ℝ) 1) ≤ ((N : ℝ) + 3 + 2 * T + L) * log E + log P := by
    have hPE : (1 : ℝ) ≤ P * E ^ (N + 3 + 2 * T + L) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hP)
      (one_le_pow₀ hE1)
    have hLE : (L : ℝ) + 1 ≤ E := by nlinarith
    have h2LE : 2 * (L : ℝ) ≤ E := by nlinarith
    have h2LE' : 2 * (L : ℝ) ≤ E := h2LE
    have hx : ((((box N L).card * P * (m₀ + 1) * qBound L l m₀ *
        (2 * L) ^ (∑ r, m r) : ℕ)) : ℝ) ≤ P * E ^ (N + 3 + 2 * T + L) := by
      simp only [card_box, qBound]
      push_cast
      have e1 : ((L : ℝ) + 1) ^ (N + 2) ≤ E ^ (N + 2) := pow_le_pow_left₀ (by positivity) hLE _
      have e2 : (m₀ : ℝ) + 1 ≤ E := by linarith
      have e3 : (2 : ℝ) ^ m₀ * (L : ℝ) ^ m₀ ≤ E ^ T := by
        rw [← mul_pow]
        exact (pow_le_pow_left₀ (by positivity) h2LE _).trans (pow_le_pow_right₀ hE1 (by omega))
      have e4 : ((l : ℝ) + 1) ^ L ≤ E ^ L := pow_le_pow_left₀ (by positivity) (by nlinarith) _
      have e5 : (2 * (L : ℝ)) ^ (∑ r, m r) ≤ E ^ T :=
        (pow_le_pow_left₀ (by positivity) h2LE _).trans (pow_le_pow_right₀ hE1 (by omega))
      calc ((L : ℝ) + 1) ^ (N + 2) * P * (m₀ + 1) * (2 ^ m₀ * L ^ m₀ * (l + 1) ^ L) *
            (2 * L) ^ (∑ r, m r)
          ≤ E ^ (N + 2) * P * E * (E ^ T * E ^ L) * E ^ T := by gcongr
        _ = P * E ^ (N + 3 + 2 * T + L) := by ring
    have hP0 : (P : ℝ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
    calc log (max ((((box N L).card * P * (m₀ + 1) * qBound L l m₀ *
          (2 * L) ^ (∑ r, m r) : ℕ)) : ℝ) 1)
        ≤ log (P * E ^ (N + 3 + 2 * T + L)) :=
          log_le_log (lt_max_of_lt_right one_pos) (max_le hx hPE)
      _ = _ := by
          rw [log_mul hP0 (pow_pos (by linarith) _).ne', log_pow]
          push_cast
          ring
  have hD : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  have h7 := mul_le_mul_of_nonneg_left h6 hD
  linarith

end Matveev.Baker.AlgData
end BaysSec_169

section BaysSec_170

open Filter

namespace Q475

variable {ι : Type} {n r : ℕ}

 
theorem germHom_polynomial_eval (U : Ultrafilter ι) (x : ι → ℂ) (p : Polynomial ℂ) :
    germHom U (fun i => p.eval (x i)) = Polynomial.aeval (germHom U x) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, map_add]
    change germHom U ((fun i => p.eval (x i)) + (fun i => q.eval (x i))) = _
    rw [map_add, hp, hq]
  | monomial d a =>
    simp only [Polynomial.eval_monomial, Polynomial.aeval_monomial]
    change germHom U ((fun _ => a) * x ^ d) = _
    rw [map_mul, germHom_const, map_pow]


 
theorem slow_bridge (H : LaurentLog) (U : Ultrafilter ι)
    (m : ι → (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ))
    (α : Fin r → ℂ) (hα : ∀ t, α t ≠ 0)
    (hi : ∀ z : Fin r → ℤ, (∏ t, α t ^ z t) = 1 → ∀ t, z t = 0)
    (ζ : (Fin n → ℤ) → ℂ) (χ : (Fin n → ℤ) → Ultra U)
    (hdiv : ∀ v, v ≠ 0 → Tendsto (fun i => ‖m i v‖) (U : Filter ι) atTop)
    (hformula : ∀ v, χ v = germHom U (fun i => ζ v * ∏ t, α t ^ (m i v t))) :
    ∀ L : Submodule ℤ (Fin n → ℤ), L ≠ ⊥ →
      ∃ K : Submodule ℤ (Fin n → ℤ), K ≤ L ∧ Module.finrank ℤ K < Module.finrank ℤ L ∧
        ∀ u ∈ L, ∀ j : Fin r, ¬ IsAlgebraic ℂ (germHom U (fun i => (m i u j : ℂ))) →
        ∀ (S : Finset (Fin n → ℤ)) (p : (Fin n → ℤ) → Polynomial ℂ), S.Nonempty →
          (∀ v ∈ S, v ∈ L ∧ p v ≠ 0) →
          (∑ v ∈ S, Polynomial.aeval (germHom U (fun i => (m i u j : ℂ))) (p v) * χ v) = 0 →
          (∀ R : Finset (Fin n → ℤ), R ⊂ S → R.Nonempty →
            (∑ v ∈ R, Polynomial.aeval (germHom U (fun i => (m i u j : ℂ))) (p v) * χ v) ≠ 0) →
          ∀ v ∈ S, ∀ w ∈ S, v - w ∈ K := by
  classical
  intro L hL
  obtain ⟨s, g, K, hg, hspan, hKL, hrank, _, _, hslow⟩ :=
    slow_growth U m L hL (fun v _ => hdiv v)
  have hgen : L = Submodule.span ℤ (Set.range g) := by
    apply le_antisymm
    · intro v hv
      obtain ⟨a, ha⟩ := hspan v hv
      rw [ha]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
    · apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact hg k
  refine ⟨K, hKL, hrank, ?_⟩
  intro u hu j _ S p hS hp he hmin
  obtain ⟨C, _, hbound⟩ := laurent_support_bound H α hα hi ζ L g hgen u hu j S hS
    (fun v hv => (hp v hv).1) p
  let x : ι → ℂ := fun i => (m i u j : ℂ)
  let f : (Fin n → ℤ) → ι → ℂ := fun v i =>
    (p v).eval (x i) * (ζ v * ∏ t, α t ^ (m i v t))
  have hsum (R : Finset (Fin n → ℤ)) :
      (∑ v ∈ R, germHom U (f v)) =
        ∑ v ∈ R, Polynomial.aeval (germHom U x) (p v) * χ v := by
    refine Finset.sum_congr rfl fun v _ => ?_
    change germHom U ((fun i => (p v).eval (x i)) *
      (fun i => ζ v * ∏ t, α t ^ (m i v t))) = _
    rw [map_mul, germHom_polynomial_eval, hformula]
  have hev := laurent_eventually_minimal U f S ((hsum S).trans he)
    (fun R hR hne hz => hmin R hR hne ((hsum R).symm.trans hz))
  intro v hv w hw
  refine hslow (v - w) (L.sub_mem (hp v hv).1 (hp w hw).1) ⟨C, ?_⟩
  filter_upwards [hev] with i hi'
  exact hbound (m i) hi'.1 hi'.2 v hv w hw

end Q475
end BaysSec_170

section BaysSec_171

namespace Q475


 
theorem matrix_algebraic {ι : Type} {n r : ℕ} (U : Ultrafilter ι)
    (x : ι → Fin n → ℂ) (β : Fin r → ℂ) (M : ι → Fin n → Fin r → ℤ)
    (k : ι → Fin n → ℤ) (N : ℕ)
    (hy : ∀ a i, IsAlgebraic ℚ (Complex.exp (x a i)))
    (hβ : LinearIndependent (algebraicClosure ℚ ℂ) (Fin.cons (2 * Real.pi * Complex.I : ℂ) β))
    (hM : ∀ a i, (N : ℂ) * x a i =
      (∑ j, (M a i j : ℂ) * β j) + (k a i : ℂ) * (2 * Real.pi * Complex.I))
    (hx : ∀ i, IsAlgebraic (IntermediateField.adjoin ℂ
      (Set.range fun l => germHom U (fun a => Complex.exp (x a l))))
      (germHom U (fun a => x a i))) :
    ∀ i j, IsAlgebraic (IntermediateField.adjoin ℂ
      (Set.range fun l => germHom U (fun a => Complex.exp (x a l))))
      (germHom U (fun a => (M a i j : ℂ))) := by
  intro i j
  have hrow : ∀ a, (N : ℂ) * x a i =
      ∑ l : Fin (r + 1), (Fin.cons (2 * Real.pi * Complex.I : ℂ) β : Fin (r + 1) → ℂ) l *
        ((Fin.cons (k a i) (M a i) : Fin (r + 1) → ℤ) l : ℂ) := by
    intro a
    rw [hM, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [add_comm, mul_comm (k a i : ℂ)]
    congr 1
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h := isAlgebraic_exponent_germ U (fun a => x a i)
    (fun l a => Complex.exp (x a l))
    (Fin.cons (2 * Real.pi * Complex.I : ℂ) β)
    (fun a => Fin.cons (k a i) (M a i)) N
    (fun l a => hy a l) hβ hrow (hx i) j.succ
  simpa only [Fin.cons_succ] using h

end Q475
end BaysSec_171

section BaysSec_172

namespace Q475


 
theorem denominator_bound (HG : Gunaydin) {n r : ℕ}
    (β : Fin r → ℂ) (hli : LinearIndependent ℚ β)
    (B : Finset (ExpBlock n)) (hfull : Submodule.span ℚ (blockDifferences B) = ⊤) :
    ∃ N : ℕ, 0 < N ∧ ∀ Q : Fin n → Fin r → ℚ,
      (∀ b ∈ B, b.Minimal (graph (rationalPoint β Q))) →
      ∀ i j, ∃ a : ℤ, (N : ℚ) * Q i j = a := by
  apply denominator_rows (blockDifferences B) hfull
    (fun Q => ∀ b ∈ B, b.Minimal (graph (rationalPoint β Q)))
  rintro _ ⟨b, hb, v, hv, w, hw, rfl⟩
  obtain ⟨N, hN, h⟩ := HG b.support ⟨v, hv⟩ b.coeff
    (rationalPointLinear β) (exponentLinear β)
  refine ⟨N, hN, ?_⟩
  intro Q hQ j
  have hterm (u) : MvPolynomial.eval (rationalPointLinear β Q) (b.coeff u) *
      Complex.exp (exponentLinear β u Q) = b.term (graph (rationalPoint β Q)) u := by
    rw [exponentLinear_graph]
    rfl
  obtain ⟨a, ha, he⟩ := h Q
    (by simpa only [hterm] using (hQ b hb).2.2.1)
    (by simpa only [hterm] using (hQ b hb).2.2.2)
  choose z hz using ha
  refine ⟨∑ i, (v i - w i) * z i j, ?_⟩
  rw [exponentLinear_difference β hli v w Q a (he v hv w hw) j, Finset.mul_sum,
    Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul, ← hz]
  ring

end Q475
end BaysSec_172

section BaysSec_173

namespace Q475



 
private theorem bp173_dual_integer_rows {m : ℕ} (φ : Module.Dual ℚ (Fin (m + 1) → ℚ))
    (i : Fin (m + 1)) (hi : φ (Pi.single i 1) ≠ 0) :
    ∃ A : Fin m → Fin (m + 1) → ℤ, LinearIndependent ℤ A ∧
      ∀ a, φ (fun j => (A a j : ℚ)) = 0 := by
  let q (a : Fin m) := φ (Pi.single (i.succAbove a) 1) / φ (Pi.single i 1)
  let A (a : Fin m) : Fin (m + 1) → ℤ :=
    Pi.single (i.succAbove a) ((q a).den : ℤ) - Pi.single i (q a).num
  refine ⟨A, Fintype.linearIndependent_iff.mpr ?_, ?_⟩
  · intro c hc a
    have ha := congrFun hc (i.succAbove a)
    rw [Finset.sum_apply, Finset.sum_eq_single a] at ha
    · have hd : ((q a).den : ℤ) ≠ 0 := by exact_mod_cast (q a).den_ne_zero
      simp only [Pi.smul_apply, smul_eq_mul, A, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (i.succAbove_ne a), sub_zero, Pi.zero_apply] at ha
      exact (mul_eq_zero.mp ha).resolve_right hd
    · intro b _ hba
      have hab : i.succAbove a ≠ i.succAbove b :=
        fun h => hba (Fin.succAbove_right_injective h.symm)
      simp [A, hab, i.succAbove_ne a]
    · simp
  · intro a
    have hrow : (fun j => (A a j : ℚ)) =
        ((q a).den : ℚ) • (Pi.single (i.succAbove a) 1 : Fin (m + 1) → ℚ) -
        ((q a).num : ℚ) • (Pi.single i 1 : Fin (m + 1) → ℚ) := by
      funext j
      simp [A, Pi.single_apply, mul_ite]
    have hd : ((q a).den : ℚ) ≠ 0 := by exact_mod_cast (q a).den_ne_zero
    have hnum : ((q a).num : ℚ) = q a * ((q a).den : ℚ) :=
      (div_eq_iff hd).mp (q a).num_div_den
    have hq : q a * φ (Pi.single i 1) = φ (Pi.single (i.succAbove a) 1) :=
      div_mul_cancel₀ _ hi
    rw [hrow, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hnum,
      mul_comm (q a), mul_assoc, hq, sub_self]


 
theorem stabilizer_rows {n : ℕ} (hn : 0 < n) (V : Set (Point n))
    (B : Finset (ExpBlock n)) (hproper : Submodule.span ℚ (blockDifferences B) ≠ ⊤)
    (hst : ∀ z : Fin n → ℂ, (∀ i, z i ≠ 0) →
      (∀ b ∈ B, ∀ u ∈ b.support, ∀ w ∈ b.support, character u z = character w z) →
      z ∈ pureStabilizer V) :
    ∃ (A : Fin (n - 1) → Fin n → ℤ) (z : ℝ → Fin n → ℂ) (i : Fin n),
      LinearIndependent ℤ A ∧ Function.Injective (fun s => z s i) ∧
      (∀ s, z s ∈ pureStabilizer V) ∧ (∀ s a, character (A a) (z s) = 1) := by
  obtain _ | m := n
  · exact absurd hn (lt_irrefl _)
  obtain ⟨φ, hne, hmap⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top hproper.lt_top inferInstance
  obtain ⟨i, hi⟩ : ∃ i, φ (Pi.single i 1) ≠ 0 := by
    by_contra! h
    apply hne
    apply LinearMap.ext
    intro v
    rw [dual_coordinate_sum φ v]
    simp [h]
  obtain ⟨A, hA, hker⟩ := bp173_dual_integer_rows φ i hi
  let z : ℝ → Fin (m + 1) → ℂ := fun s j =>
    Complex.exp ((s * (φ (Pi.single j 1) : ℝ) : ℝ) : ℂ)
  refine ⟨A, z, i, hA, ?_, ?_, ?_⟩
  · intro s t h
    have hreal : (φ (Pi.single i 1) : ℝ) ≠ 0 := by exact_mod_cast hi
    dsimp only [z] at h
    rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.ofReal_inj,
      Real.exp_eq_exp] at h
    exact mul_right_cancel₀ hreal h
  · intro s
    apply hst (z s) (fun _ => Complex.exp_ne_zero _)
    intro b hb u hu w hw
    have heq : φ (fun j => (u j : ℚ)) = φ (fun j => (w j : ℚ)) := by
      rw [← sub_eq_zero, ← map_sub, ← Submodule.mem_bot ℚ, ← hmap, Submodule.mem_map]
      refine ⟨_, Submodule.subset_span ?_, rfl⟩
      refine ⟨b, hb, u, hu, w, hw, ?_⟩
      funext j
      simp only [Pi.sub_apply, Int.cast_sub]
    dsimp only [z]
    rw [character_dual_exp, character_dual_exp, heq]
  · intro s a
    dsimp only [z]
    rw [character_dual_exp, hker]
    simp

end Q475
end BaysSec_173

section BaysSec_174

open Filter

namespace Q475


 
theorem eventually_orders_constant {ι : Type*} {n : ℕ} (U : Ultrafilter ι)
    (B : Finset (ExpBlock n)) (hspan : Submodule.span ℚ (blockDifferences B) = ⊤)
    (z : ι → Fin n → ℤ)
    (hbound : ∀ b ∈ B, ∀ u ∈ b.support, ∀ w ∈ b.support, ∃ C : ℤ,
      ∀ᶠ a in (U : Filter ι), |∑ i, (u i - w i) * z a i| ≤ C) :
    ∃ v : Fin n → ℤ, ∀ᶠ a in (U : Filter ι), z a = v := by
  have hpairs : ∀ᶠ a₀ in (U : Filter ι), ∀ᶠ a in (U : Filter ι),
      ∀ b ∈ B, ∀ u ∈ b.support, ∀ w ∈ b.support,
        (∑ i, (u i - w i) * z a i) = ∑ i, (u i - w i) * z a₀ i := by
    simp only [eventually_all_finset]
    intro b hb u hu w hw
    obtain ⟨C, hC⟩ := hbound b hb u hu w hw
    have hmem : ∀ᶠ a in (U : Filter ι), ∃ t ∈ Set.Icc (-C) C,
        (∑ i, (u i - w i) * z a i) = t :=
      hC.mono fun _ ha => ⟨_, abs_le.mp ha, rfl⟩
    obtain ⟨t, _, ht⟩ := (Ultrafilter.eventually_exists_mem_iff
      (f := U) (P := fun t a => (∑ i, (u i - w i) * z a i) = t)
      (Set.finite_Icc (-C) C)).mp hmem
    exact ht.mono fun _ ha₀ => ht.mono fun _ ha => ha.trans ha₀.symm
  obtain ⟨a₀, ha₀⟩ := hpairs.exists
  refine ⟨z a₀, ha₀.mono fun a ha => sub_eq_zero.mp ?_⟩
  apply blockDifferences_zero B hspan
  intro b hb u hu w hw
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ha b hb u hu w hw, sub_self]

end Q475
end BaysSec_174

section BaysSec_175

namespace Q475


 
theorem stabilizer_coord {n m : ℕ} (V : Set (Point n)) (_ht : Toric V)
    (A : Fin m → Fin n → ℤ) (z : Fin n → ℂ) (hz : z ∈ pureStabilizer V)
    (hA : ∀ a, character (A a) z = 1) (f : V → ℂ) (hf : f ∈ rowCoord V A) :
    f ∈ coord V ∧ ∀ p : V,
      f ⟨(p.val.1, z * p.val.2), (hz.2 p.val).mp p.property⟩ = f p := by
  have hspan (u : Fin n → ℤ) (hu : u ∈ Submodule.span ℤ (Set.range A)) :
      character u z = 1 := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨a, rfl⟩ := hu
      exact hA a
    | zero => simp [character]
    | add u v _ _ hu hv =>
      change (∏ i, z i ^ (u i + v i)) = 1
      simp only [zpow_add₀ (hz.1 _), Finset.prod_mul_distrib]
      change character u z * character v z = 1
      rw [hu, hv, one_mul]
    | smul c u _ hu =>
      calc
        character (c • u) z = character u z ^ c := by
          simp only [character, Pi.smul_apply, smul_eq_mul, ← Finset.prod_zpow, ← zpow_mul,
            mul_comm c]
        _ = 1 := by rw [hu, one_zpow]
  refine ⟨rowCoord_le_coord V A hf, ?_⟩
  unfold rowCoord at hf
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with (⟨u, _, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact fun _ => rfl
    · intro p
      change character u (z * p.val.2) = character u p.val.2
      simp only [character, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
      change character u z * character u p.val.2 = character u p.val.2
      rw [hspan u hu, one_mul]
  | algebraMap c => exact fun _ => rfl
  | add g h _ _ hg hh => exact fun p => congrArg₂ (· + ·) (hg p) (hh p)
  | mul g h _ _ hg hh => exact fun p => congrArg₂ (· * ·) (hg p) (hh p)

end Q475
end BaysSec_175

section BaysSec_176

namespace Q475


 
private theorem bp176_regular_infinite_range {n : ℕ} (V : Set (Point n)) (hir : Irred V)
    (f : V → ℂ) (hf : f ∈ coord V) (hn : ∀ c : ℂ, ∃ p : V, f p ≠ c) :
    (Set.range f).Infinite := by
  classical
  have avoid (S : Finset ℂ) :
      ∃ g : V → ℂ, g ∈ coord V ∧ g ≠ 0 ∧ ∀ p : V, f p ∈ S → g p = 0 := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨p, hp⟩ := hir.1
      refine ⟨1, one_mem _, ?_, by simp⟩
      exact fun h => one_ne_zero (congrFun h (⟨p, hp⟩ : V) : (1 : ℂ) = 0)
    | @insert c S hc ih =>
      obtain ⟨g, hg, hg0, hz⟩ := ih
      have hreg := (coord V).sub_mem hf ((coord V).algebraMap_mem c)
      have hne : f - algebraMap ℂ (V → ℂ) c ≠ 0 := by
        obtain ⟨p, hp⟩ := hn c
        exact fun e => hp (congrFun (sub_eq_zero.mp e) p)
      refine ⟨_, mul_mem hreg hg, hir.2 _ _ hreg hg hne hg0, ?_⟩
      intro p hp
      change (f p - c) * g p = 0
      rcases Finset.mem_insert.mp hp with h | h
      · rw [h, sub_self, zero_mul]
      · rw [hz p h, mul_zero]
  intro hfin
  obtain ⟨g, _, hg, hz⟩ := avoid hfin.toFinset
  exact hg (baysFunext fun p => hz p (hfin.mem_toFinset.mpr (Set.mem_range_self p)))

theorem stabilizer_one (V : Set (Point 1)) (hir : Irred V) (ha : AddFree V) :
    AlgebraicIndependent ℂ
      (fun (_ : Fin 1) (p : V) => addForm (fun _ : Fin 1 => (1 : ℤ)) p.val.1) := by
  let f := fun p : V => addForm (fun _ : Fin 1 => (1 : ℤ)) p.val.1
  have hrow : (fun _ : Fin 1 => (1 : ℤ)) ≠ 0 :=
    fun he => one_ne_zero (congrFun he 0 : (1 : ℤ) = 0)
  have hi := bp176_regular_infinite_range V hir f (addForm_mem_coord V _) (ha _ hrow)
  apply algebraicIndependent_unique_type_iff.mpr
  change Transcendental ℂ f
  apply transcendental_iff.mpr
  intro P hP
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine hi.mono ?_
  rintro _ ⟨p, rfl⟩
  change Polynomial.eval (f p) P = 0
  have he := Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℂ (fun _ : V => ℂ) p) f P
  rw [hP, map_zero] at he
  exact he

end Q475
end BaysSec_176

section BaysSec_177




 





































































 

public section

namespace exteriorPower

open Matrix Module



 

section Dual

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]



 
end Dual
end exteriorPower
end
section BaysRootTmp_177_97
open exteriorPower
open Matrix Module
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem Pi.basisFun_toDual_apply (x y : ι → R) :
    (Pi.basisFun R ι).toDual x y = x ⬝ᵥ y := by
  conv_lhs => rw [← (Pi.basisFun R ι).sum_repr y]
  rw [map_sum]
  simp only [map_smul, Basis.toDual_apply_left, Pi.basisFun_repr, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end BaysRootTmp_177_97
section
namespace exteriorPower
open Matrix Module
section Dual
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

end Dual

section Basis

variable {R : Type*} [CommRing R] {ι : Type*} [Finite ι] [LinearOrder ι]



 
private lemma bp177_pairingDual_map_toDual_basis (k : ℕ) (s : Set.powersetCard ι k)
    (y : ⋀[R]^k (ι → R)) :
    pairingDual R (ι → R) k
        (map k (Pi.basisFun R ι).toDual ((Pi.basisFun R ι).exteriorPower k s)) y
      = ((Pi.basisFun R ι).exteriorPower k).repr y s := by
  rw [basis_apply, map_apply_ιMulti_family,
    show (Pi.basisFun R ι).toDual ∘ (Pi.basisFun R ι) = (Pi.basisFun R ι).coord from
      funext fun i ↦ Basis.coe_toDual_self _ i, basis_repr_apply]
  rfl

end Basis

section CauchyBinet

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}


 
private lemma bp177_pairingDual_map_toDual (k : ℕ) (x y : ⋀[R]^k (ι → R)) :
    pairingDual R (ι → R) k (map k (Pi.basisFun R ι).toDual x) y
      = ∑ s : Set.powersetCard ι k, ((Pi.basisFun R ι).exteriorPower k).repr x s *
          ((Pi.basisFun R ι).exteriorPower k).repr y s := by
  conv_lhs => rw [← ((Pi.basisFun R ι).exteriorPower k).sum_repr x]
  rw [map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, bp177_pairingDual_map_toDual_basis, smul_eq_mul]



 
theorem sum_plucker_mul_plucker (k : ℕ) (v w : Fin k → (ι → R)) :
    ∑ s : Set.powersetCard ι k, plucker k v s * plucker k w s
      = (Matrix.of fun i j ↦ v i ⬝ᵥ w j).det := by
  have h := bp177_pairingDual_map_toDual k (ιMulti R k v) (ιMulti R k w)
  rw [map_apply_ιMulti, pairingDual_ιMulti_ιMulti] at h
  simp only [plucker, Basis.equivFun_apply]
  rw [← h]
  simp only [Function.comp_apply, Pi.basisFun_toDual_apply]
  rw [← Matrix.det_transpose (Matrix.of fun i j ↦ v i ⬝ᵥ w j)]
  rfl


 
theorem plucker_map {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) (v : Fin k → (ι → R))
    (s : Set.powersetCard ι k) : plucker k (fun i ↦ f ∘ v i) s = f (plucker k v s) := by
  rw [plucker_apply, plucker_apply, RingHom.map_det]
  rfl

end CauchyBinet

end exteriorPower

namespace Matrix

open Module exteriorPower



 

section CauchyBinet

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

 
theorem plucker_row_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix (Fin m) ι R)
    (s : Set.powersetCard ι m) : plucker m (A.map f).row s = f (plucker m A.row s) :=
  plucker_map f m A.row s



 
theorem det_mul_transpose_eq_sum_plucker (A B : Matrix (Fin m) ι R) :
    (A * Bᵀ).det = ∑ s : Set.powersetCard ι m, plucker m A.row s * plucker m B.row s :=
  (sum_plucker_mul_plucker m A.row B.row).symm



 
theorem det_mul_eq_sum_plucker (A : Matrix (Fin m) ι R) (B : Matrix ι (Fin m) R) :
    (A * B).det = ∑ s : Set.powersetCard ι m, plucker m A.row s * plucker m B.col s := by
  conv_lhs => rw [← Matrix.transpose_transpose B]
  exact (sum_plucker_mul_plucker m A.row Bᵀ.row).symm


 
theorem det_mul_transpose_eq_sum_det_submatrix (A B : Matrix (Fin m) ι R) :
    (A * Bᵀ).det = ∑ s : Set.powersetCard ι m,
      (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det *
        (B.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [det_mul_transpose_eq_sum_plucker]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [plucker_row_eq_det_submatrix, plucker_row_eq_det_submatrix]


 
theorem det_mul_eq_sum_det_submatrix (A : Matrix (Fin m) ι R) (B : Matrix ι (Fin m) R) :
    (A * B).det = ∑ s : Set.powersetCard ι m,
      (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det *
        (B.submatrix ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s)) id).det := by
  rw [det_mul_eq_sum_plucker]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [plucker_row_eq_det_submatrix, show B.col = Bᵀ.row from rfl, plucker_row_eq_det_submatrix,
    ← Matrix.det_transpose (B.submatrix _ id), Matrix.transpose_submatrix]

end CauchyBinet



 

section Gram

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}



 
theorem det_mul_transpose_self_eq_sum_sq (A : Matrix (Fin m) ι R) :
    (A * Aᵀ).det = ∑ s : Set.powersetCard ι m, plucker m A.row s ^ 2 := by
  rw [det_mul_transpose_eq_sum_plucker]
  exact Finset.sum_congr rfl fun s _ ↦ (sq _).symm

variable {S : Type*} [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]

 
theorem det_mul_transpose_self_nonneg (A : Matrix (Fin m) ι S) : 0 ≤ (A * Aᵀ).det := by
  rw [det_mul_transpose_self_eq_sum_sq]
  exact Finset.sum_nonneg fun s _ ↦ sq_nonneg _

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]


 
theorem det_mul_transpose_self_eq_zero_iff (A : Matrix (Fin m) ι K) :
    (A * Aᵀ).det = 0 ↔ ¬ LinearIndependent K A.row := by
  rw [det_mul_transpose_self_eq_sum_sq, ← plucker_eq_zero_iff m A.row,
    Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ sq_nonneg _]
  simp [funext_iff]


 
theorem det_mul_transpose_self_pos_iff (A : Matrix (Fin m) ι K) :
    0 < (A * Aᵀ).det ↔ LinearIndependent K A.row :=
  ⟨fun h ↦ by
    by_contra hA
    exact h.ne' ((det_mul_transpose_self_eq_zero_iff A).2 hA),
   fun hA ↦ lt_of_le_of_ne (det_mul_transpose_self_nonneg A)
    (Ne.symm fun h ↦ (det_mul_transpose_self_eq_zero_iff A).1 h hA)⟩

 
theorem linearIndependent_row_iff_det_mul_transpose_self_ne_zero (A : Matrix (Fin m) ι K) :
    LinearIndependent K A.row ↔ (A * Aᵀ).det ≠ 0 :=
  ⟨fun hA h ↦ (det_mul_transpose_self_eq_zero_iff A).1 h hA,
   fun h ↦ not_not.1 fun hA ↦ h ((det_mul_transpose_self_eq_zero_iff A).2 hA)⟩

end Gram



 

section Star

variable {R : Type*} [CommRing R] [StarRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}


 
theorem det_mul_conjTranspose_self_eq_sum (A : Matrix (Fin m) ι R) :
    (A * Aᴴ).det =
      ∑ s : Set.powersetCard ι m, plucker m A.row s * star (plucker m A.row s) := by
  rw [show Aᴴ = (A.map (starRingEnd R))ᵀ from rfl, det_mul_transpose_eq_sum_plucker]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [plucker_row_map]; rfl

variable {K : Type*} [RCLike K]


 
theorem det_mul_conjTranspose_self_eq_sum_sq_norm (A : Matrix (Fin m) ι K) :
    (A * Aᴴ).det = ((∑ s : Set.powersetCard ι m, ‖plucker m A.row s‖ ^ 2 : ℝ) : K) := by
  rw [det_mul_conjTranspose_self_eq_sum]
  push_cast
  exact Finset.sum_congr rfl fun s _ ↦ RCLike.mul_conj _

end Star

end Matrix

namespace NumberField.InfinitePlace

open Matrix exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}





 
theorem det_map_embedding_mul_conjTranspose_self (v : InfinitePlace K) (A : Matrix (Fin m) ι K) :
    ((A.map v.embedding) * (A.map v.embedding)ᴴ).det
      = ((∑ s : Set.powersetCard ι m, v (plucker m A.row s) ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_mul_conjTranspose_self_eq_sum_sq_norm]
  exact congrArg _ (Finset.sum_congr rfl fun s _ ↦ by
    rw [Matrix.plucker_row_map, norm_embedding_eq])

end NumberField.InfinitePlace

section Examples

open Matrix exteriorPower




 
example : (∑ s : Set.powersetCard (Fin 3) 2,
    plucker 2 (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row s ^ 2) = 14 := by
  rw [← Matrix.det_mul_transpose_self_eq_sum_sq, Matrix.det_fin_two]
  norm_num [Matrix.mul_apply, Fin.sum_univ_succ]



 
example : ((Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ)ᵀ *
    (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ)).det = 0 := by
  rw [Matrix.det_fin_three]
  norm_num [Matrix.mul_apply, Fin.sum_univ_succ]


 
example {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}
    (A B : Matrix (Fin m) ι R) (C : Matrix (Fin m) ι ℂ) :
    (A * Bᵀ).det = ∑ s : Set.powersetCard ι m, plucker m A.row s * plucker m B.row s ∧
      (A * Aᵀ).det = ∑ s : Set.powersetCard ι m, plucker m A.row s ^ 2 ∧
      (C * Cᴴ).det = ((∑ s : Set.powersetCard ι m, ‖plucker m C.row s‖ ^ 2 : ℝ) : ℂ) :=
  ⟨Matrix.det_mul_transpose_eq_sum_plucker A B, Matrix.det_mul_transpose_self_eq_sum_sq A,
    Matrix.det_mul_conjTranspose_self_eq_sum_sq_norm C⟩

end Examples

end
end BaysSec_177

section BaysSec_178




 









































































 

public section

open Finset Module Set.powersetCard exteriorPower

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*}





 
theorem mulHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K} (h : ∀ i, y i = x i ∨ y i = -x i) :
    mulHeight y = mulHeight x := by
  have hv (v : AbsoluteValue K ℝ) (i : ι) : v (y i) = v (x i) := by
    rcases h i with hi | hi
    · rw [hi]
    · rw [hi, v.map_neg]
  have hzero : y = 0 ↔ x = 0 := by
    simp only [funext_iff, Pi.zero_apply]
    refine ⟨fun h0 i ↦ ?_, fun h0 i ↦ ?_⟩ <;> rcases h i with hi | hi
    · rw [← hi]; exact h0 i
    · have := h0 i; rw [hi, neg_eq_zero] at this; exact this
    · rw [hi, h0 i]
    · rw [hi, h0 i, neg_zero]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hzero.2 rfl]
  · have hy : y ≠ 0 := fun h0 ↦ hx (hzero.1 h0)
    rw [mulHeight_eq hx, mulHeight_eq hy]
    congr 1
    · exact congrArg Multiset.prod (Multiset.map_congr rfl fun v _ ↦ iSup_congr (hv v))
    · exact finprod_congr fun v ↦ iSup_congr (hv v.val)

 
theorem logHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K} (h : ∀ i, y i = x i ∨ y i = -x i) :
    logHeight y = logHeight x := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    mulHeight_eq_of_forall_eq_or_eq_neg h]

end Height

namespace NumberField

variable {K : Type*} [Field K] {ι : Type*}

section Arakelov

variable [NumberField K] [Fintype ι]



 
theorem arakelovMulHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K}
    (h : ∀ i, y i = x i ∨ y i = -x i) : arakelovMulHeight y = arakelovMulHeight x := by
  have hinf (v : InfinitePlace K) (i : ι) : v (y i) = v (x i) := by
    rcases h i with hi | hi
    · rw [hi]
    · rw [hi]; exact v.1.map_neg _
  have hfin (v : FinitePlace K) (i : ι) : v (y i) = v (x i) := by
    rcases h i with hi | hi
    · rw [hi]
    · rw [hi]; simp
  have hzero : y = 0 ↔ x = 0 := by
    simp only [funext_iff, Pi.zero_apply]
    refine ⟨fun h0 i ↦ ?_, fun h0 i ↦ ?_⟩ <;> rcases h i with hi | hi
    · rw [← hi]; exact h0 i
    · have := h0 i; rw [hi, neg_eq_zero] at this; exact this
    · rw [hi, h0 i]
    · rw [hi, h0 i, neg_zero]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hzero.2 rfl]
  · have hy : y ≠ 0 := fun h0 ↦ hx (hzero.1 h0)
    rw [arakelovMulHeight_eq hx, arakelovMulHeight_eq hy]
    congr 1
    · exact Finset.prod_congr rfl fun v _ ↦ by
        rw [Finset.sum_congr rfl fun i _ ↦ by rw [hinf v i]]
    · exact finprod_congr fun v ↦ iSup_congr (hfin v)

 
theorem arakelovLogHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K}
    (h : ∀ i, y i = x i ∨ y i = -x i) : arakelovLogHeight y = arakelovLogHeight x := by
  rw [arakelovLogHeight, arakelovLogHeight, arakelovMulHeight_eq_of_forall_eq_or_eq_neg h]

end Arakelov

section Absolute

variable [CharZero K] [Finite ι]



 
theorem absMulHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K} (h : ∀ i, y i = x i ∨ y i = -x i) :
    absMulHeight y = absMulHeight x := by
  by_cases hx : ∀ i, IsIntegral ℚ (x i)
  · have hmem (i : ι) : y i ∈ IntermediateField.adjoin ℚ (Set.range x) := by
      rcases h i with hi | hi
      · exact hi ▸ IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
      · exact hi ▸ neg_mem (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)
    have hmemx (i : ι) : x i ∈ IntermediateField.adjoin ℚ (Set.range x) :=
      IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range x)) :=
      IntermediateField.finiteDimensional_adjoin fun z hz ↦ by
        obtain ⟨i, rfl⟩ := hz; exact hx i
    have : NumberField (IntermediateField.adjoin ℚ (Set.range x)) := {}
    rw [absMulHeight_eq_of_mem hmem, absMulHeight_eq_of_mem hmemx]
    refine congrArg (· ^ _) (Height.mulHeight_eq_of_forall_eq_or_eq_neg fun i ↦ ?_)
    rcases h i with hi | hi
    · exact Or.inl (Subtype.ext hi)
    · exact Or.inr (Subtype.ext hi)
  · have hy : ¬ ∀ i, IsIntegral ℚ (y i) := fun hy ↦ hx fun i ↦ by
      rcases h i with hi | hi
      · exact hi ▸ hy i
      · have := (hy i).neg
        rwa [hi, neg_neg] at this
    rw [absMulHeight_eq_one_of_not_isIntegral hx, absMulHeight_eq_one_of_not_isIntegral hy]

 
theorem absLogHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K} (h : ∀ i, y i = x i ∨ y i = -x i) :
    absLogHeight y = absLogHeight x := by
  rw [absLogHeight_eq_log_absMulHeight, absLogHeight_eq_log_absMulHeight,
    absMulHeight_eq_of_forall_eq_or_eq_neg h]

end Absolute

end NumberField

namespace Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {k l : ℕ}



 
private lemma bp178_mul_eq_submatrix_mul_submatrix {m p r : Type*} [Fintype r]
    (X : Matrix m ι R) (Y : Matrix ι p R) (e : r ≃ ι) :
    X * Y = X.submatrix id e * Y.submatrix e id := by
  rw [Matrix.submatrix_mul_equiv X Y id e id, Matrix.submatrix_id_id]

variable [LinearOrder ι]



 
private noncomputable def bp178_enumEquiv {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) :
    Fin k ⊕ Fin l ≃ ι :=
  (Equiv.sumCongr (s.orderIsoOfFin hs).toEquiv
    ((sᶜ.orderIsoOfFin hsc).toEquiv.trans
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl))).trans (Equiv.sumCompl (· ∈ s))

private lemma bp178_enumEquiv_inl {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) (a : Fin k) :
    bp178_enumEquiv hs hsc (Sum.inl a) = s.orderEmbOfFin hs a :=
  Finset.coe_orderIsoOfFin_apply s hs a

private lemma bp178_enumEquiv_inr {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) (b : Fin l) :
    bp178_enumEquiv hs hsc (Sum.inr b) = sᶜ.orderEmbOfFin hsc b :=
  Finset.coe_orderIsoOfFin_apply sᶜ hsc b





 
private theorem bp178_det_submatrix_inl_eq_mul (C D : Matrix (Fin k ⊕ Fin l) ι R) (hCD : C * Dᵀ = 1)
    {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) :
    ((C.submatrix Sum.inl id).submatrix id (s.orderEmbOfFin hs)).det
      = (C.submatrix id (bp178_enumEquiv hs hsc)).det *
          ((D.submatrix Sum.inr id).submatrix id (sᶜ.orderEmbOfFin hsc)).det := by
  classical
  have hdual (r c : Fin k ⊕ Fin l) :
      ∑ i, C r i * D c i = (1 : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) R) r c := by
    rw [← hCD, Matrix.mul_apply]
    rfl
  set E : Matrix ι (Fin k ⊕ Fin l) R :=
    Matrix.of fun i r ↦ Sum.elim (fun a ↦ if i = s.orderEmbOfFin hs a then 1 else 0)
      (fun b ↦ D (Sum.inr b) i) r with hE
  have hCE : C * E = Matrix.fromBlocks
      ((C.submatrix Sum.inl id).submatrix id (s.orderEmbOfFin hs)) 0
      ((C.submatrix Sum.inr id).submatrix id (s.orderEmbOfFin hs)) 1 := by
    ext r c
    rcases c with a | b
    · rcases r with a' | b' <;>
        simp [Matrix.mul_apply, hE, mul_ite, Finset.sum_ite_eq' Finset.univ]
    · rcases r with a' | b' <;>
        simp [Matrix.mul_apply, hE, hdual _ (Sum.inr b), Matrix.one_apply]
  have hEσ : E.submatrix (bp178_enumEquiv hs hsc) id = Matrix.fromBlocks 1
      (Matrix.of fun a' b ↦ D (Sum.inr b) (s.orderEmbOfFin hs a')) 0
      ((D.submatrix Sum.inr id).submatrix id (sᶜ.orderEmbOfFin hsc))ᵀ := by
    ext r c
    rcases r with a' | b' <;> rcases c with a | b
    · simp only [Matrix.submatrix_apply, id_eq, bp178_enumEquiv_inl, hE, Matrix.of_apply, Sum.elim_inl,
        Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      exact if_congr ⟨fun h ↦ (s.orderEmbOfFin hs).injective h, fun h ↦ by rw [h]⟩ rfl rfl
    · simp [hE, bp178_enumEquiv_inl]
    · have hne : sᶜ.orderEmbOfFin hsc b' ≠ s.orderEmbOfFin hs a := by
        intro hcon
        have h1 : sᶜ.orderEmbOfFin hsc b' ∈ sᶜ := sᶜ.orderEmbOfFin_mem hsc b'
        rw [hcon, Finset.mem_compl] at h1
        exact h1 (s.orderEmbOfFin_mem hs a)
      simp [hE, bp178_enumEquiv_inr, hne]
    · simp [hE, bp178_enumEquiv_inr, Matrix.transpose_apply]
  have hdet : (C * E).det = ((C.submatrix Sum.inl id).submatrix id (s.orderEmbOfFin hs)).det := by
    rw [hCE, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  rw [← hdet, bp178_mul_eq_submatrix_mul_submatrix C E (bp178_enumEquiv hs hsc), Matrix.det_mul, hEσ,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_transpose]

end Matrix

namespace Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {r : Type*} [Fintype r] [DecidableEq r]

omit [Fintype ι] in

 
theorem det_submatrix_equiv_eq_or_eq_neg (X : Matrix r ι K) (e₁ e₂ : r ≃ ι) :
    (X.submatrix id e₁).det = (X.submatrix id e₂).det ∨
      (X.submatrix id e₁).det = -(X.submatrix id e₂).det := by
  have h : X.submatrix id e₁ = (X.submatrix id e₂).submatrix id (e₁.trans e₂.symm) := by
    ext i j
    simp
  rw [h, Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e₁.trans e₂.symm)) with hs | hs <;> rw [hs] <;> simp

 
theorem isUnit_det_submatrix_of_mul_transpose_eq_one {C D : Matrix r ι K}
    (hCD : C * Dᵀ = 1) (e : r ≃ ι) : IsUnit (C.submatrix id e).det :=
  IsUnit.of_mul_eq_one ((Dᵀ).submatrix e id).det <| by
    rw [← Matrix.det_mul, ← bp178_mul_eq_submatrix_mul_submatrix, hCD, Matrix.det_one]

omit [Fintype r] in
 
theorem linearIndependent_row_of_mul_transpose_eq_one {C D : Matrix r ι K}
    (hCD : C * Dᵀ = 1) : LinearIndependent K C.row := by
  refine linearIndependent_iff'.2 fun t g hg i hi ↦ ?_
  have h := congrArg (· ⬝ᵥ D.row i) hg
  simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul] at h
  rw [Finset.sum_congr rfl fun j _ ↦ by
    rw [show C.row j ⬝ᵥ D.row i = (C * Dᵀ) j i from rfl, hCD]] at h
  simpa [Matrix.one_apply, Finset.sum_ite_eq' t, hi] using h


 
private lemma bp178_eq_sum_dotProduct_smul_row {C D : Matrix r ι K} (hCD : C * Dᵀ = 1)
    (hcard : Fintype.card r = Fintype.card ι) (x : ι → K) :
    x = ∑ j, (C.row j ⬝ᵥ x) • D.row j := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivOfCardEq hcard
  have hsq : (Dᵀ.submatrix e id) * (C.submatrix id e) = 1 := by
    refine mul_eq_one_comm.1 ?_
    rw [← bp178_mul_eq_submatrix_mul_submatrix, hCD]
  have hDC : Dᵀ * C = 1 := by
    have hsub : (Dᵀ * C).submatrix e e = (Dᵀ.submatrix e id) * (C.submatrix id e) := by
      ext a b
      simp [Matrix.mul_apply]
    have h : (Dᵀ * C).submatrix e e = (1 : Matrix ι ι K).submatrix e e := by
      rw [hsub, hsq, Matrix.submatrix_one_equiv]
    have h2 := congrArg (fun M ↦ M.submatrix e.symm e.symm) h
    simpa [Matrix.submatrix_submatrix] using h2
  funext i
  have hx : x i = ∑ a, (Dᵀ * C) i a * x a := by
    rw [hDC]
    simp [Matrix.one_apply, Finset.sum_ite_eq]
  rw [hx, Finset.sum_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    Matrix.row, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring





 
theorem plucker_inl_eq_or_eq_neg [LinearOrder ι] {k l : ℕ} (C D : Matrix (Fin k ⊕ Fin l) ι K)
    (hCD : C * Dᵀ = 1) (hlk : l + k = Fintype.card ι) (e : Fin k ⊕ Fin l ≃ ι)
    (s : Set.powersetCard ι k) :
    exteriorPower.plucker k (C.submatrix Sum.inl id).row s =
        (C.submatrix id e).det *
          exteriorPower.plucker l (D.submatrix Sum.inr id).row (Set.powersetCard.compl hlk s) ∨
      exteriorPower.plucker k (C.submatrix Sum.inl id).row s =
        -((C.submatrix id e).det *
          exteriorPower.plucker l (D.submatrix Sum.inr id).row (Set.powersetCard.compl hlk s)) := by
  have hs : (s : Finset ι).card = k := Set.powersetCard.card_eq s
  have hsc : ((s : Finset ι))ᶜ.card = l := by
    rw [Finset.card_compl, hs]
    omega
  rw [Matrix.plucker_row_eq_det_submatrix, Matrix.plucker_row_eq_det_submatrix,
    Matrix.bp178_det_submatrix_inl_eq_mul C D hCD hs hsc]
  rcases det_submatrix_equiv_eq_or_eq_neg C (Matrix.bp178_enumEquiv hs hsc) e with hsign | hsign
  · refine Or.inl ?_
    rw [hsign]
    rfl
  · refine Or.inr ?_
    rw [hsign, neg_mul]
    rfl

end Matrix

namespace Submodule

open Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {k l : ℕ}



 
theorem mem_comap_piEquiv_dualAnnihilator {V : Submodule K (ι → K)} {x : ι → K} :
    x ∈ V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap ↔ ∀ v ∈ V, v ⬝ᵥ x = 0 := by
  simp only [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  refine forall₂_congr fun v _ ↦ ?_
  rw [show ((Module.piEquiv ι K K).toLinearMap x) v = Module.piEquiv ι K K x v from rfl,
    Module.piEquiv_apply_apply]
  simp [dotProduct]

omit [Fintype ι] in


 
theorem comap_piEquiv_dualAnnihilator_eq_map [Finite ι] (V : Submodule K (ι → K)) :
    V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap
      = V.dualAnnihilator.map (Module.piEquiv ι K K).symm.toLinearMap := by
  ext x
  rw [Submodule.mem_comap, Submodule.mem_map]
  refine ⟨fun h ↦ ⟨Module.piEquiv ι K K x, h, (Module.piEquiv ι K K).symm_apply_apply x⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  rwa [show (Module.piEquiv ι K K).toLinearMap ((Module.piEquiv ι K K).symm.toLinearMap y) = y from
    (Module.piEquiv ι K K).apply_symm_apply y]

 
private lemma bp178_span_le_ker_piEquiv {s : Set (ι → K)} {x : ι → K} (h : ∀ v ∈ s, v ⬝ᵥ x = 0) :
    span K s ≤ LinearMap.ker (Module.piEquiv ι K K x) := by
  rw [Submodule.span_le]
  intro v hv
  simpa only [SetLike.mem_coe, LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul,
    dotProduct] using h v hv



 
theorem exists_dual_matrices (V : Submodule K (ι → K)) (hk : finrank K V = k)
    (hlk : l + k = Fintype.card ι) :
    ∃ C D : Matrix (Fin k ⊕ Fin l) ι K, C * Dᵀ = 1 ∧
      span K (Set.range (C.submatrix Sum.inl id).row) = V := by
  classical
  obtain ⟨W, hW⟩ := V.exists_isCompl
  have hWrank : finrank K W = l := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, hk, Module.finrank_pi] at h
    omega
  let bV := Module.finBasisOfFinrankEq K V hk
  let bW := Module.finBasisOfFinrankEq K W hWrank
  let c : Module.Basis (Fin k ⊕ Fin l) K (ι → K) :=
    (bV.prod bW).map (V.prodEquivOfIsCompl W hW)
  have hcl (a : Fin k) : c (Sum.inl a) = (bV a : ι → K) := by
    simp only [c, Module.Basis.map_apply]
    rw [show (bV.prod bW) (Sum.inl a) = ((bV a : V), (0 : W)) from
      Prod.ext (bV.prod_apply_inl_fst bW a) (bV.prod_apply_inl_snd bW a)]
    simp [V.coe_prodEquivOfIsCompl' W hW ((bV a : V), (0 : W))]
  refine ⟨Matrix.of fun r ↦ (c r), Matrix.of fun s i ↦ c.coord s (Pi.basisFun K ι i), ?_, ?_⟩
  · ext r s
    rw [Matrix.mul_apply, Matrix.one_apply]
    have : ∑ i, c r i * c.coord s (Pi.basisFun K ι i) = c.coord s (c r) := by
      conv_rhs => rw [← (Pi.basisFun K ι).sum_repr (c r)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, smul_eq_mul, Pi.basisFun_repr]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [this, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  · have hrange : Set.range ((Matrix.of fun r ↦ (c r) : Matrix (Fin k ⊕ Fin l) ι K).submatrix
        Sum.inl id).row = V.subtype '' (Set.range bV) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (baysFunext fun a ↦ hcl a)
    rw [hrange, Submodule.span_image, bV.span_eq, Submodule.map_top,
      Submodule.range_subtype]

variable [LinearOrder ι]

omit [LinearOrder ι] in
 
theorem span_range_inr_row_eq {V : Submodule K (ι → K)} {C D : Matrix (Fin k ⊕ Fin l) ι K}
    (hCD : C * Dᵀ = 1) (hlk : l + k = Fintype.card ι)
    (hV : span K (Set.range (C.submatrix Sum.inl id).row) = V) :
    span K (Set.range (D.submatrix Sum.inr id).row)
      = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap := by
  have hdual (r t : Fin k ⊕ Fin l) :
      C.row r ⬝ᵥ D.row t = (1 : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) K) r t := by
    rw [← hCD]
    rfl
  have hcard : Fintype.card (Fin k ⊕ Fin l) = Fintype.card ι := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx ↦ ?_
  · rintro _ ⟨b, rfl⟩
    rw [SetLike.mem_coe, mem_comap_piEquiv_dualAnnihilator]
    intro v hv
    rw [← hV] at hv
    have hker := bp178_span_le_ker_piEquiv (s := Set.range (C.submatrix Sum.inl id).row)
      (x := (D.submatrix Sum.inr id).row b) (fun y hy ↦ ?_) hv
    · simpa only [LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul, dotProduct]
        using hker
    · obtain ⟨a, rfl⟩ := hy
      rw [show (C.submatrix Sum.inl id).row a ⬝ᵥ (D.submatrix Sum.inr id).row b
        = C.row (Sum.inl a) ⬝ᵥ D.row (Sum.inr b) from rfl, hdual]
      simp
  · rw [mem_comap_piEquiv_dualAnnihilator] at hx
    have hzero (a : Fin k) : C.row (Sum.inl a) ⬝ᵥ x = 0 :=
      hx _ (hV ▸ Submodule.subset_span ⟨a, rfl⟩)
    have hmem : (∑ j, (C.row j ⬝ᵥ x) • D.row j)
        ∈ span K (Set.range (D.submatrix Sum.inr id).row) := by
      rw [Fintype.sum_sum_type]
      simp only [hzero, zero_smul, Finset.sum_const_zero, zero_add]
      exact Submodule.sum_mem _ fun b _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    rwa [← Matrix.bp178_eq_sum_dotProduct_smul_row hCD hcard x] at hmem




 
theorem exists_plucker_eq_plucker_compl (V : Submodule K (ι → K)) (hk : finrank K V = k)
    (hlk : l + k = Fintype.card ι) :
    ∃ (v : Fin k → (ι → K)) (w : Fin l → (ι → K)) (c : K), c ≠ 0 ∧
      LinearIndependent K v ∧ LinearIndependent K w ∧
      span K (Set.range v) = V ∧
      span K (Set.range w) = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap ∧
      ∀ s : Set.powersetCard ι k,
        exteriorPower.plucker k v s
            = c * exteriorPower.plucker l w (Set.powersetCard.compl hlk s) ∨
          exteriorPower.plucker k v s
            = -(c * exteriorPower.plucker l w (Set.powersetCard.compl hlk s)) := by
  classical
  obtain ⟨C, D, hCD, hV⟩ := exists_dual_matrices V hk hlk
  have hcard : Fintype.card (Fin k ⊕ Fin l) = Fintype.card ι := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨e₀⟩ := Fintype.truncEquivOfCardEq hcard
  have hDC : D * Cᵀ = 1 := by
    have h := congrArg Matrix.transpose hCD
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h
  refine ⟨(C.submatrix Sum.inl id).row, (D.submatrix Sum.inr id).row, (C.submatrix id e₀).det,
    (Matrix.isUnit_det_submatrix_of_mul_transpose_eq_one hCD e₀).ne_zero,
    (Matrix.linearIndependent_row_of_mul_transpose_eq_one hCD).comp _ Sum.inl_injective,
    (Matrix.linearIndependent_row_of_mul_transpose_eq_one hDC).comp _ Sum.inr_injective,
    hV, span_range_inr_row_eq hCD hlk hV, fun s ↦ ?_⟩
  have hs : (s : Finset ι).card = k := Set.powersetCard.card_eq s
  have hsc : ((s : Finset ι))ᶜ.card = l := by
    rw [Finset.card_compl, hs]
    omega
  rw [Matrix.plucker_row_eq_det_submatrix, Matrix.plucker_row_eq_det_submatrix,
    Matrix.bp178_det_submatrix_inl_eq_mul C D hCD hs hsc]
  rcases Matrix.det_submatrix_equiv_eq_or_eq_neg C (Matrix.bp178_enumEquiv hs hsc) e₀ with hsign | hsign
  · refine Or.inl ?_
    rw [hsign]
    rfl
  · refine Or.inr ?_
    rw [hsign, neg_mul]
    rfl

end Submodule

namespace Submodule

open Matrix exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]



 
private lemma bp178_exists_plucker_pair (V : Submodule K (ι → K)) :
    ∃ (k l : ℕ) (hlk : l + k = Fintype.card ι) (v : Fin k → (ι → K)) (w : Fin l → (ι → K))
      (c : K), c ≠ 0 ∧ LinearIndependent K v ∧ LinearIndependent K w ∧
      span K (Set.range v) = V ∧
      span K (Set.range w) = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap ∧
      ∀ s : Set.powersetCard ι k,
        plucker k v s = c * plucker l w (Set.powersetCard.compl hlk s) ∨
          plucker k v s = -(c * plucker l w (Set.powersetCard.compl hlk s)) := by
  have hle : Module.finrank K V ≤ Fintype.card ι := by
    have h := V.finrank_le (R := K)
    rwa [Module.finrank_pi] at h
  obtain ⟨v, w, c, hc, hv, hw, hVv, hWw, hpl⟩ :=
    exists_plucker_eq_plucker_compl V (l := Fintype.card ι - Module.finrank K V) rfl (by omega)
  exact ⟨_, _, _, v, w, c, hc, hv, hw, hVv, hWw, hpl⟩

section Relative

variable [Height.AdmissibleAbsValues K]




 
theorem mulHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).mulHeight = V.mulHeight := by
  obtain ⟨k, l, hlk, v, w, c, hc, hv, hw, hVv, hWw, hpl⟩ := bp178_exists_plucker_pair V
  rw [← hWw, ← hVv, mulHeight_span_range hv, mulHeight_span_range hw,
    Height.mulHeight_eq_of_forall_eq_or_eq_neg hpl,
    show (fun s ↦ c * plucker l w (Set.powersetCard.compl hlk s))
      = c • (plucker l w ∘ (Set.powersetCard.compl hlk)) from rfl,
    Height.mulHeight_smul_eq_mulHeight _ hc, Height.mulHeight_comp_equiv]

 
theorem logHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).logHeight = V.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    mulHeight_comap_piEquiv_dualAnnihilator]

end Relative

section Arakelov

variable [NumberField K]



 
theorem arakelovMulHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).arakelovMulHeight =
      V.arakelovMulHeight := by
  obtain ⟨k, l, hlk, v, w, c, hc, hv, hw, hVv, hWw, hpl⟩ := bp178_exists_plucker_pair V
  rw [← hWw, ← hVv, arakelovMulHeight_span_range hv, arakelovMulHeight_span_range hw,
    NumberField.arakelovMulHeight_eq_of_forall_eq_or_eq_neg hpl,
    show (fun s ↦ c * plucker l w (Set.powersetCard.compl hlk s))
      = c • (plucker l w ∘ (Set.powersetCard.compl hlk)) from rfl,
    NumberField.arakelovMulHeight_smul_eq _ hc, NumberField.arakelovMulHeight_comp_equiv]

 
theorem arakelovLogHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).arakelovLogHeight =
      V.arakelovLogHeight := by
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovLogHeight_eq_log_arakelovMulHeight,
    arakelovMulHeight_comap_piEquiv_dualAnnihilator]

end Arakelov

section Absolute

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

 
theorem absMulHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).absMulHeight =
      V.absMulHeight := by
  obtain ⟨k, l, hlk, v, w, c, hc, hv, hw, hVv, hWw, hpl⟩ := bp178_exists_plucker_pair V
  rw [← hWw, ← hVv, absMulHeight_span_range hv, absMulHeight_span_range hw,
    NumberField.absMulHeight_eq_of_forall_eq_or_eq_neg hpl,
    show (fun s ↦ c * plucker l w (Set.powersetCard.compl hlk s))
      = c • (plucker l w ∘ (Set.powersetCard.compl hlk)) from rfl,
    NumberField.absMulHeight_smul_eq _ hc (Algebra.IsAlgebraic.isAlgebraic c),
    NumberField.absMulHeight_comp_equiv]

 
theorem absLogHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).absLogHeight =
      V.absLogHeight := by
  rw [absLogHeight_eq_log_absMulHeight, absLogHeight_eq_log_absMulHeight,
    absMulHeight_comap_piEquiv_dualAnnihilator]

end Absolute

end Submodule

namespace Submodule

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]




 
theorem eq_comap_piEquiv_dualAnnihilator_of_forall_dotProduct_eq_zero
    {V W : Submodule K (ι → K)} (h : ∀ x, x ∈ W ↔ ∀ v ∈ V, v ⬝ᵥ x = 0) :
    W = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap :=
  SetLike.ext fun x ↦ (h x).trans mem_comap_piEquiv_dualAnnihilator.symm

end Submodule

namespace Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : Type*}

omit [LinearOrder ι] in
 
theorem ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator (A : Matrix m ι K) :
    LinearMap.ker A.mulVecLin =
      (Submodule.span K (Set.range A.row)).dualAnnihilator.comap
        (Module.piEquiv ι K K).toLinearMap := by
  refine Submodule.eq_comap_piEquiv_dualAnnihilator_of_forall_dotProduct_eq_zero fun x ↦ ?_
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine ⟨fun h v hv ↦ ?_, fun h ↦ funext fun i ↦ h _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hker := Submodule.bp178_span_le_ker_piEquiv (s := Set.range A.row) (x := x)
    (fun y hy ↦ by obtain ⟨i, rfl⟩ := hy; exact congrFun h i) hv
  simpa only [LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul, dotProduct] using hker

section Relative

variable [Height.AdmissibleAbsValues K]



 
theorem mulHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).mulHeight = (Submodule.span K (Set.range A.row)).mulHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.mulHeight_comap_piEquiv_dualAnnihilator]

 
theorem logHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).logHeight = (Submodule.span K (Set.range A.row)).logHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.logHeight_comap_piEquiv_dualAnnihilator]

end Relative

section Arakelov

variable [NumberField K]


 
theorem arakelovMulHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).arakelovMulHeight =
      (Submodule.span K (Set.range A.row)).arakelovMulHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.arakelovMulHeight_comap_piEquiv_dualAnnihilator]

 
theorem arakelovLogHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).arakelovLogHeight =
      (Submodule.span K (Set.range A.row)).arakelovLogHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.arakelovLogHeight_comap_piEquiv_dualAnnihilator]

end Arakelov

section Absolute

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

 
theorem absMulHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).absMulHeight =
      (Submodule.span K (Set.range A.row)).absMulHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.absMulHeight_comap_piEquiv_dualAnnihilator]

 
theorem absLogHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).absLogHeight =
      (Submodule.span K (Set.range A.row)).absLogHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.absLogHeight_comap_piEquiv_dualAnnihilator]

end Absolute

end Matrix



 

section Examples

open Matrix Submodule

 
private lemma bp178_mulHeight_one_three : Height.mulHeight ![(1 : ℚ), 3] = 3 := by
  have hx : (![(1 : ℚ), 3]) = ((↑) : ℤ → ℚ) ∘ ![(1 : ℤ), 3] := by
    funext i
    fin_cases i <;> simp
  have hs : (⨆ i, |(![(1 : ℤ), 3]) i|) = 3 := by
    refine le_antisymm (ciSup_le fun i ↦ ?_)
      (le_ciSup_of_le (Finite.bddAbove_range _) 1 (by norm_num))
    fin_cases i <;> norm_num
  rw [hx, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hs]
  norm_num

 
private lemma bp178_mulHeight_zero_one : Height.mulHeight ![(0 : ℚ), 1] = 1 := by
  have hx : (![(0 : ℚ), 1]) = ((↑) : ℤ → ℚ) ∘ ![(0 : ℤ), 1] := by
    funext i
    fin_cases i <;> simp
  have hs : (⨆ i, |(![(0 : ℤ), 1]) i|) = 1 := by
    refine le_antisymm (ciSup_le fun i ↦ ?_)
      (le_ciSup_of_le (Finite.bddAbove_range _) 1 (by norm_num))
    fin_cases i <;> norm_num
  rw [hx, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hs]
  norm_num






 
example :
    (LinearMap.ker (Matrix.of ![![(1 : ℚ), 3]] : Matrix (Fin 1) (Fin 2) ℚ).mulVecLin).mulHeight
      = 3 := by
  rw [Matrix.mulHeight_ker_mulVecLin]
  have hrange : Set.range (Matrix.of ![![(1 : ℚ), 3]] : Matrix (Fin 1) (Fin 2) ℚ).row
      = {![(1 : ℚ), 3]} := Set.range_unique
  have hne : ![(1 : ℚ), 3] ≠ 0 := fun h ↦ by simpa using congrFun h 0
  rw [hrange, Submodule.mulHeight_span_singleton hne, bp178_mulHeight_one_three]





 
example : (span ℚ {![(1 : ℚ), 3]}) ⊔ (span ℚ {![(0 : ℚ), 1]}) = ⊤ ∧
    (span ℚ {![(0 : ℚ), 1]}).mulHeight ≠ (span ℚ {![(1 : ℚ), 3]}).mulHeight := by
  constructor
  · refine Submodule.eq_top_iff'.2 fun x ↦ ?_
    have hx : x = x 0 • ![(1 : ℚ), 3] + (x 1 - 3 * x 0) • ![(0 : ℚ), 1] := by
      funext i
      fin_cases i
      · simp
      · simp
        ring
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  · have h0 : ![(0 : ℚ), 1] ≠ 0 := fun h ↦ by simpa using congrFun h 1
    have h1 : ![(1 : ℚ), 3] ≠ 0 := fun h ↦ by simpa using congrFun h 0
    rw [Submodule.mulHeight_span_singleton h0, Submodule.mulHeight_span_singleton h1,
      bp178_mulHeight_zero_one, bp178_mulHeight_one_three]
    norm_num





 
example :
    (LinearMap.ker
        (Matrix.of ![![(1 : ℚ), 1, 1]] : Matrix (Fin 1) (Fin 3) ℚ).mulVecLin).arakelovMulHeight
      = Real.sqrt 3 := by
  have hrange : Set.range (Matrix.of ![![(1 : ℚ), 1, 1]] : Matrix (Fin 1) (Fin 3) ℚ).row
      = {![(1 : ℚ), 1, 1]} := Set.range_unique
  have hne : ![(1 : ℚ), 1, 1] ≠ 0 := fun h ↦ by simpa using congrFun h 0
  rw [Matrix.arakelovMulHeight_ker_mulVecLin, hrange,
    Submodule.arakelovMulHeight_span_singleton hne,
    show ![(1 : ℚ), 1, 1] = 1 from by funext i; fin_cases i <;> rfl,
    NumberField.arakelovMulHeight_one, Fintype.card_fin, NumberField.totalWeight_eq_finrank,
    Module.finrank_self, Nat.cast_one, Real.sqrt_eq_rpow]
  norm_num






 
example : ![(1 : ℂ), Complex.I] ∈
    (Submodule.span ℂ {![(1 : ℂ), Complex.I]}).dualAnnihilator.comap
      (Module.piEquiv (Fin 2) ℂ ℂ).toLinearMap := by
  rw [Submodule.mem_comap_piEquiv_dualAnnihilator]
  intro v hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  simp only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_one]
  rw [mul_assoc, Complex.I_mul_I]
  ring


 
example {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] (V : Submodule K (ι → K)) {m : Type*} (A : Matrix m ι K) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).mulHeight = V.mulHeight ∧
      (LinearMap.ker A.mulVecLin).mulHeight = (span K (Set.range A.row)).mulHeight :=
  ⟨Submodule.mulHeight_comap_piEquiv_dualAnnihilator V, Matrix.mulHeight_ker_mulVecLin A⟩

end Examples
end
end BaysSec_178

section BaysSec_179




 















































 

 public section

open Finset Height AdmissibleAbsValues

namespace MvPolynomial

 

section Support

variable {σ : Type*} [Fintype σ] {R : Type*} [CommSemiring R]

 
theorem card_support_le_prod {d : σ → ℕ} {P : MvPolynomial σ R} (h : ∀ j, P.degreeOf j ≤ d j) :
    (Finset.card P.support) ≤ ∏ j, (d j + 1) := by
  classical
  have hsub : P.support ⊆ Finset.image (boxMonomial d) Finset.univ := fun ν hν ↦ by
    obtain ⟨I, rfl⟩ := mem_range_boxMonomial_of_mem_support h hν
    exact Finset.mem_image.mpr ⟨I, Finset.mem_univ I, rfl⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_image_le) ?_)
  rw [Finset.card_univ, Fintype.card_pi]
  simp

 
theorem card_support_le_two_pow {d : σ → ℕ} {P : MvPolynomial σ R} (h : ∀ j, P.degreeOf j ≤ d j) :
    (Finset.card P.support) ≤ 2 ^ ∑ j, d j := by
  refine le_trans (card_support_le_prod h) ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun j _ ↦ Nat.lt_two_pow_self

end Support

 

section Local

variable {K : Type*} [Field K] {σ ι : Type*} {v : AbsoluteValue K ℝ}

 
theorem bddAbove_range_coeff (P : MvPolynomial σ K) (v : AbsoluteValue K ℝ) :
    BddAbove (Set.range fun ν ↦ v (P.coeff ν)) :=
  Finsupp.bddAbove_range_apply P.coeff v

 
theorem le_iSup_coeff (P : MvPolynomial σ K) (v : AbsoluteValue K ℝ) (ν : σ →₀ ℕ) :
    v (P.coeff ν) ≤ ⨆ ρ, v (P.coeff ρ) :=
  le_ciSup (bddAbove_range_coeff P v) ν

 
theorem iSup_coeff_nonneg (P : MvPolynomial σ K) (v : AbsoluteValue K ℝ) :
    0 ≤ ⨆ ν, v (P.coeff ν) :=
  Real.iSup_nonneg fun _ ↦ v.nonneg _

 
theorem iSup_coeff_neg (P : MvPolynomial σ K) (v : AbsoluteValue K ℝ) :
    (⨆ ν, v ((-P).coeff ν)) = ⨆ ν, v (P.coeff ν) := by
  simp

 
theorem iSup_coeff_one (v : AbsoluteValue K ℝ) :
    (⨆ ν : σ →₀ ℕ, v ((1 : MvPolynomial σ K).coeff ν)) = 1 := by
  classical
  have h0 : v ((1 : MvPolynomial σ K).coeff 0) = 1 := by
    rw [MvPolynomial.coeff_one, ite_eq_left rfl, map_one]
  refine le_antisymm (Real.iSup_le (fun ν ↦ ?_) zero_le_one) (le_of_eq_of_le h0.symm
    (le_iSup_coeff _ v 0))
  rcases eq_or_ne ν 0 with rfl | h
  · exact le_of_eq h0
  · rw [MvPolynomial.coeff_one, ite_eq_right (Ne.symm h), map_zero]
    exact zero_le_one

 
theorem iSup_coeff_prod_le (s : Finset ι) (f : ι → MvPolynomial σ K) {B C : ℝ} (hB : 1 ≤ B)
    (hC : 0 ≤ C) (hsupp : ∀ a ∈ s, ((Finset.card (f a).support) : ℝ) ≤ B)
    (hf : ∀ a ∈ s, (⨆ ν, v ((f a).coeff ν)) ≤ C) :
    (⨆ ν, v ((∏ a ∈ s, f a).coeff ν)) ≤ (B * C) ^ (Finset.card s) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using le_of_eq (iSup_coeff_one v)
  | insert a s ha ih =>
      have hBC : (0 : ℝ) ≤ B * C := mul_nonneg (le_trans zero_le_one hB) hC
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      refine le_trans (iSup_coeff_mul_le_card_support v (f a) (∏ b ∈ s, f b)) ?_
      refine le_trans (mul_le_mul (le_trans (by exact_mod_cast Nat.cast_le.mpr (min_le_left _ _))
        (hsupp a (Finset.mem_insert_self a s)))
        (mul_le_mul (hf a (Finset.mem_insert_self a s))
          (ih (fun b hb ↦ hsupp b (Finset.mem_insert_of_mem hb))
            fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
          (iSup_coeff_nonneg _ v) hC)
        (mul_nonneg (iSup_coeff_nonneg _ v) (iSup_coeff_nonneg _ v))
        (le_trans zero_le_one hB)) (le_of_eq (by ring)) |>.trans (le_of_eq rfl)


 
theorem iSup_coeff_prod_le_of_isNonarchimedean (hv : IsNonarchimedean v) (s : Finset ι)
    (f : ι → MvPolynomial σ K) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ a ∈ s, (⨆ ν, v ((f a).coeff ν)) ≤ C) :
    (⨆ ν, v ((∏ a ∈ s, f a).coeff ν)) ≤ C ^ (Finset.card s) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using le_of_eq (iSup_coeff_one v)
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ',
        iSup_coeff_mul hv]
      exact mul_le_mul (hf a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) (iSup_coeff_nonneg _ v) hC

 
theorem iSup_coeff_sum_le (s : Finset ι) (f : ι → MvPolynomial σ K) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ a ∈ s, (⨆ ν, v ((f a).coeff ν)) ≤ C) :
    (⨆ ν, v ((∑ a ∈ s, f a).coeff ν)) ≤ (Finset.card s) * C := by
  refine Real.iSup_le (fun ν ↦ ?_) (by positivity)
  rw [coeff_sum]
  refine le_trans (v.sum_le _ _) ?_
  calc ∑ a ∈ s, v ((f a).coeff ν) ≤ ∑ _a ∈ s, C :=
        Finset.sum_le_sum fun a ha ↦ le_trans (le_iSup_coeff _ v ν) (hf a ha)
    _ = (Finset.card s) * C := by rw [Finset.sum_const, nsmul_eq_mul]

 
theorem iSup_coeff_sum_le_of_isNonarchimedean (hv : IsNonarchimedean v) (s : Finset ι)
    (f : ι → MvPolynomial σ K) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ a ∈ s, (⨆ ν, v ((f a).coeff ν)) ≤ C) :
    (⨆ ν, v ((∑ a ∈ s, f a).coeff ν)) ≤ C := by
  refine Real.iSup_le (fun ν ↦ ?_) hC
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hC
  rw [coeff_sum]
  obtain ⟨b, hb, hble⟩ := hv.finset_image_add_of_nonempty (g := fun a ↦ (f a).coeff ν) hs
  exact le_trans hble (le_trans (le_iSup_coeff _ v ν) (hf b hb))

end Local

 

section Det

variable {K : Type*} [Field K] {σ : Type*} {v : AbsoluteValue K ℝ} {n : ℕ}

 
theorem iSup_coeff_det_le (A : Matrix (Fin n) (Fin n) (MvPolynomial σ K)) {B C : ℝ} (hB : 1 ≤ B)
    (hC : 0 ≤ C) (hsupp : ∀ i j, (Finset.card (A i j).support : ℝ) ≤ B)
    (hA : ∀ i j, (⨆ ν, v ((A i j).coeff ν)) ≤ C) :
    (⨆ ν, v (A.det.coeff ν)) ≤ (n.factorial : ℝ) * (B * C) ^ n := by
  classical
  rw [Matrix.det_apply']
  refine le_trans (iSup_coeff_sum_le (C := (B * C) ^ n) _ _ (by positivity) fun τ _ ↦ ?_)
    (le_of_eq ?_)
  · have hprod : (⨆ ν, v ((∏ i, A (τ i) i).coeff ν)) ≤ (B * C) ^ n := by
      simpa using iSup_coeff_prod_le Finset.univ (fun i ↦ A (τ i) i) hB hC
        (fun i _ ↦ hsupp _ _) fun i _ ↦ hA _ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h] <;> simpa using hprod
  · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

 
theorem iSup_coeff_det_le_of_isNonarchimedean (hv : IsNonarchimedean v)
    (A : Matrix (Fin n) (Fin n) (MvPolynomial σ K)) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ i j, (⨆ ν, v ((A i j).coeff ν)) ≤ C) :
    (⨆ ν, v (A.det.coeff ν)) ≤ C ^ n := by
  classical
  rw [Matrix.det_apply']
  refine iSup_coeff_sum_le_of_isNonarchimedean hv _ _ (by positivity) fun τ _ ↦ ?_
  have hprod : (⨆ ν, v ((∏ i, A (τ i) i).coeff ν)) ≤ C ^ n := by
    simpa using iSup_coeff_prod_le_of_isNonarchimedean hv Finset.univ (fun i ↦ A (τ i) i) hC
      fun i _ ↦ hA _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h] <;> simpa using hprod

variable [AdmissibleAbsValues K]



 
theorem mulHeight_det_le (A : Matrix (Fin n) (Fin n) (MvPolynomial σ K))
    {P : MvPolynomial σ K} (hP : P ≠ 0) {B C : ℝ} (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hsupp : ∀ i j, (Finset.card (A i j).support : ℝ) ≤ B)
    (harch : ∀ v ∈ archAbsVal (K := K), ∀ i j,
      (⨆ ν, v ((A i j).coeff ν)) ≤ C * ⨆ ν, v (P.coeff ν))
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), ∀ i j,
      (⨆ ν, v ((A i j).coeff ν)) ≤ ⨆ ν, v (P.coeff ν)) :
    A.det.mulHeight ≤ ((n.factorial : ℝ) * (B * C) ^ n) ^ totalWeight K * P.mulHeight ^ n := by
  have hone : (1 : ℝ) ≤ (n.factorial : ℝ) * (B * C) ^ n := by
    have h1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    have h2 : (1 : ℝ) ≤ (B * C) ^ n := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hB hC)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  refine mulHeight_le_pow_of_forall_iSup_le hP hone (fun v hv ↦ ?_) fun v hv ↦ ?_
  · refine le_trans (iSup_coeff_det_le A hB
      (mul_nonneg (le_trans zero_le_one hC) (iSup_coeff_nonneg P v)) hsupp (harch v hv))
      (le_of_eq ?_)
    rw [mul_pow]
    ring
  · exact iSup_coeff_det_le_of_isNonarchimedean (AdmissibleAbsValues.isNonarchimedean v hv) A
      (iSup_coeff_nonneg P v) (hnon v hv)

end Det

end MvPolynomial
end
end BaysSec_179
