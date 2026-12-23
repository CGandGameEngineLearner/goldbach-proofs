import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_000
import Conjectures.CenterManuscripts.BaysDagger.B_000
import Conjectures.CenterManuscripts.BaysDagger.B_000

section BaysSec_46

open Filter

namespace Q475

variable {ι : Type} {n r s : ℕ}

theorem generator_norm_bound (m : ι → (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ))
    (g : Fin s → Fin n → ℤ) (a : Fin s → ℤ) (i : ι) :
    ‖m i (∑ k, a k • g k)‖ ≤ (∑ k, ‖a k‖) * ‖fun k => m i (g k)‖ := by
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro k _
  rw [map_smul]
  exact (norm_zsmul_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun j => m i (g j)) k) (norm_nonneg _))

theorem int_vector_norm_le_smul {a : ℤ} (ha : a ≠ 0) (v : Fin r → ℤ) :
    ‖v‖ ≤ ‖a • v‖ := by
  have h1 : 1 ≤ ‖a‖ := by
    have h : (1 : ℤ) ≤ |a| := by
      have hpos := abs_pos.mpr ha
      omega
    rw [Int.norm_eq_abs]
    exact_mod_cast h
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  calc
    ‖v j‖ ≤ ‖a‖ * ‖v j‖ := le_mul_of_one_le_left (norm_nonneg _) h1
    _ = ‖(a • v) j‖ := by
      simp only [Pi.smul_apply, smul_eq_mul, Int.norm_eq_abs, Int.cast_mul, abs_mul]
    _ ≤ ‖a • v‖ := norm_le_pi_norm _ _

theorem log_bound_eventually_half {F : Filter ι} {H : ι → ℝ}
    (hH : Tendsto H F atTop) (C : ℝ) :
    ∀ᶠ i in F, C * Real.log (2 + H i) ≤ H i / 2 := by
  have ht : Tendsto (fun i => 2 + H i) F atTop := by
    exact tendsto_atTop_mono (fun i => le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)) hH
  have hb := (Real.isLittleO_log_id_atTop.const_mul_left C).bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [ht.eventually hb, hH.eventually (eventually_ge_atTop 2)] with i hi h2
  change ‖C * Real.log (2 + H i)‖ ≤ (1 / 4 : ℝ) * ‖2 + H i‖ at hi
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 2 + H i by linarith)] at hi
  exact (le_abs_self _).trans (hi.trans (by linarith))

def logGrowthSubmodule (F : Filter ι) (m : ι → (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ))
    (L : Submodule ℤ (Fin n → ℤ)) (H : ι → ℝ) : Submodule ℤ (Fin n → ℤ) :=
  { carrier := {v | v ∈ L ∧ ∃ C : ℝ, ∀ᶠ i in F, ‖m i v‖ ≤ C * Real.log (2 + H i)}
  , zero_mem' := ⟨L.zero_mem, 0, Eventually.of_forall fun i => by simp⟩
  , add_mem' := by
      rintro u v ⟨hu, C, hC⟩ ⟨hv, D, hD⟩
      refine ⟨L.add_mem hu hv, C + D, ?_⟩
      filter_upwards [hC, hD] with i hCi hDi
      rw [map_add, add_mul]
      exact (norm_add_le _ _).trans (add_le_add hCi hDi)
  , smul_mem' := by
      rintro a u ⟨hu, C, hC⟩
      refine ⟨L.smul_mem a hu, ‖a‖ * C, ?_⟩
      filter_upwards [hC] with i hi
      rw [map_smul, mul_assoc]
      exact (norm_zsmul_le _ _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _)) }

end Q475
end BaysSec_46

section BaysSec_47

namespace Q475

 
theorem exists_smul_mem_of_finrank_eq {n : ℕ} {L K : Submodule ℤ (Fin n → ℤ)}
    (hKL : K ≤ L) (hdim : Module.finrank ℤ K = Module.finrank ℤ L)
    {v : Fin n → ℤ} (hv : v ∈ L) : ∃ a : ℤ, a ≠ 0 ∧ a • v ∈ K := by
  let N := K.comap L.subtype
  have hN : Module.finrank ℤ N = Module.finrank ℤ L := by
    rw [← Submodule.finrank_map_subtype_eq L N]
    dsimp only [N]
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hKL, hdim]
  have hzero : Module.finrank ℤ (L ⧸ N) = 0 := by
    have h := N.finrank_quotient_add_finrank
    rw [hN] at h
    exact Nat.add_right_cancel (h.trans (zero_add _).symm)
  obtain ⟨a, ha, he⟩ := (Module.finrank_eq_zero_iff.mp hzero) (N.mkQ ⟨v, hv⟩)
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at he
  exact ⟨a, ha, he⟩

end Q475
end BaysSec_47

section BaysSec_48

namespace Q475

 
theorem lattice_height_bound {d : ℕ} (h : (Fin d → ℤ) → ℝ)
    (hadd : ∀ a b, h (a + b) ≤ h a + h b)
    (hmul : ∀ (k : ℤ) a, h (k • a) = ‖k‖ * h a)
    {H : ℝ} (hH : 0 ≤ H) (he : ∀ i, h (Pi.single i 1) ≤ H)
    (a : Fin d → ℤ) : h a ≤ (d : ℝ) * H * ‖a‖ := by
  have expand : (∑ i : Fin d, a i • (Pi.single i 1 : Fin d → ℤ)) = a := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Ne.symm hij]
    · simp
  have bound (s : Finset (Fin d)) :
      h (∑ i ∈ s, a i • Pi.single i 1) ≤ (s.card : ℝ) * H * ‖a‖ := by
    induction s using Finset.induction_on with
    | empty =>
      have hzero : h 0 = 0 := by simpa using hmul 0 0
      simp [hzero]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      refine (hadd _ _).trans ?_
      rw [hmul]
      calc
        _ ≤ ‖a‖ * H + (s.card : ℝ) * H * ‖a‖ := add_le_add ((mul_le_mul_of_nonneg_left (he i) (norm_nonneg (a i))).trans
            (mul_le_mul_of_nonneg_right (norm_le_pi_norm a i) hH)) ih
        _ = _ := by ring
  simpa only [expand, Finset.card_univ, Fintype.card_fin] using bound Finset.univ

end Q475
end BaysSec_48

section BaysSec_49

namespace Q475

 
theorem lattice_log_bound (K : ℝ) (hK : 1 ≤ K) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H x : ℝ, 0 ≤ H → x ≤ K * (2 + H)^d →
      Real.log (max 1 x) ≤ C * Real.log (2 + H) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc := div_nonneg (Real.log_nonneg hK) h2.le
  refine ⟨Real.log K / Real.log 2 + d, add_nonneg hc (Nat.cast_nonneg d), ?_⟩
  intro H x hH hx
  have hp : 1 ≤ (2 + H)^d := one_le_pow₀ (by linarith : 1 ≤ 2 + H)
  have hmax : max 1 x ≤ K * (2 + H)^d :=
    max_le (one_le_mul_of_one_le_of_one_le hK hp) hx
  calc
    Real.log (max 1 x) ≤ Real.log (K * (2 + H)^d) :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax
    _ = Real.log K + d * Real.log (2 + H) := by
      rw [Real.log_mul (by linarith : K ≠ 0) (by linarith : (2 + H)^d ≠ 0), Real.log_pow]
    _ ≤ (Real.log K / Real.log 2 + d) * Real.log (2 + H) := by
      rw [add_mul]
      apply add_le_add_left
      exact (div_mul_cancel₀ (Real.log K) h2.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by linarith)) hc)

end Q475
end BaysSec_49

section BaysSec_50

namespace Q475








 

def LaurentConstant : Prop :=
  ∀ {I : Type} {s r : ℕ} (S : Finset I), S.Nonempty →
    ∀ (p : I → ℂ) (χ : I → (Fin s → Fin r → ℤ) → ℂ),
    (∀ a, χ a 0 = 1) → (∀ a b c, χ a (b + c) = χ a b * χ a c) →
    ∃ B : Finset (Fin s → Fin r → ℤ), ∀ x : Fin s → Fin r → ℤ,
    (∑ a ∈ S, p a * χ a x) = 0 →
    (∀ R : Finset I, R ⊂ S → R.Nonempty → (∑ a ∈ R, p a * χ a x) ≠ 0) →
    ∃ b ∈ B, ∀ v ∈ S, ∀ w ∈ S, χ v (x - b) = χ w (x - b)

def LaurentLog : Prop :=
  ∀ {I : Type} {s r : ℕ} (S : Finset I), S.Nonempty →
    ∀ (p : I → Polynomial ℂ) (d : (Fin s → Fin r → ℤ) →ₗ[ℤ] ℤ)
      (χ : I → (Fin s → Fin r → ℤ) → ℂ),
    (∀ a, χ a 0 = 1) → (∀ a b c, χ a (b + c) = χ a b * χ a c) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin s → Fin r → ℤ,
    (∑ a ∈ S, (p a).eval (d x : ℂ) * χ a x) = 0 →
    (∀ R : Finset I, R ⊂ S → R.Nonempty →
      (∑ a ∈ R, (p a).eval (d x : ℂ) * χ a x) ≠ 0) →
    ∃ b : Fin s → Fin r → ℤ, ‖b‖ ≤ C * Real.log (2 + ‖x‖) ∧
      ∀ v ∈ S, ∀ w ∈ S, χ v (x - b) = χ w (x - b)

variable {r : ℕ}

noncomputable def laurentCharacter (α : Fin r → ℂ) (z : Fin r → ℤ) : ℂ :=
  ∏ t, α t ^ z t

theorem laurentCharacter_zero (α : Fin r → ℂ) : laurentCharacter α 0 = 1 := by
  simp [laurentCharacter]

theorem laurentCharacter_add (α : Fin r → ℂ) (hα : ∀ t, α t ≠ 0)
    (x y : Fin r → ℤ) :
    laurentCharacter α (x + y) = laurentCharacter α x * laurentCharacter α y := by
  simp only [laurentCharacter, Pi.add_apply, zpow_add₀ (hα _), Finset.prod_mul_distrib]

theorem laurentCharacter_sub (α : Fin r → ℂ) (hα : ∀ t, α t ≠ 0)
    (x y : Fin r → ℤ) :
    laurentCharacter α (x - y) = laurentCharacter α x / laurentCharacter α y := by
  simp only [laurentCharacter, Pi.sub_apply, zpow_sub₀ (hα _), Finset.prod_div_distrib]

theorem laurentCharacter_ne_zero (α : Fin r → ℂ) (hα : ∀ t, α t ≠ 0)
    (x : Fin r → ℤ) : laurentCharacter α x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun t _ => zpow_ne_zero _ (hα t)

theorem laurentCharacter_injective (α : Fin r → ℂ) (hα : ∀ t, α t ≠ 0)
    (hi : ∀ z : Fin r → ℤ, (∏ t, α t ^ z t) = 1 → ∀ t, z t = 0) :
    Function.Injective (laurentCharacter α) := by
  intro x y h
  have hrel : laurentCharacter α (x - y) = 1 := by
    rw [laurentCharacter_sub α hα, h, div_self (laurentCharacter_ne_zero α hα y)]
  exact sub_eq_zero.mp (baysFunext (hi (x - y) hrel))

end Q475
end BaysSec_50

section BaysSec_51

namespace Q475


 
theorem laurent_minimal_subset {A F : Type*} [Field F] (f : A → F) (S : Finset A)
    (hne : ∃ a ∈ S, f a ≠ 0) (he : (∑ a ∈ S, f a) = 0) :
    ∃ T : Finset A, T ⊆ S ∧ T.Nonempty ∧ (∑ a ∈ T, f a) = 0 ∧
      (∀ R : Finset A, R ⊂ T → R.Nonempty → (∑ a ∈ R, f a) ≠ 0) ∧
      ∃ v ∈ T, ∃ w ∈ T, v ≠ w := by
  classical
  let support := S.filter (fun a => f a ≠ 0)
  have hsub : support ⊆ S := Finset.filter_subset _ _
  have hs : support.Nonempty := by
    obtain ⟨a, ha, hfa⟩ := hne
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hfa⟩⟩
  have hsum : (∑ a ∈ support, f a) = 0 := by
    refine (Finset.sum_subset hsub ?_).trans he
    intro a ha h
    by_contra hfa
    exact h (Finset.mem_filter.mpr ⟨ha, hfa⟩)
  let candidates := support.powerset.filter
    (fun T => T.Nonempty ∧ (∑ a ∈ T, f a) = 0)
  have hc : candidates.Nonempty :=
    ⟨support, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by exact fun _ h => h), hs, hsum⟩⟩
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image candidates Finset.card hc
  obtain ⟨hTsub, hTne, hTsum⟩ := Finset.mem_filter.mp hT
  have hTs : T ⊆ support := Finset.mem_powerset.mp hTsub
  refine ⟨T, fun _ h => hsub (hTs h), hTne, hTsum, ?_, ?_⟩
  · intro R hR hRne hRsum
    have hRs : R ⊆ support := fun _ h => hTs (hR.1 h)
    have hRc : R ∈ candidates :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hRs, hRne, hRsum⟩
    exact (not_lt_of_ge (hmin R hRc)) (Finset.card_lt_card hR)
  · obtain ⟨v, hv⟩ := hTne
    refine ⟨v, hv, ?_⟩
    by_contra h
    have hsingle : T = {v} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hv, ?_⟩
      intro w hw
      by_contra hwv
      exact h ⟨w, hw, Ne.symm hwv⟩
    have hfv : f v ≠ 0 := (Finset.mem_filter.mp (hTs hv)).2
    rw [hsingle, Finset.sum_singleton] at hTsum
    exact hfv hTsum

theorem laurent_minimal {A F : Type*} [Field F] (f : A → F) (S : Finset A)
    (hne : ∃ a ∈ S, f a ≠ 0) (he : (∑ a ∈ S, f a) = 0) :
    ∃ T : Finset A, T.Nonempty ∧ (∑ a ∈ T, f a) = 0 ∧
      (∀ R : Finset A, R ⊂ T → R.Nonempty → (∑ a ∈ R, f a) ≠ 0) ∧
      ∃ v ∈ T, ∃ w ∈ T, v ≠ w := by
  obtain ⟨T, _, h⟩ := laurent_minimal_subset f S hne he
  exact ⟨T, h⟩

end Q475
end BaysSec_51

section BaysSec_52

namespace Q475


 
theorem laurent_rows {n s r : ℕ} (L : Submodule ℤ (Fin n → ℤ)) (g : Fin s → Fin n → ℤ)
    (hg : L = Submodule.span ℤ (Set.range g)) :
    ∃ (f : (Fin n → ℤ) → ((Fin s → Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ))) (K : (Fin n → ℤ) → ℝ),
      (∀ v ∈ L, ∀ m : (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ), f v (fun k => m (g k)) = m v) ∧
      (∀ v, 0 ≤ K v) ∧ (∀ v b, ‖f v b‖ ≤ K v * ‖b‖) := by
  classical
  subst L
  have rows : ∀ v : Fin n → ℤ, ∃ (f : (Fin s → Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ)) (K : ℝ),
      (v ∈ Submodule.span ℤ (Set.range g) →
        ∀ m : (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ), f (fun k => m (g k)) = m v) ∧
      0 ≤ K ∧ ∀ b, ‖f b‖ ≤ K * ‖b‖ := by
    intro v
    by_cases hv : v ∈ Submodule.span ℤ (Set.range g)
    · induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        refine ⟨LinearMap.proj i, 1, fun _ _ => rfl, zero_le_one, ?_⟩
        intro b
        rw [one_mul]
        exact norm_le_pi_norm b i
      | zero =>
        exact ⟨0, 0, fun _ m => (map_zero m).symm, le_rfl, by simp⟩
      | add x y hx hy ihx ihy =>
        obtain ⟨f, K, hf, hK, hfb⟩ := ihx
        obtain ⟨j, H, hj, hH, hjb⟩ := ihy
        refine ⟨f + j, K + H, ?_, add_nonneg hK hH, ?_⟩
        · intro _ m
          rw [LinearMap.add_apply, hf hx m, hj hy m, map_add]
        · intro b
          rw [LinearMap.add_apply, add_mul]
          exact (norm_add_le _ _).trans (add_le_add (hfb b) (hjb b))
      | smul a x hx ih =>
        obtain ⟨f, K, hf, hK, hfb⟩ := ih
        refine ⟨a • f, ‖a‖ * K, ?_, mul_nonneg (norm_nonneg _) hK, ?_⟩
        · intro _ m
          rw [LinearMap.smul_apply, hf hx m, map_smul]
        · intro b
          rw [LinearMap.smul_apply, mul_assoc]
          exact (norm_zsmul_le a (f b)).trans (mul_le_mul_of_nonneg_left (hfb b) (norm_nonneg a))
    · exact ⟨0, 0, fun h => (hv h).elim, le_rfl, by simp⟩
  choose f K h using rows
  exact ⟨f, K, fun v => (h v).1, fun v => (h v).2.1, fun v => (h v).2.2⟩

end Q475
end BaysSec_52

section BaysSec_53

namespace Q475

 
def FullRankOver {n : ℕ} (Γ : Submodule ℚ ℂ) (x : Fin n → ℂ) : Prop :=
  LinearIndependent ℚ (fun i => Γ.mkQ (x i))


 
theorem fullRankOver_iff {n : ℕ} {Γ : Submodule ℚ ℂ} {x : Fin n → ℂ} :
    FullRankOver Γ x ↔
      ∀ u : Fin n → ℤ, u ≠ 0 → (∑ i, (u i : ℂ) * x i) ∉ Γ := by
  rw [FullRankOver, ← LinearIndependent.iff_fractionRing ℤ ℚ,
    Fintype.linearIndependent_iff]
  have hrow (u : Fin n → ℤ) :
      (∑ i, u i • Γ.mkQ (x i)) = 0 ↔ (∑ i, (u i : ℂ) * x i) ∈ Γ := by
    simp only [← map_zsmul, ← map_sum]
    simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, zsmul_eq_mul]
  constructor
  · intro h u hu hmem
    exact hu (baysFunext (h u ((hrow u).mpr hmem)))
  · intro h u he i
    by_cases hu : u = 0
    · rw [hu, Pi.zero_apply]
    · exact (h u hu ((hrow u).mp he)).elim

 
theorem fullRankOver_mono {n : ℕ} {Γ Δ : Submodule ℚ ℂ} {x : Fin n → ℂ}
    (h : Γ ≤ Δ) (hx : FullRankOver Δ x) : FullRankOver Γ x := by
  exact fullRankOver_iff.mpr fun u hu hmem => fullRankOver_iff.mp hx u hu (h hmem)

end Q475
end BaysSec_53

section BaysSec_54

namespace Q475


 
theorem single_mem_span_of_sum_eq_zero {r : ℕ} {ι : Type*} (v : ι → Fin r → ℂ)
    (h : ∀ a : Fin r → ℂ, (∀ i, ∑ j, a j * v i j = 0) → ∀ j, a j = 0)
    (j : Fin r) :
    (Pi.single j 1 : Fin r → ℂ) ∈ Submodule.span ℂ (Set.range v) := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ
  refine h (fun k => φ (Pi.single k 1)) ?_ j
  intro i
  have expand : (∑ k, v i k • (Pi.single k 1 : Fin r → ℂ)) = v i := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    ∑ k, φ (Pi.single k 1) * v i k =
        φ (∑ k, v i k • (Pi.single k 1 : Fin r → ℂ)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    _ = 0 := by
      rw [expand]
      exact hφ (v i) (Submodule.subset_span (Set.mem_range_self i))

end Q475
end BaysSec_54

section BaysSec_55

noncomputable section
open scoped Classical

namespace Q475

def rationalSpan (s : Finset ℂ) : Submodule ℚ ℂ :=
  Submodule.span ℚ (s : Set ℂ)

def graphField (s : Finset ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ((s : Set ℂ) ∪ Complex.exp '' (s : Set ℂ))

def graphDegree (s : Finset ℂ) : ℕ := (Algebra.trdeg ℚ (graphField s)).toNat

def graphRank (s : Finset ℂ) : ℕ := Module.finrank ℚ (rationalSpan s)

 
def Schanuel : Prop := ∀ s : Finset ℂ, graphRank s ≤ graphDegree s


 
def StrongBase (s : Finset ℂ) : Prop :=
  (2 * Real.pi * Complex.I : ℂ) ∈ rationalSpan s ∧
  ∀ t : Finset ℂ, s ⊆ t →
    graphDegree s + graphRank t ≤ graphDegree t + graphRank s

theorem StrongBase.relative {s : Finset ℂ} (hs : StrongBase s) (t : Finset ℂ) :
    graphRank (s ∪ t) - graphRank s ≤ graphDegree (s ∪ t) - graphDegree s := by
  have h := hs.2 (s ∪ t) Finset.subset_union_left
  omega

 
theorem strong_extension (hSC : Schanuel) (Γ : Submodule ℚ ℂ)
    (hΓ : Γ.FG) (params : Finset ℂ) :
    ∃ s : Finset ℂ, Γ ≤ rationalSpan s ∧ params ⊆ s ∧ StrongBase s := by
  obtain ⟨old, hold⟩ := hΓ
  let start : Finset ℂ := insert (2 * Real.pi * Complex.I : ℂ) (old ∪ params)
  let attainable (d : ℕ) : Prop :=
    ∃ s : Finset ℂ, start ⊆ s ∧ graphDegree s - graphRank s = d
  have hex : ∃ d, attainable d := ⟨_, start, Finset.Subset.refl _, rfl⟩
  obtain ⟨s, hs, hd⟩ := Nat.find_spec hex
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · rw [← hold]
    apply Submodule.span_mono
    intro z hz
    exact hs (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz))
  · intro z hz
    exact hs (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz))
  · exact Submodule.subset_span (hs (Finset.mem_insert_self _ _))
  · intro t ht
    have hmin : Nat.find hex ≤ graphDegree t - graphRank t :=
      Nat.find_min' hex ⟨t, hs.trans ht, rfl⟩
    have h1 := hSC s
    have h2 := hSC t
    omega

end Q475
end
end BaysSec_55

section BaysSec_56

open Filter
noncomputable section
namespace Q475

abbrev Ultra {ι : Type} (U : Ultrafilter ι) := Germ (U : Filter ι) ℂ

variable {ι : Type} (U : Ultrafilter ι)

def germHom : (ι → ℂ) →+* Ultra U where
  toFun f := Germ.ofFun f
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def constHom : ℂ →+* Ultra U where
  toFun c := germHom U (fun _ => c)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance ultraAlgebra : Algebra ℂ (Ultra U) := (constHom U).toAlgebra

@[simp] theorem germHom_const (c : ℂ) :
    germHom U (fun _ => c) = algebraMap ℂ (Ultra U) c := rfl

theorem germHom_eq (f g : ι → ℂ) :
    germHom U f = germHom U g ↔ ∀ᶠ i in (U : Filter ι), f i = g i :=
  Germ.coe_eq

theorem germHom_eq_zero (f : ι → ℂ) :
    germHom U f = 0 ↔ ∀ᶠ i in (U : Filter ι), f i = 0 :=
  germHom_eq U f (fun _ => 0)

theorem germHom_ne_zero (f : ι → ℂ) :
    germHom U f ≠ 0 ↔ ∀ᶠ i in (U : Filter ι), f i ≠ 0 := by
  rw [Ne, germHom_eq_zero]
  exact Ultrafilter.eventually_not.symm

end Q475

end
end BaysSec_56

section BaysSec_57

 

namespace Q475

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {ι : Type*} [Fintype ι]


 
private theorem bp57_detected_circuit (K : Type*) [Field K] [Algebra K F] (x y : ι → F)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i ≠ 0) :
    ∃ (n : ℕ) (e : Fin (n+1) → ι) (c : Fin (n+1) → K),
      Function.Injective e ∧ (∀ i, c i ≠ 0) ∧
      (∑ i, c i • x (e i)) = 0 ∧ (∑ i, c i • y (e i)) ≠ 0 ∧
      LinearIndependent K (fun i : Fin n => x (e i.succ)) := by
  classical
  let P : ℕ → Prop := fun m => ∃ (e : Fin m → ι) (c : Fin m → K),
    Function.Injective e ∧ (∑ i, c i • x (e i)) = 0 ∧ (∑ i, c i • y (e i)) ≠ 0
  have hex : ∃ m, P m := by
    let e := (Fintype.equivFin ι).symm
    refine ⟨Fintype.card ι, e, fun _ => 1, e.injective, ?_, ?_⟩
    · simpa only [one_smul] using (e.sum_comp x).trans hx
    · simpa only [one_smul] using (show ∑ i, y (e i) ≠ 0 from (e.sum_comp y).trans_ne hy)
  obtain ⟨m, hm, hmin⟩ : ∃ m, P m ∧ ∀ k, k < m → ¬ P k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ h => Nat.find_min hex h⟩
  obtain ⟨e, c, he, hcx, hcy⟩ := hm
  cases m with
  | zero => simp at hcy
  | succ n =>
    
    have cut (d : Fin (n+1) → K) (k : Fin (n+1)) (hk : d k = 0)
        (hd : (∑ i, d i • x (e i)) = 0) : (∑ i, d i • y (e i)) = 0 := by
      by_contra hy'
      rw [Fin.sum_univ_succAbove _ k, hk, zero_smul, zero_add] at hd hy'
      exact hmin n (Nat.lt_succ_self n) ⟨e ∘ k.succAbove, d ∘ k.succAbove,
        he.comp Fin.succAbove_right_injective, hd, hy'⟩
    refine ⟨n, e, c, he, fun i hi => hcy (cut c i hi hcx), hcx, hcy, ?_⟩
    by_contra hdep
    obtain ⟨a, ha, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
    let d : Fin (n+1) → K := Fin.cons 0 a
    have hdx : (∑ i, d i • x (e i)) = 0 := by
      simpa only [Fin.sum_univ_succ, d, Fin.cons_zero, Fin.cons_succ, zero_smul,
        zero_add] using ha
    have hdy := cut d 0 (by simp [d]) hdx
    have hdj : d j.succ ≠ 0 := by simpa [d] using hj
    let r := c j.succ / d j.succ
    have hz : c j.succ - r * d j.succ = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hdj).symm
    have hr : (∑ i, (c i - r * d i) • x (e i)) = 0 := by
      simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hcx,
        hdx, smul_zero, sub_zero]
    have hs := cut (fun i => c i - r * d i) j.succ hz hr
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hdy,
      smul_zero, sub_zero] at hs
    exact hcy hs


 
theorem circuit_connected (x : ι → F) (_hx : ∀ i, x i ≠ 0)
    (hzero : ∑ i, x i = 0)
    (hmin : ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, x i ≠ 0)
    (R : ι → ι → Prop) (hR : Equivalence R)
    (hc : ∀ (n : ℕ) (e : Fin (n+1) → ι) (c : Fin (n+1) → K),
      Function.Injective e → (∀ i, c i ≠ 0) → (∑ i, c i • x (e i)) = 0 →
      LinearIndependent K (fun i : Fin n => x (e i.succ)) → ∀ i j, R (e i) (e j)) :
    ∀ i j, R i j := by
  classical
  intro i j
  by_contra h
  let y : ι → F := fun k => if R i k then x k else 0
  have hy : ∑ k, y k ≠ 0 := by
    change (∑ k, if R i k then x k else 0) ≠ 0
    rw [← Finset.sum_filter]
    refine hmin _ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR.refl i⟩⟩ ?_
    intro he
    exact h (Finset.mem_filter.mp (he.symm ▸ Finset.mem_univ j)).2
  obtain ⟨n, e, c, he, hne, hcx, hcy, hli⟩ := bp57_detected_circuit K x y hzero hy
  have hconn := hc n e c he hne hcx hli
  apply hcy
  by_cases hi : R i (e 0)
  · have hall (k) : R i (e k) := hR.trans hi (hconn 0 k)
    simpa only [y, ite_eq_left, hall] using hcx
  · have hnone (k) : ¬R i (e k) := fun hk => hi (hR.trans hk (hconn k 0))
    simp [y, hnone]

end Q475
end BaysSec_57

section BaysSec_58

namespace Q475

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {ι τ : Type*}


 
theorem fg_polynomial_values (V : Submodule K F) (hV : V.FG) (P : MvPolynomial ι F) :
    ∃ U : Submodule K F, U.FG ∧ ∀ x : ι → F, (∀ i, x i ∈ V) →
      MvPolynomial.eval x P ∈ U := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Submodule.span K {a}, Submodule.fg_span_singleton a, fun x _ => ?_⟩
    rw [MvPolynomial.eval_C]
    exact Submodule.subset_span (Set.mem_singleton a)
  | add P Q hP hQ =>
    obtain ⟨U, hU, hPU⟩ := hP
    obtain ⟨W, hW, hQW⟩ := hQ
    refine ⟨U ⊔ W, hU.sup hW, fun x hx => ?_⟩
    rw [MvPolynomial.eval_add]
    exact Submodule.add_mem_sup (hPU x hx) (hQW x hx)
  | mul_X P i hP =>
    obtain ⟨U, hU, hPU⟩ := hP
    refine ⟨U * V, hU.mul hV, fun x hx => ?_⟩
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    exact Submodule.mul_mem_mul (hPU x hx) (hx i)

 
theorem fg_polynomial_family_values [Fintype τ]
    (V : Submodule K F) (hV : V.FG) (P : τ → MvPolynomial ι F) :
    ∃ U : Submodule K F, U.FG ∧ ∀ x : ι → F, (∀ i, x i ∈ V) →
      ∀ t : τ, MvPolynomial.eval x (P t) ∈ U := by
  choose U hU hmem using fun t => fg_polynomial_values V hV (P t)
  exact ⟨⨆ t, U t, Submodule.fg_iSup U hU,
    fun x hx t => Submodule.mem_iSup_of_mem t (hmem t x hx)⟩

end Q475
end BaysSec_58

section BaysSec_59

namespace Q475

open Matrix

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

 
noncomputable def wronskianMatrix (D : Derivation K F F) {n : ℕ} (x : Fin n → F) :
    Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => D^[i.val] (x j)


 
private theorem bp59_wronskian_tail (D : Derivation K F F) {n : ℕ} (x : Fin (n+1) → F)
    (ht : (wronskianMatrix D (fun j : Fin n => x j.succ)).det ≠ 0)
    (a : Fin (n+1) → F) (h0 : a 0 = 0)
    (hrow : ∀ i : Fin n, ∑ j, D^[i.val] (x j) * a j = 0) : a = 0 := by
  have ha : (fun j : Fin n => a j.succ) = 0 := by
    apply Matrix.mulVec_injective_of_det_ne_zero ht
    rw [Matrix.mulVec_zero]
    funext i
    have h := hrow i
    rw [Fin.sum_univ_succ, h0, mul_zero, zero_add] at h
    exact h
  funext j
  refine Fin.cases h0 (fun k => ?_) j
  exact congrFun ha k

 
theorem iterate_constant_relation (D : Derivation K F F) {ι : Type*} [Fintype ι]
    (x : ι → F) (c : ι → K) (he : ∑ i, c i • x i = 0) (r : ℕ) :
    ∑ i, D^[r] (x i) * algebraMap K F (c i) = 0 := by
  induction r with
  | zero =>
    simpa only [Function.iterate_zero_apply, Algebra.smul_def, mul_comm] using he
  | succ r ih =>
    have h := congrArg D ih
    simp only [map_sum, Derivation.leibniz, Derivation.map_algebraMap,
      smul_eq_mul, mul_zero, zero_add, map_zero] at h
    simpa only [Function.iterate_succ_apply', mul_comm] using h


 
theorem wronskian_det_ne_zero (D : Derivation K F F)
    (hconst : ∀ z : F, D z = 0 → ∃ b : K, algebraMap K F b = z)
    {n : ℕ} (x : Fin n → F) (hx : LinearIndependent K x) :
    (wronskianMatrix D x).det ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : (wronskianMatrix D (fun j : Fin n => x j.succ)).det ≠ 0 :=
      ih _ (hx.comp Fin.succ (Fin.succ_injective n))
    intro hdet
    obtain ⟨a, hne, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hrow (i : Fin (n+1)) : ∑ j, D^[i.val] (x j) * a j = 0 := congrFun hker i
    have ha : a 0 ≠ 0 := fun h =>
      hne (bp59_wronskian_tail D x ht a h (fun i => hrow i.castSucc))
    let b := fun j => a j / a 0
    have hb : b 0 = 1 := div_self ha
    have hrel (i : Fin (n+1)) : ∑ j, D^[i.val] (x j) * b j = 0 := by
      simp only [b, ← mul_div_assoc, ← Finset.sum_div, hrow, zero_div]
    have hdiff : (fun j => D (b j)) = 0 := by
      refine bp59_wronskian_tail D x ht _ (by rw [hb, D.map_one_eq_zero]) ?_
      intro i
      have h := congrArg D (hrel i.castSucc)
      simp only [map_sum, Derivation.leibniz, Fin.val_castSucc, smul_eq_mul,
        Finset.sum_add_distrib, map_zero] at h
      have hn : ∑ j, b j * D (D^[i.val] (x j)) = 0 := by
        simpa only [Fin.val_succ, Function.iterate_succ_apply', mul_comm] using hrel i.succ
      rwa [hn, add_zero] at h
    choose c hc using fun j => hconst (b j) (congrFun hdiff j)
    have hsum : ∑ j, c j • x j = 0 := by
      simpa only [Algebra.smul_def, hc, Fin.val_zero, Function.iterate_zero_apply,
        mul_comm] using hrel 0
    have hz := (Fintype.linearIndependent_iff.mp hx c hsum) 0
    have he := hc 0
    rw [hz, map_zero, hb] at he
    exact zero_ne_one he

 
theorem wronskian_det_ne_zero_iff (D : Derivation K F F)
    (hconst : ∀ z : F, D z = 0 → ∃ b : K, algebraMap K F b = z)
    {n : ℕ} (x : Fin n → F) :
    (wronskianMatrix D x).det ≠ 0 ↔ LinearIndependent K x := by
  refine ⟨fun hdet => Fintype.linearIndependent_iff.mpr ?_, wronskian_det_ne_zero D hconst x⟩
  intro c he
  have hc : (fun j => algebraMap K F (c j)) = 0 := by
    apply Matrix.mulVec_injective_of_det_ne_zero hdet
    rw [Matrix.mulVec_zero]
    funext i
    exact iterate_constant_relation D x c he i.val
  intro j
  exact (algebraMap K F).injective (by rw [map_zero]; exact congrFun hc j)

end Q475
end BaysSec_59

section BaysSec_60










 

namespace Q475
noncomputable section

open Polynomial

theorem exists_euler_weights (K ι : Type) [Field K] [CharZero K] [IsAlgClosed K]
    [Fintype ι] : ∃ c : ι → K, LinearIndependent ℚ c := by
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (Fintype.card ι + 1)
  have hirr := cyclotomic.irreducible_rat hp'.pos
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero K (cyclotomic p ℚ)
    (degree_pos_of_ne_zero_of_nonunit hirr.ne_zero hirr.not_isUnit).ne'
  have hmin := minpoly.eq_of_irreducible_of_monic hirr hz (cyclotomic.monic p ℚ)
  have hle : Fintype.card ι ≤ Fintype.card (Fin (minpoly ℚ z).natDegree) := by
    rw [Fintype.card_fin, ← hmin, natDegree_cyclotomic, Nat.totient_prime hp']
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  exact ⟨_, (linearIndependent_pow (K := ℚ) z).comp e e.injective⟩

variable {K F ι : Type} [Field K] [Field F] [Algebra K F]

private def bp60_eulerConstants (D : Derivation K F F) : IntermediateField K F :=
  { carrier := {x | D x = 0}
  , zero_mem' := D.map_zero
  , one_mem' := D.map_one_eq_zero
  , add_mem' := by
      intro x y (hx : D x = 0) (hy : D y = 0)
      change D (x + y) = 0
      rw [D.map_add, hx, hy, add_zero]
  , mul_mem' := by
      intro x y (hx : D x = 0) (hy : D y = 0)
      change D (x * y) = 0
      rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  , inv_mem' := by
      intro x (hx : D x = 0)
      change D x⁻¹ = 0
      rw [D.leibniz_inv, hx, smul_zero]
  , algebraMap_mem' := fun r => D.map_algebraMap r }

private def bp60_eulerLinear (D : Derivation K F F) : Module.End (bp60_eulerConstants D) F where
  toFun := D
  map_add' := D.map_add
  map_smul' := by
    intro a x
    change D ((a : F) * x) = (a : F) * D x
    have ha : D (a : F) = 0 := a.property
    rw [D.leibniz, ha, smul_zero, add_zero, smul_eq_mul]

private theorem bp60_euler_product {t : ι → F} {c : ι → K} (D : Derivation K F F)
    (hD : ∀ i, D (t i) = algebraMap K F (c i) * t i)
    (m : ι →₀ ℕ) (s : Finset ι) :
    D (∏ i ∈ s, t i ^ m i) =
      algebraMap K F (∑ i ∈ s, (m i : K) * c i) * (∏ i ∈ s, t i ^ m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D.map_one_eq_zero]
  | @insert i s hi ih =>
    have hp : D (t i ^ m i) = algebraMap K F ((m i : K) * c i) * t i ^ m i := by
      rw [D.leibniz_pow, hD, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
      cases m i with
      | zero => simp
      | succ n => rw [Nat.succ_sub_one, pow_succ]; ring
    rw [Finset.prod_insert hi, Finset.sum_insert hi, D.leibniz, hp, ih, map_add,
      smul_eq_mul, smul_eq_mul]
    ring

variable [Fintype ι]

private theorem bp60_euler_weight_injective [CharZero K] {c : ι → K}
    (hc : LinearIndependent ℚ c) :
    Function.Injective (fun m : ι →₀ ℕ => ∑ i, (m i : K) * c i) := by
  intro m n he
  have h : ∑ i, (m i : ℚ) • c i = ∑ i, (n i : ℚ) • c i := by
    simpa only [Algebra.smul_def, map_natCast] using he
  ext i
  exact_mod_cast Fintype.linearIndependent_iffₛ.mp hc _ _ h i

set_option synthInstance.maxHeartbeats 80000 in
private theorem bp60_euler_monomials_independent [CharZero K] {t : ι → F} {c : ι → K}
    (ht : ∀ i, t i ≠ 0) (hc : LinearIndependent ℚ c) (D : Derivation K F F)
    (hD : ∀ i, D (t i) = algebraMap K F (c i) * t i) :
    LinearIndependent (bp60_eulerConstants D) (fun m : ι →₀ ℕ => ∏ i, t i ^ m i) := by
  apply (bp60_eulerLinear D).eigenvectors_linearIndependent'
    (fun m : ι →₀ ℕ => algebraMap K (bp60_eulerConstants D) (∑ i, (m i : K) * c i))
    ((algebraMap K (bp60_eulerConstants D)).injective.comp (bp60_euler_weight_injective hc))
  intro m
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, Finset.prod_ne_zero_iff.mpr
    (fun i _ => pow_ne_zero _ (ht i))⟩
  exact bp60_euler_product D hD m Finset.univ

private theorem bp60_euler_algebraicIndependent [CharZero K] {t : ι → F} {c : ι → K}
    (ht : ∀ i, t i ≠ 0) (hc : LinearIndependent ℚ c) (D : Derivation K F F)
    (hD : ∀ i, D (t i) = algebraMap K F (c i) * t i) :
    AlgebraicIndependent (bp60_eulerConstants D) t := by
  classical
  refine algebraicIndependent_iff.mpr ?_
  intro p hp
  have hsum : ∑ m ∈ p.support, p.coeff m • (∏ i, t i ^ m i) = 0 := by
    rw [p.as_sum, map_sum] at hp
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) hp
    rw [MvPolynomial.aeval_monomial, Algebra.smul_def,
      Finsupp.prod_fintype m (fun i k => t i ^ k) (fun _ => pow_zero _)]
  ext m : 1
  change p.coeff m = 0
  by_cases hm : m ∈ p.support
  · exact linearIndependent_iff'.mp (bp60_euler_monomials_independent ht hc D hD)
      p.support (fun d => p.coeff d) hsum m hm
  · exact MvPolynomial.notMem_support_iff.mp hm

theorem euler_constants [CharZero K] [IsAlgClosed K] {t : ι → F} {c : ι → K}
    (ht : IsTranscendenceBasis K t) (hc : LinearIndependent ℚ c) (D : Derivation K F F)
    (hD : ∀ i, D (t i) = algebraMap K F (c i) * t i) :
    ∀ x : F, D x = 0 → ∃ k : K, algebraMap K F k = x := by
  have h := bp60_euler_algebraicIndependent ht.1.ne_zero hc D hD
  have halg : Algebra.IsAlgebraic K (bp60_eulerConstants D) := by
    rw [← trdeg_eq_zero_iff]
    by_contra hn
    have hle := (add_le_add (Cardinal.one_le_iff_ne_zero.mpr hn)
      h.cardinalMk_le_trdeg).trans_eq (trdeg_add_eq K (bp60_eulerConstants D) (A := F))
    rw [← ht.cardinalMk_eq_trdeg, Cardinal.mk_fintype] at hle
    have hbad : 1 + Fintype.card ι ≤ Fintype.card ι := by exact_mod_cast hle
    omega
  have hbot := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (bp60_eulerConstants D)
  intro x hx
  have hmem : x ∈ bp60_eulerConstants D := hx
  rw [hbot] at hmem
  exact hmem

end
end Q475
end BaysSec_60

section BaysSec_61

namespace Q475


 
theorem fg_determinants {K F : Type*} [Field K] [Field F] [Algebra K F]
    (V : Submodule K F) (hV : V.FG) (N : ℕ) :
    ∃ U : Submodule K F, U.FG ∧ ∀ n ≤ N, ∀ B : Matrix (Fin n) (Fin n) F,
      (∀ i j, B i j ∈ V) → B.det ∈ U := by
  refine ⟨(Finset.range (N + 1)).sup (fun n => V ^ n),
    Submodule.fg_finset_sup _ _ (fun n _ => hV.pow n), ?_⟩
  intro n hn B hB
  have hle : V ^ n ≤ (Finset.range (N + 1)).sup (fun m => V ^ m) :=
    Finset.le_sup (f := fun m => V ^ m) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  apply hle
  rw [Matrix.det_apply]
  refine (V ^ n).sum_mem fun σ _ => ?_
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]
  refine (V ^ n).smul_mem _ ?_
  have hprod (s : Finset (Fin n)) : (∏ i ∈ s, B (σ i) i) ∈ V ^ s.card := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.card_empty, pow_zero]
      exact Submodule.one_le.mp le_rfl
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
      exact Submodule.mul_mem_mul (hB (σ i) i) ih
  simpa only [Finset.card_univ, Fintype.card_fin] using hprod Finset.univ

end Q475
end BaysSec_61

section BaysSec_62






 

namespace Q475

 
theorem exists_derivation_formallyEtale {K A F : Type*}
    [CommRing K] [CommRing A] [CommRing F] [Algebra K A] [Algebra K F]
    [Algebra A F] [IsScalarTower K A F] [Algebra.FormallyEtale A F]
    (d : Derivation K A F) :
    ∃ D : Derivation K F F, ∀ a, D (algebraMap A F a) = d a := by
  have h := KaehlerDifferential.isBaseChange_of_formallyEtale K A F
  let f := h.lift d.liftKaehlerDifferential
  refine ⟨f.compDer (KaehlerDifferential.D K F), fun a => ?_⟩
  change f (KaehlerDifferential.D K F (algebraMap A F a)) = d a
  rw [← KaehlerDifferential.map_D K K A F]
  exact (h.lift_eq d.liftKaehlerDifferential (KaehlerDifferential.D K A a)).trans
    (d.liftKaehlerDifferential_comp_D a)

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem bp62_formallyEtale_transcendenceBasis {K F ι : Type*}
    [Field K] [Field F] [Algebra K F] [CharZero F] {t : ι → F}
    (ht : IsTranscendenceBasis K t) :
    Algebra.FormallyEtale (Algebra.adjoin K (Set.range t)) F := by
  have := ht.isAlgebraic_field
  have : Algebra.FormallyEtale (IntermediateField.adjoin K (Set.range t)) F :=
    Algebra.FormallyEtale.of_isSeparable _ F
  have : Algebra.FormallyEtale (Algebra.adjoin K (Set.range t))
      (IntermediateField.adjoin K (Set.range t)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  exact Algebra.FormallyEtale.comp _ (IntermediateField.adjoin K (Set.range t)) _


 
theorem exists_derivation_prescribed {K F ι : Type*}
    [Field K] [Field F] [Algebra K F] [CharZero F] {t : ι → F}
    (ht : IsTranscendenceBasis K t) (v : ι → F) :
    ∃ D : Derivation K F F, ∀ i, D (t i) = v i := by
  let : Algebra (MvPolynomial ι K) F := (MvPolynomial.aeval t).toAlgebra
  have : IsScalarTower K (MvPolynomial ι K) F :=
    IsScalarTower.of_algebraMap_eq fun k =>
      ((MvPolynomial.aeval t : MvPolynomial ι K →ₐ[K] F).commutes k).symm
  let : Algebra (MvPolynomial ι K) (Algebra.adjoin K (Set.range t)) :=
    ht.1.aevalEquiv.toAlgHom.toAlgebra
  have : IsScalarTower (MvPolynomial ι K) (Algebra.adjoin K (Set.range t)) F :=
    IsScalarTower.of_algebraMap_eq fun p => (ht.1.algebraMap_aevalEquiv p).symm
  have : Algebra.FormallyEtale (MvPolynomial ι K) (Algebra.adjoin K (Set.range t)) :=
    Algebra.FormallyEtale.of_equiv
      (AlgEquiv.ofBijective (Algebra.ofId _ _) ht.1.aevalEquiv.bijective)
  have := bp62_formallyEtale_transcendenceBasis ht
  have : Algebra.FormallyEtale (MvPolynomial ι K) F :=
    Algebra.FormallyEtale.comp _ (Algebra.adjoin K (Set.range t)) _
  obtain ⟨D, hD⟩ := exists_derivation_formallyEtale (MvPolynomial.mkDerivation K v)
  refine ⟨D, fun i => ?_⟩
  have he : algebraMap (MvPolynomial ι K) F (MvPolynomial.X i) = t i :=
    MvPolynomial.aeval_X t i
  rw [← he, hD, MvPolynomial.mkDerivation_X]

 
theorem exists_derivation_transcendenceBasis {K F ι : Type*}
    [Field K] [Field F] [Algebra K F] [CharZero F] {t : ι → F}
    (ht : IsTranscendenceBasis K t) (c : ι → K) :
    ∃ D : Derivation K F F, ∀ i, D (t i) = algebraMap K F (c i) * t i :=
  exists_derivation_prescribed ht fun i => algebraMap K F (c i) * t i

end Q475
end BaysSec_62

section BaysSec_63

namespace Q475


 
theorem fg_function_field {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : Submodule K L) (hV : V.FG) {r : ℕ} (g : Fin r → L) :
    ∃ F : IntermediateField K L, F.FG ∧ (∀ j, g j ∈ F) ∧
      ∃ W : Submodule K F, W.FG ∧ ∀ x ∈ V, ∃ a ∈ W, (a : L) = x := by
  classical
  let : Module.Finite K V := Module.Finite.iff_fg.mpr hV
  obtain ⟨s, hs⟩ := hV
  let t := s ∪ Finset.univ.image g
  let F := IntermediateField.adjoin K (t : Set L)
  have hmem : V ≤ F.toSubalgebra.toSubmodule := by
    rw [← hs]
    refine Submodule.span_le.mpr ?_
    intro x hx
    exact IntermediateField.subset_adjoin K (t : Set L) (Finset.mem_union.mpr (Or.inl hx))
  let inclusion : V →ₗ[K] F :=
    { toFun := fun x => ⟨x.val, hmem x.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨F, ⟨t, rfl⟩, ?_, inclusion.range, Submodule.fg_range inclusion, ?_⟩
  · intro j
    exact IntermediateField.subset_adjoin K (t : Set L)
      (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)))
  · intro x hx
    exact ⟨inclusion ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩

end Q475
end BaysSec_63

section BaysSec_64

namespace Q475

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {ι : Type*} [Fintype ι]

 
private theorem bp64_additive_on_monomial {A : Type*} [AddCommGroup A] (ν : F → A)
    (hmul : ∀ x y : F, x ≠ 0 → y ≠ 0 → ν (x * y) = ν x + ν y)
    (g : ι → F) (hg : ∀ i, g i ≠ 0) (m : ι → ℤ) :
    ν (∏ i, g i ^ m i) = ∑ i, m i • ν (g i) := by
  classical
  have h1 : ν 1 = 0 := by
    have h := hmul 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hpow (i : ι) (n : ℤ) : ν (g i ^ n) = n • ν (g i) := by
    induction n using Int.induction_on with
    | zero => rw [zpow_zero, h1, zero_smul]
    | succ n ih =>
      rw [zpow_add_one₀ (hg i), hmul _ _ (zpow_ne_zero _ (hg i)) (hg i), ih, add_smul, one_smul]
    | pred n ih =>
      rw [sub_smul, one_smul, eq_sub_iff_add_eq, ← ih,
        ← hmul _ _ (zpow_ne_zero _ (hg i)) (hg i), ← zpow_add_one₀ (hg i), sub_add_cancel]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, h1]
  | @insert i s hi ih =>
    have hs : (∏ j ∈ s, g j ^ m j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hg j)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, hmul _ _ (zpow_ne_zero _ (hg i)) hs,
      hpow, ih]

 
theorem wronskianLog (D : Derivation K F F) (g : ι → F) (hg : ∀ i, g i ≠ 0) :
    ∃ W : Submodule K F, W.FG ∧ ∀ m : ι → ℤ,
      D (∏ i, g i ^ m i) / (∏ i, g i ^ m i) ∈ W := by
  have hmul (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
      D (x * y) / (x * y) = D x / x + D y / y := by
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, add_div, mul_div_mul_left _ _ hx,
      mul_comm x y, mul_div_mul_left _ _ hy, add_comm]
  refine ⟨Submodule.span K (Set.range fun i => D (g i) / g i),
    Submodule.fg_span (Set.finite_range _), ?_⟩
  intro m
  rw [bp64_additive_on_monomial (fun x => D x / x) hmul g hg m]
  apply Submodule.sum_mem
  intro i _
  apply zsmul_mem
  exact Submodule.subset_span ⟨i, rfl⟩

 
theorem wronskianOrder (ν : F → ℤ)
    (hdiv : ∀ x y : F, x ≠ 0 → y ≠ 0 → ν (x / y) = ν x - ν y)
    (g : ι → F) (hg : ∀ i, g i ≠ 0) (m : ι → ℤ) :
    ν (∏ i, g i ^ m i) = ∑ i, m i * ν (g i) := by
  have hmul (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : ν (x * y) = ν x + ν y := by
    have h := hdiv (x * y) y (mul_ne_zero hx hy) hy
    rw [mul_div_cancel_right₀ _ hy] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  simpa only [zsmul_eq_mul, Int.cast_id] using bp64_additive_on_monomial ν hmul g hg m

end Q475
end BaysSec_64

section BaysSec_65

namespace Q475


 
structure DivisorSystem (K F : Type*) [Field K] [Field F] [Algebra K F] where
  places : Set (F → ℤ)
  sep : ∀ ν ∈ places, ∀ x y : F, x ≠ 0 → y ≠ 0 → ν x < ν y →
    x + y ≠ 0 ∧ ν (x + y) = ν x
  sc : ∀ ν ∈ places, ∀ (a : K) (x : F), a ≠ 0 → x ≠ 0 → ν (a • x) = ν x
  div : ∀ ν ∈ places, ∀ x y : F, x ≠ 0 → y ≠ 0 → ν (x/y) = ν x - ν y
  support : ∀ x : F, x ≠ 0 → {ν ∈ places | ν x ≠ 0}.Finite
  constants : ∀ x : F, x ≠ 0 → (∀ ν ∈ places, ν x = 0) →
    ∃ c : K, algebraMap K F c = x

 
def FunctionFieldDivisors : Prop :=
  ∀ F : IntermediateField (algebraicClosure ℚ ℂ) ℂ, F.FG →
    Nonempty (DivisorSystem (algebraicClosure ℚ ℂ) F)

 
def FunctionFieldDerivations : Prop :=
  ∀ F : IntermediateField (algebraicClosure ℚ ℂ) ℂ, F.FG →
    ∃ D : Derivation (algebraicClosure ℚ ℂ) F F, ∀ x : F, D x = 0 →
      ∃ c : algebraicClosure ℚ ℂ, algebraMap (algebraicClosure ℚ ℂ) F c = x

end Q475
end BaysSec_65

section BaysSec_66

namespace Q475


 
theorem wronskian_ratio {n : ℕ} {K F : Type*} [Field K] [Field F] [Algebra K F]
    (B : Matrix (Fin n) (Fin (n+1)) F) (y : Fin (n+1) → F) (c : Fin (n+1) → K)
    (hy : ∀ j, y j ≠ 0) (hc : ∀ j, c j ≠ 0)
    (hker : ∀ i, ∑ j, B i j * y j * algebraMap K F (c j) = 0)
    (hdet : (B.submatrix id Fin.succ).det ≠ 0) (j : Fin n) :
    ∃ σ : Fin n → Fin (n+1), (B.submatrix id σ).det ≠ 0 ∧
      y j.succ / y 0 = -(algebraMap K F (c 0) / algebraMap K F (c j.succ)) *
        ((B.submatrix id σ).det / (B.submatrix id Fin.succ).det) := by
  let A := B.submatrix id Fin.succ
  let σ : Fin n → Fin (n+1) := Function.update Fin.succ j 0
  have hcol : A.updateCol j (fun i => B i 0) = B.submatrix id σ := by
    ext i k
    by_cases h : k = j
    · subst k
      simp [σ, Matrix.updateCol_self]
    · simp [A, σ, Matrix.updateCol_apply, h, Ne.symm h]
  have hsum :
      (fun i => ∑ k : Fin n, (y k.succ * algebraMap K F (c k.succ)) • A i k) =
        (-(y 0 * algebraMap K F (c 0))) • (fun i => B i 0) := by
    funext i
    have hi := hker i
    rw [Fin.sum_univ_succ] at hi
    trans ∑ k : Fin n, B i k.succ * y k.succ * algebraMap K F (c k.succ)
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [A, Matrix.submatrix_apply, id_eq, smul_eq_mul]
      ring
    · rw [eq_neg_of_add_eq_zero_right hi, Pi.smul_apply, smul_eq_mul]
      ring
  have hprod := Matrix.det_updateCol_sum A j
    (fun k => y k.succ * algebraMap K F (c k.succ))
  rw [hsum, Matrix.det_updateCol_smul, hcol, smul_eq_mul] at hprod
  have hcj : algebraMap K F (c j.succ) ≠ 0 := by
    intro hz
    apply hc j.succ
    apply (algebraMap K F).injective
    rw [hz, map_zero]
  refine ⟨σ, ?_, ?_⟩
  · intro hz
    rw [hz, mul_zero] at hprod
    exact mul_ne_zero (mul_ne_zero (hy j.succ) hcj) hdet hprod.symm
  · change y j.succ / y 0 = -(algebraMap K F (c 0) / algebraMap K F (c j.succ)) *
      ((B.submatrix id σ).det / A.det)
    rw [neg_mul, div_mul_div_comm, ← neg_div, div_eq_div_iff (hy 0) (mul_ne_zero hcj hdet)]
    linear_combination -hprod

end Q475
end BaysSec_66

section BaysSec_67

namespace Q475

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem bp67_normalized_derivative_step (D : Derivation K F F) (z y : F) (hy : y ≠ 0) :
    D z / y = D (z / y) + (z / y) * (D y / y) := by
  have h := D.leibniz (z / y) y
  rw [div_mul_cancel₀ _ hy, smul_eq_mul, smul_eq_mul] at h
  rw [h, add_div, mul_div_assoc, mul_comm y, mul_div_cancel_right₀ _ hy, add_comm]


 
theorem wronskianSpaces (D : Derivation K F F) (V W : Submodule K F)
    (hV : V.FG) (hW : W.FG) (N : ℕ) :
    ∃ U : Submodule K F, U.FG ∧ ∀ (a y : F), y ≠ 0 → a ∈ V → D y / y ∈ W →
      ∀ r ≤ N, D^[r] (a * y) / y ∈ U := by
  induction N with
  | zero =>
    refine ⟨V, hV, ?_⟩
    intro a y hy ha _ r hr
    rwa [Nat.eq_zero_of_le_zero hr, Function.iterate_zero_apply, mul_div_cancel_right₀ _ hy]
  | succ N ih =>
    obtain ⟨U, hU, h⟩ := ih
    refine ⟨U ⊔ (U.map D.toLinearMap ⊔ U * W),
      hU.sup ((hU.map D.toLinearMap).sup (hU.mul hW)), ?_⟩
    intro a y hy ha hw r hr
    cases r with
    | zero => exact Submodule.mem_sup_left (h a y hy ha hw 0 (Nat.zero_le N))
    | succ r =>
      have hz := h a y hy ha hw r (Nat.le_of_succ_le_succ hr)
      rw [Function.iterate_succ_apply', bp67_normalized_derivative_step D _ y hy]
      exact Submodule.mem_sup_right (Submodule.mem_sup.mpr
        ⟨_, ⟨_, hz, rfl⟩, _, Submodule.mul_mem_mul hz hw, rfl⟩)

end Q475
end BaysSec_67

section BaysSec_68

namespace Q475

variable {K F : Type*} [Field K] [Field F] [Algebra K F]


 
private theorem bp68_valuation_add_sum (ν : F → ℤ)
    (hsep : ∀ x y : F, x ≠ 0 → y ≠ 0 → ν x < ν y → x + y ≠ 0 ∧ ν (x + y) = ν x)
    (x : F) (hx : x ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, f i ≠ 0 → ν x < ν (f i)) :
    x + ∑ i ∈ s, f i ≠ 0 ∧ ν (x + ∑ i ∈ s, f i) = ν x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hx]
  | @insert i s hi ih =>
    obtain ⟨hne, heq⟩ := ih (fun j hj => h j (Finset.mem_insert.mpr (Or.inr hj)))
    rw [Finset.sum_insert hi, add_comm (f i), ← add_assoc]
    by_cases hz : f i = 0
    · rw [hz, add_zero]
      exact ⟨hne, heq⟩
    obtain ⟨hn, hv⟩ := hsep _ _ hne hz (heq.trans_lt (h i (Finset.mem_insert_self i s) hz))
    exact ⟨hn, hv.trans heq⟩


 
theorem finite_valuation_image (ν : F → ℤ)
    (hsep : ∀ x y : F, x ≠ 0 → y ≠ 0 → ν x < ν y → x + y ≠ 0 ∧ ν (x + y) = ν x)
    (hsc : ∀ (a : K) (x : F), a ≠ 0 → x ≠ 0 → ν (a • x) = ν x)
    (V : Submodule K F) [FiniteDimensional K V] :
    (ν '' {x : F | x ∈ V ∧ x ≠ 0}).Finite := by
  classical
  let S := ν '' {x : F | x ∈ V ∧ x ≠ 0}
  have hrep (i : S) : ∃ x : F, x ∈ V ∧ x ≠ 0 ∧ ν x = i.val := by
    obtain ⟨x, ⟨hx, hn⟩, hv⟩ := i.property
    exact ⟨x, hx, hn, hv⟩
  choose x hx hn hv using hrep
  have hli : LinearIndependent K x := by
    refine linearIndependent_iff'.mpr ?_
    intro s a hsum i hi
    by_contra hai
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (s.filter fun k => a k ≠ 0)
      (fun k => k.val) ⟨i, Finset.mem_filter.mpr ⟨hi, hai⟩⟩
    obtain ⟨hjs, haj⟩ := Finset.mem_filter.mp hj
    have hlt (k : S) (hk : k ∈ s.erase j) (hak : a k • x k ≠ 0) :
        ν (a j • x j) < ν (a k • x k) := by
      have hne : a k ≠ 0 := fun h => hak (by rw [h, zero_smul])
      obtain ⟨hkj, hks⟩ := Finset.mem_erase.mp hk
      rw [hsc _ _ haj (hn j), hsc _ _ hne (hn k), hv, hv]
      exact lt_of_le_of_ne (hmin k (Finset.mem_filter.mpr ⟨hks, hne⟩))
        (fun he => hkj (Subtype.ext he.symm))
    have h := bp68_valuation_add_sum ν hsep (a j • x j) (smul_ne_zero haj (hn j))
      (s.erase j) (fun k => a k • x k) hlt
    exact h.1 ((Finset.add_sum_erase s (fun k => a k • x k) hjs).trans hsum)
  obtain ⟨t, ht⟩ := (show V.FG from Module.Finite.iff_fg.mp inferInstance)
  apply Set.finite_coe_iff.mp
  apply hli.finite_of_le_span_finite x (t : Set F)
  rw [ht]
  rintro _ ⟨i, rfl⟩
  exact hx i

end Q475
end BaysSec_68

section BaysSec_69




 




























































 

public section

namespace NumberField

open Finset Function Height InfinitePlace Module

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable {ι : Type*} [Finite ι]






 

section Archimedean


 
lemma prod_embeddings_eq {M : Type*} [CommMonoid M] (f : InfinitePlace K → M) :
    ∏ φ : K →+* ℂ, f (InfinitePlace.mk φ) = ∏ w : InfinitePlace K, f w ^ w.mult := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ ↦ f (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [Finset.prod_congr rfl (fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2]),
    Finset.prod_const, card_filter_mk_eq]

open scoped Classical in
 
private lemma bp69_card_filter_comp_eq (ψ : K →+* ℂ) :
    #{φ : L →+* ℂ | φ.comp (algebraMap K L) = ψ} = finrank K L := by
  let : Algebra K ℂ := ψ.toAlgebra
  rw [← AlgHom.card K L ℂ]
  refine (Finset.card_nbij AlgHom.toRingHom (fun σ _ ↦ ?_) AlgHom.toRingHom_injective.injOn
    (fun φ hφ ↦ ?_)).symm
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_univ, true_and]
    ext r
    simp [RingHom.algebraMap_toAlgebra]
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hφ
    exact ⟨⟨φ, fun r ↦ by simp [RingHom.algebraMap_toAlgebra, ← hφ]⟩, mem_univ _, rfl⟩

open scoped Classical in

 
lemma prod_comp_eq_prod_pow (F : (K →+* ℂ) → ℝ) :
    ∏ φ : L →+* ℂ, F (φ.comp (algebraMap K L)) = (∏ ψ : K →+* ℂ, F ψ) ^ finrank K L := by
  rw [← Finset.prod_fiberwise Finset.univ (fun φ : L →+* ℂ ↦ φ.comp (algebraMap K L))
    (fun φ ↦ F (φ.comp (algebraMap K L))), ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun ψ _ ↦ ?_
  rw [Finset.prod_congr rfl (fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2]),
    Finset.prod_const, bp69_card_filter_comp_eq]





 
theorem prod_infinitePlace_pow_mult_eq (f : InfinitePlace K → ℝ) (g : InfinitePlace L → ℝ)
    (h : ∀ φ : L →+* ℂ, g (InfinitePlace.mk φ) = f (InfinitePlace.mk (φ.comp (algebraMap K L)))) :
    ∏ w : InfinitePlace L, g w ^ w.mult = (∏ v : InfinitePlace K, f v ^ v.mult) ^ finrank K L := by
  rw [← prod_embeddings_eq (K := L) g, ← prod_embeddings_eq (K := K) f,
    ← prod_comp_eq_prod_pow (fun ψ ↦ f (InfinitePlace.mk ψ))]
  exact Finset.prod_congr rfl fun φ _ ↦ h φ

omit [Finite ι] in
private lemma bp69_prod_infinitePlace_algebraMap (x : ι → K) :
    ∏ w : InfinitePlace L, (⨆ i, w (algebraMap K L (x i))) ^ w.mult =
      (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) ^ finrank K L :=
  prod_infinitePlace_pow_mult_eq _ _ fun φ ↦ iSup_congr fun i ↦ by simp [InfinitePlace.apply]

end Archimedean






 

section NonArchimedean

private lemma bp69_absNorm_map_eq (I : Ideal (𝓞 K)) :
    Ideal.absNorm (I.map (algebraMap (𝓞 K) (𝓞 L))) = Ideal.absNorm I ^ finrank K L := by
  rw [← Ideal.absNorm_relNorm (𝓞 K), Ideal.relNorm_algebraMap, map_pow,
    IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]

omit [NumberField K] [NumberField L] in
private lemma bp69_coe_algebraMap_ringOfIntegers (a : 𝓞 K) :
    ((algebraMap (𝓞 K) (𝓞 L) a : 𝓞 L) : L) = algebraMap K L (a : K) :=
  (IsScalarTower.algebraMap_apply K K L a).symm

private lemma bp69_finprod_finitePlace_algebraMap_int {y : ι → 𝓞 K} (hy : y ≠ 0) :
    ∏ᶠ w : FinitePlace L, ⨆ i, w (algebraMap K L (y i : K)) =
      (∏ᶠ v : FinitePlace K, ⨆ i, v (y i : K)) ^ finrank K L := by
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) :=
    FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)
  have hy' : (fun i ↦ algebraMap (𝓞 K) (𝓞 L) (y i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact Function.ne_iff.mpr ⟨i, fun h ↦ hi (hinj (h.trans (map_zero _).symm))⟩
  have hspan : Ideal.span (Set.range fun i ↦ algebraMap (𝓞 K) (𝓞 L) (y i)) =
      (Ideal.span (Set.range y)).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hK := absNorm_mul_finprod_finitePlace_eq_one hy
  have hL := absNorm_mul_finprod_finitePlace_eq_one hy'
  rw [hspan, bp69_absNorm_map_eq] at hL
  simp_rw [bp69_coe_algebraMap_ringOfIntegers (L := L)] at hL
  have hN : ((Ideal.span (Set.range y)).absNorm : ℝ) ≠ 0 := by
    have : Ideal.span (Set.range y) ≠ ⊥ := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      exact fun h ↦ hi (by simpa using (Ideal.span_eq_bot.mp h) (y i) ⟨i, rfl⟩)
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr this
  refine mul_left_cancel₀ (pow_ne_zero (finrank K L) hN) ?_
  rw [← mul_pow, hK, one_pow]
  exact_mod_cast hL

end NonArchimedean



 

 
private lemma bp69_exists_integer_tuple (x : ι → K) :
    ∃ (d : K) (y : ι → 𝓞 K), d ≠ 0 ∧ ∀ i, (y i : K) = d * x i := by
  have := Fintype.ofFinite ι
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 K))
    (Finset.univ : Finset ι) x
  refine ⟨algebraMap (𝓞 K) K (b : 𝓞 K), fun i ↦ (hb i (Finset.mem_univ i)).choose, ?_, fun i ↦ ?_⟩
  · exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr
      (nonZeroDivisors.coe_ne_zero b)
  · have h := (hb i (Finset.mem_univ i)).choose_spec
    rw [show (((hb i (Finset.mem_univ i)).choose : 𝓞 K) : K)
      = algebraMap (𝓞 K) K (hb i (Finset.mem_univ i)).choose from rfl, h, Algebra.smul_def]

private lemma bp69_mulHeight_pow_finrank_int (y : ι → 𝓞 K) :
    Height.mulHeight (fun i ↦ (y i : K)) ^ finrank K L
      = Height.mulHeight (fun i ↦ algebraMap K L (y i : K)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hz : (fun i ↦ (y i : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact Function.ne_iff.mpr ⟨i, by simpa using hi⟩
  have hz' : (fun i ↦ algebraMap K L (y i : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact Function.ne_iff.mpr ⟨i, fun h ↦ hi (FaithfulSMul.algebraMap_injective K L
      (by simpa using h))⟩
  rw [NumberField.mulHeight_eq hz, NumberField.mulHeight_eq hz', mul_pow,
    bp69_prod_infinitePlace_algebraMap (L := L), bp69_finprod_finitePlace_algebraMap_int hy]


 
theorem mulHeight_pow_finrank (x : ι → K) :
    Height.mulHeight x ^ finrank K L = Height.mulHeight (algebraMap K L ∘ x) := by
  obtain ⟨d, y, hd, hy⟩ := bp69_exists_integer_tuple (K := K) x
  have hd' : algebraMap K L d ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K L)).mpr hd
  have h1 : (fun i ↦ (y i : K)) = d • x := baysFunext fun i ↦ by rw [hy i]; rfl
  have h2 : (fun i ↦ algebraMap K L (y i : K)) = algebraMap K L d • (algebraMap K L ∘ x) := by
    funext i
    simp [hy i]
  have e1 : Height.mulHeight (fun i ↦ (y i : K)) = Height.mulHeight x :=
    h1 ▸ Height.mulHeight_smul_eq_mulHeight x hd
  have e2 : Height.mulHeight (fun i ↦ algebraMap K L (y i : K))
      = Height.mulHeight (algebraMap K L ∘ x) :=
    h2 ▸ Height.mulHeight_smul_eq_mulHeight _ hd'
  rw [← e1, ← e2]
  exact bp69_mulHeight_pow_finrank_int y

 
theorem mulHeight₁_pow_finrank (x : K) :
    Height.mulHeight₁ x ^ finrank K L = Height.mulHeight₁ (algebraMap K L x) := by
  rw [Height.mulHeight₁_eq_mulHeight, Height.mulHeight₁_eq_mulHeight,
    mulHeight_pow_finrank (L := L)]
  congr 1
  funext i
  fin_cases i <;> simp

 
theorem finrank_nsmul_logHeight (x : ι → K) :
    finrank K L • Height.logHeight x = Height.logHeight (algebraMap K L ∘ x) := by
  rw [Height.logHeight_eq_log_mulHeight, Height.logHeight_eq_log_mulHeight,
    ← mulHeight_pow_finrank (L := L), Real.log_pow, nsmul_eq_mul]

 
theorem finrank_nsmul_logHeight₁ (x : K) :
    finrank K L • Height.logHeight₁ x = Height.logHeight₁ (algebraMap K L x) := by
  rw [Height.logHeight₁_eq_log_mulHeight₁, Height.logHeight₁_eq_log_mulHeight₁,
    ← mulHeight₁_pow_finrank (L := L), Real.log_pow, nsmul_eq_mul]

open scoped Classical IntermediateField in

 
theorem absMulHeight₁_eq (x : K) :
    absMulHeight₁ x = Height.mulHeight₁ x ^ (finrank ℚ K : ℝ)⁻¹ := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
  have : NumberField ℚ⟮x⟯ := {}
  rw [absMulHeight₁, dite_eq_left_of_eq_true (eq_true hx)]
  have key : Height.mulHeight₁ (IntermediateField.AdjoinSimple.gen ℚ x) ^ finrank ℚ⟮x⟯ K
      = Height.mulHeight₁ x := mulHeight₁_pow_finrank _
  have hpos : (0 : ℝ) ≤ Height.mulHeight₁ (IntermediateField.AdjoinSimple.gen ℚ x) :=
    le_trans zero_le_one (Height.one_le_mulHeight₁ _)
  rw [← key, ← Real.rpow_natCast _ (finrank ℚ⟮x⟯ K), ← Real.rpow_mul hpos]
  congr 1
  rw [← Module.finrank_mul_finrank ℚ ℚ⟮x⟯ K]
  have h1 : (Module.finrank ℚ ℚ⟮x⟯ : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := ℚ⟮x⟯)).ne'
  have h2 : (Module.finrank ℚ⟮x⟯ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ⟮x⟯) (M := K)).ne'
  push_cast
  field_simp


 
theorem absMulHeight₁_pow_finrank (x : K) :
    absMulHeight₁ x ^ finrank ℚ K = Height.mulHeight₁ x := by
  rw [absMulHeight₁_eq, ← Real.rpow_natCast _ (finrank ℚ K),
    ← Real.rpow_mul (Height.mulHeight₁_nonneg x), inv_mul_cancel₀, Real.rpow_one]
  exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := K)).ne'


 
theorem absLogHeight₁_eq (x : K) :
    absLogHeight₁ x = Height.logHeight₁ x / finrank ℚ K := by
  rw [absLogHeight₁, absMulHeight₁_eq, Real.log_rpow (Height.mulHeight₁_pos x),
    Height.logHeight₁_eq_log_mulHeight₁, inv_mul_eq_div]








 

section Arakelov

variable {κ : Type*} [Fintype κ]



 
private lemma bp69_sqrt_pow_eq_rpow {S : ℝ} (hS : 0 ≤ S) (n : ℕ) :
    Real.sqrt S ^ n = S ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (S ^ ((1 : ℝ) / 2)) n, ← Real.rpow_mul hS]
  congr 1
  ring

private lemma bp69_prod_infinitePlace_arakelov_algebraMap (x : κ → K) :
    ∏ w : InfinitePlace L, (∑ i, w (algebraMap K L (x i)) ^ 2) ^ ((w.mult : ℝ) / 2) =
      (∏ v : InfinitePlace K, (∑ i, v (x i) ^ 2) ^ ((v.mult : ℝ) / 2)) ^ finrank K L := by
  have key := prod_infinitePlace_pow_mult_eq (K := K) (L := L)
    (fun v ↦ Real.sqrt (∑ i, v (x i) ^ 2))
    (fun w ↦ Real.sqrt (∑ i, w (algebraMap K L (x i)) ^ 2))
    (fun φ ↦ congrArg Real.sqrt
      (Finset.sum_congr rfl fun i _ ↦ by simp [InfinitePlace.apply]))
  calc ∏ w : InfinitePlace L, (∑ i, w (algebraMap K L (x i)) ^ 2) ^ ((w.mult : ℝ) / 2)
      = ∏ w : InfinitePlace L, Real.sqrt (∑ i, w (algebraMap K L (x i)) ^ 2) ^ w.mult :=
        Finset.prod_congr rfl fun w _ ↦ (bp69_sqrt_pow_eq_rpow (by positivity) w.mult).symm
    _ = (∏ v : InfinitePlace K, Real.sqrt (∑ i, v (x i) ^ 2) ^ v.mult) ^ finrank K L := key
    _ = _ := by
        congr 1
        exact Finset.prod_congr rfl fun v _ ↦ bp69_sqrt_pow_eq_rpow (by positivity) v.mult

private lemma bp69_arakelovMulHeight_pow_finrank_int (y : κ → 𝓞 K) :
    arakelovMulHeight (fun i ↦ (y i : K)) ^ finrank K L
      = arakelovMulHeight (fun i ↦ algebraMap K L (y i : K)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [show (fun _ : κ ↦ (0 : K)) = 0 from rfl, show (fun _ : κ ↦ (0 : L)) = 0 from rfl]
  have hz : (fun i ↦ (y i : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact Function.ne_iff.mpr ⟨i, by simpa using hi⟩
  have hz' : (fun i ↦ algebraMap K L (y i : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact Function.ne_iff.mpr ⟨i, fun h ↦ hi (FaithfulSMul.algebraMap_injective K L
      (by simpa using h))⟩
  rw [arakelovMulHeight_eq hz, arakelovMulHeight_eq hz', mul_pow,
    bp69_prod_infinitePlace_arakelov_algebraMap (L := L), bp69_finprod_finitePlace_algebraMap_int hy]



 
theorem arakelovMulHeight_pow_finrank (x : κ → K) :
    arakelovMulHeight x ^ finrank K L = arakelovMulHeight (algebraMap K L ∘ x) := by
  obtain ⟨d, y, hd, hy⟩ := bp69_exists_integer_tuple (K := K) x
  have hd' : algebraMap K L d ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K L)).mpr hd
  have h1 : (fun i ↦ (y i : K)) = d • x := baysFunext fun i ↦ by rw [hy i]; rfl
  have h2 : (fun i ↦ algebraMap K L (y i : K)) = algebraMap K L d • (algebraMap K L ∘ x) := by
    funext i
    simp [hy i]
  have e1 : arakelovMulHeight (fun i ↦ (y i : K)) = arakelovMulHeight x :=
    h1 ▸ arakelovMulHeight_smul_eq x hd
  have e2 : arakelovMulHeight (fun i ↦ algebraMap K L (y i : K))
      = arakelovMulHeight (algebraMap K L ∘ x) :=
    h2 ▸ arakelovMulHeight_smul_eq _ hd'
  rw [← e1, ← e2]
  exact bp69_arakelovMulHeight_pow_finrank_int y

 
theorem finrank_nsmul_arakelovLogHeight (x : κ → K) :
    finrank K L • arakelovLogHeight x = arakelovLogHeight (algebraMap K L ∘ x) := by
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovLogHeight_eq_log_arakelovMulHeight,
    ← arakelovMulHeight_pow_finrank (L := L), Real.log_pow, nsmul_eq_mul]

end Arakelov






 

section Examples

 
example {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι] (x : ι → ℚ) :
    Height.mulHeight x ^ finrank ℚ K = Height.mulHeight (algebraMap ℚ K ∘ x) :=
  mulHeight_pow_finrank x


 
example {K : Type*} [Field K] [NumberField K] :
    Height.mulHeight₁ (algebraMap ℚ K (3 / 4)) = 4 ^ finrank ℚ K := by
  rw [← mulHeight₁_pow_finrank, Rat.mulHeight₁_eq_max]
  norm_num

end Examples

end NumberField

end
end BaysSec_69

section BaysSec_70




 







































































 

public section

open Finset Function Height AdmissibleAbsValues Real

namespace AbsoluteValue

variable {K : Type*} [Field K] {α ι κ : Type*}




 
theorem iSup_abv_sum_comp_le' [Nonempty ι] [Finite κ] (v : AbsoluteValue K ℝ) {n : ℕ}
    {s : ι → Finset α} (hs : ∀ i, #(s i) ≤ n) (f : α → ι → κ) (w : κ → K) :
    ⨆ i, v (∑ a ∈ s i, w (f a i)) ≤ n * ⨆ k, v (w k) := by
  have hw : (0 : ℝ) ≤ ⨆ k, v (w k) := Real.iSup_nonneg_of_nonnegHomClass v _
  refine ciSup_le fun i ↦ ?_
  calc v (∑ a ∈ s i, w (f a i))
      ≤ ∑ a ∈ s i, v (w (f a i)) := v.sum_le _ _
    _ ≤ ∑ _a ∈ s i, ⨆ k, v (w k) :=
        Finset.sum_le_sum fun a _ ↦ Finite.le_ciSup_of_le (f a i) le_rfl
    _ = #(s i) * ⨆ k, v (w k) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ n * ⨆ k, v (w k) := by gcongr; exact_mod_cast hs i

 
theorem iSup_abv_sum_comp_le [Nonempty ι] [Finite κ] (v : AbsoluteValue K ℝ) (s : Finset α)
    (f : α → ι → κ) (w : κ → K) :
    ⨆ i, v (∑ a ∈ s, w (f a i)) ≤ #s * ⨆ k, v (w k) :=
  v.iSup_abv_sum_comp_le' (s := fun _ ↦ s) (fun _ ↦ le_rfl) f w

end AbsoluteValue

namespace IsNonarchimedean

variable {K : Type*} [Field K] {α ι κ : Type*}



 
theorem iSup_abv_sum_comp_le' [Nonempty ι] [Finite κ] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (s : ι → Finset α) (f : α → ι → κ) (w : κ → K) :
    ⨆ i, v (∑ a ∈ s i, w (f a i)) ≤ ⨆ k, v (w k) := by
  have hw : (0 : ℝ) ≤ ⨆ k, v (w k) := Real.iSup_nonneg_of_nonnegHomClass v _
  refine ciSup_le fun i ↦ (hv.apply_sum_le).trans ?_
  rcases isEmpty_or_nonempty (s i : Type _) with h | h
  · simpa using hw
  exact ciSup_le fun a ↦ Finite.le_ciSup_of_le (f a.val i) le_rfl

 
theorem iSup_abv_sum_comp_le [Nonempty ι] [Finite κ] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (s : Finset α) (f : α → ι → κ) (w : κ → K) :
    ⨆ i, v (∑ a ∈ s, w (f a i)) ≤ ⨆ k, v (w k) :=
  hv.iSup_abv_sum_comp_le' (fun _ ↦ s) f w

end IsNonarchimedean

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {α ι κ : Type*}



 








 
theorem mulHeight_sum_comp_le' [Finite ι] [Finite κ] {n : ℕ} (hn : 0 < n) {s : ι → Finset α}
    (hs : ∀ i, #(s i) ≤ n) (f : α → ι → κ) (w : κ → K) :
    mulHeight (fun i ↦ ∑ a ∈ s i, w (f a i)) ≤ (n : ℝ) ^ totalWeight K * mulHeight w := by
  have hcard : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs1 : (1 : ℝ) ≤ (n : ℝ) ^ totalWeight K := one_le_pow₀ hcard
  rcases eq_or_ne (fun i ↦ ∑ a ∈ s i, w (f a i)) (0 : ι → K) with h0 | h0
  · rw [h0, mulHeight_zero]
    exact hs1.trans <| le_mul_of_one_le_right (by positivity) (one_le_mulHeight w)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp h0
  have hι : Nonempty ι := ⟨i₀⟩
  have hw : w ≠ 0 := by
    rintro rfl
    exact hi₀ (by simp)
  rw [mulHeight_eq h0, mulHeight_eq hw]
  have hconst : ((n : ℝ)) ^ totalWeight K
      = (Multiset.map (fun _ : AbsoluteValue K ℝ ↦ (n : ℝ)) archAbsVal).prod := by
    rw [Multiset.map_const', Multiset.prod_replicate]
    rfl
  rw [hconst, ← mul_assoc, ← Multiset.prod_map_mul]
  refine mul_le_mul ?_ ?_ ?_ ?_
  · exact Multiset.prod_map_le_prod_map₀ _ _
      (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _) fun v _ ↦ v.iSup_abv_sum_comp_le' hs f w
  · exact finprod_le_finprod₀ (Height.baysHasFiniteMulSupport_iSup h0)
      (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
      (Height.baysHasFiniteMulSupport_iSup hw) fun v ↦
        (isNonarchimedean _ v.prop).iSup_abv_sum_comp_le' s f w
  · exact finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _
  · exact Multiset.prod_map_nonneg fun v _ ↦
      mul_nonneg (by positivity) (Real.iSup_nonneg_of_nonnegHomClass v _)

 
theorem mulHeight_sum_comp_le [Finite ι] [Finite κ] {s : Finset α} (hs : s.Nonempty)
    (f : α → ι → κ) (w : κ → K) :
    mulHeight (fun i ↦ ∑ a ∈ s, w (f a i)) ≤ (#s : ℝ) ^ totalWeight K * mulHeight w :=
  mulHeight_sum_comp_le' hs.card_pos (s := fun _ ↦ s) (fun _ ↦ le_rfl) f w

 
theorem logHeight_sum_comp_le [Finite ι] [Finite κ] {s : Finset α} (hs : s.Nonempty)
    (f : α → ι → κ) (w : κ → K) :
    logHeight (fun i ↦ ∑ a ∈ s, w (f a i)) ≤ totalWeight K * log #s + logHeight w := by
  have hcard : (0 : ℝ) < (#s : ℝ) := by exact_mod_cast hs.card_pos
  simp only [logHeight_eq_log_mulHeight]
  refine (log_le_log (mulHeight_pos _) (mulHeight_sum_comp_le hs f w)).trans_eq ?_
  rw [log_mul (by positivity) (mulHeight_ne_zero w), log_pow]



 












 
theorem mulHeight₁_sum_mul_le [Fintype ι] [Nonempty ι] (a x : ι → K) :
    mulHeight₁ (∑ i, a i * x i)
      ≤ (Nat.card ι : ℝ) ^ totalWeight K * (mulHeightAff a * mulHeightAff x) := by
  classical
  have hpos : 0 < Nat.card ι := Nat.card_pos
  set A : Option ι → K := fun o ↦ o.elim 1 a with hA
  set X : Option ι → K := fun o ↦ o.elim 1 x with hX
  set w : Option ι × Option ι → K := fun p ↦ A p.1 * X p.2 with hw
  set s : Fin 2 → Finset (Option ι) :=
    ![(Finset.univ : Finset ι).image some, {none}] with hs
  have hcard : ∀ j, #(s j) ≤ Nat.card ι := by
    intro j
    fin_cases j
    · simp [hs, Finset.card_image_of_injective _ (Option.some_injective ι),
        Nat.card_eq_fintype_card]
    · simpa [hs] using hpos.nat_succ_le
  have key : (fun j : Fin 2 ↦ ∑ o ∈ s j, w (o, o)) = ![∑ i, a i * x i, 1] := by
    ext j
    fin_cases j
    · simp [hs, hw, hA, hX, Finset.sum_image, Option.some_injective ι]
    · simp [hs, hw, hA, hX]
  have hbound := mulHeight_sum_comp_le' (K := K) hpos hcard (fun o (_ : Fin 2) ↦ (o, o)) w
  rw [key] at hbound
  rw [mulHeight₁_eq_mulHeight]
  refine hbound.trans ?_
  gcongr
  exact le_of_eq (mulHeight_fun_mul_eq (optionElim_one_ne_zero a) (optionElim_one_ne_zero x))

 
theorem logHeight₁_sum_mul_le [Fintype ι] [Nonempty ι] (a x : ι → K) :
    logHeight₁ (∑ i, a i * x i)
      ≤ totalWeight K * log (Nat.card ι) + (logHeightAff a + logHeightAff x) := by
  have hpos : (0 : ℝ) < Nat.card ι := by exact_mod_cast Nat.card_pos (α := ι)
  simp only [logHeight₁_eq_log_mulHeight₁, logHeightAff_eq_log_mulHeightAff]
  refine (log_le_log (mulHeight₁_pos _) (mulHeight₁_sum_mul_le a x)).trans_eq ?_
  rw [log_mul (pow_ne_zero _ hpos.ne') (mul_ne_zero (mulHeightAff_ne_zero a)
      (mulHeightAff_ne_zero x)),
    log_mul (mulHeightAff_ne_zero a) (mulHeightAff_ne_zero x), log_pow]



 





 
theorem not_mulHeight_add_le_of_lt_mulHeight₁ {x : K}
    (hx : (2 : ℝ) ^ totalWeight K < mulHeight₁ x) :
    ¬ mulHeight ((![x, 0] : Fin 2 → K) + (![0, 1] : Fin 2 → K))
        ≤ (2 : ℝ) ^ totalWeight K
            * (mulHeight (![x, 0] : Fin 2 → K) * mulHeight (![0, 1] : Fin 2 → K)) := by
  have h1 : (![x, 0] : Fin 2 → K) + (![0, 1] : Fin 2 → K) = ![x, 1] := by
    ext i
    fin_cases i <;> simp
  rw [h1, ← mulHeight₁_eq_mulHeight]
  simpa using not_le.2 hx



 
theorem exists_not_mulHeight_add_le :
    ∃ x : ℚ, ¬ mulHeight ((![x, 0] : Fin 2 → ℚ) + (![0, 1] : Fin 2 → ℚ))
      ≤ (2 : ℝ) ^ totalWeight ℚ
          * (mulHeight (![x, 0] : Fin 2 → ℚ) * mulHeight (![0, 1] : Fin 2 → ℚ)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 : ℝ) ^ totalWeight ℚ)
  have hpos : (0 : ℝ) ≤ 2 ^ totalWeight ℚ := by positivity
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero] at hn
    exact hpos.not_gt hn
  have : NeZero n := ⟨hn0⟩
  exact ⟨(n : ℚ), not_mulHeight_add_le_of_lt_mulHeight₁ (by rwa [Rat.mulHeight₁_natCast])⟩

end Height

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι ι' : Type*} [Fintype ι] [Fintype ι']








 

omit [NumberField K] in

 
private lemma bp70_sum_sq_apply_linearMap_le (v : InfinitePlace K) (A : ι' × ι → K) (x : ι → K) :
    ∑ j, v (∑ i, A (j, i) * x i) ^ 2 ≤ (∑ p, v (A p) ^ 2) * ∑ i, v (x i) ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc v (∑ i, A (j, i) * x i) ^ 2
      ≤ (∑ i, v (A (j, i)) * v (x i)) ^ 2 := by
        gcongr ?_ ^ 2
        refine (v.1.sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
        exact map_mul ..
    _ ≤ (∑ i, v (A (j, i)) ^ 2) * ∑ i, v (x i) ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _










 
theorem arakelovMulHeight_linearMap_apply_le (A : ι' × ι → K) (x : ι → K) :
    arakelovMulHeight (fun j ↦ ∑ i, A (j, i) * x i)
      ≤ arakelovMulHeight A * arakelovMulHeight x := by
  rcases eq_or_ne (fun j ↦ ∑ i, A (j, i) * x i) (0 : ι' → K) with h0 | h0
  · rw [h0, arakelovMulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_arakelovMulHeight A) (one_le_arakelovMulHeight x)
  have hA : A ≠ 0 := by
    rintro rfl
    exact h0 (by ext j; simp)
  have hx : x ≠ 0 := by
    rintro rfl
    exact h0 (by ext j; simp)
  have hfinA : (fun v : FinitePlace K ↦ ⨆ p, v (A p)).HasFiniteMulSupport :=
    Height.baysHasFiniteMulSupport_iSup hA
  have hfinx : (fun v : FinitePlace K ↦ ⨆ i, v (x i)).HasFiniteMulSupport :=
    Height.baysHasFiniteMulSupport_iSup hx
  have hfin0 : (fun v : FinitePlace K ↦ ⨆ j, v (∑ i, A (j, i) * x i)).HasFiniteMulSupport :=
    Height.baysHasFiniteMulSupport_iSup h0
  have hnonarch (v : FinitePlace K) :
      ⨆ j, v (∑ i, A (j, i) * x i) ≤ (⨆ p, v (A p)) * ⨆ i, v (x i) :=
    IsNonarchimedean.iSup_abv_linearMap_apply_le (v := v.1) (FinitePlace.add_le v) A x
  rw [arakelovMulHeight_eq h0, arakelovMulHeight_eq hA, arakelovMulHeight_eq hx, mul_mul_mul_comm]
  refine mul_le_mul ?_ ?_ ?_ ?_
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ ?_
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (bp70_sum_sq_apply_linearMap_le v A x) (by positivity)
  · rw [← finprod_mul_distrib hfinA hfinx]
    exact finprod_le_finprod₀ hfin0 (fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
      (hfinA.mul hfinx) hnonarch
  · exact finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  · positivity


 
theorem arakelovLogHeight_linearMap_apply_le (A : ι' × ι → K) (x : ι → K) :
    arakelovLogHeight (fun j ↦ ∑ i, A (j, i) * x i)
      ≤ arakelovLogHeight A + arakelovLogHeight x := by
  simp only [arakelovLogHeight_eq_log_arakelovMulHeight]
  refine (log_le_log (arakelovMulHeight_pos _)
    (arakelovMulHeight_linearMap_apply_le A x)).trans_eq ?_
  rw [log_mul (arakelovMulHeight_ne_zero A) (arakelovMulHeight_ne_zero x)]

end NumberField







 

section Examples

open Height NumberField



 
example :
    mulHeight (fun i : Fin 2 ↦ ∑ a ∈ (Finset.univ : Finset (Fin 2)),
        (![1, 0] : Fin 2 → ℚ) (![![0, 0], ![0, 1]] a i)) = 2
      ∧ mulHeight (![1, 0] : Fin 2 → ℚ) = 1
      ∧ ((#(Finset.univ : Finset (Fin 2)) : ℝ)) ^ totalWeight ℚ = 2 := by
  have hw : totalWeight ℚ = 1 := by
    rw [NumberField.totalWeight_eq_finrank, Module.finrank_self]
  have h1 : (fun i : Fin 2 ↦ ∑ a ∈ (Finset.univ : Finset (Fin 2)),
      (![1, 0] : Fin 2 → ℚ) (![![0, 0], ![0, 1]] a i))
      = ((↑) : ℤ → ℚ) ∘ (![2, 1] : Fin 2 → ℤ) := by
    ext i
    fin_cases i <;> norm_num [Fin.sum_univ_two]
  have h2 : (![1, 0] : Fin 2 → ℚ) = ((↑) : ℤ → ℚ) ∘ (![1, 0] : Fin 2 → ℤ) := by
    ext i
    fin_cases i <;> simp
  refine ⟨?_, ?_, by rw [hw]; norm_num⟩
  · rw [h1, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide)]
    norm_num [show (⨆ i : Fin 2, |(![2, 1] : Fin 2 → ℤ) i|) = 2 from
      le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> decide)
        (Finite.le_ciSup_of_le 0 (by decide))]
  · rw [h2, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide)]
    norm_num [show (⨆ i : Fin 2, |(![1, 0] : Fin 2 → ℤ) i|) = 1 from
      le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> decide)
        (Finite.le_ciSup_of_le 0 (by decide))]





 
example :
    mulHeight₁ (∑ i, (![1, 1] : Fin 2 → ℚ) i * (![1, 1] : Fin 2 → ℚ) i) = 2
      ∧ mulHeightAff (![1, 1] : Fin 2 → ℚ) = 1
      ∧ (Nat.card (Fin 2) : ℝ) ^ totalWeight ℚ = 2 := by
  have hw : totalWeight ℚ = 1 := by
    rw [NumberField.totalWeight_eq_finrank, Module.finrank_self]
  have haff : (fun o : Option (Fin 2) ↦ o.elim 1 (![1, 1] : Fin 2 → ℚ)) = 1 := by
    ext o
    rcases o with _ | i
    · rfl
    · fin_cases i <;> rfl
  refine ⟨?_, by rw [mulHeightAff, haff, mulHeight_one],
    by rw [hw, Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num⟩
  rw [show (∑ i, (![1, 1] : Fin 2 → ℚ) i * (![1, 1] : Fin 2 → ℚ) i) = ((2 : ℕ) : ℚ) by
    norm_num [Fin.sum_univ_two]]
  rw [Rat.mulHeight₁_natCast]
  norm_num



 
example {K : Type*} [Field K] [NumberField K] {ι' : Type*} [Fintype ι'] (A : ι' × Fin 1 → K) :
    arakelovMulHeight (fun j ↦ ∑ i, A (j, i) * (1 : Fin 1 → K) i)
      = arakelovMulHeight A * arakelovMulHeight (1 : Fin 1 → K) := by
  have he : (fun j ↦ ∑ i, A (j, i) * (1 : Fin 1 → K) i)
      = A ∘ (Equiv.prodUnique ι' (Fin 1)).symm := by
    ext j
    simp
  rw [he, arakelovMulHeight_comp_equiv (Equiv.prodUnique ι' (Fin 1)).symm,
    arakelovMulHeight_eq_one_of_subsingleton (1 : Fin 1 → K), mul_one]

end Examples
end
end BaysSec_70
