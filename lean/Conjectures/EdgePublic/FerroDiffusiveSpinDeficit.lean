import Mathlib
import Conjectures.EdgePublic.FerroSpinGapUniformSectors.Core
import Conjectures.EdgePublic.FerroThermalTraceUniformBound.DyadicBound

section
namespace FSM

section weights
variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]

def net (τ : I → Equiv.Perm X) {n : ℕ} (p : Fin n → I) : Equiv.Perm X :=
  (List.finRange n).foldl (fun a i => a.trans (τ (p i))) 1

theorem snoc (τ : I → Equiv.Perm X) {n : ℕ} (p : Fin n → I) (i : I) :
    net τ ((Fin.snocEquiv (fun _ : Fin (n+1) => I)) (i,p)) = τ i * net τ p := by
  simp only [net,List.finRange_succ_last,List.foldl_append,List.foldl_map,
    List.foldl_cons,List.foldl_nil,Fin.snocEquiv_apply,Fin.snoc_castSucc,Fin.snoc_last]
  rfl

noncomputable def totf (τ : I → Equiv.Perm X) (g : ℝ) (f : Equiv.Perm X → ℝ) : ℝ :=
  ∑' n : ℕ, g^n/(n.factorial:ℝ) * (∑ p : Fin n → I, f (net τ p))

lemma tot_summable (τ : I → Equiv.Perm X) (g : ℝ) (f : Equiv.Perm X → ℝ) :
    Summable fun n : ℕ => g^n/(n.factorial:ℝ) * (∑ p : Fin n → I, f (net τ p)) := by
  refine Summable.of_norm_bounded
    (g := fun n : ℕ => (|g| * Fintype.card I)^n/(n.factorial:ℝ) * ∑ σ, |f σ|)
    ((Real.summable_pow_div_factorial _).mul_right _) fun n => ?_
  rw [norm_mul, norm_div, norm_pow, Real.norm_eq_abs, Real.norm_natCast, mul_pow]
  have h : ‖∑ p : Fin n → I, f (net τ p)‖ ≤ (Fintype.card I:ℝ)^n * ∑ σ, |f σ| := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _p : Fin n → I, ∑ σ, |f σ| := Finset.sum_le_sum fun p _ =>
          Finset.single_le_sum (f := fun σ => |f σ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
      _ = _ := by simp
  calc _ ≤ |g|^n/(n.factorial:ℝ) * ((Fintype.card I:ℝ)^n * ∑ σ, |f σ|) := by gcongr
    _ = _ := by ring

noncomputable def ww (τ : I → Equiv.Perm X) (g : ℝ) (σ : Equiv.Perm X) : ℝ :=
  totf τ g fun ρ => if ρ = σ then 1 else 0

lemma tot_eq (τ : I → Equiv.Perm X) (g : ℝ) (f : Equiv.Perm X → ℝ) :
    totf τ g f = ∑ σ, f σ * ww τ g σ := by
  have h := hasSum_sum (s := (Finset.univ : Finset (Equiv.Perm X))) fun σ _ =>
    (tot_summable τ g fun ρ => if ρ = σ then 1 else 0).hasSum.mul_left (f σ)
  refine Eq.trans ?_ h.tsum_eq
  refine tsum_congr fun n => ?_
  simp only [mul_left_comm (f _), ← Finset.mul_sum]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp

end weights

section torus
variable (L : ℕ)

abbrev Tor := Fin 3 → ZMod L

def tip {L : ℕ} (e : Tor L × Fin 3) : Tor L := fun i => e.1 i + if i = e.2 then 1 else 0
def tau (e : Tor L × Fin 3) : Equiv.Perm (Tor L) := Equiv.swap e.1 (tip e)

variable [NeZero L]

noncomputable def f0 (σ : Equiv.Perm (Tor L)) : ℝ := ∑ u : Tor L → Bool, if u ∘ σ = u then (1:ℝ) else 0

end torus

lemma tot_sum {X I J : Type} [Fintype X] [DecidableEq X] [Fintype I] (τ : I → Equiv.Perm X) (g : ℝ)
    (s : Finset J) (F : J → Equiv.Perm X → ℝ) :
    totf τ g (fun σ => ∑ a ∈ s, F a σ) = ∑ a ∈ s, totf τ g (F a) := by
  simp only [tot_eq, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma tot_mul {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] (τ : I → Equiv.Perm X) (g c : ℝ)
    (f : Equiv.Perm X → ℝ) : totf τ g (fun σ => c * f σ) = c * totf τ g f := by
  simp only [tot_eq, Finset.mul_sum, mul_assoc]

end FSM
end

section
namespace FSM
open Function Equiv Fintype Filter Topology
variable {X C : Type}

/- 以下四条轨道计数引理取自已核验模块 Conjectures.EdgePublic.FerroCycleTiltSubextensiveCost。 -/
theorem period [Fintype X] [DecidableEq X] (σ : Perm X) (x : X) :
    ((List.range (card X+1)).filter (fun j => decide (0 < j ∧ (σ^j) x = x))).headD 0 =
      minimalPeriod σ x := by
  let s := (List.range (card X+1)).filter (fun j => decide (0 < j ∧ (σ^j) x = x))
  have hs : minimalPeriod σ x ∈ s :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le minimalPeriod_le_card),
      decide_eq_true ⟨minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts _), by
        rw [Perm.coe_pow,iterate_minimalPeriod]⟩⟩
  have hp : s.Pairwise (· ≤ ·) := (List.pairwise_lt_range.sublist
    (show s.Sublist (List.range (card X+1)) from List.filter_sublist)).imp fun h => h.le
  have step : ∀ j ∈ s, minimalPeriod σ x ≤ j := by
    intro j hj
    obtain ⟨h₁,h₂⟩ := of_decide_eq_true (List.mem_filter.mp hj).2
    rw [Perm.coe_pow] at h₂
    exact IsPeriodicPt.minimalPeriod_le h₁ h₂
  change s.headD 0 = _
  have he : s.headD 0 = s.head (List.ne_nil_of_mem hs) := by
    simp [List.head?_eq_some_head (List.ne_nil_of_mem hs)]
  rw [he]
  exact le_antisymm (hp.rel_head hs) (step _ (List.head_mem _))

noncomputable def orb (σ : Perm X) (x : X) : Set.range (periodicOrbit σ) :=
  ⟨_,x,rfl⟩

theorem orbEq [Fintype X] (σ : Perm X) (x y : X) :
    orb σ x = orb σ y ↔ ∃ n, (σ : X → X)^[n] x = y := by
  have hp := σ.injective.mem_periodicPts x
  constructor
  · intro e
    rw [← mem_periodicOrbit_iff hp]
    have he : periodicOrbit σ x = periodicOrbit σ y := congrArg Subtype.val e
    exact he.symm ▸ self_mem_periodicOrbit (σ.injective.mem_periodicPts y)
  · rintro ⟨n,rfl⟩
    exact Subtype.ext (periodicOrbit_apply_iterate_eq hp n).symm

theorem orbCount [Fintype X] (σ : Perm X) (q : ℕ) :
    (∏ x, (q:ℝ)^((1:ℝ)/minimalPeriod σ x)) =
      (q:ℝ) ^ (Nat.card (Set.range (periodicOrbit σ))) := by
  classical
  let Y := ↥(Set.range (periodicOrbit σ))
  let _ := Fintype.ofFinite Y
  rw [Nat.card_eq_fintype_card, ← Fintype.prod_fiberwise (orb σ)]
  have er : (q:ℝ) ^ card Y = ∏ _ : Y, (q:ℝ) := by simp
  rw [er]
  refine Finset.prod_congr rfl ?_
  intro y _
  obtain ⟨x,rfl⟩ : ∃ x, orb σ x = y := by
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,Subtype.ext hx⟩
  have hp := σ.injective.mem_periodicPts x
  have hn := minimalPeriod_pos_of_mem_periodicPts hp
  let e : Fin (minimalPeriod σ x) → {r // orb σ r = orb σ x} :=
    fun i => ⟨(σ : X → X)^[i.val] x, ((orbEq _ _ _).mpr ⟨_,rfl⟩).symm⟩
  have hi : Injective e := fun i j h => Fin.ext
    (iterate_injOn_Iio_minimalPeriod i.isLt j.isLt (congrArg Subtype.val h))
  have hu : Surjective e := by
    rintro ⟨r,hr⟩
    obtain ⟨i,rfl⟩ := (orbEq _ _ _).mp hr.symm
    exact ⟨⟨_,Nat.mod_lt i hn⟩,Subtype.ext iterate_mod_minimalPeriod_eq⟩
  rw [← (Equiv.ofBijective e ⟨hi,hu⟩).prod_comp]
  change (∏ i : Fin (minimalPeriod σ x),
    (q:ℝ)^((1:ℝ)/minimalPeriod σ ((σ : X → X)^[i.val] x))) = _
  simp only [minimalPeriod_apply_iterate hp,Finset.prod_const,Finset.card_univ,card_fin]
  rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity),Real.rpow_one]

theorem colorCount [Fintype X] [Fintype C] [DecidableEq X] [DecidableEq C] (σ : Perm X) :
    (∏ x, (card C:ℝ)^((1:ℝ)/minimalPeriod σ x)) =
      ∑ u : X → C, if u ∘ σ = u then (1:ℝ) else 0 := by
  classical
  let Y := ↥(Set.range (periodicOrbit σ))
  let _ := Fintype.ofFinite Y
  let e : (Y → C) → {u : X → C // u ∘ σ = u} := fun f =>
    ⟨f ∘ orb σ,funext fun x => congrArg f ((orbEq _ _ _).mpr ⟨1,rfl⟩).symm⟩
  have h : Surjective (orb σ) := by
    intro y
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,Subtype.ext hx⟩
  have hi : Injective e := by
    intro f g he
    funext y
    obtain ⟨x,rfl⟩ := h y
    exact congrFun (congrArg Subtype.val he) x
  have hu : Surjective e := by
    rintro ⟨u,hu⟩
    choose r hr using h
    refine ⟨fun y => u (r y),Subtype.ext (funext fun x => ?_)⟩
    change u (r (orb σ x)) = u x
    obtain ⟨i,hi⟩ := (orbEq _ _ _).mp (hr (orb σ x)).symm
    rw [← hi]
    clear hi
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply',show ∀ z, u (σ z) = u z from congrFun hu,ih]
  have hc := Fintype.card_congr (Equiv.ofBijective e ⟨hi,hu⟩)
  rw [Fintype.card_fun,Fintype.card_subtype (fun u : X → C => u ∘ σ = u)] at hc
  rw [orbCount,Nat.card_eq_fintype_card,← Nat.cast_pow,hc,← Finset.sum_filter]
  simp

end FSM
end

section
namespace FSM
open Filter Topology

lemma f0_wt (L : ℕ) [NeZero L] (σ : Equiv.Perm (Tor L))
    (dec : ∀ (x : Tor L) (j : ℕ), Decidable (0 < j ∧ (σ^j) x = x)) :
    (∏ x : Tor L, (2*Real.cosh (0*((((List.range (L^3+1)).filter
      (fun j => @decide _ (dec x j))).headD 0 : ℕ):ℝ)/2))^((1:ℝ)/(((List.range (L^3+1)).filter
      (fun j => @decide _ (dec x j))).headD 0 : ℕ))) = f0 L σ := by
  have hcard : Fintype.card (Tor L) = L^3 := by simp [Tor, ZMod.card]
  have h := colorCount (C := Bool) σ
  unfold f0
  rw [← h]
  refine Finset.prod_congr rfl fun x _ => ?_
  have hp := period σ x
  rw [hcard] at hp
  have hd : ((List.range (L^3+1)).filter (fun j => @decide _ (dec x j))).headD 0 =
      Function.minimalPeriod σ x := by
    rw [← hp]; congr!
  simp only [hd]
  simp

end FSM
end

section
namespace FDD
open Matrix NormedSpace

section heat
variable {n : Type} [Fintype n] [DecidableEq n]

noncomputable def hk (A : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ := NormedSpace.exp ((-t) • A)

lemma hk_zero (A : Matrix n n ℝ) : hk A 0 = 1 := by simp [hk]

lemma hk_plus (A : Matrix n n ℝ) (s t : ℝ) : hk A (s+t) = hk A s * hk A t := by
  unfold hk
  rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _), ← add_smul]
  congr 2; ring

lemma hk_transpose (A : Matrix n n ℝ) (hA : Aᵀ = A) (t : ℝ) : (hk A t)ᵀ = hk A t := by
  unfold hk; rw [← Matrix.exp_transpose, transpose_smul, hA]

lemma hk_symm (A : Matrix n n ℝ) (hA : Aᵀ = A) (t : ℝ) (i j : n) : hk A t i j = hk A t j i := by
  conv_lhs => rw [← hk_transpose A hA t]
  rfl

open scoped Matrix.Norms.L2Operator in
lemma exp_comm_aux (A B : Matrix n n ℝ) (h : Commute A B) : Commute A (NormedSpace.exp B) :=
  h.exp_right

lemma hk_comm (A : Matrix n n ℝ) (t : ℝ) : A * hk A t = hk A t * A :=
  by
  have h : Commute A ((-t) • A) := (Commute.refl A).smul_right (-t)
  exact (exp_comm_aux A _ h).eq

open scoped Matrix.Norms.L2Operator in
lemma hk_hasSum (A : Matrix n n ℝ) (t : ℝ) (i j : n) :
    HasSum (fun m : ℕ => ((m.factorial:ℝ)⁻¹) * (((-t) • A)^m) i j) (hk A t i j) := by
  have h : HasSum (fun m : ℕ => ((m.factorial:ℝ)⁻¹) • ((-t) • A)^m) (hk A t) := by
    unfold hk
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) ((-t) • A)).hasSum
  exact Pi.hasSum.mp (Pi.hasSum.mp h i) j

open scoped Matrix.Norms.L2Operator in
lemma hk_deriv (A : Matrix n n ℝ) (t : ℝ) (i j : n) :
    HasDerivAt (fun s => hk A s i j) (-(A * hk A t) i j) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-A) t
  have e : (fun s : ℝ => NormedSpace.exp (s • (-A))) = fun s => hk A s := by
    funext s; unfold hk; rw [smul_neg, neg_smul]
  rw [e] at h
  have e2 : (-A) * NormedSpace.exp (t • (-A)) = -(A * hk A t) := by
    unfold hk; rw [smul_neg, neg_smul, neg_mul]
  rw [e2] at h
  have h1 := (hasDerivAt_pi.mp h) i
  exact (hasDerivAt_pi.mp h1) j

lemma hk_nonneg (A : Matrix n n ℝ) (hoff : ∀ i j, i ≠ j → A i j ≤ 0) {t : ℝ} (ht : 0 ≤ t) (i j : n) :
    0 ≤ hk A t i j := by
  let c := ∑ i, |A i i|
  let Q : Matrix n n ℝ := c • 1 - A
  have hQ : ∀ i j, 0 ≤ Q i j := by
    intro i j
    simp only [Q, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with h
    · subst h
      have : |A i i| ≤ ∑ i, |A i i| :=
        Finset.single_le_sum (f := fun i => |A i i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have h2 := le_abs_self (A i i)
      simp only [c]; linarith
    · have := hoff i j h; linarith
  have hQm : ∀ m : ℕ, ∀ i j, 0 ≤ (Q^m) i j := by
    intro m
    induction m with
    | zero => intro i j; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ m ih => intro i j; rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ => mul_nonneg (ih _ _) (hQ _ _)
  have e : hk A t = Real.exp (-(t*c)) • hk Q (-t) := by
    unfold hk
    have : (-t) • A = (-(t*c)) • (1 : Matrix n n ℝ) + (-(-t)) • Q := by
      simp only [Q, smul_sub, smul_smul]; module
    rw [this, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _)]
    have h2 : NormedSpace.exp ((-(t*c)) • (1 : Matrix n n ℝ)) = Real.exp (-(t*c)) • (1 : Matrix n n ℝ) := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.exp_diagonal, ← Matrix.diagonal_smul]
      congr 1; funext i; simp [Pi.coe_exp, Real.exp_eq_exp_ℝ]
    rw [h2, smul_mul_assoc, one_mul]
  rw [e, Matrix.smul_apply, smul_eq_mul]
  refine mul_nonneg (Real.exp_pos _).le ((hk_hasSum Q (-t) i j).nonneg fun m => ?_)
  rw [neg_neg, smul_pow, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg ht _) (hQm _ _ _))

/-- 初值问题唯一性。 -/
lemma hk_unique (A : Matrix n n ℝ) (G : ℝ → Matrix n n ℝ) (h0 : G 0 = 1)
    (hG : ∀ t i j, HasDerivAt (fun s => G s i j) (-(A * G t) i j) t) (t : ℝ) : G t = hk A t := by
  have hd : ∀ i j t, HasDerivAt (fun s => (hk A (-s) * G s) i j) 0 t := by
    intro i j t
    simp only [Matrix.mul_apply]
    have h : ∀ k, HasDerivAt (fun s => hk A (-s) i k * G s k j)
        ((A * hk A (-t)) i k * G t k j + hk A (-t) i k * (-(A * G t) k j)) t := by
      intro k
      have h1 : HasDerivAt (fun s => hk A (-s) i k) ((A * hk A (-t)) i k) t := by
        have := (hk_deriv A (-t) i k).comp t (hasDerivAt_neg t)
        rw [neg_mul_neg, mul_one] at this
        exact this
      exact h1.mul (hG t k j)
    have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => h k
    convert h2 using 1
    rw [Finset.sum_add_distrib]
    have e1 : ∑ k, (A * hk A (-t)) i k * G t k j = (A * hk A (-t) * G t) i j := by simp only [Matrix.mul_apply (N := G t)]
    have e2 : ∑ k, hk A (-t) i k * (-(A * G t) k j) = -(hk A (-t) * (A * G t)) i j := by
      rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_neg]
    rw [e1, e2, hk_comm, mul_assoc]; ring
  have hc : hk A (-t) * G t = 1 := by
    ext i j
    have : (hk A (-t) * G t) i j = (hk A (-0) * G 0) i j :=
      is_const_of_deriv_eq_zero (fun s => (hd i j s).differentiableAt) (fun s => (hd i j s).deriv) t 0
    rw [this, neg_zero, hk_zero, h0, one_mul]
  have h2 : hk A t * hk A (-t) = 1 := by rw [← hk_plus, add_neg_cancel, hk_zero]
  calc G t = hk A t * hk A (-t) * G t := by rw [h2, one_mul]
    _ = hk A t := by rw [mul_assoc, hc, mul_one]

lemma spec (A : Matrix n n ℝ) (hA : Aᵀ = A) (hp : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x)) :
    ∃ (U : Matrix n n ℝ) (lam : n → ℝ), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ (∀ i, 0 ≤ lam i) ∧
      A = U * diagonal lam * Uᵀ ∧ ∀ t, hk A t = U * diagonal (fun i => Real.exp (-t * lam i)) * Uᵀ := by
  have hH : A.IsHermitian := by simpa [Matrix.IsHermitian] using hA
  let U : Matrix n n ℝ := (hH.eigenvectorUnitary : Matrix n n ℝ)
  let lam := hH.eigenvalues
  have h1 : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [star_eq_conjTranspose, U] using this
  have h2 : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [star_eq_conjTranspose, U] using this
  have h3 : A = U * diagonal lam * Uᵀ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [star_eq_conjTranspose, U, lam, Function.comp_def] using this
  refine ⟨U, lam, h1, h2, ?_, h3, ?_⟩
  · intro i
    have hq := hp (U *ᵥ Pi.single i 1)
    have e : (U *ᵥ Pi.single i 1) ⬝ᵥ (A *ᵥ (U *ᵥ Pi.single i 1)) = lam i := by
      conv_lhs => rw [h3]
      rw [mulVec_mulVec, show U * diagonal lam * Uᵀ * U = U * diagonal lam by rw [mul_assoc, h2, mul_one],
        ← mulVec_mulVec, dotProduct_mulVec, vecMul_mulVec, h2, vecMul_one]
      simp [mulVec_diagonal]
    rwa [e] at hq
  · intro t
    let u : (Matrix n n ℝ)ˣ := ⟨U, Uᵀ, h1, h2⟩
    have := Matrix.exp_units_conj u ((-t) • diagonal lam)
    unfold hk
    have e : (-t) • A = U * ((-t) • diagonal lam) * Uᵀ := by
      conv_lhs => rw [h3]
      rw [mul_smul_comm, smul_mul_assoc]
    rw [e]
    refine this.trans ?_
    rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
    congr 3
    funext i; simp [Pi.coe_exp, Real.exp_eq_exp_ℝ]

lemma hk_diag_sq (A : Matrix n n ℝ) (hA : Aᵀ = A) (t : ℝ) (i j : n) :
    (hk A t i j)^2 ≤ hk A t i i * hk A t j j := by
  have e : ∀ i j, hk A t i j = ∑ k, hk A (t/2) i k * hk A (t/2) j k := by
    intro i j
    conv_lhs => rw [show t = t/2 + t/2 by ring, hk_plus, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [hk_symm A hA _ k j]
  rw [e i j, e i i, e j j]
  simp only [← sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

end heat

section gen
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J]

/-- 对合跳跃的生成元。 -/
noncomputable def gen (s : J → n → n) : Matrix n n ℝ := fun x y =>
  (1/2:ℝ) * ∑ j, ((if x = y then 1 else 0) - (if s j x = y then 1 else 0))

lemma gen_mulVec (s : J → n → n) (f : n → ℝ) (x : n) :
    (gen s *ᵥ f) x = (1/2) * ∑ j, (f x - f (s j x)) := by
  simp only [mulVec, dotProduct, gen, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [sub_mul, Finset.sum_sub_distrib]

lemma gen_mul {m : Type} (s : J → n → n) (G : Matrix n m ℝ) (x : n) (y : m) :
    (gen s * G) x y = (1/2) * ∑ j, (G x y - G (s j x) y) :=
  gen_mulVec s (fun z => G z y) x

lemma gen_transpose (s : J → n → n) (hs : ∀ j, Function.Involutive (s j)) : (gen s)ᵀ = gen s := by
  ext x y
  simp only [transpose_apply, gen]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (y = x) = (x = y) := propext eq_comm
  have h2 : (s j y = x) = (s j x = y) := propext ⟨fun h => by rw [← h, hs j], fun h => by rw [← h, hs j]⟩
  simp only [h1, h2]

lemma gen_quad (s : J → n → n) (hs : ∀ j, Function.Involutive (s j)) (f : n → ℝ) :
    f ⬝ᵥ (gen s *ᵥ f) = (1/4) * ∑ x, ∑ j, (f x - f (s j x))^2 := by
  have h : ∀ j, ∑ x, (f x - f (s j x))^2 = 2 * ∑ x, f x * (f x - f (s j x)) := by
    intro j
    have e1 : ∑ x, f (s j x) * (f (s j x) - f x) = ∑ x, f x * (f x - f (s j x)) := by
      rw [← Equiv.sum_comp (hs j).toPerm]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Function.Involutive.coe_toPerm, hs j x]
    rw [two_mul]
    nth_rewrite 1 [← e1]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [Finset.sum_comm]
  simp only [h, dotProduct, gen_mulVec]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by ring

lemma gen_psd (s : J → n → n) (hs : ∀ j, Function.Involutive (s j)) (f : n → ℝ) :
    0 ≤ f ⬝ᵥ (gen s *ᵥ f) := by
  rw [gen_quad s hs]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma gen_off (s : J → n → n) (x y : n) (h : x ≠ y) : gen s x y ≤ 0 := by
  unfold gen
  have : ∑ j, ((if x = y then (1:ℝ) else 0) - (if s j x = y then 1 else 0)) ≤ 0 := by
    refine Finset.sum_nonpos fun j _ => ?_
    rw [ite_eq_right h]; split_ifs <;> norm_num
  linarith

end gen

lemma prod_gen {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] (s : J → X → X) (p : ℕ)
    (H : Matrix X X ℝ) (y y' : Fin p → X) :
    (gen (fun (q : Fin p × J) (y : Fin p → X) => Function.update y q.1 (s q.2 (y q.1))) *
      (Matrix.of fun y y' : Fin p → X => ∏ i, H (y i) (y' i))) y y' =
    ∑ i, (∏ i' ∈ Finset.univ.erase i, H (y i') (y' i')) * (gen s * H) (y i) (y' i) := by
  rw [gen_mul]
  simp only [Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gen_mul]
  have e : ∀ j, ∏ i', H (Function.update y i (s j (y i)) i') (y' i') =
      (∏ i' ∈ Finset.univ.erase i, H (y i') (y' i')) * H (s j (y i)) (y' i) := by
    intro j
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i' hi' => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi')]
  have e0 : ∏ i', H (y i') (y' i') =
      (∏ i' ∈ Finset.univ.erase i, H (y i') (y' i')) * H (y i) (y' i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm]
  simp only [e, e0, ← mul_sub, ← Finset.mul_sum]
  ring

/-- 乘积核。 -/
lemma prod_kernel {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] (s : J → X → X) (p : ℕ) (t : ℝ)
    (y y' : Fin p → X) :
    hk (gen fun (q : Fin p × J) (y : Fin p → X) => Function.update y q.1 (s q.2 (y q.1))) t y y' =
      ∏ i, hk (gen s) t (y i) (y' i) := by
  have h := hk_unique (gen fun (q : Fin p × J) (y : Fin p → X) => Function.update y q.1 (s q.2 (y q.1)))
    (fun t => Matrix.of fun y y' => ∏ i, hk (gen s) t (y i) (y' i)) (by
      ext y y'
      simp only [hk_zero, Matrix.of_apply]
      by_cases h : y = y'
      · subst h; simp
      · rw [Matrix.one_apply_ne h]
        obtain ⟨i, hi⟩ := Function.ne_iff.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)) (fun t y y' => by
      have hd := HasDerivAt.fun_finsetProd (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
        hk_deriv (gen s) t (y i) (y' i)
      refine hd.congr_deriv ?_
      rw [prod_gen, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_neg]) t
  exact (congrFun (congrFun h y) y').symm

end FDD
end

section
namespace FDD
open Matrix

section gen2
variable {n : Type} [Fintype n] [DecidableEq n]

lemma hk_row (A : Matrix n n ℝ) (h : ∀ i, ∑ j, A i j = 0) (t : ℝ) (i : n) : ∑ j, hk A t i j = 1 := by
  have h1 := hasSum_sum (s := (Finset.univ : Finset n)) fun j _ => hk_hasSum A t i j
  refine h1.unique ?_
  have h2 : ∀ m : ℕ, ∀ i, ∑ j, (((-t) • A)^(m+1)) i j = 0 := by
    intro m i
    have : ∀ j, (((-t) • A)^(m+1)) i j = ∑ k, (((-t) • A)^m) i k * ((-t) * A k j) := by
      intro j; rw [pow_succ, Matrix.mul_apply]; rfl
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, h, mul_zero, mul_zero]
  convert hasSum_single (f := fun m : ℕ => ∑ j, ((m.factorial:ℝ)⁻¹) * (((-t) • A)^m) i j) 0 ?_ using 1
  · simp [Matrix.one_apply]
  · intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [← Finset.mul_sum, h2, mul_zero]

lemma hk_block (A : Matrix n n ℝ) (C : n → Prop) (h : ∀ i j, C i → ¬ C j → A i j = 0) (t : ℝ) (i j : n)
    (hi : C i) (hj : ¬ C j) : hk A t i j = 0 := by
  refine (hk_hasSum A t i j).unique ?_
  have h2 : ∀ m : ℕ, ∀ i j, C i → ¬ C j → (((-t) • A)^m) i j = 0 := by
    intro m
    induction m with
    | zero => intro i j hi hj; rw [pow_zero, Matrix.one_apply_ne]; rintro rfl; exact hj hi
    | succ m ih =>
      intro i j hi hj
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : C k
      · rw [Matrix.smul_apply, h k j hk hj, smul_zero, mul_zero]
      · rw [ih i k hi hk, zero_mul]
  simp only [h2 _ i j hi hj, mul_zero]
  exact hasSum_zero

lemma interp (A B : Matrix n n ℝ) (t s : ℝ) (y w : n) :
    HasDerivAt (fun s => (hk A s * hk B (t-s)) y w) ((hk A s * ((B - A) * hk B (t-s))) y w) s := by
  simp only [Matrix.mul_apply (M := hk A _) (N := hk B _)]
  have h : ∀ k, HasDerivAt (fun s => hk A s y k * hk B (t-s) k w)
      (-(A * hk A s) y k * hk B (t-s) k w + hk A s y k * (B * hk B (t-s)) k w) s := by
    intro k
    have h1 : HasDerivAt (fun s => hk B (t-s) k w) ((B * hk B (t-s)) k w) s := by
      have := (hk_deriv B (t-s) k w).comp s ((hasDerivAt_id s).const_sub t)
      rw [neg_mul_neg, mul_one] at this
      exact this
    exact (hk_deriv A s y k).mul h1
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => h k).congr_deriv ?_
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply, ← mul_assoc (hk A s) A, ← hk_comm, Finset.sum_add_distrib,
    Matrix.mul_apply (M := A * hk A s), Matrix.mul_apply (M := hk A s)]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

lemma gen_row {J : Type} [Fintype J] (s : J → n → n) (x : n) : ∑ y, gen s x y = 0 := by
  have := gen_mulVec s (fun _ => 1) x
  simpa [mulVec, dotProduct] using this

end gen2

section walk
variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {p : ℕ}

def st (τ : I → Equiv.Perm X) (i : I) (y : Fin p → X) : Fin p → X := fun k => τ i (y k)
def fr (τ : I → Equiv.Perm X) (q : Fin p × I) (y : Fin p → X) : Fin p → X :=
  Function.update y q.1 (τ q.2 (y q.1))
noncomputable def GA (p : ℕ) (τ : I → Equiv.Perm X) : Matrix (Fin p → X) (Fin p → X) ℝ := gen (st τ)
noncomputable def GB (p : ℕ) (τ : I → Equiv.Perm X) : Matrix (Fin p → X) (Fin p → X) ℝ := gen (fr τ)
noncomputable def G1 (τ : I → Equiv.Perm X) : Matrix X X ℝ := gen fun i x => τ i x

/-- 单条边上两个生成元之差。 -/
noncomputable def me (σ : Equiv.Perm X) (F : (Fin p → X) → ℝ) (z : Fin p → X) : ℝ :=
  ∑ k, (F z - F (Function.update z k (σ (z k)))) - (F z - F fun k => σ (z k))

lemma M_eq (τ : I → Equiv.Perm X) (F : (Fin p → X) → ℝ) (z : Fin p → X) :
    ((GB p τ - GA p τ) *ᵥ F) z = (1/2) * ∑ i, me (τ i) F z := by
  rw [Matrix.sub_mulVec, Pi.sub_apply]
  unfold GA GB
  rw [gen_mulVec, gen_mulVec, Fintype.sum_prod_type, Finset.sum_comm, ← mul_sub, ← Finset.sum_sub_distrib]
  rfl

lemma me_zero (σ : Equiv.Perm X) (F : (Fin p → X) → ℝ) (z : Fin p → X)
    (h : ∀ i j, i ≠ j → σ (z i) = z i ∨ σ (z j) = z j) : me σ F z = 0 := by
  unfold me
  by_cases h0 : ∀ i, σ (z i) = z i
  · simp [h0]
  · push Not at h0
    obtain ⟨i0, hi0⟩ := h0
    have h1 : ∀ i, i ≠ i0 → σ (z i) = z i := fun i hi => (h i i0 hi).resolve_right hi0
    rw [Finset.sum_eq_single i0]
    · have : Function.update z i0 (σ (z i0)) = fun k => σ (z k) := by
        funext k
        by_cases hk : k = i0
        · subst hk; simp
        · rw [Function.update_of_ne hk, h1 k hk]
      rw [this, sub_self]
    · intro i _ hi
      rw [h1 i hi, Function.update_eq_self, sub_self]
    · simp

/-- 两粒子交换时乘积函数的差非正。 -/
lemma me_prod (a b : X) (u : X → ℝ) (hu : ∀ x, 0 ≤ u x) (z : Fin p → X) (hz : Function.Injective z) :
    me (Equiv.swap a b) (fun y => ∏ k, u (y k)) z ≤ 0 := by
  by_cases h : ∀ i j, i ≠ j → Equiv.swap a b (z i) = z i ∨ Equiv.swap a b (z j) = z j
  · exact (me_zero _ _ z h).le
  push Not at h
  obtain ⟨i, j, hij, hi, hj⟩ := h
  have hmem : ∀ k, Equiv.swap a b (z k) ≠ z k → z k = a ∨ z k = b := by
    intro k hk
    by_contra hc
    push Not at hc
    exact hk (Equiv.swap_apply_of_ne_of_ne hc.1 hc.2)
  have hij' : z i ≠ z j := fun h => hij (hz h)
  have hsi : Equiv.swap a b (z i) = z j := by
    rcases hmem i hi with h1 | h1 <;> rcases hmem j hj with h2 | h2
    · exact absurd (h1.trans h2.symm) hij'
    · rw [h1, h2, Equiv.swap_apply_left]
    · rw [h1, h2, Equiv.swap_apply_right]
    · exact absurd (h1.trans h2.symm) hij'
  have hsj : Equiv.swap a b (z j) = z i := by rw [← hsi, Equiv.swap_apply_self]
  have hoth : ∀ k, k ≠ i → k ≠ j → Equiv.swap a b (z k) = z k := by
    intro k h1 h2
    by_contra hc
    have h3 : z k ≠ z i := fun h => h1 (hz h)
    have h4 : z k ≠ z j := fun h => h2 (hz h)
    rcases hmem k hc with h5 | h5 <;> rcases hmem i hi with h6 | h6 <;> rcases hmem j hj with h7 | h7 <;>
      simp_all
  let r := ∏ k ∈ (Finset.univ.erase i).erase j, u (z k)
  have hr : 0 ≤ r := Finset.prod_nonneg fun k _ => hu _
  have hjm : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have split : ∀ v : Fin p → X, (∀ k, k ≠ i → k ≠ j → v k = z k) → ∏ k, u (v k) = u (v i) * (u (v j) * r) := by
    intro v hv
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ hjm]
    congr 2
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    rw [hv k hk.2.1 hk.1]
  unfold me
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hjm, Finset.sum_eq_zero (s := (Finset.univ.erase i).erase j)]
  · beta_reduce
    rw [split z (fun _ _ _ => rfl), split (Function.update z i _) (fun k h1 _ => Function.update_of_ne h1 _ _),
      split (Function.update z j _) (fun k _ h2 => Function.update_of_ne h2 _ _), split (fun k => Equiv.swap a b (z k)) hoth]
    simp only [Function.update_self, Function.update_of_ne hij, Function.update_of_ne hij.symm, hsi, hsj]
    have := mul_nonneg (sq_nonneg (u (z i) - u (z j))) hr
    nlinarith
  · intro k hk
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    rw [hoth k hk.2.1 hk.1, Function.update_eq_self, sub_self]

lemma GA_block (τ : I → Equiv.Perm X) (y z : Fin p → X) (hy : Function.Injective y)
    (hz : ¬ Function.Injective z) : GA p τ y z = 0 := by
  unfold GA gen
  have h1 : y ≠ z := by rintro rfl; exact hz hy
  have h2 : ∀ i, st τ i y ≠ z := by rintro i rfl; exact hz ((τ i).injective.comp hy)
  simp [h1, h2]

variable (τ : I → Equiv.Perm X) (hτ : ∀ i, ∃ a b, τ i = Equiv.swap a b)

include hτ in
lemma st_inv (i : I) : Function.Involutive (st (p := p) τ i) := by
  obtain ⟨a, b, h⟩ := hτ i
  intro y; funext k; simp [st, h]

include hτ in
lemma fr_inv (q : Fin p × I) : Function.Involutive (fr (p := p) τ q) := by
  obtain ⟨a, b, h⟩ := hτ q.2
  intro y; simp [fr, h]

include hτ in
lemma g1_inv (i : I) : Function.Involutive (fun x => τ i x) := by
  obtain ⟨a, b, h⟩ := hτ i
  intro y; simp [h]

lemma PB_eq (t : ℝ) (y z : Fin p → X) : hk (GB p τ) t y z = ∏ i, hk (G1 τ) t (y i) (z i) :=
  prod_kernel (fun i x => τ i x) p t y z

lemma PA_nonneg {t : ℝ} (ht : 0 ≤ t) (y z : Fin p → X) : 0 ≤ hk (GA p τ) t y z :=
  hk_nonneg _ (gen_off _) ht _ _
lemma PB_nonneg {t : ℝ} (ht : 0 ≤ t) (y z : Fin p → X) : 0 ≤ hk (GB p τ) t y z :=
  hk_nonneg _ (gen_off _) ht _ _
lemma P1_nonneg {t : ℝ} (ht : 0 ≤ t) (y z : X) : 0 ≤ hk (G1 τ) t y z :=
  hk_nonneg _ (gen_off _) ht _ _

lemma PB_prod (t : ℝ) (φ : X → ℝ) (y : Fin p → X) :
    ∑ w, hk (GB p τ) t y w * ∏ k, φ (w k) = ∏ k, ∑ x, hk (G1 τ) t (y k) x * φ x := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [PB_eq, Finset.prod_mul_distrib]

include hτ in
/-- Liggett 型比较。 -/
lemma liggett {t : ℝ} (ht : 0 ≤ t) (φ : X → ℝ) (hφ : ∀ x, 0 ≤ φ x) (y : Fin p → X)
    (hy : Function.Injective y) :
    ∑ w, hk (GA p τ) t y w * ∏ k, φ (w k) ≤ ∏ k, ∑ x, hk (G1 τ) t (y k) x * φ x := by
  let f : (Fin p → X) → ℝ := fun w => ∏ k, φ (w k)
  let g : ℝ → ℝ := fun s => ∑ w, (hk (GA p τ) s * hk (GB p τ) (t-s)) y w * f w
  have hd : ∀ s, HasDerivAt g (∑ w, (hk (GA p τ) s * ((GB p τ - GA p τ) * hk (GB p τ) (t-s))) y w * f w) s :=
    fun s => HasDerivAt.fun_sum fun w _ => (interp _ _ t s y w).mul_const _
  have hneg : ∀ s ∈ Set.Icc 0 t, ∑ w, (hk (GA p τ) s * ((GB p τ - GA p τ) * hk (GB p τ) (t-s))) y w * f w ≤ 0 := by
    intro s hs
    have e : ∑ w, (hk (GA p τ) s * ((GB p τ - GA p τ) * hk (GB p τ) (t-s))) y w * f w =
        ∑ z, hk (GA p τ) s y z * ((GB p τ - GA p τ) *ᵥ (hk (GB p τ) (t-s) *ᵥ f)) z := by
      change ((hk (GA p τ) s * ((GB p τ - GA p τ) * hk (GB p τ) (t-s))) *ᵥ f) y = _
      rw [← mulVec_mulVec, ← mulVec_mulVec]; rfl
    rw [e]
    refine Finset.sum_nonpos fun z _ => ?_
    by_cases hz : Function.Injective z
    · refine mul_nonpos_of_nonneg_of_nonpos (PA_nonneg τ hs.1 _ _) ?_
      rw [M_eq]
      have e2 : hk (GB p τ) (t-s) *ᵥ f = fun y => ∏ k, ∑ x, hk (G1 τ) (t-s) (y k) x * φ x := by
        funext y; exact PB_prod τ _ φ y
      rw [e2]
      have : ∑ i, me (τ i) (fun y : Fin p → X => ∏ k, ∑ x, hk (G1 τ) (t-s) (y k) x * φ x) z ≤ 0 := by
        refine Finset.sum_nonpos fun i _ => ?_
        obtain ⟨a, b, h⟩ := hτ i
        rw [h]
        exact me_prod a b (fun x' => ∑ x, hk (G1 τ) (t-s) x' x * φ x)
          (fun x' => Finset.sum_nonneg fun x _ => mul_nonneg (P1_nonneg τ (by linarith [hs.2]) _ _) (hφ x)) z hz
      linarith
    · rw [hk_block (GA p τ) Function.Injective (GA_block τ) s y z hy hz, zero_mul]
  have hanti : AntitoneOn g (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(hd s).deriv]
    rw [interior_Icc] at hs
    exact hneg s ⟨hs.1.le, hs.2.le⟩
  have h := hanti (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  simp only [g, sub_self, sub_zero, hk_zero, mul_one, one_mul] at h
  rw [← PB_prod]
  exact h

include hτ in
lemma PA_diag {t κ : ℝ} (ht : 0 ≤ t) (hκ : ∀ x x', hk (G1 τ) t x x' ≤ κ) (y : Fin p → X)
    (hy : Function.Injective y) : hk (GA p τ) t y y ≤ (p*κ)^p := by
  classical
  let φ : X → ℝ := fun x => if x ∈ Finset.univ.image y then 1 else 0
  have h0 : ∀ x, 0 ≤ φ x := fun x => by dsimp only [φ]; split_ifs <;> norm_num
  have h := liggett τ hτ ht φ h0 y hy
  have h1 : hk (GA p τ) t y y ≤ ∑ w, hk (GA p τ) t y w * ∏ k, φ (w k) := by
    refine le_trans ?_ (Finset.single_le_sum (fun w _ => mul_nonneg (PA_nonneg τ ht y w)
      (Finset.prod_nonneg fun k _ => h0 _)) (Finset.mem_univ y))
    have : ∏ k, φ (y k) = 1 := Finset.prod_eq_one fun k _ => by simp [φ]
    rw [this, mul_one]
  refine h1.trans (h.trans ?_)
  have h2 : ∀ k, ∑ x, hk (G1 τ) t (y k) x * φ x ≤ p*κ := by
    intro k
    simp only [φ, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_card_nsmul _ _ κ fun x _ => hκ _ _).trans ?_
    have hc : (Finset.univ.filter fun x => x ∈ Finset.univ.image y).card = p := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_image_of_injective _ hy, Finset.card_fin]
    rw [hc, nsmul_eq_mul]
  calc _ ≤ ∏ _k : Fin p, (p*κ) := Finset.prod_le_prod₀ (fun k _ => Finset.sum_nonneg fun x _ =>
        mul_nonneg (P1_nonneg τ ht _ _) (h0 x)) fun k _ => h2 k
    _ = _ := by simp

include hτ in
lemma PA_sup {t κ : ℝ} (ht : 0 ≤ t) (hκ : ∀ x x', hk (G1 τ) t x x' ≤ κ) (y z : Fin p → X)
    (hy : Function.Injective y) : hk (GA p τ) t y z ≤ (p*κ)^p := by
  by_cases hz : Function.Injective z
  · have h1 := hk_diag_sq (GA p τ) (gen_transpose _ (st_inv τ hτ)) t y z
    have h2 := PA_diag τ hτ ht hκ y hy
    have h3 := PA_diag τ hτ ht hκ z hz
    have h4 := PA_nonneg τ ht y y
    refine abs_le_of_sq_le_sq' (h1.trans ?_) (h4.trans h2) |>.2
    rw [sq]
    exact mul_le_mul h2 h3 (PA_nonneg τ ht z z) (h4.trans h2)
  · rw [hk_block (GA p τ) Function.Injective (GA_block τ) t y z hy hz]
    exact (PA_nonneg τ ht y y).trans (PA_diag τ hτ ht hκ y hy)

end walk
end FDD
end

section
namespace FDD
open Matrix

section cnt
variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {p : ℕ}

lemma cnt_pair (S : Finset X) (i j : Fin p) (hij : i ≠ j) :
    ((Finset.univ.filter fun z : Fin p → X => z i ∈ S ∧ z j ∈ S).card:ℝ) * (Fintype.card X:ℝ)^2 =
      (S.card:ℝ)^2 * (Fintype.card X:ℝ)^p := by
  have e : (Finset.univ.filter fun z : Fin p → X => z i ∈ S ∧ z j ∈ S) =
      Fintype.piFinset fun k => if k = i ∨ k = j then S else Finset.univ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ k
      split_ifs with h
      · rcases h with rfl | rfl <;> assumption
      · exact Finset.mem_univ _
    · intro h
      have h1 := h i
      have h2 := h j
      simp only [true_or, or_true, ite_true] at h1 h2
      exact ⟨h1, h2⟩
  have two : ∀ c : ℝ, ∏ k : Fin p, (if k = i ∨ k = j then c else 1) = c^2 := by
    intro c
    have : ∀ k, (if k = i ∨ k = j then c else 1) = (if k = i then c else 1) * (if k = j then c else 1) := by
      intro k
      by_cases h1 : k = i
      · have h2 : k ≠ j := fun h => hij (h1.symm.trans h)
        simp [h1, hij]
      · simp [h1]
    simp only [this, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [e, Fintype.card_piFinset, Nat.cast_prod, ← two (Fintype.card X), ← two S.card, ← Finset.prod_mul_distrib]
  have : (Fintype.card X:ℝ)^p = ∏ _k : Fin p, (Fintype.card X:ℝ) := by simp
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- 核的单边差。 -/
noncomputable def mk1 (σ : Equiv.Perm X) (z w : Fin p → X) : ℝ := me σ (fun y => if y = w then 1 else 0) z

lemma M_entry (τ : I → Equiv.Perm X) (z w : Fin p → X) :
    (GB p τ - GA p τ) z w = (1/2) * ∑ i, mk1 (τ i) z w := by
  have h := M_eq τ (fun y => if y = w then (1:ℝ) else 0) z
  rw [← show ((GB p τ - GA p τ) *ᵥ fun y => if y = w then (1:ℝ) else 0) z = (GB p τ - GA p τ) z w by
    simp [mulVec, dotProduct]]
  exact h

lemma mk1_sum (σ : Equiv.Perm X) (z : Fin p → X) : ∑ w, |mk1 σ z w| ≤ 2*p+2 := by
  have h1 : ∀ y : Fin p → X, ∑ w, |(if y = w then (1:ℝ) else 0)| = 1 := by
    intro y
    have : ∀ w, |(if y = w then (1:ℝ) else 0)| = if y = w then 1 else 0 := by
      intro w; split_ifs <;> simp
    simp [this]
  have h2 : ∀ w, |mk1 σ z w| ≤ ∑ k : Fin p, (|(if z = w then (1:ℝ) else 0)| +
      |(if Function.update z k (σ (z k)) = w then (1:ℝ) else 0)|) + (|(if z = w then (1:ℝ) else 0)| +
      |(if (fun k => σ (z k)) = w then (1:ℝ) else 0)|) := by
    intro w
    unfold mk1 me
    refine (abs_sub _ _).trans ?_
    refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => abs_sub _ _)) (abs_sub _ _)
  refine (Finset.sum_le_sum fun w _ => h2 w).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp only [Finset.sum_add_distrib, h1]
  simp; ring

lemma mk1_total (a b : X) (hp : 0 < Fintype.card X) :
    ∑ z : Fin p → X, ∑ w, |mk1 (Equiv.swap a b) z w| ≤
      4 * p^2 * (2*p+2) * (Fintype.card X:ℝ)^p / (Fintype.card X:ℝ)^2 := by
  classical
  have hV : (0:ℝ) < Fintype.card X := by exact_mod_cast hp
  let S : Finset X := {a, b}
  have hS : (S.card:ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
  have h1 : ∀ z : Fin p → X, ∑ w, |mk1 (Equiv.swap a b) z w| ≤
      ∑ q ∈ (Finset.univ : Finset (Fin p × Fin p)).filter (fun q => q.1 ≠ q.2),
        (if z q.1 ∈ S ∧ z q.2 ∈ S then (2*p+2:ℝ) else 0) := by
    intro z
    have hnn : ∀ q ∈ (Finset.univ : Finset (Fin p × Fin p)).filter (fun q => q.1 ≠ q.2),
        0 ≤ (if z q.1 ∈ S ∧ z q.2 ∈ S then (2*p+2:ℝ) else 0) := by
      intro q _; split_ifs <;> positivity
    by_cases h : ∀ i j, i ≠ j → Equiv.swap a b (z i) = z i ∨ Equiv.swap a b (z j) = z j
    · have : ∀ w, mk1 (Equiv.swap a b) z w = 0 := fun w => me_zero _ _ z h
      simp only [this, abs_zero, Finset.sum_const_zero]
      exact Finset.sum_nonneg hnn
    · push Not at h
      obtain ⟨i, j, hij, hi, hj⟩ := h
      have hmem : ∀ k, Equiv.swap a b (z k) ≠ z k → z k ∈ S := by
        intro k hk
        by_contra hc
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        exact hk (Equiv.swap_apply_of_ne_of_ne hc.1 hc.2)
      refine (mk1_sum _ z).trans (le_trans (le_of_eq ?_) (Finset.single_le_sum hnn
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)))
      simp only [hmem i hi, hmem j hj, and_self, ite_true]
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [Finset.sum_comm]
  have h2 : ∀ q ∈ (Finset.univ : Finset (Fin p × Fin p)).filter (fun q => q.1 ≠ q.2),
      ∑ z : Fin p → X, (if z q.1 ∈ S ∧ z q.2 ∈ S then (2*p+2:ℝ) else 0) ≤
        4 * (Fintype.card X:ℝ)^p / (Fintype.card X:ℝ)^2 * (2*p+2) := by
    intro q hq
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [le_div_iff₀ (by positivity), cnt_pair S q.1 q.2 (Finset.mem_filter.mp hq).2]
    have : (S.card:ℝ)^2 ≤ 4 := by nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  refine (Finset.sum_le_card_nsmul _ _ _ h2).trans ?_
  have hc : (((Finset.univ : Finset (Fin p × Fin p)).filter (fun q => q.1 ≠ q.2)).card:ℝ) ≤ p^2 := by
    have : ((Finset.univ : Finset (Fin p × Fin p)).filter (fun q => q.1 ≠ q.2)).card ≤ p^2 := by
      refine (Finset.card_filter_le _ _).trans ?_
      simp [sq]
    exact_mod_cast this
  rw [nsmul_eq_mul]
  calc _ ≤ (p:ℝ)^2 * (4 * (Fintype.card X:ℝ)^p / (Fintype.card X:ℝ)^2 * (2*p+2)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

lemma noninj_card :
    ((Finset.univ.filter fun z : Fin p → X => ¬ Function.Injective z).card:ℝ) ≤
      p^2 * ((Fintype.card X:ℝ) * ((Fintype.card X:ℝ)^p / (Fintype.card X:ℝ)^2)) := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hp
  · have : IsEmpty X := Fintype.card_eq_zero_iff.mp h0
    have e : (Finset.univ.filter fun z : Fin p → X => ¬ Function.Injective z) = ∅ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_not]
      intro i; exact (IsEmpty.false (z i)).elim
    rw [e]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
  have hV : (0:ℝ) < Fintype.card X := by exact_mod_cast hp
  have hsub : (Finset.univ.filter fun z : Fin p → X => ¬ Function.Injective z) ⊆
      ((Finset.univ : Finset (Fin p × Fin p)).filter (fun q => q.1 ≠ q.2)).biUnion fun q =>
        (Finset.univ : Finset X).biUnion fun a => Finset.univ.filter fun z : Fin p → X => z q.1 ∈ ({a}:Finset X) ∧ z q.2 ∈ ({a}:Finset X) := by
    intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    unfold Function.Injective at hz'
    push Not at hz'
    obtain ⟨i, j, h, hij⟩ := hz'
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨(i, j), hij, z i, rfl, h.symm⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∀ q ∈ (Finset.univ : Finset (Fin p × Fin p)).filter (fun q => q.1 ≠ q.2),
      (((Finset.univ : Finset X).biUnion fun a => Finset.univ.filter fun z : Fin p → X =>
        z q.1 ∈ ({a}:Finset X) ∧ z q.2 ∈ ({a}:Finset X)).card:ℝ) ≤
        (Fintype.card X:ℝ) * ((Fintype.card X:ℝ)^p / (Fintype.card X:ℝ)^2) := by
    intro q hq
    have h3 : (((Finset.univ : Finset X).biUnion fun a => Finset.univ.filter fun z : Fin p → X =>
        z q.1 ∈ ({a}:Finset X) ∧ z q.2 ∈ ({a}:Finset X)).card:ℝ) ≤
        ∑ a : X, ((Finset.univ.filter fun z : Fin p → X =>
        z q.1 ∈ ({a}:Finset X) ∧ z q.2 ∈ ({a}:Finset X)).card:ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h3.trans (le_of_eq ?_)
    have h4 : ∀ a : X, ((Finset.univ.filter fun z : Fin p → X =>
        z q.1 ∈ ({a}:Finset X) ∧ z q.2 ∈ ({a}:Finset X)).card:ℝ) = (Fintype.card X:ℝ)^p / (Fintype.card X:ℝ)^2 := by
      intro a
      rw [eq_div_iff (by positivity), cnt_pair {a} q.1 q.2 (Finset.mem_filter.mp hq).2]
      simp
    simp only [h4, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have h1' : ((Finset.univ.filter fun z : Fin p → X => ¬ Function.Injective z).card:ℝ) ≤
      ∑ q ∈ (Finset.univ : Finset (Fin p × Fin p)).filter (fun q => q.1 ≠ q.2),
      (((Finset.univ : Finset X).biUnion fun a => Finset.univ.filter fun z : Fin p → X =>
        z q.1 ∈ ({a}:Finset X) ∧ z q.2 ∈ ({a}:Finset X)).card:ℝ) := by exact_mod_cast h1
  refine h1'.trans ((Finset.sum_le_card_nsmul _ _ _ h2).trans ?_)
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : ((Finset.univ : Finset (Fin p × Fin p)).filter (fun q => q.1 ≠ q.2)).card ≤ p^2 := by
    refine (Finset.card_filter_le _ _).trans ?_
    simp [sq]
  exact_mod_cast this

end cnt

section cmp
variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {p : ℕ}
variable (τ : I → Equiv.Perm X) (hτ : ∀ i, ∃ a b, τ i = Equiv.swap a b)

/-- 误差总量。 -/
noncomputable def Dt (V n p : ℝ) (q : ℕ) : ℝ := n/2 * (4 * p^2 * (2*p+2) * V^q / V^2)

include hτ in
lemma M_total (hp : 0 < Fintype.card X) :
    ∑ z : Fin p → X, ∑ w, |(GB p τ - GA p τ) z w| ≤ Dt (Fintype.card X) (Fintype.card I) p p := by
  have h : ∀ z w : Fin p → X, |(GB p τ - GA p τ) z w| ≤ (1/2) * ∑ i, |mk1 (τ i) z w| := by
    intro z w
    rw [M_entry, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
  refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => h z w).trans ?_
  simp only [← Finset.mul_sum]
  have e : ∑ z : Fin p → X, ∑ w, ∑ i, |mk1 (τ i) z w| = ∑ i, ∑ z : Fin p → X, ∑ w, |mk1 (τ i) z w| := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset I))]
  rw [e]
  have h2 : ∀ i ∈ (Finset.univ : Finset I), ∑ z : Fin p → X, ∑ w, |mk1 (τ i) z w| ≤
      4 * p^2 * (2*p+2) * (Fintype.card X:ℝ)^p / (Fintype.card X:ℝ)^2 := by
    intro i _
    obtain ⟨a, b, h⟩ := hτ i
    rw [h]; exact mk1_total a b hp
  have := Finset.sum_le_card_nsmul _ _ _ h2
  rw [nsmul_eq_mul, Finset.card_univ] at this
  unfold Dt
  linarith

include hτ in
/-- 固定粒子数时搅拌过程与独立粒子的扭曲迹之差。 -/
theorem cmp_inj (hp : 0 < Fintype.card X) (h1p : 1 ≤ p) {t κ : ℝ} (ht : 0 ≤ t)
    (hκ : ∀ s ∈ Set.Icc (t/2) t, ∀ x x', hk (G1 τ) s x x' ≤ κ) (ρ : Equiv.Perm (Fin p)) :
    |∑ y ∈ Finset.univ.filter (fun y : Fin p → X => Function.Injective y),
        (hk (GA p τ) t y (y ∘ ρ) - hk (GB p τ) t y (y ∘ ρ))| ≤
      t * ((p*κ)^p * Dt (Fintype.card X) (Fintype.card I) p p) := by
  classical
  obtain ⟨x0⟩ : Nonempty X := Fintype.card_pos_iff.mp hp
  have hκ0 : 0 ≤ κ := (P1_nonneg τ ht x0 x0).trans (hκ t ⟨by linarith, le_rfl⟩ x0 x0)
  let J := Finset.univ.filter (fun y : Fin p → X => Function.Injective y)
  let M := GB p τ - GA p τ
  let g : ℝ → ℝ := fun s => ∑ y ∈ J, (hk (GA p τ) s * hk (GB p τ) (t-s)) y (y ∘ ρ)
  let g' : ℝ → ℝ := fun s => ∑ y ∈ J, (hk (GA p τ) s * (M * hk (GB p τ) (t-s))) y (y ∘ ρ)
  have hd : ∀ s, HasDerivAt g (g' s) s := fun s => HasDerivAt.fun_sum fun y _ => interp _ _ t s y _
  have hκp : κ^p ≤ (p*κ)^p := by
    refine pow_le_pow_left₀ hκ0 ?_ _
    have : (1:ℝ) ≤ p := by exact_mod_cast h1p
    nlinarith
  have hsA := gen_transpose _ (st_inv (p := p) τ hτ)
  have hsB := gen_transpose _ (fr_inv (p := p) τ hτ)
  have hb : ∀ s ∈ Set.Icc 0 t, ‖g' s‖ ≤ (p*κ)^p * Dt (Fintype.card X) (Fintype.card I) p p := by
    intro s hs
    have hts : 0 ≤ t - s := by linarith [hs.2]
    have hy : ∀ y ∈ J, |(hk (GA p τ) s * (M * hk (GB p τ) (t-s))) y (y ∘ ρ)| ≤
        ∑ z, ∑ w, |M z w| * (hk (GA p τ) s y z * hk (GB p τ) (t-s) w (y ∘ ρ)) := by
      intro y _
      rw [Matrix.mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [abs_mul, abs_of_nonneg (PA_nonneg τ hs.1 _ _), Matrix.mul_apply]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (PA_nonneg τ hs.1 _ _)).trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [abs_mul, abs_of_nonneg (PB_nonneg τ hts w _)]; ring
    have hin : ∀ z w, ∑ y ∈ J, hk (GA p τ) s y z * hk (GB p τ) (t-s) w (y ∘ ρ) ≤ (p*κ)^p := by
      intro z w
      rcases le_total (t/2) s with h | h
      · calc _ ≤ ∑ y ∈ J, (p*κ)^p * hk (GB p τ) (t-s) w (y ∘ ρ) := Finset.sum_le_sum fun y hy =>
              mul_le_mul_of_nonneg_right (PA_sup τ hτ hs.1 (hκ s ⟨h, hs.2⟩) y z (Finset.mem_filter.mp hy).2)
                (PB_nonneg τ hts _ _)
          _ ≤ ∑ y : Fin p → X, (p*κ)^p * hk (GB p τ) (t-s) w (y ∘ ρ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ =>
                mul_nonneg (by positivity) (PB_nonneg τ hts _ _)
          _ = (p*κ)^p := by
              have h1 : ∑ y : Fin p → X, hk (GB p τ) (t-s) w (y ∘ ρ) = 1 :=
                (Equiv.sum_comp (Equiv.arrowCongr ρ.symm (Equiv.refl X))
                  (fun y => hk (GB p τ) (t-s) w y)).trans (hk_row (GB p τ) (gen_row _) _ _)
              rw [← Finset.mul_sum, h1, mul_one]
      · have hB : ∀ y : Fin p → X, hk (GB p τ) (t-s) w y ≤ (p*κ)^p := by
          intro y
          rw [PB_eq]
          refine le_trans ?_ hκp
          calc _ ≤ ∏ _k : Fin p, κ := Finset.prod_le_prod₀ (fun k _ => P1_nonneg τ hts _ _) fun k _ =>
                hκ (t-s) ⟨by linarith, by linarith [hs.1]⟩ _ _
            _ = _ := by simp
        calc _ ≤ ∑ y ∈ J, hk (GA p τ) s y z * (p*κ)^p := Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (hB _) (PA_nonneg τ hs.1 _ _)
          _ ≤ ∑ y : Fin p → X, hk (GA p τ) s y z * (p*κ)^p :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ =>
                mul_nonneg (PA_nonneg τ hs.1 _ _) (by positivity)
          _ = (p*κ)^p := by
              rw [← Finset.sum_mul]
              have : ∀ y, hk (GA p τ) s y z = hk (GA p τ) s z y := fun y => hk_symm _ hsA s y z
              simp only [this]
              rw [hk_row (GA p τ) (gen_row _), one_mul]
    calc ‖g' s‖ ≤ ∑ y ∈ J, ∑ z, ∑ w, |M z w| * (hk (GA p τ) s y z * hk (GB p τ) (t-s) w (y ∘ ρ)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hy)
      _ = ∑ z, ∑ w, |M z w| * ∑ y ∈ J, hk (GA p τ) s y z * hk (GB p τ) (t-s) w (y ∘ ρ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ z, ∑ w, |M z w| * (p*κ)^p := Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hin z w) (abs_nonneg _)
      _ = (p*κ)^p * ∑ z, ∑ w, |M z w| := by
          simp only [← Finset.sum_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (M_total τ hτ hp) (by positivity)
  have h := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) hb (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  have e : g t - g 0 = ∑ y ∈ J, (hk (GA p τ) t y (y ∘ ρ) - hk (GB p τ) t y (y ∘ ρ)) := by
    simp only [g, sub_self, sub_zero, hk_zero, mul_one, one_mul, Finset.sum_sub_distrib]
  rw [e, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht] at h
  rw [mul_comm]; exact h

lemma noninj_B (hp : 0 < Fintype.card X) {t κ : ℝ} (ht : 0 ≤ t) (hκ : ∀ x x', hk (G1 τ) t x x' ≤ κ)
    (ρ : Equiv.Perm (Fin p)) :
    |∑ y ∈ Finset.univ.filter (fun y : Fin p → X => ¬ Function.Injective y), hk (GB p τ) t y (y ∘ ρ)| ≤
      p^2 * ((Fintype.card X:ℝ) * ((Fintype.card X:ℝ)^p / (Fintype.card X:ℝ)^2)) * κ^p := by
  obtain ⟨x0⟩ : Nonempty X := Fintype.card_pos_iff.mp hp
  have hκ0 : 0 ≤ κ := (P1_nonneg τ ht x0 x0).trans (hκ x0 x0)
  rw [abs_of_nonneg (Finset.sum_nonneg fun y _ => PB_nonneg τ ht _ _)]
  refine (Finset.sum_le_card_nsmul _ _ (κ^p) fun y _ => ?_).trans ?_
  · rw [PB_eq]
    calc _ ≤ ∏ _k : Fin p, κ := Finset.prod_le_prod₀ (fun k _ => P1_nonneg τ ht _ _) fun k _ => hκ _ _
      _ = _ := by simp
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right noninj_card (by positivity)

end cmp
end FDD
end

section
namespace FDD
open Matrix

section rep
variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {p : ℕ}

def TT (p : ℕ) (σ : Equiv.Perm X) : Matrix (Fin p → X) (Fin p → X) ℝ := fun y z =>
  if (fun k => σ (y k)) = z then 1 else 0

lemma TT_mul (σ ρ : Equiv.Perm X) : TT p σ * TT p ρ = TT p (ρ * σ) := by
  ext a b
  simp only [TT, Matrix.mul_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

lemma TT_net (τ : I → Equiv.Perm X) (n : ℕ) :
    ∑ q : Fin n → I, TT p (FSM.net τ q) = (∑ i, TT p (τ i))^n := by
  induction n with
  | zero =>
    ext a b
    simp only [FSM.net, TT, List.finRange_zero, List.foldl_nil, Fintype.sum_unique, pow_zero, Matrix.one_apply]
    rfl
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => I)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [FSM.snoc, ← TT_mul, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ih, pow_succ]

lemma GA_eq (τ : I → Equiv.Perm X) :
    GA p τ = ((Fintype.card I:ℝ)/2) • (1 : Matrix (Fin p → X) (Fin p → X) ℝ) - (1/2:ℝ) • ∑ i, TT p (τ i) := by
  ext y z
  have hst : ∀ i, st τ i y = fun k => τ i (y k) := fun _ => rfl
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.sum_apply]
  simp only [GA, gen, hst, TT, Finset.sum_sub_distrib, Matrix.one_apply, smul_eq_mul, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ]
  ring

lemma PA_rep (τ : I → Equiv.Perm X) (t : ℝ) (y z : Fin p → X) :
    hk (GA p τ) t y z = Real.exp (-(Fintype.card I:ℝ)*t/2) *
      FSM.totf τ (t/2) (fun σ => if (fun k => σ (y k)) = z then 1 else 0) := by
  have e : hk (GA p τ) t = Real.exp (-(Fintype.card I:ℝ)*t/2) • hk (∑ i, TT p (τ i)) (-(t/2)) := by
    unfold hk
    have : (-t) • GA p τ = (-(Fintype.card I:ℝ)*t/2) • (1 : Matrix (Fin p → X) (Fin p → X) ℝ) +
        (-(-(t/2))) • ∑ i, TT p (τ i) := by
      rw [GA_eq]; module
    rw [this, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _)]
    have h2 : NormedSpace.exp ((-(Fintype.card I:ℝ)*t/2) • (1 : Matrix (Fin p → X) (Fin p → X) ℝ)) =
        Real.exp (-(Fintype.card I:ℝ)*t/2) • (1 : Matrix (Fin p → X) (Fin p → X) ℝ) := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.exp_diagonal, ← Matrix.diagonal_smul]
      congr 1; funext i; simp [Pi.coe_exp, Real.exp_eq_exp_ℝ]
    rw [h2, smul_mul_assoc, one_mul]
  rw [e, Matrix.smul_apply, smul_eq_mul]
  congr 1
  rw [← (hk_hasSum (∑ i, TT p (τ i)) (-(t/2)) y z).tsum_eq]
  unfold FSM.totf
  refine tsum_congr fun n => ?_
  rw [neg_neg, smul_pow, ← TT_net, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [TT]
  ring

/-- 不变 p 子集个数的有序元组表示。 -/
lemma fix_rep (σ : Equiv.Perm X) :
    (p.factorial:ℝ) * (((Finset.univ.powersetCard p).filter (fun A : Finset X => A.image σ = A)).card:ℝ) =
      ∑ ρ : Equiv.Perm (Fin p), ∑ y ∈ Finset.univ.filter (fun y : Fin p → X => Function.Injective y),
        if (fun k => σ (y k)) = y ∘ ρ then (1:ℝ) else 0 := by
  classical
  rw [Finset.sum_comm]
  have h1 : ∀ y ∈ Finset.univ.filter (fun y : Fin p → X => Function.Injective y),
      ∑ ρ : Equiv.Perm (Fin p), (if (fun k => σ (y k)) = y ∘ ρ then (1:ℝ) else 0) =
        if (Finset.univ.image y).image σ = Finset.univ.image y then 1 else 0 := by
    intro y hy
    have hy := (Finset.mem_filter.mp hy).2
    by_cases h : (Finset.univ.image y).image σ = Finset.univ.image y
    · rw [ite_eq_left h]
      have hex : ∀ k, ∃ k', y k' = σ (y k) := by
        intro k
        have : σ (y k) ∈ (Finset.univ.image y).image σ :=
          Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        rw [h] at this
        obtain ⟨k', _, hk'⟩ := Finset.mem_image.mp this
        exact ⟨k', hk'⟩
      choose r hr using hex
      have hri : Function.Injective r := fun a b hab => hy (σ.injective (by rw [← hr, ← hr, hab]))
      let ρ : Equiv.Perm (Fin p) := Equiv.ofBijective r (Finite.injective_iff_bijective.mp hri)
      rw [Finset.sum_eq_single ρ]
      · rw [ite_eq_left]; funext k; exact (hr k).symm
      · intro ρ' _ hne
        rw [ite_eq_right]
        intro hc
        refine hne (Equiv.ext fun k => hy ?_)
        have := congrFun hc k
        simp only [Function.comp] at this
        rw [← this]; exact (hr k).symm
      · simp
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun ρ _ => ite_eq_right fun hc => h ?_
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨ρ k, (congrFun hc k).symm⟩
      · rintro ⟨k, rfl⟩
        refine ⟨ρ.symm k, (congrFun hc _).trans ?_⟩
        simp
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun y : Fin p → X => Finset.univ.image y)
    (t := (Finset.univ.powersetCard p).filter (fun A : Finset X => A.image σ = A))]
  · have h2 : ∀ A ∈ (Finset.univ.powersetCard p).filter (fun A : Finset X => A.image σ = A),
        (Finset.filter (fun y : Fin p → X => Finset.univ.image y = A)
          (Finset.filter (fun y : Fin p → X => (Finset.univ.image y).image σ = Finset.univ.image y)
            (Finset.univ.filter (fun y : Fin p → X => Function.Injective y)))).card = p.factorial := by
      intro A hA
      obtain ⟨hA1, hA2⟩ := Finset.mem_filter.mp hA
      have hc := (Finset.mem_powersetCard.mp hA1).2
      have e0 : Fintype.card (Fin p ≃ A) = p.factorial := by
        rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hc]))]; simp
      rw [← e0, ← Finset.card_univ]
      symm
      refine Finset.card_bij (fun (e : Fin p ≃ A) _ => fun k => (e k : X)) ?_ ?_ ?_
      · intro e _
        have him : Finset.univ.image (fun k => (e k : X)) = A := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k, rfl⟩; exact (e k).2
          · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨fun a b hab => e.injective (Subtype.ext hab), by rw [him, hA2]⟩, him⟩
      · intro e _ e' _ h
        exact Equiv.ext fun k => Subtype.ext (congrFun h k)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        obtain ⟨⟨hy1, _⟩, hy3⟩ := hy
        have hm : ∀ k, y k ∈ A := fun k => hy3 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
        refine ⟨Equiv.ofBijective (fun k => (⟨y k, hm k⟩ : A)) ⟨fun a b hab => hy1 (congrArg Subtype.val hab), ?_⟩,
          Finset.mem_univ _, rfl⟩
        rintro ⟨x, hx⟩
        rw [← hy3] at hx
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hx
        exact ⟨k, Subtype.ext hk⟩
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, Nat.cast_mul, mul_comm]
  · intro y hy
    have hy := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hy.2⟩
    rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hy.1).2, Finset.card_fin]

/-- 不变子集总权重等于有序元组上的扭曲迹。 -/
lemma bg_fix (τ : I → Equiv.Perm X) (t : ℝ) :
    Real.exp (-(Fintype.card I:ℝ)*t/2) * FSM.totf τ (t/2)
      (fun σ => (((Finset.univ.powersetCard p).filter (fun A : Finset X => A.image σ = A)).card:ℝ)) =
    (1/(p.factorial:ℝ)) * ∑ ρ : Equiv.Perm (Fin p),
      ∑ y ∈ Finset.univ.filter (fun y : Fin p → X => Function.Injective y), hk (GA p τ) t y (y ∘ ρ) := by
  have h : (fun σ : Equiv.Perm X => (((Finset.univ.powersetCard p).filter (fun A : Finset X => A.image σ = A)).card:ℝ)) =
      fun σ => (1/(p.factorial:ℝ)) * ∑ ρ : Equiv.Perm (Fin p), ∑ y ∈ Finset.univ.filter (fun y : Fin p → X => Function.Injective y),
        if (fun k => σ (y k)) = y ∘ ρ then (1:ℝ) else 0 := by
    funext σ
    rw [← fix_rep, ← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
  rw [h, FSM.tot_mul, FSM.tot_sum]
  simp only [FSM.tot_sum, PA_rep, ← Finset.mul_sum]
  ring

end rep
end FDD
end

section
namespace FDD
open Matrix Filter Topology

lemma pi_hasSum {I κ : Type} [Fintype I] [DecidableEq I] (f : I → κ → ℝ) (a : I → ℝ) (h0 : ∀ i k, 0 ≤ f i k)
    (h : ∀ i, HasSum (f i) (a i)) : HasSum (fun n : I → κ => ∏ i, f i (n i)) (∏ i, a i) := by
  classical
  have hnn : ∀ n : I → κ, 0 ≤ ∏ i, f i (n i) := fun n => Finset.prod_nonneg fun i _ => h0 _ _
  have hs : Summable (fun n : I → κ => ∏ i, f i (n i)) := by
    refine summable_of_sum_le (c := ∏ i, a i) hnn fun u => ?_
    have hsub : u ⊆ Fintype.piFinset fun i => u.image fun n => n i := by
      intro n hn
      exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem (fun n => n i) hn
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hnn n).trans ?_
    rw [← Finset.prod_univ_sum]
    exact Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun k _ => h0 i k) fun i _ =>
      sum_le_hasSum _ (fun k _ => h0 i k) (h i)
  have ht : Tendsto (fun s : Finset κ => Fintype.piFinset fun _ : I => s) atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun s t hst => Fintype.piFinset_subset _ _ fun _ => hst) fun n => ?_
    exact ⟨Finset.univ.image n, Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have h1 := hs.hasSum.comp ht
  have h2 : Tendsto (fun s : Finset κ => ∏ i, ∑ k ∈ s, f i k) atTop (𝓝 (∏ i, a i)) :=
    tendsto_finsetProd _ fun i _ => h i
  have h3 : ((fun u : Finset (I → κ) => ∑ n ∈ u, ∏ i, f i (n i)) ∘ fun s : Finset κ => Fintype.piFinset fun _ : I => s) =
      fun s : Finset κ => ∏ i, ∑ k ∈ s, f i k := by
    funext s; exact (Finset.prod_univ_sum _ _).symm
  rw [h3] at h1
  rw [← tendsto_nhds_unique h1 h2]
  exact hs.hasSum

section occ
variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ}

def cc (k : Fin p → I) : I → ℕ := fun i => (Finset.univ.filter fun a => k a = i).card

lemma cc_sum (k : Fin p → I) : ∑ i, cc k i = p := by
  have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin p))) (t := (Finset.univ : Finset I)) (f := k)
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

lemma cc_prod (x : I → ℝ) (k : Fin p → I) : ∏ a, x (k a) = ∏ i, x i ^ cc k i := by
  rw [← Finset.prod_fiberwise (s := Finset.univ) (g := k)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => x i) (fun a ha => by rw [(Finset.mem_filter.mp ha).2]), Finset.prod_const]
  rfl

lemma cc_comp (k : Fin p → I) (ρ : Equiv.Perm (Fin p)) : cc (k ∘ ρ) = cc k := by
  funext i
  refine Finset.card_bij (fun a _ => ρ a) ?_ ?_ ?_
  · intro a ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
  · intro a _ b _ h; exact ρ.injective h
  · intro b hb
    exact ⟨ρ.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hb).2⟩, by simp⟩

lemma cc_eq {k k' : Fin p → I} (h : cc k = cc k') : ∃ ρ : Equiv.Perm (Fin p), k' ∘ ρ = k := by
  have e : ∀ i, Nonempty ({a // k a = i} ≃ {a // k' a = i}) := fun i => by
    refine Fintype.card_eq.mp ?_
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact congrFun h i
  let e' := fun i => Classical.choice (e i)
  exact ⟨Equiv.ofFiberEquiv e', funext fun a => Equiv.ofFiberEquiv_map e' a⟩

lemma cc_exists (n : I → ℕ) (hn : ∑ i, n i = p) : ∃ k : Fin p → I, cc k = n := by
  have hc : Fintype.card (Fin p) = Fintype.card (Σ i, Fin (n i)) := by simp [hn]
  let e := Fintype.equivOfCardEq hc
  refine ⟨fun a => (e a).1, funext fun i => ?_⟩
  have : Fintype.card {a // (e a).1 = i} = Fintype.card (Fin (n i)) := by
    refine Fintype.card_congr ((e.subtypeEquiv (q := fun s => s.1 = i) fun a => Iff.rfl).trans 
      ⟨fun s => s.2 ▸ s.1.2, fun j => ⟨⟨i, j⟩, rfl⟩, by rintro ⟨⟨_, j⟩, rfl⟩; rfl, fun j => rfl⟩)
  unfold cc
  rw [← Fintype.card_subtype, this, Fintype.card_fin]

/-- 按占据数归组。 -/
lemma occ_sum (x : I → ℝ) :
    ∑ ρ : Equiv.Perm (Fin p), ∑ k : Fin p → I, (if k ∘ ρ = k then ∏ a, x (k a) else 0) =
      (p.factorial:ℝ) * ∑ n ∈ Finset.piAntidiag Finset.univ p, ∏ i, x i ^ n i := by
  rw [Finset.sum_comm]
  have h1 : ∀ k : Fin p → I, ∑ ρ : Equiv.Perm (Fin p), (if k ∘ ρ = k then ∏ a, x (k a) else 0) =
      ((Finset.univ.filter fun ρ : Equiv.Perm (Fin p) => k ∘ ρ = k).card:ℝ) * ∏ i, x i ^ cc k i := by
    intro k
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, cc_prod]
  simp only [h1]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.piAntidiag Finset.univ p) (g := cc)
    (fun k _ => by simp [Finset.mem_piAntidiag, cc_sum]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨k0, hk0⟩ := cc_exists n (Finset.mem_piAntidiag.mp hn).1
  have h2 : ∀ k ∈ Finset.univ.filter (fun k : Fin p → I => cc k = n),
      ((Finset.univ.filter fun ρ : Equiv.Perm (Fin p) => k ∘ ρ = k).card:ℝ) * ∏ i, x i ^ cc k i =
      ((Finset.univ.filter fun ρ : Equiv.Perm (Fin p) => k0 ∘ ρ = k).card:ℝ) * ∏ i, x i ^ n i := by
    intro k hk
    have hk := (Finset.mem_filter.mp hk).2
    obtain ⟨ρ1, h1⟩ := cc_eq (hk.trans hk0.symm)
    rw [hk]
    congr 2
    refine Finset.card_bij (fun ρ _ => ρ1 * ρ) ?_ ?_ ?_
    · intro ρ hρ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have := (Finset.mem_filter.mp hρ).2
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, h1, this]
    · intro a _ b _ h; exact mul_left_cancel h
    · intro b hb
      refine ⟨ρ1⁻¹ * b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      have := (Finset.mem_filter.mp hb).2
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc]
      have h3 : k ∘ (ρ1⁻¹ : Equiv.Perm (Fin p)) = k0 := by
        rw [← h1]; funext a; simp
      rw [h3, this]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_mul]
  congr 1
  have h3 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin p))))
    (t := Finset.univ.filter (fun k : Fin p → I => cc k = n)) (f := fun ρ : Equiv.Perm (Fin p) => k0 ∘ ρ)
    (fun ρ _ => by
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      exact (cc_comp k0 ρ).trans hk0)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h3
  rw [h3]; push_cast; rfl

noncomputable def hh (x : I → ℝ) (p : ℕ) : ℝ := ∑ n ∈ Finset.piAntidiag Finset.univ p, ∏ i, x i ^ n i

lemma hh_nonneg (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (p : ℕ) : 0 ≤ hh x p :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _

lemma hh_gen (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (z : ℝ) (hz : 0 ≤ z) (h : ∀ i, z * x i < 1) :
    HasSum (fun p => hh x p * z^p) (∏ i, (1 - z * x i)⁻¹) := by
  have h1 := pi_hasSum (fun i (n : ℕ) => (z * x i)^n) (fun i => (1 - z * x i)⁻¹)
    (fun i n => pow_nonneg (mul_nonneg hz (hx i)) n)
    (fun i => hasSum_geometric_of_lt_one (mul_nonneg hz (hx i)) (h i))
  have h2 := (Equiv.sigmaFiberEquiv (fun n : I → ℕ => ∑ i, n i)).hasSum_iff.mpr h1
  have h6 : ∀ p, HasSum (fun c : {n : I → ℕ // ∑ i, n i = p} => ∏ i, (z * x i)^(c.1 i)) (hh x p * z^p) := by
   intro p
   have h3 : HasSum (Set.indicator {n : I → ℕ | ∑ i, n i = p} fun n => ∏ i, (z * x i)^n i) (hh x p * z^p) := by
     have h4 : HasSum (Set.indicator {n : I → ℕ | ∑ i, n i = p} fun n => ∏ i, (z * x i)^n i)
        (∑ n ∈ Finset.piAntidiag Finset.univ p, Set.indicator {n : I → ℕ | ∑ i, n i = p} (fun n => ∏ i, (z * x i)^n i) n) := hasSum_sum_of_ne_finset_zero
       (s := Finset.piAntidiag Finset.univ p) (fun n hn => by
         refine Set.indicator_of_notMem (fun hc => hn ?_) _
         simpa [Finset.mem_piAntidiag] using hc)
     convert h4 using 1
     unfold hh
     rw [Finset.sum_mul]
     refine Finset.sum_congr rfl fun n hn => ?_
     have hn := (Finset.mem_piAntidiag.mp hn).1
     rw [Set.indicator_of_mem (show n ∈ {n : I → ℕ | ∑ i, n i = p} from hn)]
     simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hn]
     ring
   exact hasSum_subtype_iff_indicator.mpr h3
  exact h2.sigma h6

end occ

section tr
variable {X : Type} [Fintype X] [DecidableEq X] {p : ℕ}

/-- 自由玻色子的扭曲迹等于完全齐次对称函数。 -/
lemma twist_trace (U : Matrix X X ℝ) (d : X → ℝ) (h2 : Uᵀ * U = 1) :
    ∑ ρ : Equiv.Perm (Fin p), ∑ y : Fin p → X, ∏ i, (U * diagonal d * Uᵀ) (y i) (y (ρ i)) =
      (p.factorial:ℝ) * hh d p := by
  have key : ∀ ρ : Equiv.Perm (Fin p), ∑ y : Fin p → X, ∏ i, (U * diagonal d * Uᵀ) (y i) (y (ρ i)) =
      ∑ k : Fin p → X, if k ∘ (ρ⁻¹ : Equiv.Perm (Fin p)) = k then ∏ a, d (k a) else 0 := by
    intro ρ
    have e : ∀ a b, (U * diagonal d * Uᵀ) a b = ∑ k, U a k * d k * U b k := by
      intro a b
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    have o : ∀ a b, ∑ y, U y a * U y b = if a = b then 1 else 0 := by
      intro a b
      have := congrFun (congrFun h2 a) b
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      exact this
    simp only [e, Finset.prod_univ_sum, Fintype.piFinset_univ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 : ∀ y : Fin p → X, ∏ i, (U (y i) (k i) * d (k i) * U (y (ρ i)) (k i)) =
        (∏ a, d (k a)) * ∏ i, U (y i) (k i) * U (y i) (k ((ρ⁻¹ : Equiv.Perm (Fin p)) i)) := by
      intro y
      have h4 : ∏ i, U (y (ρ i)) (k i) = ∏ i, U (y i) (k ((ρ⁻¹ : Equiv.Perm (Fin p)) i)) := by
        rw [← Equiv.prod_comp ρ (fun i => U (y i) (k ((ρ⁻¹ : Equiv.Perm (Fin p)) i)))]; simp
      simp only [Finset.prod_mul_distrib, h4]; ring
    simp only [h3, ← Finset.mul_sum]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ)
      (fun i y => U y (k i) * U y (k ((ρ⁻¹ : Equiv.Perm (Fin p)) i)))]
    simp only [o]
    split_ifs with h
    · have h5 : ∏ i, (if k i = k ((ρ⁻¹ : Equiv.Perm (Fin p)) i) then (1:ℝ) else 0) = 1 :=
        Finset.prod_eq_one fun i _ => ite_eq_left (congrFun h i).symm
      rw [h5, mul_one]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      have h5 : ∏ i, (if k i = k ((ρ⁻¹ : Equiv.Perm (Fin p)) i) then (1:ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right fun hc => hi (Eq.symm hc))
      rw [h5, mul_zero]
  simp only [key]
  exact (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin p)))
    (fun ρ => ∑ k : Fin p → X, if k ∘ ρ = k then ∏ a, d (k a) else 0)).trans (occ_sum d)

end tr
end FDD
end

section
namespace FDD
open Matrix Filter Topology

section cyc
variable (L : ℕ) [NeZero L]

noncomputable def ch (u : ZMod L) : ℝ := (ZMod.stdAddChar u : ℂ).re

lemma ch_le (u : ZMod L) : ch L u ≤ 1 := by
  refine (Complex.re_le_norm _).trans (le_of_eq ?_)
  exact AddChar.norm_apply _ _

lemma ch_zero : ch L 0 = 1 := by simp [ch]

lemma ch_int (m : ℤ) : ch L (m : ZMod L) = Real.cos (2*Real.pi*m/L) := by
  unfold ch
  rw [ZMod.stdAddChar_coe]
  have : 2 * (Real.pi:ℂ) * Complex.I * (m:ℂ) / (L:ℂ) = ((2*Real.pi*m/L : ℝ):ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

lemma ch_add_sub (u v : ZMod L) : ch L (u+v) + ch L (u-v) = 2 * (ch L u * ch L v) := by
  unfold ch
  have h : (ZMod.stdAddChar (-v) : ℂ) = (starRingEnd ℂ) (ZMod.stdAddChar v) := by
    rw [AddChar.map_neg_eq_conj]
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, h]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma ch_sum (u : ZMod L) : ∑ k, ch L (k * u) = if u = 0 then (L:ℝ) else 0 := by
  have h := AddChar.sum_mulShift u (ZMod.isPrimitive_stdAddChar L)
  unfold ch
  rw [← Complex.re_sum, h]
  split_ifs <;> simp [ZMod.card]

noncomputable def cg : Matrix (ZMod L) (ZMod L) ℝ := gen fun (b : Bool) a => if b then a + 1 else a - 1

noncomputable def th (t : ℝ) : ℝ := ∑ k : ZMod L, Real.exp (-t * (1 - ch L k))

lemma cg_kernel (t : ℝ) (a b : ZMod L) :
    hk (cg L) t a b = (1/(L:ℝ)) * ∑ k, Real.exp (-t * (1 - ch L k)) * ch L (k*(a-b)) := by
  have hL : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have h := hk_unique (cg L) (fun t => Matrix.of fun a b => (1/(L:ℝ)) * ∑ k, Real.exp (-t * (1 - ch L k)) * ch L (k*(a-b))) (by
      ext a b
      simp only [Matrix.of_apply, neg_zero, zero_mul, Real.exp_zero, one_mul, ch_sum, Matrix.one_apply, sub_eq_zero]
      split_ifs
      · field_simp
      · simp) (fun t a b => by
      have h1 : ∀ k : ZMod L, HasDerivAt (fun s => Real.exp (-s * (1 - ch L k)) * ch L (k*(a-b)))
          (Real.exp (-t * (1 - ch L k)) * (-(1 - ch L k)) * ch L (k*(a-b))) t := by
        intro k
        have : HasDerivAt (fun s : ℝ => -s * (1 - ch L k)) (-(1 - ch L k)) t := by
          have := ((hasDerivAt_id t).neg).mul_const (1 - ch L k)
          simpa using this
        exact this.exp.mul_const _
      have h2 := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => h1 k).const_mul (1/(L:ℝ))
      refine h2.congr_deriv ?_
      have h3 := gen_mul (fun (b : Bool) (a : ZMod L) => if b then a + 1 else a - 1)
        (Matrix.of fun a b => (1/(L:ℝ)) * ∑ k, Real.exp (-t * (1 - ch L k)) * ch L (k*(a-b))) a b
      refine Eq.trans ?_ (congrArg Neg.neg h3).symm
      simp only [Fintype.sum_bool, Matrix.of_apply, ite_true, Bool.false_eq_true, ite_false]
      rw [← mul_sub, ← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        mul_left_comm, ← mul_neg]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h4 := ch_add_sub L (k*(a-b)) k
      rw [show k*(a+1-b) = k*(a-b)+k by ring, show k*(a-1-b) = k*(a-b)-k by ring]
      linear_combination (-(1/2) * Real.exp (-t * (1 - ch L k))) * h4) t
  exact (congrFun (congrFun h a) b).symm

lemma cg_le (t : ℝ) (a b : ZMod L) : hk (cg L) t a b ≤ th L t / L := by
  rw [cg_kernel, one_div, inv_mul_eq_div]
  have hL : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => ?_) hL.le
  have := mul_le_mul_of_nonneg_left (ch_le L (k*(a-b))) (Real.exp_pos (-t * (1 - ch L k))).le
  rwa [mul_one] at this

lemma cg_diag (t : ℝ) (a : ZMod L) : hk (cg L) t a a = th L t / L := by
  rw [cg_kernel, one_div, inv_mul_eq_div]
  simp [th, ch_zero]

lemma cg_nonneg {t : ℝ} (ht : 0 ≤ t) (a b : ZMod L) : 0 ≤ hk (cg L) t a b := hk_nonneg _ (gen_off _) ht _ _

/-- 环面单粒子生成元按坐标分解。 -/
lemma G1_eq (hL : 3 ≤ L) : G1 (FSM.tau L) = gen (fun (q : Fin 3 × Bool) (x : Fin 3 → ZMod L) =>
    Function.update x q.1 ((fun (b : Bool) (a : ZMod L) => if b then a + 1 else a - 1) q.2 (x q.1))) := by
  have : Fact (1 < L) := ⟨by omega⟩
  have key : ∀ f : (Fin 3 → ZMod L) → ℝ, G1 (FSM.tau L) *ᵥ f = gen (fun (q : Fin 3 × Bool) (x : Fin 3 → ZMod L) =>
    Function.update x q.1 ((fun (b : Bool) (a : ZMod L) => if b then a + 1 else a - 1) q.2 (x q.1))) *ᵥ f := by
    intro f
    funext x
    unfold G1
    rw [gen_mulVec, gen_mulVec, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    let u : Fin 3 → ZMod L := fun i => if i = d then 1 else 0
    have ht : ∀ a, FSM.tip (a, d) = a + u := fun a => rfl
    have hu : u ≠ 0 := fun h => by
      have := congrFun h d
      simp [u] at this
    have h1 : Function.update x d (x d + 1) = x + u := by
      funext i
      by_cases hi : i = d
      · subst hi; simp [u]
      · simp [u, hi]
    have h2 : Function.update x d (x d - 1) = x - u := by
      funext i
      by_cases hi : i = d
      · subst hi; simp [u]
      · simp [u, hi]
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, h1, h2]
    have hne : x ≠ x - u := fun h => hu (by simpa using h.symm)
    rw [Finset.sum_eq_add x (x-u) hne]
    · simp only [FSM.tau, ht, Equiv.swap_apply_left, sub_add_cancel, Equiv.swap_apply_right]
    · intro a _ ha
      have h3 : x ≠ a + u := fun h => ha.2 (by rw [h]; simp)
      simp only [FSM.tau, ht, Equiv.swap_apply_of_ne_of_ne ha.1.symm h3, sub_self]
    · simp
    · simp
  ext x y
  have := congrFun (key (Pi.single y 1)) x
  simpa using this

lemma G1_kernel (hL : 3 ≤ L) (t : ℝ) (x y : FSM.Tor L) :
    hk (G1 (FSM.tau L)) t x y = ∏ d, hk (cg L) t (x d) (y d) := by
  rw [G1_eq L hL]
  exact prod_kernel (fun (b : Bool) (a : ZMod L) => if b then a + 1 else a - 1) 3 t x y

lemma G1_le (hL : 3 ≤ L) {t : ℝ} (ht : 0 ≤ t) (x y : FSM.Tor L) :
    hk (G1 (FSM.tau L)) t x y ≤ (th L t / L)^3 := by
  rw [G1_kernel L hL]
  calc _ ≤ ∏ _d : Fin 3, (th L t / L) := Finset.prod_le_prod₀ (fun d _ => cg_nonneg L ht _ _) fun d _ => cg_le L t _ _
    _ = _ := by simp [div_pow]

lemma G1_trace (hL : 3 ≤ L) (t : ℝ) : trace (hk (G1 (FSM.tau L)) t) = th L t^3 := by
  have hL0 : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  simp only [trace, diag_apply, G1_kernel L hL, cg_diag]
  have : Fintype.card (FSM.Tor L) = L^3 := by simp [FSM.Tor, ZMod.card]
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, this, nsmul_eq_mul]
  push_cast
  field_simp

lemma th_mono {s t : ℝ} (h : s ≤ t) : th L t ≤ th L s := by
  refine Finset.sum_le_sum fun k _ => Real.exp_le_exp.mpr ?_
  have := ch_le L k
  nlinarith

lemma th_int (t : ℝ) : th L t = ∑' m : ℤ, if m*2 ∈ Set.Ioc (-(L:ℤ)) L then Real.exp (-t * (1 - Real.cos (2*Real.pi*m/L))) else 0 := by
  classical
  have hi : Function.Injective (ZMod.valMinAbs : ZMod L → ℤ) := ZMod.injective_valMinAbs
  have h := hi.tsum_eq (f := fun m : ℤ => if m*2 ∈ Set.Ioc (-(L:ℤ)) L then Real.exp (-t * (1 - Real.cos (2*Real.pi*m/L))) else 0) (by
    intro m hm
    have h1 : m*2 ∈ Set.Ioc (-(L:ℤ)) L := by
      by_contra hc
      exact hm (ite_eq_right hc)
    exact ⟨(m : ZMod L), (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, h1⟩⟩)
  rw [← h, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ite_eq_left (ZMod.valMinAbs_mem_Ioc k), ← ch_int, ZMod.coe_valMinAbs]

end cyc

noncomputable def Th (τ : ℝ) : ℝ := ∑' m : ℤ, Real.exp (-(2*Real.pi^2*τ) * (m:ℝ)^2)

lemma gauss_summable {c : ℝ} (hc : 0 < c) : Summable fun m : ℤ => Real.exp (-c * (m:ℝ)^2) := by
  have h : Summable fun n : ℕ => Real.exp (-c * (n:ℝ)^2) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
      (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hc))
    refine Real.exp_le_exp.mpr ?_
    have : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by norm_num) n
    nlinarith
  refine Summable.of_nat_of_neg (by simpa using h) (by simpa using h)

lemma cos_lim (a : ℝ) : Tendsto (fun l : ℕ => ((l:ℝ)+3)^2 * (1 - Real.cos (a/((l:ℝ)+3)))) atTop (𝓝 (a^2/2)) := by
  have hR : Tendsto (fun l : ℕ => (l:ℝ)+3) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun l : ℕ => a/2/((l:ℝ)+3)) atTop (𝓝 0) := hR.const_div_atTop _
  have h1 : Tendsto (fun l : ℕ => 2 * (a/2 * Real.sinc (a/2/((l:ℝ)+3)))^2) atTop (𝓝 (2 * (a/2 * Real.sinc 0)^2)) :=
    (((Real.continuous_sinc.tendsto 0).comp h0).const_mul (a/2)).pow 2 |>.const_mul 2
  rw [Real.sinc_zero] at h1
  convert h1 using 1
  · funext l
    have hp : (0:ℝ) < (l:ℝ)+3 := by positivity
    have e : a/((l:ℝ)+3) = 2*(a/2/((l:ℝ)+3)) := by field_simp
    have hs : Real.sin (a/2/((l:ℝ)+3)) * ((l:ℝ)+3) = a/2 * Real.sinc (a/2/((l:ℝ)+3)) := by
      by_cases ha : a = 0
      · subst ha; simp
      · rw [Real.sinc_of_ne_zero (by positivity)]; field_simp
    rw [e, Real.cos_two_mul, ← hs]
    have := Real.sin_sq_add_cos_sq (a/2/((l:ℝ)+3))
    linear_combination (-2*((l:ℝ)+3)^2) * this
  · ring_nf

lemma th_lim (u : ℕ → ℝ) (τ : ℝ) (hτ : 0 < τ) (hu : Tendsto (fun l : ℕ => u l/((l:ℝ)+3)^2) atTop (𝓝 τ)) :
    Tendsto (fun l : ℕ => th (l+3) (u l)) atTop (𝓝 (Th τ)) := by
  simp only [th_int]
  unfold Th
  refine tendsto_tsum_of_dominated_convergence (bound := fun m : ℤ => Real.exp (-(4*τ) * (m:ℝ)^2)) (gauss_summable (by positivity)) ?_ ?_
  · intro m
    have h1 := hu.mul (cos_lim (2*Real.pi*m))
    have h2 : Tendsto (fun l : ℕ => Real.exp (-(u l) * (1 - Real.cos (2*Real.pi*m/((l+3:ℕ):ℝ))))) atTop
        (𝓝 (Real.exp (-(2*Real.pi^2*τ) * (m:ℝ)^2))) := by
      have h3 := (Real.continuous_exp.tendsto _).comp h1.neg
      convert h3 using 1
      · funext l
        have hp : (0:ℝ) < (l:ℝ)+3 := by positivity
        simp only [Function.comp]
        congr 1; push_cast; field_simp
      · congr 2; ring
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (2*m.natAbs)] with l hl
    rw [ite_eq_left]
    constructor <;> push_cast <;> omega
  · have h1 : ∀ᶠ l in atTop, τ/2 < u l/((l:ℝ)+3)^2 := hu.eventually (lt_mem_nhds (by linarith))
    filter_upwards [h1] with l hl m
    split_ifs with hm
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have hp : (0:ℝ) < (l:ℝ)+3 := by positivity
      have hpi := Real.pi_pos
      have hmR : |(m:ℝ)| * 2 ≤ (l:ℝ)+3 := by
        have : |m| * 2 ≤ (l:ℤ)+3 := by
          have h1 := hm.1; have h2 := hm.2
          push_cast at h1 h2
          rcases abs_cases m with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        exact_mod_cast this
      have hb : |2*Real.pi*m/((l+3:ℕ):ℝ)| ≤ Real.pi := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi), Nat.abs_cast]
        push_cast
        rw [div_le_iff₀ hp]; nlinarith
      have h2 := Real.cos_le_one_sub_mul_cos_sq hb
      have e : 2/Real.pi^2*(2*Real.pi*m/((l+3:ℕ):ℝ))^2 = 8*(m:ℝ)^2/((l:ℝ)+3)^2 := by push_cast; field_simp; ring
      rw [e] at h2
      rw [lt_div_iff₀ (by positivity)] at hl
      have h3 : 8*(m:ℝ)^2/((l:ℝ)+3)^2 ≤ 1 - Real.cos (2*Real.pi*m/((l+3:ℕ):ℝ)) := by linarith
      have h4 : 0 ≤ 8*(m:ℝ)^2/((l:ℝ)+3)^2 := by positivity
      have h5 : τ/2*((l:ℝ)+3)^2 * (8*(m:ℝ)^2/((l:ℝ)+3)^2) = 4*τ*(m:ℝ)^2 := by field_simp; ring
      have h6 := mul_le_mul hl.le h3 h4 ((by positivity : (0:ℝ) ≤ τ/2*((l:ℝ)+3)^2).trans hl.le)
      linarith
    · rw [norm_zero]; exact (Real.exp_pos _).le

/-- 单粒子模态和的三维分解。 -/
lemma Th_cube (τ : ℝ) (hτ : 0 < τ) :
    HasSum (fun k : Fin 3 → ℤ => Real.exp (-τ * (2*Real.pi^2*(∑ i, (k i:ℝ)^2)))) (Th τ^3) := by
  have h := pi_hasSum (I := Fin 3) (fun _ (m : ℤ) => Real.exp (-(2*Real.pi^2*τ) * (m:ℝ)^2)) (fun _ => Th τ)
    (fun _ _ => (Real.exp_pos _).le) (fun _ => (gauss_summable (by have := Real.pi_pos; positivity)).hasSum)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum] at h
  convert h using 3 with k
  rw [← Finset.mul_sum]; ring

end FDD
end

section
namespace FDD
open Matrix Filter Topology

lemma log_gen {I : Type} [Fintype I] (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    ∏ i, (1 - z * x i)⁻¹ = Real.exp (∑' j : ℕ, z^(j+1)/((j:ℝ)+1) * ∑ i, x i^(j+1)) := by
  have hlt : ∀ i, z * x i < 1 := fun i => by nlinarith [hx i, hx1 i]
  have h1 : ∀ i, HasSum (fun j : ℕ => (z * x i)^(j+1)/((j:ℝ)+1)) (-Real.log (1 - z * x i)) := fun i =>
    Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg (mul_nonneg hz.le (hx i))]; exact hlt i)
  have h2 := hasSum_sum (s := (Finset.univ : Finset I)) fun i _ => h1 i
  have h3 : ∑' j : ℕ, z^(j+1)/((j:ℝ)+1) * ∑ i, x i^(j+1) = ∑ i, -Real.log (1 - z * x i) := by
    rw [← h2.tsum_eq]
    refine tsum_congr fun j => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
  rw [h3, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.exp_neg, Real.exp_log (by linarith [hlt i])]

abbrev Md := Fin 3 → ℤ
noncomputable def En (x : Md) : ℝ := 2*Real.pi^2*(∑ i, (x i:ℝ)^2)
lemma En_nonneg (x : Md) : 0 ≤ En x := by
  unfold En; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma En_sum {τ : ℝ} (hτ : 0 < τ) : HasSum (fun x : Md => Real.exp (-τ * En x)) (Th τ^3) := Th_cube τ hτ

lemma Th_nonneg (τ : ℝ) : 0 ≤ Th τ := tsum_nonneg fun _ => (Real.exp_pos _).le

lemma Th_mono {s t : ℝ} (hs : 0 < s) (h : s ≤ t) : Th t ≤ Th s := by
  have := Real.pi_pos
  refine (gauss_summable (by have := hs.trans_le h; positivity)).tsum_le_tsum (fun m => Real.exp_le_exp.mpr ?_) (gauss_summable (by positivity))
  have h1 : 0 ≤ 2*Real.pi^2*(m:ℝ)^2 := by positivity
  nlinarith

noncomputable def SS (t z : ℝ) : ℝ := ∑' x : Md, -Real.log (1 - z * Real.exp (-t * En x))

lemma SS_eq {t z : ℝ} (ht : 0 < t) (hz : 0 < z) (hz1 : z < 1) :
    SS t z = ∑' j : ℕ, z^(j+1)/((j:ℝ)+1) * Th (((j:ℝ)+1)*t)^3 := by
  have hy : ∀ x, Real.exp (-t * En x) ≤ 1 := fun x => Real.exp_le_one_iff.mpr (by nlinarith [En_nonneg x])
  have h1 : ∀ x, HasSum (fun j : ℕ => (z * Real.exp (-t * En x))^(j+1)/((j:ℝ)+1)) (-Real.log (1 - z * Real.exp (-t * En x))) := fun x =>
    Real.hasSum_pow_div_log_of_abs_lt_one (by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [hy x, Real.exp_pos (-t * En x)])
  have hterm : ∀ (j : ℕ) (x : Md), (z * Real.exp (-t * En x))^(j+1)/((j:ℝ)+1) = z^(j+1)/((j:ℝ)+1) * Real.exp (-(((j:ℝ)+1)*t) * En x) := by
    intro j x
    rw [mul_pow, ← Real.exp_nat_mul, show ((j+1:ℕ):ℝ) * (-t * En x) = -(((j:ℝ)+1)*t) * En x by push_cast; ring]; ring
  have h2 : ∀ j : ℕ, HasSum (fun x : Md => (z * Real.exp (-t * En x))^(j+1)/((j:ℝ)+1)) (z^(j+1)/((j:ℝ)+1) * Th (((j:ℝ)+1)*t)^3) := by
    intro j
    simp only [hterm]
    exact (En_sum (by positivity)).mul_left _
  have hs : Summable (Function.uncurry fun (j : ℕ) (x : Md) => (z * Real.exp (-t * En x))^(j+1)/((j:ℝ)+1)) := by
    refine (summable_prod_of_nonneg fun q => ?_).mpr ⟨fun j => (h2 j).summable, ?_⟩
    · simp only [Function.uncurry, Pi.zero_apply]; positivity
    · have e : (fun j : ℕ => ∑' x : Md, Function.uncurry (fun (j : ℕ) (x : Md) => (z * Real.exp (-t * En x))^(j+1)/((j:ℝ)+1)) (j, x)) =
        fun j : ℕ => z^(j+1)/((j:ℝ)+1) * Th (((j:ℝ)+1)*t)^3 := funext fun j => (h2 j).tsum_eq
      rw [e]
      refine Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (pow_nonneg (Th_nonneg _) _)) (fun j => ?_)
        (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hz.le hz1)).mul_right (Th t^3))
      refine mul_le_mul (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j]))
        (pow_le_pow_left₀ (Th_nonneg _) (Th_mono ht (by nlinarith [Nat.cast_nonneg (α := ℝ) j])) _) (pow_nonneg (Th_nonneg _) _) (by positivity)
  unfold SS
  rw [tsum_congr fun x => (h1 x).tsum_eq.symm]
  exact hs.tsum_comm.trans (tsum_congr fun j => (h2 j).tsum_eq)

/-- 非负系数幂级数在 (0,1) 上收敛蕴含系数收敛。 -/
lemma coeffs (a : ℕ → ℕ → ℝ) (ha : ∀ l k, 0 ≤ a l k) (Gl : ℕ → ℝ → ℝ) (G : ℝ → ℝ)
    (h1 : ∀ l z, 0 < z → z < 1 → HasSum (fun k => a l k * z^k) (Gl l z))
    (h2 : ∀ z, 0 < z → z < 1 → Tendsto (fun l => Gl l z) atTop (𝓝 (G z))) :
    ∃ c : ℕ → ℝ, (∀ k, 0 ≤ c k) ∧ (∀ k, Tendsto (fun l => a l k) atTop (𝓝 (c k))) ∧
      ∀ z, 0 < z → z < 1 → HasSum (fun k => c k * z^k) (G z) := by
  have hex : ∀ k, ∃ c, Tendsto (fun l => a l k) atTop (𝓝 c) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      choose! c hc using ih
      refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε => ?_)
      have hB : ∀ᶠ l in atTop, Gl l (1/2) < G (1/2) + 1 :=
        (h2 (1/2) (by norm_num) (by norm_num)).eventually (gt_mem_nhds (by linarith))
      have hG0 : 0 ≤ G (1/2) := ge_of_tendsto' (h2 (1/2) (by norm_num) (by norm_num)) fun l =>
        (h1 l (1/2) (by norm_num) (by norm_num)).nonneg fun k => mul_nonneg (ha l k) (by positivity)
      let K := 2^(k+1) * (G (1/2) + 1)
      have hK : 0 < K := by positivity
      let z := min (1/2) (ε/(8*K))
      have hz : 0 < z := by positivity
      have hz2 : z ≤ 1/2 := min_le_left _ _
      have hzK : K * z ≤ ε/8 := by
        have : z ≤ ε/(8*K) := min_le_right _ _
        calc K * z ≤ K * (ε/(8*K)) := by gcongr
          _ = _ := by field_simp
      have hF : Tendsto (fun l => (Gl l z - ∑ j ∈ Finset.range k, a l j * z^j) / z^k) atTop
          (𝓝 ((G z - ∑ j ∈ Finset.range k, c j * z^j) / z^k)) :=
        ((h2 z hz (by linarith)).sub (tendsto_finsetSum _ fun j hj => (hc j (Finset.mem_range.mp hj)).mul_const _)).div_const _
      have hFe := (Metric.tendsto_atTop.mp hF (ε/8) (by positivity))
      obtain ⟨N1, hN1⟩ := hFe
      obtain ⟨N2, hN2⟩ := eventually_atTop.mp hB
      have hclose : ∀ l, N2 ≤ l → |a l k - (Gl l z - ∑ j ∈ Finset.range k, a l j * z^j) / z^k| ≤ ε/8 := by
        intro l hl
        have hs := h1 l z hz (by linarith)
        have hs2 := h1 l (1/2) (by norm_num) (by norm_num)
        have e := hs.summable.sum_add_tsum_nat_add (k+1)
        rw [hs.tsum_eq, Finset.sum_range_succ] at e
        have t0 : 0 ≤ ∑' j, a l (j+(k+1)) * z^(j+(k+1)) := tsum_nonneg fun j => mul_nonneg (ha _ _) (by positivity)
        have t1 : ∑' j, a l (j+(k+1)) * z^(j+(k+1)) ≤ (2*z)^(k+1) * Gl l (1/2) := by
          have hs3 := (summable_nat_add_iff (k+1)).mpr hs2.summable
          calc _ ≤ ∑' j, (2*z)^(k+1) * (a l (j+(k+1)) * (1/2)^(j+(k+1))) := by
                refine ((summable_nat_add_iff (k+1)).mpr hs.summable).tsum_le_tsum (fun j => ?_) (hs3.mul_left _)
                have h3 : (2*z)^(j+(k+1)) ≤ (2*z)^(k+1) :=
                  pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)
                have h4 : z^(j+(k+1)) = (2*z)^(j+(k+1)) * (1/2)^(j+(k+1)) := by rw [← mul_pow]; congr 1; ring
                rw [h4, mul_left_comm]
                exact mul_le_mul_of_nonneg_right h3 (mul_nonneg (ha _ _) (by positivity))
            _ = (2*z)^(k+1) * ∑' j, (a l (j+(k+1)) * (1/2)^(j+(k+1))) := tsum_mul_left
            _ ≤ _ := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have e2 := hs2.summable.sum_add_tsum_nat_add (k+1)
                rw [hs2.tsum_eq] at e2
                have : 0 ≤ ∑ i ∈ Finset.range (k+1), a l i * (1/2:ℝ)^i :=
                  Finset.sum_nonneg fun i _ => mul_nonneg (ha _ _) (by positivity)
                linarith
        have e3 : a l k - (Gl l z - ∑ j ∈ Finset.range k, a l j * z^j) / z^k =
            -((∑' j, a l (j+(k+1)) * z^(j+(k+1))) / z^k) := by
          rw [← e]; field_simp; ring
        rw [e3, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
        refine t1.trans ?_
        have h5 : Gl l (1/2) ≤ G (1/2) + 1 := (hN2 l hl).le
        calc (2*z)^(k+1) * Gl l (1/2) ≤ (2*z)^(k+1) * (G (1/2) + 1) := by gcongr
          _ = K * z * z^k := by simp only [K]; rw [mul_pow]; ring
          _ ≤ _ := by gcongr
      refine ⟨max N1 N2, fun n hn => ?_⟩
      have b1 := hclose n (le_of_max_le_right hn)
      have b2 := hclose (max N1 N2) (le_max_right _ _)
      have b3 := hN1 n (le_of_max_le_left hn)
      have b4 := hN1 (max N1 N2) (le_max_left _ _)
      rw [Real.dist_eq] at b3 b4 ⊢
      rw [abs_lt] at *
      rw [abs_le] at b1 b2
      constructor <;> linarith
  choose c hc using hex
  have hc0 : ∀ k, 0 ≤ c k := fun k => ge_of_tendsto' (hc k) fun l => ha l k
  refine ⟨c, hc0, hc, fun z hz hz1 => ?_⟩
  let r := (1+z)/2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by simp only [r]; linarith
  have hzr : z < r := by simp only [r]; linarith
  have hB : ∀ᶠ l in atTop, Gl l r < G r + 1 := (h2 r hr0 hr1).eventually (gt_mem_nhds (by linarith))
  have hbd : ∀ᶠ l in atTop, ∀ k, a l k * z^k ≤ (G r + 1) * (z/r)^k := by
    filter_upwards [hB] with l hl k
    have h3 : a l k * r^k ≤ Gl l r := le_hasSum (h1 l r hr0 hr1) k fun j _ => mul_nonneg (ha _ _) (by positivity)
    calc a l k * z^k = a l k * r^k * (z/r)^k := by rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hr0.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (h3.trans hl.le) (by positivity)
  have hsb : Summable fun k : ℕ => (G r + 1) * (z/r)^k :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hr0).mpr hzr)).mul_left _
  have hlim := tendsto_tsum_of_dominated_convergence hsb (fun k => (hc k).mul_const (z^k)) (by
    filter_upwards [hbd] with l hl k
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha _ _) (by positivity))]
    exact hl k)
  have hsum : Summable fun k => c k * z^k := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hc0 k) (by positivity)) (fun k => ?_) hsb
    exact le_of_tendsto ((hc k).mul_const _) (hbd.mono fun l hl => hl k)
  have h5 := hlim.congr fun l => (h1 l z hz hz1).tsum_eq
  rw [tendsto_nhds_unique (h2 z hz hz1) h5]
  exact hsum.hasSum

end FDD
end

section
namespace FDD
open Matrix Filter Topology

section one
variable (L : ℕ) [NeZero L]

/-- 不变 p 子集的归一化权重。 -/
noncomputable def Fb (t : ℝ) (p : ℕ) : ℝ := Real.exp (-3*((L^3:ℕ):ℝ)*t/2) * FSM.totf (FSM.tau L) (t/2)
  (fun σ => (((Finset.univ.powersetCard p).filter (fun A : Finset (FSM.Tor L) => A.image σ = A)).card:ℝ))

lemma cardT : Fintype.card (FSM.Tor L) = L^3 := by simp [FSM.Tor, ZMod.card]

lemma tau_swap (e : FSM.Tor L × Fin 3) : ∃ a b, FSM.tau L e = Equiv.swap a b := ⟨_, _, rfl⟩

lemma Fb_eq (t : ℝ) (p : ℕ) : Fb L t p = (1/(p.factorial:ℝ)) * ∑ ρ : Equiv.Perm (Fin p),
      ∑ y ∈ Finset.univ.filter (fun y : Fin p → FSM.Tor L => Function.Injective y), hk (GA p (FSM.tau L)) t y (y ∘ ρ) := by
  rw [← bg_fix]
  unfold Fb
  congr 3
  rw [Fintype.card_prod, cardT, Fintype.card_fin]; push_cast; ring

/-- 单粒子玻尔兹曼因子。 -/
lemma factors (hL : 3 ≤ L) (β : ℝ) (hβ : 0 ≤ β) : ∃ x : FSM.Tor L → ℝ, (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1) ∧
    (∀ j : ℕ, ∑ i, x i^(j+1) = th L (((j:ℝ)+1)*β)^3) ∧
    ∀ p : ℕ, (1/(p.factorial:ℝ)) * ∑ ρ : Equiv.Perm (Fin p), ∑ y : Fin p → FSM.Tor L,
      hk (GB p (FSM.tau L)) β y (y ∘ ρ) = hh x p := by
  obtain ⟨U, lam, h1, h2, hl, h3, h4⟩ := spec (G1 (FSM.tau L)) (gen_transpose _ (g1_inv _ (tau_swap L)))
    (gen_psd _ (g1_inv _ (tau_swap L)))
  refine ⟨fun i => Real.exp (-β * lam i), fun i => (Real.exp_pos _).le, fun i => Real.exp_le_one_iff.mpr ?_, ?_, ?_⟩
  · have := mul_nonneg hβ (hl i); linarith
  · intro j
    rw [← G1_trace L hL, h4, trace_mul_comm, ← mul_assoc, h2, one_mul, trace_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  · intro p
    simp only [PB_eq, h4 β, Function.comp]
    rw [twist_trace U _ h2, ← mul_assoc, one_div_mul_cancel (by positivity), one_mul]

lemma diff_zero (t : ℝ) (ρ : Equiv.Perm (Fin 0)) (y : Fin 0 → FSM.Tor L) :
    hk (GA 0 (FSM.tau L)) t y (y ∘ ρ) = hk (GB 0 (FSM.tau L)) t y (y ∘ ρ) := by
  have h1 := hk_row (GA 0 (FSM.tau L)) (gen_row _) t y
  have h2 := hk_row (GB 0 (FSM.tau L)) (gen_row _) t y
  rw [Fintype.sum_unique] at h1 h2
  have h3 := Subsingleton.elim (y ∘ ρ) (@default (Fin 0 → FSM.Tor L) Unique.instInhabited)
  rw [h3]
  exact h1.trans h2.symm

lemma diff_le (hL : 3 ≤ L) {β : ℝ} (hβ : 0 ≤ β) {p : ℕ} (hp : 1 ≤ p) (x : FSM.Tor L → ℝ)
    (hx : (1/(p.factorial:ℝ)) * ∑ ρ : Equiv.Perm (Fin p), ∑ y : Fin p → FSM.Tor L,
      hk (GB p (FSM.tau L)) β y (y ∘ ρ) = hh x p) :
    |Fb L β p - hh x p| ≤ (th L (β/2)^3)^p * ((β * ((p:ℝ)^p * (6*p^2*(2*p+2))) + p^2) / (L:ℝ)^3) := by
  have hL0 : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hV : (Fintype.card (FSM.Tor L):ℝ) = (L:ℝ)^3 := by rw [cardT]; push_cast; ring
  have hc : 0 < Fintype.card (FSM.Tor L) := by rw [cardT]; positivity
  let κ := (th L (β/2)/L)^3
  have hκ : ∀ s, β/2 ≤ s → ∀ a b, hk (G1 (FSM.tau L)) s a b ≤ κ := fun s hs a b =>
    (G1_le L hL (by linarith) a b).trans (pow_le_pow_left₀
      (div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hL0.le) (div_le_div_of_nonneg_right (th_mono L hs) hL0.le) _)
  have hκp : κ^p * ((L:ℝ)^3)^p = (th L (β/2)^3)^p := by
    rw [← mul_pow]; congr 1; simp only [κ]; rw [div_pow]; field_simp
  have hρ : ∀ ρ : Equiv.Perm (Fin p),
      |∑ y ∈ Finset.univ.filter (fun y : Fin p → FSM.Tor L => Function.Injective y), hk (GA p (FSM.tau L)) β y (y ∘ ρ) -
        ∑ y : Fin p → FSM.Tor L, hk (GB p (FSM.tau L)) β y (y ∘ ρ)| ≤
      (th L (β/2)^3)^p * ((β * ((p:ℝ)^p * (6*p^2*(2*p+2))) + p^2) / (L:ℝ)^3) := by
    intro ρ
    have a1 := cmp_inj (FSM.tau L) (tau_swap L) hc hp hβ (fun s hs => hκ s hs.1) ρ
    have a2 := noninj_B (FSM.tau L) hc hβ (hκ β (by linarith)) ρ
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin p → FSM.Tor L => Function.Injective y)
      (fun y => hk (GB p (FSM.tau L)) β y (y ∘ ρ)), ← sub_sub, ← Finset.sum_sub_distrib]
    refine (abs_sub _ _).trans ((add_le_add a1 a2).trans (le_of_eq ?_))
    have hI : (Fintype.card (FSM.Tor L × Fin 3):ℝ) = (L:ℝ)^3*3 := by
      rw [Fintype.card_prod, Nat.cast_mul, hV]; simp
    rw [hI, hV, ← hκp]
    unfold Dt
    rw [mul_pow]
    field_simp
    ring
  rw [Fb_eq, ← hx, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < 1/(p.factorial:ℝ))]
  have := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul Finset.univ _ _ fun ρ _ => hρ ρ)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at this
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact this

end one

/-- 固定粒子数权重的极限与其生成函数。 -/
theorem fixed_lim (β : ℕ → ℝ) (t : ℝ) (hβ : ∀ l, 0 < β l) (ht : 0 < t)
    (hlim : Tendsto (fun l : ℕ => β l/((l:ℝ)+3)^2) atTop (𝓝 t)) :
    ∃ c : ℕ → ℝ, (∀ k, 0 ≤ c k) ∧ (∀ k, Tendsto (fun l => Fb (l+3) (β l) k) atTop (𝓝 (c k))) ∧
      ∀ z, 0 < z → z < 1 → HasSum (fun k => c k * z^k) (Real.exp (SS t z)) := by
  choose x hx0 hx1 hx2 hx3 using fun l : ℕ => factors (l+3) (by omega) (β l) (hβ l).le
  have hth : ∀ j : ℕ, Tendsto (fun l : ℕ => th (l+3) (((j:ℝ)+1)*β l)) atTop (𝓝 (Th (((j:ℝ)+1)*t))) := by
    intro j
    refine th_lim _ _ (by positivity) ?_
    refine (hlim.const_mul ((j:ℝ)+1)).congr fun l => ?_
    rw [mul_div_assoc]
  have hG : ∀ z, 0 < z → z < 1 → Tendsto (fun l => ∏ i, (1 - z * x l i)⁻¹) atTop (𝓝 (Real.exp (SS t z))) := by
    intro z hz hz1
    simp only [fun l => log_gen (x l) (hx0 l) (hx1 l) hz hz1, hx2]
    refine (Real.continuous_exp.tendsto _).comp ?_
    rw [SS_eq ht hz hz1]
    have hB : ∀ᶠ l in atTop, th (l+3) (β l) < Th t + 1 := by
      have := hth 0
      simp only [Nat.cast_zero, zero_add, one_mul] at this
      exact this.eventually (gt_mem_nhds (by linarith))
    refine tendsto_tsum_of_dominated_convergence (bound := fun j : ℕ => z^(j+1) * (Th t + 1)^3)
      (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hz.le hz1)).mul_right _)
      (fun j => ((hth j).pow 3).const_mul _) ?_
    filter_upwards [hB] with l hl j
    have h0 : 0 ≤ th (l+3) (((j:ℝ)+1)*β l) := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg h0 _))]
    refine mul_le_mul (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])) (pow_le_pow_left₀ h0 ?_ _)
      (pow_nonneg h0 _) (by positivity)
    refine (th_mono (l+3) ?_).trans hl.le
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (hβ l).le
    linarith
  obtain ⟨c, hc0, hc1, hc2⟩ := coeffs (fun l k => hh (x l) k) (fun l k => hh_nonneg _ (hx0 l) k)
    (fun l z => ∏ i, (1 - z * x l i)⁻¹) (fun z => Real.exp (SS t z))
    (fun l z hz hz1 => hh_gen (x l) (hx0 l) z hz.le fun i => by nlinarith [hx0 l i, hx1 l i]) hG
  refine ⟨c, hc0, fun k => ?_, hc2⟩
  have hd : Tendsto (fun l => Fb (l+3) (β l) k - hh (x l) k) atTop (𝓝 0) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine tendsto_const_nhds.congr fun l => ?_
      rw [← hx3 l 0, Fb_eq]
      have : (Finset.univ.filter fun y : Fin 0 → FSM.Tor (l+3) => Function.Injective y) = Finset.univ :=
        Finset.filter_true_of_mem fun y _ => Function.injective_of_subsingleton y
      simp only [this, diff_zero, sub_self]
    · have hR : Tendsto (fun l : ℕ => (l:ℝ)+3) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have hinv : Tendsto (fun l : ℕ => ((l:ℝ)+3)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hR
      have hT : Tendsto (fun l : ℕ => th (l+3) (β l/2)) atTop (𝓝 (Th (t/2))) := by
        refine th_lim _ _ (by positivity) ((hlim.div_const 2).congr fun l => ?_)
        ring
      let K := (k:ℝ)^k * (6*k^2*(2*k+2))
      have hlim2 : Tendsto (fun l : ℕ => (th (l+3) (β l/2)^3)^k * ((β l/((l:ℝ)+3)^2 * K) * ((l:ℝ)+3)⁻¹ + k^2 * (((l:ℝ)+3)⁻¹)^3))
          atTop (𝓝 ((Th (t/2)^3)^k * ((t*K)*0 + k^2 * 0^3))) :=
        ((hT.pow 3).pow k).mul (((hlim.mul_const K).mul hinv).add ((hinv.pow 3).const_mul _))
      have e0 : (Th (t/2)^3)^k * ((t*K)*0 + (k:ℝ)^2 * 0^3) = 0 := by ring
      rw [e0] at hlim2
      refine squeeze_zero_norm (fun l => ?_) hlim2
      rw [Real.norm_eq_abs]
      refine (diff_le (l+3) (by omega) (hβ l).le hk (x l) (hx3 l k)).trans (le_of_eq ?_)
      have hp : (0:ℝ) < (l:ℝ)+3 := by positivity
      simp only [K]
      push_cast
      field_simp
  have := hd.add (hc1 k)
  simpa using this

end FDD
end

section
namespace FDD
open Filter Topology Conjectures.EdgePublic.FerroThermalTraceUniformBound

lemma bg_bridge (l : ℕ) (t : ℝ) (p : ℕ) : FerroSpinGap.bg l t (FerroSpinGap.fix p) = Fb (l+3) t p := by
  unfold FerroSpinGap.bg Fb FerroSpinGap.tot FSM.totf
  congr 1

noncomputable def Zf (L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  Real.exp (-3*((L^3:ℕ):ℝ)*t/2) * FSM.totf (FSM.tau L) (t/2) (FSM.f0 L)

lemma Z_bridge (l : ℕ) (t : ℝ) : ferroZ l t = Zf (l+3) t := by
  unfold ferroZ ferroBg
    Zf ferroTot FSM.totf
  congr 1
  refine tsum_congr fun n => ?_
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  exact FSM.f0_wt (l+3) _ _

section comb
variable {X : Type} [Fintype X] [DecidableEq X]

def fx (p : ℕ) (σ : Equiv.Perm X) : ℝ :=
  (((Finset.univ.powersetCard p).filter (fun A : Finset X => A.image σ = A)).card:ℝ)

lemma col_eq (σ : Equiv.Perm X) : ∑ u : X → Bool, (if u ∘ σ = u then (1:ℝ) else 0) =
    ∑ p ∈ Finset.range (Fintype.card X+1), fx p σ := by
  classical
  have h1 : ∑ u : X → Bool, (if u ∘ σ = u then (1:ℝ) else 0) = ∑ A : Finset X, if A.image σ = A then (1:ℝ) else 0 := by
    let e : (X → Bool) ≃ Finset X :=
      ⟨fun u => Finset.univ.filter fun x => u x = true, fun A x => decide (x ∈ A), fun u => by funext x; simp,
        fun A => by ext x; simp⟩
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · ext x
      simp only [e, Equiv.coe_fn_mk, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, rfl⟩; rw [← hy]; exact congrFun h y
      · intro hx
        refine ⟨σ.symm x, ?_, by simp⟩
        have := congrFun h (σ.symm x)
        simp only [Function.comp, Equiv.apply_symm_apply] at this
        rw [← this, hx]
    · funext x
      have h2 : ∀ x, σ x ∈ e u ↔ x ∈ e u := by
        intro x
        nth_rewrite 1 [← h]
        rw [Finset.mem_image]
        constructor
        · rintro ⟨y, hy, hxy⟩; rwa [← σ.injective hxy]
        · intro hx; exact ⟨x, hx, rfl⟩
      have h3 := h2 x
      simp only [e, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact Bool.eq_iff_iff.mpr h3
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (Fintype.card X+1)) (g := Finset.card)
    (fun A _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ A)))]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold fx
  rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext A
  simp [Finset.mem_powersetCard]

lemma fx_symm (σ : Equiv.Perm X) (p : ℕ) (hp : p ≤ Fintype.card X) : fx p σ = fx (Fintype.card X - p) σ := by
  unfold fx
  congr 1
  have hinv : ∀ A : Finset X, A.image σ = A → (Aᶜ).image σ = Aᶜ := by
    intro A h
    have : (Aᶜ).image σ = (A.image σ)ᶜ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_compl, not_exists, not_and]
      constructor
      · rintro ⟨y, hy, rfl⟩ z hz h; exact hy (σ.injective h ▸ hz)
      · intro hx; exact ⟨σ.symm x, fun hc => hx _ hc (by simp), by simp⟩
    rw [this, h]
  refine Finset.card_bij (fun A _ => Aᶜ) ?_ ?_ ?_
  · intro A hA
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hA
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hinv A h2⟩
    rw [Finset.card_compl, (Finset.mem_powersetCard.mp h1).2]
  · intro A _ B _ h; exact compl_injective h
  · intro B hB
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hB
    refine ⟨Bᶜ, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hinv B h2⟩, compl_compl B⟩
    rw [Finset.card_compl, (Finset.mem_powersetCard.mp h1).2]; omega

end comb

lemma parts (a : ℕ → ℝ) (V : ℕ) (hs : ∀ p, p ≤ V → a p = a (V-p)) :
    ∑ p ∈ Finset.range (V+1), a p =
      ∑ p ∈ Finset.range (V/2+1), ((V:ℝ)-2*p+1) * (a p - if p = 0 then 0 else a (p-1)) := by
  have h1 : ∀ M : ℕ, ∑ p ∈ Finset.range (M+1), ((V:ℝ)-2*p+1) * (a p - if p = 0 then 0 else a (p-1)) =
      ((V:ℝ)-2*M+1) * a M + 2 * ∑ p ∈ Finset.range M, a p := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun p => a p) M]
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      push_cast; ring
  rw [h1]
  set M := V/2 with hM
  have hMV : M ≤ V := Nat.div_le_self _ _
  have h2 : ∑ p ∈ Finset.range (V+1), a p = ∑ p ∈ Finset.range (M+1), a p + ∑ j ∈ Finset.range (V-M), a j := by
    rw [show V+1 = (M+1) + (V-M) by omega, Finset.sum_range_add, ← Finset.sum_range_reflect (fun j => a j) (V-M)]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    rw [hs (M+1+j) (by omega)]
    congr 1; omega
  rw [h2, Finset.sum_range_succ]
  rcases Nat.even_or_odd' V with ⟨m, hm | hm⟩
  · have e1 : M = m := by omega
    have e2 : V - M = M := by omega
    have e3 : (V:ℝ) = 2*M := by rw [hm, e1]; push_cast; ring
    rw [e2, e3]; ring
  · have e1 : M = m := by omega
    have e2 : V - M = M+1 := by omega
    have e3 : (V:ℝ) = 2*M+1 := by rw [hm, e1]; push_cast; ring
    rw [e2, e3, Finset.sum_range_succ]; ring

/-- 总权重按自旋扇区分解。 -/
lemma Z_sector (l : ℕ) (t : ℝ) : Zf (l+3) t =
    ∑ p ∈ Finset.range ((l+3)^3/2+1), ((((l+3)^3:ℕ):ℝ)-2*p+1) * FerroSpinGap.W l t p := by
  have hc := cardT (l+3)
  have h1 : Zf (l+3) t = ∑ p ∈ Finset.range ((l+3)^3+1), Fb (l+3) t p := by
    unfold Zf Fb
    rw [← Finset.mul_sum, ← FSM.tot_sum]
    congr 2
    funext σ
    rw [← hc]
    exact col_eq σ
  rw [h1, parts _ ((l+3)^3) fun p hp => ?_]
  · refine Finset.sum_congr rfl fun p _ => ?_
    unfold FerroSpinGap.W
    rw [bg_bridge, bg_bridge]
  · unfold Fb
    congr 2
    funext σ
    have := fx_symm σ p (by rw [hc]; exact hp)
    rw [hc] at this
    exact this

lemma W_nonneg (l p : ℕ) (hp : 2*p ≤ (l+3)^3) (t : ℝ) : 0 ≤ FerroSpinGap.W l t p := by
  rw [FerroSpinGap.W_eq_sum_kEval l p hp]
  exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

lemma mult_pos (V p : ℕ) (hp : 2*p ≤ V) : (0:ℝ) < (V:ℝ)-2*p+1 := by
  have : (2:ℝ)*p ≤ V := by exact_mod_cast hp
  linarith

lemma W_le_Z (l p : ℕ) (hp : 2*p ≤ (l+3)^3) (t : ℝ) :
    ((((l+3)^3:ℕ):ℝ)-2*p+1) * FerroSpinGap.W l t p ≤ Zf (l+3) t := by
  rw [Z_sector]
  refine Finset.single_le_sum (f := fun p : ℕ => ((((l+3)^3:ℕ):ℝ)-2*p+1) * FerroSpinGap.W l t p) (fun q hq => ?_)
    (Finset.mem_range.mpr (by omega))
  have hq := Finset.mem_range.mp hq
  exact mul_nonneg (mult_pos _ _ (by omega)).le (W_nonneg l q (by omega) t)

lemma W_decay (l p : ℕ) (hp : 2*p ≤ (l+3)^3) {t : ℝ} (ht : 0 ≤ t) :
    FerroSpinGap.W l t p ≤ Real.exp (-(t/2) * FerroSpinGap.E₀ l p) * FerroSpinGap.W l (t/2) p := by
  rw [FerroSpinGap.W_eq_sum_kEval l p hp, FerroSpinGap.W_eq_sum_kEval l p hp, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have := mul_le_mul_of_nonneg_left (FerroSpinGap.E₀_le_kEval (FerroSpinGap.kDim_pos hp) i) (by linarith : 0 ≤ t/2)
  linarith

/-- 一致指数尾界。 -/
theorem tail (β : ℕ → ℝ) (t : ℝ) (hβ : ∀ l, 0 < β l) (ht : 0 < t)
    (hlim : Tendsto (fun l : ℕ => β l/((l:ℝ)+3)^2) atTop (𝓝 t)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ l in atTop, ∀ p : ℕ, 2*p ≤ (l+3)^3 →
      ((((l+3)^3:ℕ):ℝ)-2*p+1) * FerroSpinGap.W l (β l) p ≤ ((((l+3)^3:ℕ):ℝ)+1) * (K * Real.exp (-t*p)) := by
  obtain ⟨C, hC, hE⟩ := FerroSpinGap.exists_lower_bound_const
  let c := ferroC
  have hc : 0 < c := ferroC_pos
  refine ⟨Real.exp (c * (t/4)^(-(3:ℝ)/2)), Real.exp_pos _, ?_⟩
  have hR : Tendsto (fun l : ℕ => (l:ℝ)+3) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have e1 : ∀ᶠ l in atTop, t/2 < β l/((l:ℝ)+3)^2 := hlim.eventually (lt_mem_nhds (by linarith))
  have e2 : ∀ᶠ l : ℕ in atTop, C * ((l:ℝ)+3)^(-(4:ℝ)/13) < 1/2 := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 4/13)).comp hR).const_mul C
    rw [mul_zero] at h
    have h2 := h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
    filter_upwards [h2] with l hl
    rw [neg_div]; exact hl
  have e3 : ∀ᶠ l : ℕ in atTop, Real.pi^2*t < β l * (1 - Real.cos (2*Real.pi/((l:ℝ)+3))) := by
    have h := hlim.mul (cos_lim (2*Real.pi))
    have h1 : Real.pi^2*t < t * ((2*Real.pi)^2/2) := by
      have := mul_pos (pow_pos Real.pi_pos 2) ht
      nlinarith
    filter_upwards [h.eventually (lt_mem_nhds h1)] with l hl
    have hp : (0:ℝ) < (l:ℝ)+3 := by positivity
    calc _ < _ := hl
      _ = _ := by field_simp
  have e4 : ∀ᶠ l : ℕ in atTop, 4/t ≤ (l:ℝ)+3 := hR.eventually_ge_atTop _
  filter_upwards [e1, e2, e3, e4] with l h1 h2 h3 h4 p hp
  have hR0 : (0:ℝ) < (l:ℝ)+3 := by positivity
  have hR3 : (3:ℝ) ≤ (l:ℝ)+3 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  rw [lt_div_iff₀ (by positivity)] at h1
  have hb : t/4*((l:ℝ)+3)^2 ≤ β l/2 := by linarith
  have hb1 : 1 ≤ β l/2 := by
    rw [div_le_iff₀ ht] at h4
    nlinarith
  have hZ : Zf (l+3) (β l/2) ≤ ((((l+3)^3:ℕ):ℝ)+1) * Real.exp (c * (t/4)^(-(3:ℝ)/2)) := by
    rw [← Z_bridge]
    refine (ferroZ_le_uniform_bound l hb1).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    have h5 : (β l/2)^(-(3:ℝ)/2) ≤ (t/4*((l:ℝ)+3)^2)^(-(3:ℝ)/2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hb (by norm_num)
    rw [Real.mul_rpow (by positivity) (by positivity)] at h5
    have h6 : (((l:ℝ)+3)^2)^(-(3:ℝ)/2) = (((l:ℝ)+3)^3)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le, ← Real.rpow_natCast, ← Real.rpow_neg hR0.le]
      congr 1; norm_num
    rw [h6] at h5
    have h7 : (ferroV l : ℝ) = ((l:ℝ)+3)^3 := by
      unfold ferroV; push_cast; ring
    rw [h7]
    calc _ ≤ ((l:ℝ)+3)^3 * ((t/4)^(-(3:ℝ)/2) * (((l:ℝ)+3)^3)⁻¹) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by field_simp
  have hdec : Real.exp (-(β l/2) * FerroSpinGap.E₀ l p) ≤ Real.exp (-t*p) := by
    refine Real.exp_le_exp.mpr ?_
    rcases Nat.eq_zero_or_pos p with rfl | hp1
    · obtain ⟨i, hi⟩ := FerroSpinGap.exists_kEval_eq_E₀ (FerroSpinGap.kDim_pos hp)
      have := mul_nonneg (by linarith [hβ l] : 0 ≤ β l/2) (hi ▸ FerroSpinGap.kEval_nonneg l 0 i)
      push_cast; linarith
    · have h5 := hE l p hp1 hp
      have hV : (0:ℝ) < (((l+3)^3:ℕ):ℝ) := by positivity
      have hpV : (p:ℝ)/(((l+3)^3:ℕ):ℝ) ≤ 1/2 := by
        rw [div_le_iff₀ hV]
        have : (2:ℝ)*p ≤ (((l+3)^3:ℕ):ℝ) := by exact_mod_cast hp
        linarith
      have hg : 0 ≤ FerroSpinGap.gap l := by unfold FerroSpinGap.gap; linarith [Real.cos_le_one (2*Real.pi/FerroSpinGap.R l)]
      have hpp : (0:ℝ) < p := by exact_mod_cast hp1
      have h6 : 1/2 * FerroSpinGap.gap l * p * (1/2) ≤ FerroSpinGap.E₀ l p := by
        refine le_trans ?_ h5
        have a1 : (1:ℝ)/2 ≤ 1 - C * FerroSpinGap.R l^(-(4:ℝ)/13) := by
          have : FerroSpinGap.R l = (l:ℝ)+3 := rfl
          rw [this]; linarith
        have a2 : (1:ℝ)/2 ≤ 1 - (p:ℝ)/FerroSpinGap.V l := by
          have : (FerroSpinGap.V l:ℝ) = (((l+3)^3:ℕ):ℝ) := rfl
          rw [this]; linarith
        gcongr
      have h7 : Real.pi^2*t < β l * FerroSpinGap.gap l := h3
      have h8 := mul_le_mul_of_nonneg_left h6 (by linarith [hβ l] : 0 ≤ β l/2)
      have h9 : Real.pi^2*t*p ≤ β l * FerroSpinGap.gap l * p := mul_le_mul_of_nonneg_right h7.le hpp.le
      have h10 : (9:ℝ) ≤ Real.pi^2 := by nlinarith [Real.pi_gt_three]
      have h11 : 9*(t*p) ≤ Real.pi^2*(t*p) := mul_le_mul_of_nonneg_right h10 (by positivity)
      have h12 : 0 < t*p := by positivity
      linarith
  have hm := mult_pos _ _ hp
  have hW := W_nonneg l p hp (β l/2)
  calc _ ≤ ((((l+3)^3:ℕ):ℝ)-2*p+1) * (Real.exp (-(β l/2) * FerroSpinGap.E₀ l p) * FerroSpinGap.W l (β l/2) p) :=
        mul_le_mul_of_nonneg_left (W_decay l p hp (hβ l).le) hm.le
    _ ≤ ((((l+3)^3:ℕ):ℝ)-2*p+1) * (Real.exp (-t*p) * FerroSpinGap.W l (β l/2) p) := by gcongr
    _ = Real.exp (-t*p) * (((((l+3)^3:ℕ):ℝ)-2*p+1) * FerroSpinGap.W l (β l/2) p) := by ring
    _ ≤ Real.exp (-t*p) * (((((l+3)^3:ℕ):ℝ)+1) * Real.exp (c * (t/4)^(-(3:ℝ)/2))) := by
        exact mul_le_mul_of_nonneg_left ((W_le_Z l p hp _).trans hZ) (Real.exp_pos _).le
    _ = _ := by ring

end FDD
end

section
namespace FDD
open Filter Topology Conjectures.EdgePublic.FerroThermalTraceUniformBound

lemma elt1 {x : ℝ} (h : x < 0) : Real.exp x < 1 := by
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr h

/-- 去掉零模的对数和。 -/
noncomputable def S0 (t z : ℝ) : ℝ := ∑' x : Md, if x = 0 then 0 else -Real.log (1 - z * Real.exp (-t * En x))

lemma En_zero : En 0 = 0 := by simp [En]

lemma En_ge (x : Md) (hx : x ≠ 0) : 1 ≤ En x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have h1 : (1:ℝ) ≤ (x i:ℝ)^2 := by
    have : (1:ℤ) ≤ (x i)^2 := by
      have : 0 < (x i)^2 := by have : x i ≠ 0 := hi
                               positivity
      omega
    exact_mod_cast this
  have h2 : (x i:ℝ)^2 ≤ ∑ i, (x i:ℝ)^2 := Finset.single_le_sum (f := fun i => (x i:ℝ)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h3 := Real.pi_gt_three
  unfold En
  nlinarith

lemma neglog_le {t : ℝ} (ht : 0 < t) (x : Md) (hx : x ≠ 0) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ -Real.log (1 - z * Real.exp (-t * En x)) ∧
    -Real.log (1 - z * Real.exp (-t * En x)) ≤ (1 - Real.exp (-t))⁻¹ * Real.exp (-t * En x) := by
  have h1 : Real.exp (-t * En x) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by nlinarith [En_ge x hx])
  have h2 : Real.exp (-t) < 1 := elt1 (by linarith)
  have h3 := Real.exp_pos (-t * En x)
  set e := Real.exp (-t * En x)
  have h4 : z * e ≤ e := by nlinarith
  have h5 : 0 ≤ z * e := by positivity
  have h6 : 0 < 1 - z * e := by linarith
  constructor
  · have := Real.log_nonpos h6.le (by linarith); linarith
  · have h7 := Real.one_sub_inv_le_log_of_pos h6
    have h8 : (1 - z*e)⁻¹ - 1 = z*e * (1 - z*e)⁻¹ := by field_simp; ring
    have h9 : (1 - z*e)⁻¹ ≤ (1 - Real.exp (-t))⁻¹ := inv_anti₀ (by linarith) (by linarith)
    calc _ ≤ z*e * (1 - z*e)⁻¹ := by linarith
      _ ≤ e * (1 - Real.exp (-t))⁻¹ := mul_le_mul h4 h9 (by positivity) h3.le
      _ = _ := by ring

lemma S0_summable {t : ℝ} (ht : 0 < t) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Summable fun x : Md => if x = 0 then 0 else -Real.log (1 - z * Real.exp (-t * En x)) := by
  have h2 : Real.exp (-t) < 1 := elt1 (by linarith)
  refine Summable.of_nonneg_of_le (fun x => ?_) (fun x => ?_) ((En_sum ht).summable.mul_left (1 - Real.exp (-t))⁻¹)
  · split_ifs with h
    · exact le_rfl
    · exact (neglog_le ht x h hz hz1).1
  · split_ifs with h
    · have : 0 < 1 - Real.exp (-t) := by linarith
      positivity
    · exact (neglog_le ht x h hz hz1).2

lemma SS_split {t : ℝ} (ht : 0 < t) {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    (1 - z) * Real.exp (SS t z) = Real.exp (S0 t z) := by
  have h1 := S0_summable ht hz.le hz1.le
  have h2 : HasSum (fun x : Md => if x = 0 then -Real.log (1-z) else 0) (-Real.log (1-z)) := hasSum_ite_eq 0 _
  have h3 := h2.add h1.hasSum
  have e : (fun x : Md => (if x = 0 then -Real.log (1-z) else 0) + if x = 0 then 0 else -Real.log (1 - z * Real.exp (-t * En x))) =
      fun x : Md => -Real.log (1 - z * Real.exp (-t * En x)) := by
    funext x
    split_ifs with h
    · rw [h, En_zero, mul_zero, Real.exp_zero, mul_one]; ring
    · rw [zero_add]
  rw [e] at h3
  unfold SS
  rw [h3.tsum_eq, Real.exp_add, Real.exp_neg, Real.exp_log (by linarith), ← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
  rfl

lemma S0_lim {t : ℝ} (ht : 0 < t) : Tendsto (fun z => S0 t z) (𝓝[<] 1) (𝓝 (S0 t 1)) := by
  have hev : ∀ᶠ z : ℝ in 𝓝[<] 1, 0 < z ∧ z < 1 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with z hz using hz
  refine tendsto_tsum_of_dominated_convergence ((En_sum ht).summable.mul_left (1 - Real.exp (-t))⁻¹) (fun x => ?_) ?_
  · by_cases h : x = 0
    · simp only [h, ite_true]; exact tendsto_const_nhds
    · simp only [h, ite_false]
      have h1 : Real.exp (-t * En x) < 1 := elt1 (by nlinarith [En_ge x h])
      have : ContinuousAt (fun z : ℝ => -Real.log (1 - z * Real.exp (-t * En x))) 1 := by
        refine ContinuousAt.neg (ContinuousAt.log (by fun_prop) ?_)
        rw [one_mul]; linarith
      exact this.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [hev] with z hz x
    split_ifs with h
    · rw [norm_zero]
      have h2 : Real.exp (-t) < 1 := elt1 (by linarith)
      have : 0 < 1 - Real.exp (-t) := by linarith
      positivity
    · have := neglog_le ht x h hz.1.le hz.2.le
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2

/-- 主定理的抽象形式。 -/
theorem deficit (β : ℕ → ℝ) (t : ℝ) (hβ : ∀ l, 0 < β l) (ht : 0 < t)
    (hlim : Tendsto (fun l : ℕ => β l/((l:ℝ)+3)^2) atTop (𝓝 t)) :
    ∃ p : ℕ → ℝ, (∀ k, 0 ≤ p k) ∧ HasSum p 1 ∧
      (∀ z, 0 < z → z < 1 → (∑' k, p k * z^k) = Real.exp (S0 t z - S0 t 1)) ∧
      Tendsto (fun l => ∑' k : ℕ, |(if 2*k ≤ (l+3)^3 then
        ((((l+3)^3:ℕ):ℝ)-2*k+1) * FerroSpinGap.W l (β l) k / Zf (l+3) (β l) else 0) - p k|) atTop (𝓝 0) := by
  obtain ⟨c, hc0, hc1, hc2⟩ := fixed_lim β t hβ ht hlim
  obtain ⟨K, hK, hT⟩ := tail β t hβ ht hlim
  let w : ℕ → ℝ := fun k => c k - if k = 0 then 0 else c (k-1)
  let g : ℕ → ℕ → ℝ := fun l k => if 2*k ≤ (l+3)^3 then
    ((((l+3)^3:ℕ):ℝ)-2*k+1) * FerroSpinGap.W l (β l) k / ((((l+3)^3:ℕ):ℝ)+1) else 0
  have hVinf : Tendsto (fun l : ℕ => (((l+3)^3:ℕ):ℝ)+1) atTop atTop := by
    refine tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp ?_)
    exact tendsto_atTop_mono (fun l => show l ≤ (l+3)^3 by nlinarith [sq_nonneg l]) tendsto_id
  have hg0 : ∀ l k, 0 ≤ g l k := by
    intro l k
    simp only [g]; split_ifs with h
    · exact div_nonneg (mul_nonneg (mult_pos _ _ h).le (W_nonneg l k h _)) (by positivity)
    · exact le_rfl
  have hgb : ∀ᶠ l in atTop, ∀ k, g l k ≤ K * Real.exp (-t*k) := by
    filter_upwards [hT] with l hl k
    simp only [g]; split_ifs with h
    · rw [div_le_iff₀ (by positivity), mul_comm (K * _)]; exact hl k h
    · positivity
  have hgw : ∀ k, Tendsto (fun l => g l k) atTop (𝓝 (w k)) := by
    intro k
    have hW : Tendsto (fun l => FerroSpinGap.W l (β l) k) atTop (𝓝 (w k)) := by
      unfold FerroSpinGap.W
      simp only [bg_bridge, w]
      by_cases h : k = 0
      · simp only [h, ite_true]; exact (hc1 0).sub_const 0
      · simp only [h, ite_false]; exact (hc1 k).sub (hc1 (k-1))
    have h1 : Tendsto (fun l : ℕ => 1 - 2*(k:ℝ)/((((l+3)^3:ℕ):ℝ)+1)) atTop (𝓝 (1-0)) :=
      tendsto_const_nhds.sub (hVinf.const_div_atTop _)
    have h2 := h1.mul hW
    rw [sub_zero, one_mul] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (2*k)] with l hl
    have : 2*k ≤ (l+3)^3 := by nlinarith [sq_nonneg l]
    simp only [g, this, ite_true]
    have hp : (0:ℝ) < (((l+3)^3:ℕ):ℝ)+1 := by positivity
    field_simp; ring
  have hsb : Summable fun k : ℕ => K * Real.exp (-t*k) := by
    refine Summable.mul_left _ ?_
    have := Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos ht)
    exact this.congr fun k => by congr 1; ring
  have hw0 : ∀ k, 0 ≤ w k := fun k => ge_of_tendsto' (hgw k) fun l => hg0 l k
  have hwb : ∀ k, w k ≤ K * Real.exp (-t*k) := fun k => le_of_tendsto (hgw k) (hgb.mono fun l hl => hl k)
  have hws : Summable w := Summable.of_nonneg_of_le hw0 hwb hsb
  let S := ∑' k, w k
  -- 生成函数
  have hgen : ∀ z, 0 < z → z < 1 → ∑' k, w k * z^k = Real.exp (S0 t z) := by
    intro z hz hz1
    have h1 := hc2 z hz hz1
    have h2 : HasSum (fun k : ℕ => (if k = 0 then 0 else c (k-1)) * z^k) (z * Real.exp (SS t z)) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.range_one, Finset.sum_singleton, ite_true, zero_mul, sub_zero, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ite_false, Nat.add_sub_cancel]
      convert h1.mul_left z using 2 with k
      ring
    have h3 := h1.sub h2
    rw [← SS_split ht hz hz1, sub_mul, one_mul, ← h3.tsum_eq]
    exact tsum_congr fun k => by simp only [w]; ring
  have hS : S = Real.exp (S0 t 1) := by
    have h1 : Tendsto (fun z : ℝ => ∑' k, w k * z^k) (𝓝[<] 1) (𝓝 (∑' k, w k * 1^k)) := by
      refine tendsto_tsum_of_dominated_convergence hws (fun k => ?_) ?_
      · have : Continuous fun z : ℝ => w k * z^k := by fun_prop
        exact (this.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with z hz k
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 k) (pow_nonneg hz.1.le _))]
        exact mul_le_of_le_one_right (hw0 k) (pow_le_one₀ hz.1.le hz.2.le)
    simp only [one_pow, mul_one] at h1
    have h2 : Tendsto (fun z : ℝ => ∑' k, w k * z^k) (𝓝[<] 1) (𝓝 (Real.exp (S0 t 1))) := by
      refine ((Real.continuous_exp.tendsto _).comp (S0_lim ht)).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with z hz
      exact (hgen z hz.1 hz.2).symm
    exact tendsto_nhds_unique h1 h2
  have hSpos : 0 < S := hS ▸ Real.exp_pos _
  have hZ : ∀ l, ∑' k, g l k = Zf (l+3) (β l) / ((((l+3)^3:ℕ):ℝ)+1) := by
    intro l
    rw [tsum_eq_sum (s := Finset.range ((l+3)^3/2+1)) fun k hk => ?_, Z_sector, Finset.sum_div]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_range.mp hk
      simp only [g]; rw [ite_eq_left (by omega)]
    · have : ¬ 2*k ≤ (l+3)^3 := fun h => hk (Finset.mem_range.mpr (by omega))
      simp only [g]; rw [ite_eq_right this]
  have hZlim : Tendsto (fun l => Zf (l+3) (β l) / ((((l+3)^3:ℕ):ℝ)+1)) atTop (𝓝 S) := by
    simp only [← hZ]
    refine tendsto_tsum_of_dominated_convergence hsb hgw ?_
    filter_upwards [hgb] with l hl k
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 l k)]; exact hl k
  have hZ1 : ∀ l, 1 ≤ Zf (l+3) (β l) / ((((l+3)^3:ℕ):ℝ)+1) := by
    intro l
    rw [le_div_iff₀ (by positivity), one_mul, ← Z_bridge]
    exact ferroZ_ge_ground_mult l (hβ l).le
  refine ⟨fun k => w k / S, fun k => div_nonneg (hw0 k) hSpos.le, ?_, ?_, ?_⟩
  · have := hws.hasSum.div_const S
    rwa [div_self hSpos.ne'] at this
  · intro z hz hz1
    rw [Real.exp_sub, ← hS, ← hgen z hz hz1, ← tsum_div_const]
    exact tsum_congr fun k => by ring
  · have hq : ∀ l k, (if 2*k ≤ (l+3)^3 then
        ((((l+3)^3:ℕ):ℝ)-2*k+1) * FerroSpinGap.W l (β l) k / Zf (l+3) (β l) else 0) =
        g l k / (Zf (l+3) (β l) / ((((l+3)^3:ℕ):ℝ)+1)) := by
      intro l k
      simp only [g]; split_ifs with h
      · have hp : (0:ℝ) < (((l+3)^3:ℕ):ℝ)+1 := by positivity
        have hz := lt_of_lt_of_le one_pos (hZ1 l)
        have hz2 : Zf (l+3) (β l) ≠ 0 := fun h => by rw [h, zero_div] at hz; exact lt_irrefl _ hz
        field_simp
      · rw [zero_div]
    simp only [hq]
    have hz0 : (0:ℝ) = ∑' _k : ℕ, (0:ℝ) := tsum_zero.symm
    rw [hz0]
    refine tendsto_tsum_of_dominated_convergence (bound := fun k : ℕ => K * Real.exp (-t*k) + w k / S)
      (hsb.add (hws.div_const S)) (fun k => ?_) ?_
    · have h1 := ((hgw k).div hZlim hSpos.ne').sub_const (w k / S)
      rw [sub_self] at h1
      simpa using h1.abs
    · filter_upwards [hgb] with l hl k
      rw [Real.norm_eq_abs, abs_abs]
      refine (abs_sub _ _).trans (add_le_add ?_ (le_of_eq (abs_of_nonneg (div_nonneg (hw0 k) hSpos.le))))
      rw [abs_of_nonneg (div_nonneg (hg0 l k) (zero_le_one.trans (hZ1 l)))]
      exact (div_le_self (hg0 l k) (hZ1 l)).trans (hl k)

lemma S0_diff {t : ℝ} (ht : 0 < t) {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    S0 t z - S0 t 1 = ∑' x : Md, if x = 0 then 0 else
      Real.log ((1-Real.exp (-t*En x))/(1-z*Real.exp (-t*En x))) := by
  unfold S0
  rw [← (S0_summable ht hz.le hz1.le).tsum_sub (S0_summable ht zero_le_one le_rfl)]
  refine tsum_congr fun x => ?_
  split_ifs with h
  · simp
  · have h1 : Real.exp (-t * En x) < 1 := elt1 (by nlinarith [En_ge x h])
    have h2 := Real.exp_pos (-t * En x)
    rw [Real.log_div (by linarith) (by nlinarith), one_mul]; ring

end FDD
end

theorem Conjectures.EdgePublic.FerroDiffusiveSpinDeficit : (by
  classical
  exact (let X := fun l : ℕ => Fin 3 → ZMod (l+3)
let E := fun l : ℕ => X l × Fin 3
let V := fun l : ℕ => (l+3)^3
let tip := fun {l : ℕ} (e : E l) => fun i : Fin 3 => e.1 i + if i=e.2 then 1 else 0
let net := fun {l n : ℕ} (e : Fin n → E l) =>
 (List.finRange n).foldl (fun (a : Equiv.Perm (X l)) i => a.trans (Equiv.swap (e i).1 (tip (e i)))) 1
let len := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l+1)).filter (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0
let wt := fun {l : ℕ} (h : ℝ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (2*Real.cosh (h*(len σ x:ℝ)/2))^((1:ℝ)/len σ x)
let tot := fun (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 ∑' n : ℕ, (β/2)^n/(n.factorial:ℝ)*(∑ e : Fin n → E l, f (net e))
let av := fun (l : ℕ) (β h : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 tot l β (fun σ => wt h σ*f σ)/tot l β (wt h)

let R := fun l : ℕ => (l:ℝ)+3
let gap := fun l => 1-Real.cos (2*Real.pi/R l)
let bg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-3*(V l:ℝ)*t/2)*tot l t f
let Z := fun l t => bg l t (wt 0)

let fix := fun {l : ℕ} (p : ℕ) (σ : Equiv.Perm (X l)) =>
 (((Finset.univ.powersetCard p).filter (fun A : Finset (X l) => A.image σ = A)).card:ℝ)
let W := fun l t p => bg l t (fix p)-(if p = 0 then 0 else bg l t (fix (p-1)))
let pr := fun l t p => ((V l:ℝ)-2*p+1)*W l t p/Z l t

let modes := Fin 3 → ℤ
let energy := fun x : modes => 2*Real.pi^2*(∑ i, (x i:ℝ)^2)
let ht := fun (t : ℝ) (j : ℕ) => ∑' k : modes, Real.exp (-t*j*energy k)
∀ (β : ℕ → ℝ) (t : ℝ), (∀ l, 0 < β l) → 0 < t →
 Filter.Tendsto (fun l => β l/R l^2) Filter.atTop (nhds t) →

∃ p : ℕ → ℝ, (∀ k, 0 ≤ p k) ∧ HasSum p 1 ∧
 (∀ z : ℝ, 0 < z → z < 1 →
 (∑' k : ℕ, p k*z^k) = Real.exp (∑' x : modes, if x = 0 then 0 else
  Real.log ((1-Real.exp (-t*energy x))/(1-z*Real.exp (-t*energy x))))) ∧
 Filter.Tendsto (fun l => ∑' k : ℕ, |(if 2*k ≤ V l then pr l (β l) k else 0)-p k|)
  Filter.atTop (nhds 0))) := by
  classical
  intro X E V tip net len wt tot av R gap bg Z fix W pr modes energy ht β t hβ ht0 hlim
  obtain ⟨p, hp0, hp1, hp2, hp3⟩ := FDD.deficit β t hβ ht0 hlim
  have hZ : ∀ l, Z l (β l) = FDD.Zf (l+3) (β l) := by
    intro l
    have hw : ∀ σ : Equiv.Perm (X l), wt 0 σ = FSM.f0 (l+3) σ := fun σ => FSM.f0_wt (l+3) σ _
    simp only [Z, bg, tot, FDD.Zf, FSM.totf, hw]
    rfl
  have hbg : ∀ l q, bg l (β l) (fix q) = FerroSpinGap.bg l (β l) (FerroSpinGap.fix q) := by
    intro l q
    simp only [bg, tot, FerroSpinGap.bg, FerroSpinGap.tot]
    congr!
  have hW : ∀ l q, W l (β l) q = FerroSpinGap.W l (β l) q := by
    intro l q
    simp only [W, FerroSpinGap.W, hbg]
  refine ⟨p, hp0, hp1, fun z hz hz1 => ?_, ?_⟩
  · rw [hp2 z hz hz1, FDD.S0_diff ht0 hz hz1]
    congr 1
  · refine hp3.congr fun l => tsum_congr fun k => ?_
    simp only [pr, hZ, hW]
    rfl
