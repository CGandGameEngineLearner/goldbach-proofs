import Mathlib
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.PlaceApprox
import Conjectures.Bsd.ClosureShaAvApproxBaseV1.M01PadAndBase

/-!
Port of OAI `ShaFiniteness/Adelic/{Modulus,CRT,Sections}`, `ShaFiniteness/Pad/{Dense,Iso}`
(Galois-equivariant parts) and `ShaFiniteness/Seed/Often`, stated for the platform
definitions `Conjectures.Bsd.ShaAvApproxBaseV1.{adelicCost, Covariant}` and
`Conjectures.Bsd.ShaAvCoarseV1.SAV.Often`.

Strong approximation is supplied by `Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.placeApprox`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Adelic

open Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.RankCircuits
open Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness
open Real Module Filter

/-! ## A finite modulus (Adelic.Modulus) -/

section Modulus

open Divisor

variable (K : Type) [Field K] [NumberField K]
variable (S : Finset Nat.Primes) (n : Nat.Primes → ℕ)

/-- Log integral modulus as a divisor. -/
def modulus : Divisor K :=
  ∑ p ∈ S, n p • (Divisor.arch (log p.val) - prin (p.val : K))

theorem modulus_deg :
    (modulus K S n).deg = ∑ p ∈ S, n p * log p.val := by
  simp only [modulus, deg_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← degree_apply, map_nsmul, degree_apply, deg_sub, deg_arch, deg_prin, sub_zero, nsmul_eq_mul]

theorem modulus_arch (σ : Arch K) :
    modulus K S n (.arch σ) = 0 := by
  simp only [modulus, Divisor.sum_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [nsmul_apply, Divisor.sub_apply, prin_apply]
  change n q • (log (q.val : ℝ) - log ‖σ (q.val : K)‖) = 0
  rw [map_natCast, Complex.norm_natCast, sub_self, smul_zero]

theorem modulus_fin {p : Nat.Primes} (e : FinEmb K p) :
    modulus K S n (.fin ⟨p,e⟩) = if p ∈ S then n p * log p.val else 0 := by
  have hs : modulus K S n (.fin ⟨p,e⟩) =
      ∑ q ∈ S, (if q = p then (n p : ℝ) * log p.val else 0) := by
    simp only [modulus, Divisor.sum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [nsmul_apply, Divisor.sub_apply, prin_apply]
    change n q • ((0 : ℝ) - log ‖e (q.val : K)‖) = _
    rw [map_natCast, zero_sub, nsmul_eq_mul]
    split
    · rename_i hq
      subst q
      rw [cp_norm_p, log_inv, neg_neg]
    · rename_i hn
      rw [cp_norm_nat_unit.mpr, log_one, neg_zero, mul_zero]
      intro hd
      exact hn (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp hd).symm)
  rw [hs, Finset.sum_ite_eq']

end Modulus

/-! ## Approximation in a local extension (Pad.Dense) -/

section Dense

variable {p : Nat.Primes}

/-- Approximation in `K ⊔ padQ e` by elements of `K`. -/
theorem padApprox (K : Amb) (e : Pad p) {z : ℂ} (hz : z ∈ K ⊔ padQ e) {r : ℝ} (hr : 0 < r) :
    ∃ y : K, ‖e (y-z)‖ < r := by
  let F := (padRes K e).fieldRange
  let H : IntermediateField ℚ (Cp p) :=
    F.topologicalClosure.toIntermediateField fun x => by
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ _
  have hKH : K ⊔ padQ e ≤ H.comap (e.toRingHom.toRatAlgHom) := by
    refine sup_le (fun x hx => ?_) (fun x hx => ?_)
    · change e x ∈ closure (F : Set (Cp p))
      exact subset_closure ⟨⟨x,hx⟩, rfl⟩
    · obtain ⟨y,rfl⟩ := AlgHom.mem_fieldRange.mp hx
      change e (e.symm (algebraMap ℚ_[p.val] (Cp p) y)) ∈ closure (F : Set (Cp p))
      rw [e.apply_symm_apply]
      refine (Padic.denseRange_ratCast _).induction_on y
        (isClosed_closure.preimage (continuous_algebraMap ..)) ?_
      intro q
      rw [map_ratCast]
      exact subset_closure (SubfieldClass.ratCast_mem F q)
  obtain ⟨w,⟨y,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp
    (show e z ∈ closure (F : Set (Cp p)) from hKH hz) r hr
  exact ⟨y, by rw [map_sub, ← dist_eq_norm_sub, dist_comm]; exact hy⟩

end Dense

/-! ## Adelic approximation (Adelic.CRT) -/

section CRT

variable {p : Nat.Primes}

abbrev padV (K : Amb) (e : Pad p) : AbsoluteValue K ℝ :=
  padAV (padRes K e)

/-- Select one representative per absolute value. -/
def IsRep (K : Amb) (e : Pad p) : Prop :=
  ∃ v : Set.range (padV K (p := p)), e = Classical.choose v.property

theorem exists_rep (K : Amb) (e : Pad p) :
    ∃ e' : Pad p, IsRep K e' ∧ ∀ z ∈ K, ‖e z‖ = ‖e' z‖ := by
  let v : Set.range (padV K (p := p)) := ⟨_, e, rfl⟩
  refine ⟨_, ⟨v, rfl⟩, fun z hz => ?_⟩
  exact congrArg (fun a : AbsoluteValue K ℝ => a ⟨z,hz⟩) (Classical.choose_spec v.property).symm

theorem IsRep.unique {K : Amb} {e e' : Pad p} (he : IsRep K e) (he' : IsRep K e')
    (h : padV K e = padV K e') : e = e' := by
  obtain ⟨v,rfl⟩ := he
  obtain ⟨w,rfl⟩ := he'
  rw [Classical.choose_spec v.property, Classical.choose_spec w.property] at h
  cases Subtype.ext h
  rfl

theorem crt_abs_fin (K : Amb) (e : Pad p) (z : K) :
    Place.abs (Place.fin ⟨p, padRes K e⟩) z = ‖e (z : ℂ)‖ := rfl

theorem crt_abs_fin' {K : Type} [Field K] (v : FinEmb K p) (z : K) :
    Place.abs (Place.fin ⟨p, v⟩) z = ‖v z‖ := rfl

theorem crt_abs_arch {K : Type} [Field K] (σ : Arch K) (z : K) :
    Place.abs (Place.arch σ) z = ‖σ z‖ := rfl

theorem crt_D_fin (K : Amb) [NumberField K] (S : Finset Nat.Primes)
    (n : Nat.Primes → ℕ) (c : ℝ) (v : FinEmb K p) :
    exp ((Divisor.arch c - modulus K S n : Divisor K) (Place.fin ⟨p, v⟩)) =
      if p ∈ S then (p.val : ℝ)⁻¹ ^ n p else 1 := by
  rw [Divisor.sub_apply, Divisor.arch_fin, modulus_fin]
  split
  · rw [zero_sub, exp_neg, exp_nat_mul, exp_log (Nat.cast_pos.mpr p.property.pos), ← inv_pow]
  · rw [sub_zero, exp_zero]

theorem crt_D_arch (K : Amb) [NumberField K] (S : Finset Nat.Primes)
    (n : Nat.Primes → ℕ) (c : ℝ) (σ : Arch K) :
    (Divisor.arch c - modulus K S n : Divisor K) (Place.arch σ) = c := by
  rw [Divisor.sub_apply, Divisor.arch_arch, modulus_arch, sub_zero]

theorem crt_deg (K : Amb) [NumberField K] (S : Finset Nat.Primes)
    (n : Nat.Primes → ℕ) :
    adelicCost K ≤
      (Divisor.arch (ShaAvApproxBaseV1.adelicCost K + ∑ p ∈ S, n p * log p.val) -
        modulus K S n).deg := by
  rw [Divisor.deg_sub, Divisor.deg_arch, modulus_deg, add_sub_cancel_right]
  exact le_of_eq rfl

theorem adelic_target (K : Amb) [NumberField K] (S : Finset Nat.Primes)
    (n : Nat.Primes → ℕ) (f : ∀ p : Nat.Primes, Pad p → ℂ)
    (hf : ∀ p ∈ S, ∀ e, IsRep K e → f p e ∈ K ⊔ padQ e) :
    ∃ x : K,
      (∀ p ∈ S, ∀ e : Pad p, IsRep K e →
        ‖e (x - f p e)‖ ≤ (p.val : ℝ)⁻¹ ^ (n p)) ∧
      (∀ p ∉ S, ∀ v : FinEmb K p, ‖v x‖ ≤ 1) ∧
      (∀ σ : Arch K, ‖σ x‖ ≤
        exp (ShaAvApproxBaseV1.adelicCost K + ∑ p ∈ S, n p * log p.val)) := by
  classical
  have exists_y (p : Nat.Primes) (v : AbsoluteValue K ℝ) :
      ∃ y : K, p ∈ S → ∀ e : Pad p, IsRep K e → padV K e = v →
        ‖e (y - f p e)‖ ≤ (p.val : ℝ)⁻¹ ^ (n p) := by
    by_cases hp : p ∈ S
    · by_cases he : ∃ e : Pad p, IsRep K e ∧ padV K e = v
      · obtain ⟨e,her,hev⟩ := he
        obtain ⟨y,hy⟩ := padApprox K e (hf p hp e her)
          (show 0 < (p.val : ℝ)⁻¹ ^ (n p) by
            have ht : 0 < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
            positivity)
        refine ⟨y,fun _ d hdr hdv => ?_⟩
        rw [hdr.unique her (hdv.trans hev.symm)]
        exact hy.le
      · exact ⟨0, fun _ d hdr hdv => (he ⟨d,hdr,hdv⟩).elim⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose y hy using exists_y
  let b : Place K → K := fun
    | .arch _ => 0
    | .fin ⟨p,v⟩ => if p ∈ S then y p (padAV v) else 0
  have hb : ∀ᶠ v in cofinite, b v = 0 := by
    rw [cofinite_place, cofinite_finPlace]
    have hs : ∀ᶠ p in cofinite, p ∉ S := by
      simp [eventually_cofinite]
    filter_upwards [hs] with p hp
    exact fun _ => ite_eq_right hp
  have hb' : ∀ {v w : Place K}, v.abs = w.abs → b v = b w := by
    rintro (σ|⟨p,v⟩) (τ|⟨q,w⟩) h
    · rfl
    · exact (Divisor.arch_fin_ne _ _ h).elim
    · exact (Divisor.arch_fin_ne _ _ h.symm).elim
    · have h' : p = q := FinPlace.prime_eq (v := ⟨p,v⟩) (w := ⟨q,w⟩)
        (by rw [show FinPlace.av ⟨p,v⟩ = FinPlace.av ⟨q,w⟩ from h]; exact fun _ _ => Iff.rfl)
      subst q
      change padAV v = padAV w at h
      simp [b,h]
  obtain ⟨x,-,hx⟩ := placeApprox _ (crt_deg K S n) b hb hb'
  refine ⟨x, fun p hp e he => ?_, fun p hp v => ?_, fun σ => ?_⟩
  · rw [← sub_add_sub_cancel (x : ℂ) (y p (padV K e)) (f p e), map_add]
    refine (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le ?_ (hy p _ hp e he rfl))
    have h1 := hx (.fin ⟨p,padRes K e⟩)
    have hb1 : b (.fin ⟨p,padRes K e⟩) = y p (padV K e) := ite_eq_left hp
    rw [hb1, crt_D_fin, ite_eq_left hp, crt_abs_fin] at h1
    rw [← AddSubgroupClass.coe_sub]
    exact h1
  · have h1 := hx (.fin ⟨p,v⟩)
    have hb1 : b (.fin ⟨p,v⟩) = 0 := ite_eq_right hp
    rw [hb1, crt_D_fin, ite_eq_right hp, crt_abs_fin', sub_zero] at h1
    exact h1
  · have h1 := hx (.arch σ)
    have hb1 : b (.arch σ) = 0 := rfl
    rw [hb1, crt_D_arch, crt_abs_arch, sub_zero] at h1
    exact h1

end CRT

/-! ## Approximation of sections (Adelic.Sections) -/

section Sections

/-- Shrink a spanning family to a basis with given index type. -/
theorem exists_basis_subset'
    {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    (b : Basis ι F V) {s : Set V} (h : Submodule.span F s = ⊤) :
    ∃ c : Basis ι F V, ∀ i, c i ∈ s := by
  let c := Basis.ofSpan h.ge
  refine ⟨c.reindex (c.indexEquiv b), fun i => ?_⟩
  rw [Basis.reindex_apply]
  exact Basis.ofSpan_subset h.ge (Set.mem_range_self _)

/-- Extract a basis of the subspace from a spanning family. -/
theorem subspace_basis_subset {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (D : Submodule F V) [FiniteDimensional F D]
    {s : Set V} (h : Submodule.span F s = D) :
    ∃ b : Basis (Fin (finrank F D)) F D, ∀ i, (b i : V) ∈ s := by
  apply exists_basis_subset' (Module.finBasis F D) (s := D.subtype ⁻¹' s)
  apply Submodule.map_injective_of_injective D.subtype_injective
  rw [Submodule.map_span, Set.image_preimage_eq_of_subset ?_, h, Submodule.map_subtype_top]
  intro x hx
  exact ⟨⟨x,h ▸ Submodule.subset_span hx⟩,rfl⟩

variable {X : Type*}
variable {act : AutC → X → X} {K : Amb} {ι : Type*} [Fintype ι]
variable {D : Submodule ℂ (X → ℂ)}

theorem basis_eval (b : Basis ι ℂ D) (c : ι → ℂ) (x : X) :
    (b.equivFun.symm c).val x = ∑ i, c i * (b i).val x := by
  simp [Basis.equivFun_symm_apply, Finset.sum_apply]

theorem covariant_iff (b : Basis ι ℂ D)
    (hb : ∀ i, ShaAvApproxBaseV1.Covariant act K (b i)) (c : ι → ℂ) :
    ShaAvApproxBaseV1.Covariant act K (b.equivFun.symm c) ↔ ∀ i, c i ∈ K := by
  constructor
  · intro h i
    refine mem_iff_fixed.mpr fun g hg => ?_
    have hvec : (fun i => g.symm (c i)) = c := by
      apply b.equivFun.symm.injective
      ext x
      apply g.injective
      rw [← h g hg, basis_eval, basis_eval]
      simp only [map_sum, map_mul, RingEquiv.apply_symm_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [hb j g hg]
    exact (congrArg g (congrFun hvec.symm i)).trans (g.apply_symm_apply _)
  · intro h g hg x
    rw [basis_eval, basis_eval, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hb i g hg, map_mul, hg _ (h i)]

theorem basis_bound_fin {p : Nat.Primes} (e : Pad p)
    (b : Basis ι ℂ D) (c : ι → ℂ) (x : X)
    {w B C : ℝ} (hw : 0 ≤ w) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hb : ∀ i, ‖e ((b i).val x)‖ * w ≤ B)
    (hc : ∀ i, ‖e (c i)‖ ≤ C) :
    ‖e ((b.equivFun.symm c).val x)‖ * w ≤ C * B := by
  rcases hw.eq_or_lt with h|h
  · rw [← h, mul_zero]
    exact mul_nonneg hC hB
  rw [basis_eval, map_sum, ← le_div_iff₀ h]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i _
  rw [map_mul, norm_mul, le_div_iff₀ h, mul_assoc]
  exact mul_le_mul (hc i) (hb i) (by positivity) hC

theorem basis_bound_arch (e : AutC)
    (b : Basis ι ℂ D) (c : ι → ℂ) (x : X)
    {w B C : ℝ} (hw : 0 ≤ w) (hC : 0 ≤ C)
    (hb : ∀ i, ‖e ((b i).val x)‖ * w ≤ B)
    (hc : ∀ i, ‖e (c i)‖ ≤ C) :
    ‖e ((b.equivFun.symm c).val x)‖ * w ≤ Fintype.card ι * (C * B) := by
  rw [basis_eval, map_sum]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le ..) hw).trans ?_
  rw [Finset.sum_mul, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  rw [map_mul, norm_mul, mul_assoc]
  exact mul_le_mul (hc i) (hb i) (by positivity) hC

/-- Section approximation. Pointwise bounds are available with arbitrary
nonnegative weights `w` and benchmarks `B` (e.g. depending on the world and
on the point). -/
theorem section_target (act : AutC → X → X) (D : Submodule ℂ (X → ℂ))
    [FiniteDimensional ℂ D] (K : Amb) [NumberField K]
    (s : Set (X → ℂ)) (hs : Submodule.span ℂ s = D)
    (hsK : ∀ f ∈ s, ShaAvApproxBaseV1.Covariant act K f)
    (S : Finset Nat.Primes) (n : Nat.Primes → ℕ)
    (t : ∀ p, Pad p → X → ℂ)
    (ht : ∀ p ∈ S, ∀ e, IsRep K e → t p e ∈ D ∧
      ShaAvApproxBaseV1.Covariant act (K ⊔ padQ e) (t p e)) :
    ∃ f ∈ D, ShaAvApproxBaseV1.Covariant act K f ∧
      (∀ p ∈ S, ∀ e : Pad p, IsRep K e → ∀ x {w B : ℝ}, 0 ≤ w → 0 ≤ B →
        (∀ b ∈ s, ‖e (b x)‖ * w ≤ B) →
        ‖e (f x - t p e x)‖ * w ≤ (p.val : ℝ)⁻¹ ^ n p * B) ∧
      (∀ p ∉ S, ∀ e : Pad p, ∀ x {w B : ℝ}, 0 ≤ w → 0 ≤ B →
        (∀ b ∈ s, ‖e (b x)‖ * w ≤ B) → ‖e (f x)‖ * w ≤ B) ∧
      (∀ e : AutC, ∀ x {w B : ℝ}, 0 ≤ w → 0 ≤ B →
        (∀ b ∈ s, ‖e (b x)‖ * w ≤ B) →
        ‖e (f x)‖ * w ≤
          exp (log (finrank ℂ D) +
            (ShaAvApproxBaseV1.adelicCost K + ∑ p ∈ S, n p * log p.val)) * B) := by
  classical
  obtain ⟨b,hb⟩ := subspace_basis_subset D hs
  have hbK := fun i => hsK _ (hb i)
  have hac (p : Nat.Primes) (e : Pad p) :
      ∃ a, p ∈ S → IsRep K e →
        (b.equivFun.symm a).val = t p e ∧ ∀ i, a i ∈ K ⊔ padQ e := by
    by_cases h : p ∈ S ∧ IsRep K e
    · obtain ⟨htD,htK⟩ := ht p h.1 e h.2
      obtain ⟨a,ha⟩ := b.equivFun.symm.surjective ⟨_,htD⟩
      have hae : (b.equivFun.symm a).val = t p e := congrArg Subtype.val ha
      refine ⟨a, fun _ _ => ⟨hae, (covariant_iff b ?_ a).mp (hae.symm ▸ htK)⟩⟩
      exact fun i g hg => hbK i g (fun z hz => hg z (le_sup_left (a := K) hz))
    · exact ⟨0, fun hp he => (h ⟨hp,he⟩).elim⟩
  choose a ha using hac
  choose cK hc hc' hc'' using fun i => adelic_target K S n (fun p e => a p e i)
    (fun p hp e he => (ha p e hp he).2 i)
  let c := fun i => (cK i : ℂ)
  refine ⟨(b.equivFun.symm c).val, (b.equivFun.symm c).property,
    (covariant_iff b hbK c).mpr (fun i => (cK i).property), ?_, ?_, ?_⟩
  · intro p hp e he x w B hw hB h
    have hd : (b.equivFun.symm (c - a p e)).val x =
        (b.equivFun.symm c).val x - t p e x := by
      rw [map_sub, ← (ha p e hp he).1]
      rfl
    rw [← hd]
    exact basis_bound_fin e b _ x hw hB (by positivity) (fun i => h _ (hb i))
      (fun i => hc i p hp e he)
  · intro p hp e x w B hw hB h
    rw [← one_mul B]
    exact basis_bound_fin e b c x hw hB zero_le_one (fun i => h _ (hb i))
      (fun i => hc' i p hp (padRes K e))
  · intro e x w B hw hB h
    rw [exp_add, mul_assoc]
    refine (basis_bound_arch e b c x hw (exp_pos _).le (fun i => h _ (hb i))
      (fun i => hc'' i (e.toRingHom.comp K.val.toRingHom))).trans ?_
    rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (le_exp_log _) (by positivity)

end Sections

/-! ## Isometries of absolute worlds (Pad.Iso) -/

section Iso

variable {p : Nat.Primes}

/-- Transport the absolute value. -/
def PadIso (e d : Pad p) (g : AutC) : Prop :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ∀ z, ‖d (g z)‖ = ‖e z‖

variable {e d : Pad p} {g : AutC} {K : Amb}

theorem PadIso.inv (h : PadIso e d g) : PadIso d e g⁻¹ :=
  fun z => by
    have h' := (h (g⁻¹ z)).symm
    simpa using h'

theorem PadIso.padMap (h : PadIso e d g) (x) :
    g (Conjectures.Bsd.ShaAvCoarseV1.padMap e x) = Conjectures.Bsd.ShaAvCoarseV1.padMap d x := by
  have h2 : Conjectures.Bsd.ShaAvCoarseV1.padMap (g.trans d) =
      Conjectures.Bsd.ShaAvCoarseV1.padMap e := padMap_eq h
  rw [← h2]
  exact g.apply_symm_apply _

theorem PadIso.map_padQ (h : PadIso e d g) :
    (padQ e).map g.toRingHom.toRatAlgHom = padQ d := by
  apply le_antisymm
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,(h.padMap x).symm⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨_, padMap_mem e x, h.padMap x⟩

theorem Fixes.map_eq (hg : Fixes g K) :
    K.map g.toRingHom.toRatAlgHom = K := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    change g x ∈ K
    rwa [hg x hx]
  · exact fun x hx => ⟨x,hx,hg x hx⟩

theorem PadIso.map_local (h : PadIso e d g) (hg : Fixes g K) :
    (K ⊔ padQ e).map g.toRingHom.toRatAlgHom = K ⊔ padQ d := by
  rw [IntermediateField.map_sup, h.map_padQ, Fixes.map_eq hg]

theorem toRep (K : Amb) [NumberField K] (e : Pad p) :
    ∃ d : Pad p, IsRep K d ∧ ∃ g : AutC, Fixes g K ∧ PadIso e d g := by
  obtain ⟨d,hd,h⟩ := exists_rep K e
  exact ⟨d,hd,Pad.absTransport K e d h⟩

end Iso

/-! ## Sampling under embeddings (Seed.Often) -/

section Often

open scoped BigOperators

variable {K L : Amb} [NumberField K] [NumberField L]
  {p : Nat.Primes} {f f' : Pad p → Prop} {r r' : ℝ}

theorem Often.imp (h : Conjectures.Bsd.ShaAvCoarseV1.SAV.Often K r f) (hr : r' ≤ r)
    (hf : ∀ e, f e → f' e) :
    Conjectures.Bsd.ShaAvCoarseV1.SAV.Often K r' f' := by
  obtain ⟨s,hs,h⟩ := h
  exact ⟨s, le_trans (by gcongr) hs, fun e he => hf _ (h e he)⟩

theorem often_cardinal {P : FinEmb K p → Prop} [DecidablePred P] :
    r * finrank ℚ K ≤ (Finset.univ.filter P).card ↔
      r ≤ 𝔼 v, if P v then (1 : ℝ) else 0 := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ,
    show Fintype.card (FinEmb K p) = finrank ℚ K by
      convert NumberField.Embeddings.card K (Cp p),
    le_div_iff₀ (Nat.cast_pos.mpr finrank_pos), ← Finset.sum_filter]
  simp

theorem Often.mono (h : Conjectures.Bsd.ShaAvCoarseV1.SAV.Often K r f) (hKL : K ≤ L) :
    Conjectures.Bsd.ShaAvCoarseV1.SAV.Often L r f := by
  classical
  obtain ⟨s,hs,h⟩ := h
  let g := (IntermediateField.inclusion hKL).toRingHom
  refine ⟨Finset.univ.filter (fun v => v.comp g ∈ s), ?_,
    fun e he => h e (Finset.mem_filter.mp he).2⟩
  rw [often_cardinal]
  have key : r ≤ 𝔼 v : FinEmb K p, if v ∈ s then (1 : ℝ) else 0 :=
    often_cardinal.mp (by simpa using hs)
  refine key.trans (le_of_eq ?_)
  have hE := expect_embeddings_restrict (A := Cp p) g (fun v => if v ∈ s then (1 : ℝ) else 0)
  convert hE.symm

/-- If each e admits many successful translates, many embeddings are successful. -/
theorem often_cover
    (hf : ∀ (e : Pad p) (g : AutC), Fixes g K → f e → f (g.trans e))
    {ι : Type*} [Fintype ι] [Nonempty ι] (g : ι → AutC)
    (h : ∀ e : Pad p, ∃ s : Finset ι, r * Fintype.card ι ≤ s.card ∧
      ∀ i ∈ s, f ((g i).trans e)) :
    Conjectures.Bsd.ShaAvCoarseV1.SAV.Often K r f := by
  classical
  let P (v : FinEmb K p) := ∀ e : Pad p, padRes K e = v → f e
  have hP (e) (he : f e) : P (padRes K e) := by
    intro d hd
    let t := d.trans e.symm
    have ht : Fixes t K :=
      fun x hx => e.symm_apply_eq.mpr (RingHom.congr_fun hd ⟨x,hx⟩)
    rw [show d = t.trans e from RingEquiv.ext fun z => (e.apply_symm_apply (d z)).symm]
    exact hf e t ht he
  refine ⟨Finset.univ.filter P, often_cardinal.mpr ?_,
    fun e he => (Finset.mem_filter.mp he).2 e rfl⟩
  let a (v : FinEmb K p) : ℝ := if P v then 1 else 0
  let F i := K.map (g i).toRingHom.toRatAlgHom
  let L : Amb := ⨆ i, F i
  let j (i : ι) : K →+* L := (IntermediateField.inclusion (le_iSup F i)).toRingHom.comp
    (K.equivMap _).toRingHom
  calc
    r ≤ 𝔼 v : FinEmb L p, 𝔼 i, a (v.comp (j i)) := by
      apply Finset.le_expect Finset.univ_nonempty
      intro v _
      obtain ⟨e,rfl⟩ := padRes_surjective L p v
      obtain ⟨s,hs,h⟩ := h e
      change r ≤ 𝔼 i, if P (padRes K ((g i).trans e)) then (1 : ℝ) else 0
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ, le_div_iff₀ (by positivity),
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact hs.trans (Nat.cast_le.mpr (Finset.card_le_card fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP _ (h i hi)⟩))
    _ = 𝔼 v, a v := by
      rw [Finset.expect_comm]
      have hE : ∀ i, (𝔼 v : FinEmb L p, a (v.comp (j i))) = 𝔼 v : FinEmb K p, a v :=
        fun i => by convert expect_embeddings_restrict (A := Cp p) (j i) a
      simp only [hE]
      exact Fintype.expect_const _

end Often

end Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Adelic
