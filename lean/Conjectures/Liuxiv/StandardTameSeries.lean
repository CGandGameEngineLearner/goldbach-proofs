import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

noncomputable section
namespace Liuxiv.StandardTameSeries
open PowerSeries

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {e d : ℕ}

def base (he : e ≠ 0) : PowerSeries R →+* PowerSeries S :=
  (expand e he).toRingHom.comp (PowerSeries.map (algebraMap R S))

private theorem coeff_base_mul_C_X_pow (he : e ≠ 0) (g : PowerSeries R) (s : S)
    (i : Fin e) (k : ℕ) :
    coeff k (base he g * (C s * X ^ i.val)) =
      if k % e = i.val then algebraMap R S (coeff (k / e) g) * s else 0 := by
  have h1 : base he g * (C s * X ^ i.val) = (base he g * C s) * X ^ i.val := by ring
  rw [h1, coeff_mul_X_pow']
  by_cases hki : i.val ≤ k
  · simp only [hki, ↓reduceIte]
    rw [coeff_mul_C]
    change coeff (k - i.val) (expand e he (PowerSeries.map (algebraMap R S) g)) * s = _
    by_cases hmod : k % e = i.val
    · simp only [hmod, ↓reduceIte]
      have hsub : k - i.val = e * (k / e) := by
        have hdiv := Nat.div_add_mod k e
        omega
      rw [hsub, coeff_expand_mul]
      simp only [coeff_map]
    · simp only [hmod, ↓reduceIte]
      have hndvd : ¬ e ∣ (k - i.val) := by
        intro ⟨m, hm⟩
        apply hmod
        have hk : k = e * m + i.val := by omega
        rw [hk, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      rw [coeff_expand_of_not_dvd (h := hndvd), zero_mul]
  · simp only [hki, ↓reduceIte]
    have hmod : k % e ≠ i.val := by
      have hlt : k < e := lt_of_lt_of_le (Nat.lt_of_not_ge hki) (le_of_lt i.isLt)
      rw [Nat.mod_eq_of_lt hlt]
      omega
    simp only [hmod, ↓reduceIte]

theorem coordinates (he : e ≠ 0) (b : Module.Basis (Fin d) R S) :
    letI : Algebra (PowerSeries R) (PowerSeries S) := (base (R := R) (S := S) he).toAlgebra
    ∃ B : Module.Basis (Fin e × Fin d) (PowerSeries R) (PowerSeries S),
      (∀ i j, B (i,j) = C (b j) * X ^ i.val) ∧
      ∀ f i j n, coeff n (B.repr f (i,j)) = b.repr (coeff (e*n+i.val) f) j := by
  let _ : Algebra (PowerSeries R) (PowerSeries S) := (base (R := R) (S := S) he).toAlgebra
  have hepos : 0 < e := Nat.pos_of_ne_zero he
  let φ : (Fin e × Fin d →₀ PowerSeries R) →ₗ[PowerSeries R] PowerSeries S :=
    Finsupp.linearCombination (PowerSeries R) fun p : Fin e × Fin d => C (b p.2) * X ^ p.1.val
  let ψFun : PowerSeries S → (Fin e × Fin d → PowerSeries R) := fun f p =>
    PowerSeries.mk fun n => b.repr (coeff (e * n + p.1.val) f) p.2
  let ψ : PowerSeries S →ₗ[PowerSeries R] (Fin e × Fin d →₀ PowerSeries R) :=
    { toFun := fun f => Finsupp.equivFunOnFinite.symm (ψFun f)
      map_add' := fun f₁ f₂ => by
        ext ⟨i, j⟩ n
        change coeff n (ψFun (f₁ + f₂) (i, j)) = coeff n (ψFun f₁ (i, j) + ψFun f₂ (i, j))
        simp only [ψFun, coeff_mk, map_add, Finsupp.coe_add, Pi.add_apply]
      map_smul' := fun g f => by
        ext ⟨i, j⟩ n
        change coeff n (ψFun (g • f) (i, j)) = coeff n (g * ψFun f (i, j))
        simp only [ψFun, coeff_mk]
        change b.repr (coeff (e * n + i.val) (base he g * f)) j =
          coeff n (g * PowerSeries.mk fun m => b.repr (coeff (e * m + i.val) f) j)
        rw [coeff_mul, coeff_mul, map_sum]
        have hsum_j : (∑ x ∈ Finset.antidiagonal (e * n + i.val),
            b.repr (coeff x.1 (base he g) * coeff x.2 f)) j =
            ∑ x ∈ Finset.antidiagonal (e * n + i.val),
              b.repr (coeff x.1 (base he g) * coeff x.2 f) j := by
          rw [← Finsupp.lapply_apply (R := R) j, map_sum]
          rfl
        rw [hsum_j]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a c => b.repr (coeff a (base he g) * coeff c f) j)]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a c => coeff a g * coeff c (PowerSeries.mk fun m => b.repr (coeff (e * m + i.val) f) j))]
        have hterm : ∀ m ∈ Finset.range (e * n + i.val + 1),
            b.repr (coeff m (base he g) * coeff (e * n + i.val - m) f) j =
            if e ∣ m then
              coeff (m / e) g * b.repr (coeff (e * (n - m / e) + i.val) f) j
            else 0 := by
          intro m hm
          change b.repr (coeff m (expand e he (PowerSeries.map (algebraMap R S) g)) *
            coeff (e * n + i.val - m) f) j = _
          by_cases hdvd : e ∣ m
          · simp only [hdvd, ↓reduceIte]
            obtain ⟨q, rfl⟩ := hdvd
            rw [coeff_expand_mul, coeff_map, Nat.mul_div_cancel_left q hepos,
              ← Algebra.smul_def, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
            congr 3
            have hqn : q ≤ n := by
              have hlt := Finset.mem_range.mp hm
              have hi := i.isLt
              by_contra hgt
              have hle : e * (n + 1) ≤ e * q := Nat.mul_le_mul_left e (by omega)
              rw [mul_add, mul_one] at hle
              omega
            rw [Nat.mul_sub, Nat.sub_add_comm (Nat.mul_le_mul_left e hqn)]
          · simp only [hdvd, ↓reduceIte]
            rw [coeff_expand_of_not_dvd (h := hdvd),
              zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
        symm
        refine Finset.sum_bij (fun q _ => e * q) ?_ ?_ ?_ ?_
        · intro q hq
          rw [Finset.mem_filter, Finset.mem_range]
          have hqn : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
          have hmul : e * q ≤ e * n := Nat.mul_le_mul_left e hqn
          exact ⟨by omega, ⟨q, rfl⟩⟩
        · intro q₁ _ q₂ _ h
          exact Nat.eq_of_mul_eq_mul_left hepos h
        · intro m hm
          rw [Finset.mem_filter, Finset.mem_range] at hm
          obtain ⟨q, rfl⟩ := hm.2
          have hqn : q ≤ n := by
            have hi := i.isLt
            by_contra hgt
            have hle : e * (n + 1) ≤ e * q := Nat.mul_le_mul_left e (by omega)
            rw [mul_add, mul_one] at hle
            omega
          exact ⟨q, Finset.mem_range.mpr (Nat.lt_succ_of_le hqn), rfl⟩
        · intro q _
          rw [coeff_mk, Nat.mul_div_cancel_left q hepos] }
  have hψφ : ψ.comp φ = LinearMap.id := by
    apply Finsupp.lhom_ext'
    rintro ⟨i, j⟩
    apply LinearMap.ext
    intro g
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply]
    ext ⟨i', j'⟩ n
    change coeff n (ψFun (φ (Finsupp.single (i, j) g)) (i', j')) =
      coeff n (Finsupp.single (i, j) g (i', j'))
    simp only [ψFun, coeff_mk, φ, Finsupp.linearCombination_single]
    change b.repr (coeff (e * n + i'.val) (base he g * (C (b j) * X ^ i.val))) j' =
      coeff n (Finsupp.single (i, j) g (i', j'))
    rw [coeff_base_mul_C_X_pow he g (b j) i (e * n + i'.val)]
    have hmod : (e * n + i'.val) % e = i'.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i'.isLt]
    have hdiv : (e * n + i'.val) / e = n := by
      rw [Nat.mul_add_div hepos, Nat.div_eq_of_lt i'.isLt, add_zero]
    rw [hmod, hdiv, Finsupp.single_apply]
    by_cases hi : i' = i
    · subst hi
      simp only [↓reduceIte, ← Algebra.smul_def, map_smul, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hj : j = j'
      · subst hj
        simp only [↓reduceIte, mul_one]
      · simp only [hj, ↓reduceIte, mul_zero, Prod.mk.injEq, true_and, map_zero]
    · have hne : i'.val ≠ i.val := fun h => hi (Fin.ext h)
      have hne' : (i, j) ≠ (i', j') := fun h => hi (congrArg Prod.fst h).symm
      simp only [hne, hne', ↓reduceIte, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hφψ : φ.comp ψ = LinearMap.id := by
    apply LinearMap.ext
    intro f
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    ext k
    have hk : k = e * (k / e) + k % e := (Nat.div_add_mod k e).symm
    let i₀ : Fin e := ⟨k % e, Nat.mod_lt k hepos⟩
    have hsum : φ (ψ f) = ∑ p : Fin e × Fin d,
        base he (ψFun f p) * (C (b p.2) * X ^ p.1.val) := by
      change (Finsupp.linearCombination (PowerSeries R) fun p : Fin e × Fin d =>
        C (b p.2) * X ^ p.1.val) (Finsupp.equivFunOnFinite.symm (ψFun f)) = _
      rw [Finsupp.linearCombination_apply,
        Finsupp.sum_fintype (Finsupp.equivFunOnFinite.symm (ψFun f))
          (fun p a => a • (C (b p.2) * X ^ p.1.val)) (fun _ => zero_smul _ _)]
      rfl
    rw [hsum, map_sum]
    have hterm : ∀ p : Fin e × Fin d,
        coeff k (base he (ψFun f p) * (C (b p.2) * X ^ p.1.val)) =
        if p.1 = i₀ then b.repr (coeff k f) p.2 • b p.2 else 0 := by
      rintro ⟨i, j⟩
      rw [coeff_base_mul_C_X_pow he _ (b j) i k]
      by_cases hi : i = i₀
      · subst hi
        simp only [i₀, ↓reduceIte, ψFun, coeff_mk, ← Algebra.smul_def, ← hk]
      · have hne : k % e ≠ i.val := fun h => hi (Fin.ext h.symm)
        simp only [hi, hne, ↓reduceIte]
    rw [Finset.sum_congr rfl fun p _ => hterm p, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact b.sum_repr (coeff k f)
  let B : Module.Basis (Fin e × Fin d) (PowerSeries R) (PowerSeries S) :=
    Module.Basis.ofRepr (LinearEquiv.ofLinearMap ψ φ hψφ hφψ)
  refine ⟨B, fun i j => ?_, fun f i j n => ?_⟩
  · change φ (Finsupp.single (i, j) 1) = C (b j) * X ^ i.val
    simp only [φ, Finsupp.linearCombination_single, one_smul]
  · change coeff n (ψFun f (i, j)) = b.repr (coeff (e * n + i.val) f) j
    simp only [ψFun, coeff_mk]

private theorem algebraMap_injective_of_basis [IsDomain S] (hd : d ≠ 0)
    (b : Module.Basis (Fin d) R S) : Function.Injective (algebraMap R S) := by
  intro r₁ r₂ h
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
  have hsmul : r₁ • b i₀ = r₂ • b i₀ := by
    rw [Algebra.smul_def, Algebra.smul_def, h]
  have h1 := congrArg (fun x => b.repr x i₀) hsmul
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at h1
  exact h1

private theorem base_injective [IsDomain S] (he : e ≠ 0) (hd : d ≠ 0)
    (b : Module.Basis (Fin d) R S) : Function.Injective (base (R := R) (S := S) he) := by
  have hinjRS : Function.Injective (algebraMap R S) := algebraMap_injective_of_basis hd b
  intro f g h
  ext n
  have h1 := congrArg (coeff (e * n)) h
  change coeff (e * n) (expand e he (PowerSeries.map (algebraMap R S) f)) =
    coeff (e * n) (expand e he (PowerSeries.map (algebraMap R S) g)) at h1
  rw [coeff_expand_mul, coeff_expand_mul, coeff_map, coeff_map] at h1
  exact hinjRS h1

private theorem exists_mul_mem_base [IsDomain R] [IsDomain S] (he : e ≠ 0)
    (b : Module.Basis (Fin d) R S) (g : PowerSeries S) (hg : g ≠ 0) :
    ∃ (g' : PowerSeries S) (h : PowerSeries R), h ≠ 0 ∧ g * g' = base he h := by
  classical
  let _ : Algebra (PowerSeries R) (PowerSeries S) := (base (R := R) (S := S) he).toAlgebra
  obtain ⟨B, _, _⟩ := coordinates he b
  have : Module.Finite (PowerSeries R) (PowerSeries S) := Module.Finite.of_basis B
  have hint : IsIntegral (PowerSeries R) g := Algebra.IsIntegral.isIntegral g
  obtain ⟨p, hpMonic, hpEval⟩ := hint
  have hne : ∃ n : ℕ, ∃ q : Polynomial (PowerSeries R),
      q ≠ 0 ∧ Polynomial.aeval g q = 0 ∧ q.natDegree = n :=
    ⟨p.natDegree, p, hpMonic.ne_zero, hpEval, rfl⟩
  let n₀ := Nat.find hne
  obtain ⟨q, hq0, hqeval, hqdeg⟩ := Nat.find_spec hne
  have hcoeff0 : q.coeff 0 ≠ 0 := by
    intro hc0
    have hX : Polynomial.X ∣ q := Polynomial.X_dvd_iff.mpr hc0
    obtain ⟨q₁, hq₁⟩ := hX
    have hq₁0 : q₁ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hq₁
      exact hq0 hq₁
    have hq₁eval : Polynomial.aeval g q₁ = 0 := by
      rw [hq₁, map_mul, Polynomial.aeval_X] at hqeval
      exact (mul_eq_zero.mp hqeval).resolve_left hg
    have hq₁deg : q₁.natDegree < n₀ := by
      rw [show n₀ = q.natDegree from hqdeg.symm, hq₁, Polynomial.natDegree_X_mul hq₁0]
      exact Nat.lt_succ_self _
    exact Nat.find_min hne hq₁deg ⟨q₁, hq₁0, hq₁eval, rfl⟩
  let rPoly : Polynomial (PowerSeries R) := Polynomial.divX q
  have hqsplit : q = Polynomial.C (q.coeff 0) + Polynomial.X * rPoly := by
    rw [add_comm]
    exact (Polynomial.X_mul_divX_add q).symm
  have heval0 : base he (q.coeff 0) + g * Polynomial.aeval g rPoly = 0 := by
    have h := congrArg (Polynomial.aeval g) hqsplit
    rw [hqeval, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at h
    exact h.symm
  refine ⟨-(Polynomial.aeval g rPoly), q.coeff 0, hcoeff0, ?_⟩
  rw [mul_neg]
  exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_right heval0)

theorem galois [IsDomain R] [IsDomain S] (he : e ≠ 0) (hd : d ≠ 0)
    (b : Module.Basis (Fin d) R S) (σ : S ≃ₐ[R] S) (ord : orderOf σ = d)
    (ζ : S) (prim : IsPrimitiveRoot ζ e) (q : ℕ) (act : σ ζ = ζ ^ q) :
    let K := FractionRing (PowerSeries R)
    let L := FractionRing (PowerSeries S)
    let u := algebraMap (PowerSeries R) K
    let v := algebraMap (PowerSeries S) L
    ∃ ι : K →+* L, (∀ f, ι (u f) = v (base he f)) ∧
      letI : Algebra K L := ι.toAlgebra
      Module.finrank K L = e*d ∧ IsGalois K L ∧
      ∃ t F : L ≃ₐ[K] L,
        (∀ f, t (v f) = v (rescale ζ f) ∧ F (v f) = v (PowerSeries.map σ.toRingEquiv.toRingHom f)) ∧
        orderOf t = e ∧ orderOf F = d ∧ F * t * F⁻¹ = t ^ q ∧
        Function.Bijective (fun a : Fin e × Fin d => t ^ a.1.val * F ^ a.2.val) := by
  intro K L u v
  have hbase_inj : Function.Injective (base (R := R) (S := S) he) := base_injective he hd b
  have hu_inj : Function.Injective u := IsFractionRing.injective (PowerSeries R) K
  have hv_inj : Function.Injective v := IsFractionRing.injective (PowerSeries S) L
  have hmap_nzd : ∀ x : nonZeroDivisors (PowerSeries R),
      IsUnit ((v.comp (base he)) x.val) := by
    rintro ⟨x, hx⟩
    rw [isUnit_iff_ne_zero]
    intro h0
    have hx0 : x = 0 := hbase_inj (hv_inj (by rw [map_zero, map_zero]; exact h0))
    exact mem_nonZeroDivisors_iff_ne_zero.mp hx hx0
  let ι : K →+* L := IsLocalization.lift (M := nonZeroDivisors (PowerSeries R)) hmap_nzd
  have hιu : ∀ f, ι (u f) = v (base he f) := fun f => IsLocalization.lift_eq hmap_nzd f
  let _ : Algebra K L := ι.toAlgebra
  have hfinrank : Module.finrank K L = e * d := by
    let _ : Algebra (PowerSeries R) (PowerSeries S) := (base (R := R) (S := S) he).toAlgebra
    obtain ⟨B, _, _⟩ := coordinates he b
    have hli : LinearIndependent K (fun p : Fin e × Fin d => v (B p)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hdenom : ∀ p : Fin e × Fin d, ∃ (a : PowerSeries R) (m : nonZeroDivisors (PowerSeries R)),
          c p * u m.val = u a := fun p => by
        obtain ⟨⟨a, m⟩, hm⟩ := IsLocalization.surj (nonZeroDivisors (PowerSeries R)) (c p)
        exact ⟨a, m, hm⟩
      choose num den hden using hdenom
      let M : PowerSeries R := ∏ p : Fin e × Fin d, (den p).val
      have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ =>
        mem_nonZeroDivisors_iff_ne_zero.mp (den p).property
      let a : Fin e × Fin d → PowerSeries R := fun p =>
        num p * ∏ p' ∈ Finset.univ.erase p, (den p').val
      have hcu : ∀ p, c p * u M = u (a p) := fun p => by
        have hMsplit : M = (den p).val * ∏ p' ∈ Finset.univ.erase p, (den p').val :=
          (Finset.mul_prod_erase Finset.univ (fun p' => (den p').val) (Finset.mem_univ p)).symm
        rw [hMsplit, map_mul, ← mul_assoc, hden p, ← map_mul]
      have hsum0 : ∑ p : Fin e × Fin d, a p • B p = 0 := by
        apply hv_inj
        rw [map_zero, map_sum]
        have h1 : ι (u M) * (∑ p : Fin e × Fin d, c p • v (B p)) = 0 := by
          rw [hc, mul_zero]
        rw [Finset.mul_sum] at h1
        have hterm : ∀ p : Fin e × Fin d,
            v (a p • B p) = ι (u M) * (c p • v (B p)) := fun p => by
          change v (base he (a p) * B p) = ι (u M) * (ι (c p) * v (B p))
          rw [map_mul, ← hιu, ← mul_assoc, ← map_mul, mul_comm (u M), hcu p]
        rw [Finset.sum_congr rfl fun p _ => hterm p]
        exact h1
      have ha0 : ∀ p, a p = 0 := Fintype.linearIndependent_iff.mp B.linearIndependent a hsum0
      intro p
      have h0 : c p * u M = 0 := by rw [hcu p, ha0 p, map_zero]
      have huM0 : u M ≠ 0 := fun h => hM0 (hu_inj (h.trans (map_zero u).symm))
      exact (mul_eq_zero.mp h0).resolve_right huM0
    have hspan : Submodule.span K (Set.range fun p : Fin e × Fin d => v (B p)) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      obtain ⟨⟨f, ⟨g, hg⟩⟩, hzg⟩ := IsLocalization.surj (nonZeroDivisors (PowerSeries S)) z
      have hg0 : g ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hg
      obtain ⟨g', h, hh0, hgg'⟩ := exists_mul_mem_base he b g hg0
      have hz_eq : z = (u h)⁻¹ • v (f * g') := by
        have hvh0 : v (base he h) ≠ 0 := fun h0 =>
          hh0 (hbase_inj (hv_inj (by rw [map_zero, map_zero]; exact h0)))
        have hιh0 : ι (u h) ≠ 0 := by rwa [hιu]
        apply mul_left_cancel₀ hιh0
        change ι (u h) * z = ι (u h) * (ι (u h)⁻¹ * v (f * g'))
        rw [← mul_assoc, map_inv₀, mul_inv_cancel₀ hιh0, one_mul, hιu, ← hgg', map_mul, map_mul]
        calc v g * v g' * z = (z * v g) * v g' := by ring
          _ = v f * v g' := by rw [hzg]
      rw [hz_eq]
      apply Submodule.smul_mem
      have hfg' : f * g' = ∑ p : Fin e × Fin d, (B.repr (f * g') p) • B p :=
        (B.sum_repr (f * g')).symm
      rw [hfg', map_sum]
      apply Submodule.sum_mem
      intro p _
      have hterm : v (B.repr (f * g') p • B p) = u (B.repr (f * g') p) • v (B p) := by
        change v (base he (B.repr (f * g') p) * B p) = ι (u (B.repr (f * g') p)) * v (B p)
        rw [map_mul, hιu]
      rw [hterm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
    let BK : Module.Basis (Fin e × Fin d) K L := Module.Basis.mk hli (le_of_eq hspan.symm)
    rw [Module.finrank_eq_card_basis BK, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (by
    rw [hfinrank]; exact Nat.mul_pos (Nat.pos_of_ne_zero he) (Nat.pos_of_ne_zero hd))
  -- Construct automorphisms t and F on L
  have hζUnit : IsUnit ζ := prim.isUnit he
  obtain ⟨ζu, hζu⟩ := hζUnit
  let tRing : PowerSeries S ≃+* PowerSeries S :=
    { rescale ζ with
      invFun := rescale (↑(ζu⁻¹) : S)
      left_inv := fun f => by
        ext k
        change coeff k (rescale (↑(ζu⁻¹) : S) (rescale ζ f)) = coeff k f
        rw [coeff_rescale, coeff_rescale, ← mul_assoc, ← mul_pow, ← hζu, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_pow, one_mul]
      right_inv := fun f => by
        ext k
        change coeff k (rescale ζ (rescale (↑(ζu⁻¹) : S) f)) = coeff k f
        rw [coeff_rescale, coeff_rescale, ← mul_assoc, ← mul_pow, ← hζu, ← Units.val_mul,
          mul_inv_cancel, Units.val_one, one_pow, one_mul] }
  have htRing_base : ∀ f : PowerSeries R, tRing (base he f) = base he f := fun f => by
    ext k
    change coeff k (rescale ζ (expand e he (PowerSeries.map (algebraMap R S) f))) =
      coeff k (expand e he (PowerSeries.map (algebraMap R S) f))
    rw [coeff_rescale]
    by_cases hdvd : e ∣ k
    · obtain ⟨m, rfl⟩ := hdvd
      rw [pow_mul, prim.pow_eq_one, one_pow, one_mul]
    · rw [coeff_expand_of_not_dvd (h := hdvd), mul_zero]
  let FRing : PowerSeries S ≃+* PowerSeries S :=
    { PowerSeries.map σ.toRingEquiv.toRingHom with
      invFun := PowerSeries.map σ.symm.toRingEquiv.toRingHom
      left_inv := fun f => by
        ext k
        change coeff k (PowerSeries.map σ.symm.toRingEquiv.toRingHom
          (PowerSeries.map σ.toRingEquiv.toRingHom f)) = coeff k f
        simp only [coeff_map, AlgEquiv.coe_toRingEquiv, RingEquiv.toRingHom_eq_coe,
          RingHom.coe_coe, AlgEquiv.symm_apply_apply]
      right_inv := fun f => by
        ext k
        change coeff k (PowerSeries.map σ.toRingEquiv.toRingHom
          (PowerSeries.map σ.symm.toRingEquiv.toRingHom f)) = coeff k f
        simp only [coeff_map, AlgEquiv.coe_toRingEquiv, RingEquiv.toRingHom_eq_coe,
          RingHom.coe_coe, AlgEquiv.apply_symm_apply] }
  have hFRing_base : ∀ f : PowerSeries R, FRing (base he f) = base he f := fun f => by
    ext k
    change coeff k (PowerSeries.map σ.toRingEquiv.toRingHom
      (expand e he (PowerSeries.map (algebraMap R S) f))) =
      coeff k (expand e he (PowerSeries.map (algebraMap R S) f))
    rw [coeff_map]
    by_cases hdvd : e ∣ k
    · obtain ⟨m, rfl⟩ := hdvd
      rw [coeff_expand_mul, coeff_map]
      exact σ.commutes (coeff m f)
    · rw [coeff_expand_of_not_dvd (h := hdvd), map_zero]
  let liftAut (φ : PowerSeries S ≃+* PowerSeries S) (hφ : ∀ f, φ (base he f) = base he f) :
      L ≃ₐ[K] L :=
    let toF : L →+* L := IsLocalization.lift (M := nonZeroDivisors (PowerSeries S))
      (g := v.comp φ.toRingHom) fun ⟨x, hx⟩ => by
        rw [isUnit_iff_ne_zero]
        intro h0
        have hx0 : x = 0 := φ.injective (hv_inj (by rw [map_zero, map_zero]; exact h0))
        exact mem_nonZeroDivisors_iff_ne_zero.mp hx hx0
    let invF : L →+* L := IsLocalization.lift (M := nonZeroDivisors (PowerSeries S))
      (g := v.comp φ.symm.toRingHom) fun ⟨x, hx⟩ => by
        rw [isUnit_iff_ne_zero]
        intro h0
        have hx0 : x = 0 := φ.symm.injective (hv_inj (by rw [map_zero, map_zero]; exact h0))
        exact mem_nonZeroDivisors_iff_ne_zero.mp hx hx0
    have hto : ∀ f, toF (v f) = v (φ f) := fun f => IsLocalization.lift_eq _ f
    have hinv : ∀ f, invF (v f) = v (φ.symm f) := fun f => IsLocalization.lift_eq _ f
    have hleft : Function.LeftInverse invF toF := fun z => by
      have hcomp : invF.comp toF = RingHom.id L := by
        apply IsLocalization.ringHom_ext (nonZeroDivisors (PowerSeries S))
        ext f
        change invF (toF (v f)) = v f
        rw [hto, hinv, φ.symm_apply_apply]
      exact RingHom.congr_fun hcomp z
    have hright : Function.RightInverse invF toF := fun z => by
      have hcomp : toF.comp invF = RingHom.id L := by
        apply IsLocalization.ringHom_ext (nonZeroDivisors (PowerSeries S))
        ext f
        change toF (invF (v f)) = v f
        rw [hinv, hto, φ.apply_symm_apply]
      exact RingHom.congr_fun hcomp z
    { toF with
      invFun := invF
      left_inv := hleft
      right_inv := hright
      commutes' := fun x => by
        have hcomp : toF.comp ι = ι := by
          apply IsLocalization.ringHom_ext (nonZeroDivisors (PowerSeries R))
          ext f
          change toF (ι (u f)) = ι (u f)
          rw [hιu, hto, hφ]
        exact RingHom.congr_fun hcomp x }
  let t : L ≃ₐ[K] L := liftAut tRing htRing_base
  let F : L ≃ₐ[K] L := liftAut FRing hFRing_base
  have ht_v : ∀ f, t (v f) = v (rescale ζ f) := fun f => IsLocalization.lift_eq _ f
  have hF_v : ∀ f, F (v f) = v (PowerSeries.map σ.toRingEquiv.toRingHom f) :=
    fun f => IsLocalization.lift_eq _ f
  have ht_pow_v : ∀ (m : ℕ) (f : PowerSeries S), (t ^ m) (v f) = v (rescale (ζ ^ m) f) := by
    intro m
    induction m with
    | zero =>
      intro f
      simp only [pow_zero, AlgEquiv.one_apply, rescale_one]
      rfl
    | succ m ih =>
      intro f
      rw [pow_succ', AlgEquiv.mul_apply, ih, ht_v]
      congr 1
      ext k
      rw [coeff_rescale, coeff_rescale, coeff_rescale, ← mul_assoc, ← mul_pow, pow_succ']
  have hF_pow_v : ∀ (m : ℕ) (f : PowerSeries S),
      (F ^ m) (v f) = v (PowerSeries.map (σ ^ m).toRingEquiv.toRingHom f) := by
    intro m
    induction m with
    | zero =>
      intro f
      simp only [pow_zero, AlgEquiv.one_apply]
      congr 1
    | succ m ih =>
      intro f
      rw [pow_succ', AlgEquiv.mul_apply, ih, hF_v]
      congr 1
      ext k
      simp only [coeff_map, AlgEquiv.coe_toRingEquiv, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        pow_succ', AlgEquiv.mul_apply]
  have hord_t : orderOf t = e := by
    rw [orderOf_eq_iff (Nat.pos_of_ne_zero he)]
    constructor
    · apply AlgEquiv.ext
      intro z
      have hcomp : (t ^ e).toRingHom = RingHom.id L := by
        apply IsLocalization.ringHom_ext (nonZeroDivisors (PowerSeries S))
        ext f
        change (t ^ e) (v f) = v f
        rw [ht_pow_v, prim.pow_eq_one, rescale_one]
        rfl
      exact RingHom.congr_fun hcomp z
    · intro m hmlt hmpos hm1
      have hX := congrArg (fun g : L ≃ₐ[K] L => g (v X)) hm1
      rw [ht_pow_v, AlgEquiv.one_apply] at hX
      have hX' := hv_inj hX
      have hc1 := congrArg (coeff 1) hX'
      simp only [coeff_rescale, coeff_X, ↓reduceIte, mul_one, pow_one] at hc1
      have hdvd : e ∣ m := prim.dvd_of_pow_eq_one m hc1
      exact Nat.not_lt.mpr (Nat.le_of_dvd hmpos hdvd) hmlt
  have hord_F : orderOf F = d := by
    rw [orderOf_eq_iff (Nat.pos_of_ne_zero hd)]
    constructor
    · apply AlgEquiv.ext
      intro z
      have hcomp : (F ^ d).toRingHom = RingHom.id L := by
        apply IsLocalization.ringHom_ext (nonZeroDivisors (PowerSeries S))
        ext f
        change (F ^ d) (v f) = v f
        rw [hF_pow_v]
        congr 1
        ext k
        simp only [coeff_map, AlgEquiv.coe_toRingEquiv, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← ord, pow_orderOf_eq_one, AlgEquiv.one_apply]
      exact RingHom.congr_fun hcomp z
    · intro m hmlt hmpos hm1
      have hσm : σ ^ m = 1 := by
        ext s
        have hCs := congrArg (fun g : L ≃ₐ[K] L => g (v (C s))) hm1
        rw [hF_pow_v, AlgEquiv.one_apply] at hCs
        have hCs' := hv_inj hCs
        have hc0 := congrArg (coeff 0) hCs'
        simp only [coeff_map, coeff_zero_C, AlgEquiv.coe_toRingEquiv, RingEquiv.toRingHom_eq_coe,
          RingHom.coe_coe] at hc0
        exact hc0
      have hdvd : d ∣ m := by
        rw [← ord]
        exact orderOf_dvd_of_pow_eq_one hσm
      exact Nat.not_lt.mpr (Nat.le_of_dvd hmpos hdvd) hmlt
  have hrel : F * t * F⁻¹ = t ^ q := by
    rw [mul_inv_eq_iff_eq_mul]
    apply AlgEquiv.ext
    intro z
    have hcomp : (F * t).toRingHom = (t ^ q * F).toRingHom := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (PowerSeries S))
      ext f
      change F (t (v f)) = (t ^ q) (F (v f))
      rw [ht_v, hF_v, hF_v, ht_pow_v]
      congr 1
      ext k
      simp only [coeff_map, coeff_rescale, AlgEquiv.coe_toRingEquiv, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, map_mul, map_pow, act, ← pow_mul, mul_comm q k]
    exact RingHom.congr_fun hcomp z
  have hinj_map : Function.Injective (fun a : Fin e × Fin d => t ^ a.1.val * F ^ a.2.val) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    have hX := congrArg (fun g : L ≃ₐ[K] L => g (v X)) h
    simp only [AlgEquiv.mul_apply, hF_pow_v, ht_pow_v] at hX
    have hX' := hv_inj hX
    have hc1 := congrArg (coeff 1) hX'
    simp only [coeff_rescale, coeff_map, coeff_X, ↓reduceIte, map_one, mul_one, pow_one] at hc1
    have hi : i₁ = i₂ := Fin.ext (prim.injOn_pow
      (Finset.mem_coe.mpr (Finset.mem_range.mpr i₁.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr i₂.isLt)) hc1)
    subst hi
    have hF_eq : F ^ j₁.val = F ^ j₂.val := mul_left_cancel h
    have hσ_eq : σ ^ j₁.val = σ ^ j₂.val := by
      ext s
      have hCs := congrArg (fun g : L ≃ₐ[K] L => g (v (C s))) hF_eq
      simp only [hF_pow_v] at hCs
      have hCs' := hv_inj hCs
      have hc0 := congrArg (coeff 0) hCs'
      simp only [coeff_map, coeff_zero_C, AlgEquiv.coe_toRingEquiv, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe] at hc0
      exact hc0
    have hj : j₁ = j₂ := by
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : σ ^ (j₂.val - j₁.val) = 1 := by
          apply mul_left_cancel (a := σ ^ j₁.val)
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one]
          exact hσ_eq.symm
        have hdvd : orderOf σ ∣ (j₂.val - j₁.val) := orderOf_dvd_of_pow_eq_one hpow
        have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
        omega
      · have hpow : σ ^ (j₁.val - j₂.val) = 1 := by
          apply mul_left_cancel (a := σ ^ j₂.val)
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt), mul_one]
          exact hσ_eq
        have hdvd : orderOf σ ∣ (j₁.val - j₂.val) := orderOf_dvd_of_pow_eq_one hpow
        have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hdvd
        omega
    exact Prod.ext rfl hj
  have hcard_le : Fintype.card (L ≃ₐ[K] L) ≤ Module.finrank K L := by
    calc Fintype.card (L ≃ₐ[K] L)
        ≤ Fintype.card (L →ₐ[K] L) :=
          Fintype.card_le_of_injective (fun g : L ≃ₐ[K] L => g.toAlgHom)
            (fun g₁ g₂ h => AlgEquiv.ext fun x => AlgHom.congr_fun h x)
      _ ≤ Module.finrank K L := AlgHom.card_le
  have hcard_ge : e * d ≤ Fintype.card (L ≃ₐ[K] L) := by
    have h := Fintype.card_le_of_injective _ hinj_map
    simpa only [Fintype.card_prod, Fintype.card_fin] using h
  have hcard_eq : Fintype.card (L ≃ₐ[K] L) = Module.finrank K L :=
    le_antisymm hcard_le (hfinrank ▸ hcard_ge)
  have hgal : IsGalois K L :=
    IsGalois.of_card_aut_eq_finrank K L (by rw [Nat.card_eq_fintype_card]; exact hcard_eq)
  have hbij : Function.Bijective (fun a : Fin e × Fin d => t ^ a.1.val * F ^ a.2.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj_map, by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hcard_eq, hfinrank]⟩
  exact ⟨ι, hιu, hfinrank, hgal, t, F, fun f => ⟨ht_v f, hF_v f⟩, hord_t, hord_F, hrel, hbij⟩

end Liuxiv.StandardTameSeries
