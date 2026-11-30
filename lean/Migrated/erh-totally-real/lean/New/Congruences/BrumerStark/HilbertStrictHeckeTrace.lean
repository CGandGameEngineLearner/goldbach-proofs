import New.Congruences.BrumerStark.HilbertHeckeCuspOrbit
import New.Congruences.BrumerStark.RibetOldformRecurrence
import New.BrumerStark.HilbertEisensteinSeries
import Lib.ClassField.HeckeL.EulerProduct

/-! # The strict unramified Hecke trace estimate on the actual ordinary cusp form

Equality in the norm estimate forces the vertical neighbour of any maximizer
to be a maximizer. On a diagonal determinant component these neighbours approach
a cusp along a subsequence, which contradicts the positive maximum.
-/

noncomputable section

open New NumberField Matrix New.BrumerStark New.BrumerStark.OrdinaryFamily
open DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient
open scoped Classical

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
  {K : Type*} [NormedField K] {ι : K →+* ℂ} {p k : ℕ} {N : Ideal (𝓞 F)}
  {ψ : Ideal (𝓞 F) → ℂ} {a : Ideal (𝓞 F) → K}
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "G" => GL (Fin 2) (𝔸f F)
local notation "Gℝ" => GL (Fin 2) ℝ

/-- In spherical normalization the trace has norm strictly below q+1. -/
theorem hilbert_stabilized_strict_hecke_trace (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (w : FinPlace F) (hw : ¬w.asIdeal ∣ N) :
    (w.q : ℝ) * ((w.q : ℝ)⁻¹)^((k : ℝ)/2) * ‖ι (a w.asIdeal)‖ < w.q + 1 := by
  let f := hilbertFullGroupValue H hN
  let : Fintype (ResField w) := Fintype.ofFinite _
  obtain ⟨x₀,g₀,hpos,hmax⟩ := hilbertFullGroupValue_exists_max H hN
  let M := ‖f x₀ g₀‖
  let t := ((w.q : ℝ)⁻¹)^((k : ℝ)/2)
  let D : G := diagGL ![1,hilbertPrimeIdele w]
  have ht : 0 < t := Real.rpow_pos_of_pos (inv_pos.mpr (Nat.cast_pos.mpr w.q_pos)) _
  have hq : (w.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr w.q_ne_zero
  obtain ⟨x,u,_,hx⟩ := hilbertFullGroupValue_simultaneous H hN (fun _ : Unit ↦ (1 : G)) x₀ g₀
  let base : G := diagGL ![u,1]
  have hbase : ‖f x base‖ = M := by simpa [f,base,M] using (congrArg norm (hx ())).symm
  by_contra! hbad
  have next (g : G) (h : ‖f x g‖ = M) : ‖f x (g*D)‖ = M := by
    let g' (r : ResField w) := g * hilbertHeckeTranslate w (hilbertResidueLift w r).val
    have he := (hilbertFullGroupValue_hecke H hN w x g).1 hw
    change (w.q : ℂ)⁻¹ * (f x (g*D) + ∑ r, f x (g' r)) = (t : ℂ) * ι (a w.asIdeal) * f x g at he
    have he' := congrArg (fun z : ℂ ↦ ‖(w.q : ℂ) * z‖) he
    simp only [mul_inv_cancel_left₀ hq,norm_mul,Complex.norm_natCast,Complex.norm_of_nonneg ht.le,h] at he'
    have hs : ‖∑ r, f x (g' r)‖ ≤ (w.q : ℝ) * M := by
      calc _ ≤ ∑ r, ‖f x (g' r)‖ := norm_sum_le _ _
           _ ≤ ∑ _ : ResField w, M := Finset.sum_le_sum fun r _ ↦ hmax x (g' r)
           _ = _ := by simp [← Nat.card_eq_fintype_card,card_ResField]
    have hh := (norm_add_le (f x (g*D)) (∑ r, f x (g' r))).trans (add_le_add_right hs _)
    rw [he'] at hh
    exact le_antisymm (hmax x (g*D)) (by nlinarith only [mul_le_mul_of_nonneg_right hbad hpos.le,hh])
  have all (j : ℕ) : ‖f x (base * D^j)‖ = M := by
    induction j with
    | zero => simpa using hbase
    | succ j ih => simpa only [pow_succ,mul_assoc] using next _ ih
  obtain ⟨j,hj⟩ := hilbert_vertical_hecke_ray_small H hN w x u M hpos
  exact (all j).not_lt hj

/-- The strict spherical bound for the original ideal-indexed coefficients of
the nonzero localized ordinary eigensystem at every good prime. -/
theorem hilbert_localized_strict_hecke_trace
    {n : Ideal (𝓞 F)} {hn : n ≠ ⊥} {η χ : RayIdealClass F n hn →* K}
    (H : localizedPoint ι p k η χ a) (w : FinPlace F)
    (hw : ¬ w.asIdeal ∣ n) (hp : w.asIdeal ∉ above F p) :
    (w.q : ℝ) * ((w.q : ℝ)⁻¹)^((k : ℝ)/2) * ‖ι (a w.asIdeal)‖ < w.q + 1 := by
  obtain ⟨L,hL,h,hd,-⟩ := hilbert_localized_adelic_eigenform H
  exact hilbert_stabilized_strict_hecke_trace h hL w (hilbert_stabilized_good_level hd hw hp)

open private norm_rayWeight_le_one from New.BrumerStark.HilbertEisensteinSeries

/-- On ideals supported away from the stabilized level, the Fourier bound has
constant one, uniformly in the form, its character and its level. -/
theorem hilbert_stabilized_good_coefficient_bound
    {n : Ideal (𝓞 F)} {hn : n ≠ 0} (η : RayIdealClass F n hn →* K)
    (H : stabilizedPoint ι p k N (hilbertLocalizedWeight (ι.toMonoidHom.comp η)) a)
    (hN : N ≠ 0) (hk : 0 < k) (m : Ideal (𝓞 F)) (hm : m ≠ 0)
    (good : ∀ v : FinPlace F, v.asIdeal ∣ m → ¬ v.asIdeal ∣ N) :
    ‖ι (a m)‖ ≤ (m.absNorm : ℝ)^(k / 2 + 2) := by
  let t := k / 2
  have weight : k ≤ 2*(t+1) := by dsimp [t]; omega
  induction m using (measure (fun m : Ideal (𝓞 F) ↦ m.absNorm)).wf.induction with
  | h m ih =>
    by_cases one : m = 1
    · rw [one,H.1,map_one,map_one,Nat.cast_one,norm_one,one_pow]
    obtain ⟨v,hv⟩ : ∃ v : FinPlace F, m ≤ v.asIdeal :=
      (IsDedekindDomain.HeightOneSpectrum.ideal_ne_top_iff_exists (RingOfIntegers.not_isField F) m).mp
        (by simpa only [Ideal.one_eq_top] using one)
    obtain ⟨u,hu⟩ := Ideal.dvd_iff_le.mpr hv
    have du : u ∣ m := hu ▸ dvd_mul_left _ _
    have away := good v (Ideal.dvd_iff_le.mpr hv)
    have unz := right_ne_zero_of_mul (hu ▸ hm)
    let Q := (v.q : ℝ)
    have hQ : 2 ≤ Q := by dsimp only [Q]; exact_mod_cast (show 2 ≤ v.q from v.one_lt_q)
    have pos : 0 < Q := by linarith
    have hq : 1 ≤ Q := by linarith
    have smaller : u.absNorm < m.absNorm := by
      rw [hu,map_mul]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr unz)) v.one_lt_q
    have upper := ih u smaller unz (fun w hw ↦ good w (hw.trans du))
    have prime : ‖ι (a v.asIdeal)‖ ≤ (Q+1)*Q^t := by
      have trace := (hilbert_stabilized_strict_hecke_trace H hN v away).le
      change Q*(Q⁻¹)^((k : ℝ)/2)*_ ≤ Q+1 at trace
      rw [Real.inv_rpow pos.le] at trace
      have scaled : Q * ‖ι (a v.asIdeal)‖ ≤ (Q+1)*Q^((k : ℝ)/2) := by
        apply (div_le_iff₀ (Real.rpow_pos_of_pos pos _)).mp
        rw [div_eq_mul_inv, mul_right_comm]
        exact trace
      have exp : (k : ℝ)/2 ≤ (t : ℝ)+1 := by
        have h : (k : ℝ) ≤ 2*((t : ℝ)+1) := by exact_mod_cast weight
        linarith
      have bound := scaled.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq exp) (by positivity))
      rw [Real.rpow_add_one pos.ne',Real.rpow_natCast] at bound
      apply le_of_mul_le_mul_left (a := Q) _ pos
      calc
        _ ≤ (Q+1)*(Q^t*Q) := bound
        _ = _ := by ring
    let ψ := hilbertLocalizedWeight (ι.toMonoidHom.comp η)
    have detBound : ‖ψ v.asIdeal * (v.q : ℂ)^(k-1)‖ ≤ Q^(k-1) := by
      rw [norm_mul,norm_pow,Complex.norm_natCast]
      exact mul_le_of_le_one_left (pow_nonneg (Nat.cast_nonneg v.q) _)
        (norm_rayWeight_le_one (primitiveChar (ι.toMonoidHom.comp η)) v.asIdeal)
    let back := if d : v.asIdeal ∣ u then ι (a d.choose) else 0
    have rest : ‖ψ v.asIdeal * (v.q : ℂ)^(k-1) * back‖ ≤ Q^t*(u.absNorm : ℝ)^(t+2) := by
      dsimp only [back]
      split_ifs with d
      · let r := d.choose
        have hr : u = v.asIdeal*r := d.choose_spec
        have rnz := right_ne_zero_of_mul (hr ▸ unz)
        have le : r.absNorm ≤ u.absNorm := by
          rw [hr,map_mul]
          exact Nat.le_mul_of_pos_left _ v.q_pos
        have rr := ih r (le.trans_lt smaller) rnz (fun w hw ↦ good w
          (hw.trans ((show r ∣ u from hr ▸ dvd_mul_left _ _).trans du)))
        rw [norm_mul]
        calc
          _ ≤ Q^(k-1) * (r.absNorm : ℝ)^(t+2) := mul_le_mul detBound rr (norm_nonneg _) (by positivity)
          _ ≤ Q^(t+(t+2)) * (r.absNorm : ℝ)^(t+2) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (by omega)) (by positivity)
          _ = _ := by rw [hr,map_mul,Nat.cast_mul,mul_pow,pow_add]; change _ = Q^t*(Q^(t+2)*_); ring
      · simp [mul_nonneg (pow_nonneg pos.le _) (pow_nonneg (Nat.cast_nonneg _) _)]
    have eq : ι (a m) = ι (a v.asIdeal)*ι (a u) - ψ v.asIdeal*(v.q : ℂ)^(k-1)*back := by
      rw [hu]
      exact eq_sub_iff_add_eq.mpr (H.coeff_at_good hk v.prime away unz)
    rw [eq]
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ ((Q+1)*Q^t)*(u.absNorm : ℝ)^(t+2) + Q^t*(u.absNorm : ℝ)^(t+2) := by
        rw [norm_mul]
        exact add_le_add (mul_le_mul prime upper (norm_nonneg _) (by positivity)) rest
      _ = (Q+2)*(Q^t*(u.absNorm : ℝ)^(t+2)) := by ring
      _ ≤ Q^2*(Q^t*(u.absNorm : ℝ)^(t+2)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith only [hQ,mul_nonneg (sub_nonneg.mpr hQ) (show 0 ≤ Q+1 by positivity)]
      _ = _ := by rw [hu,map_mul,Nat.cast_mul,mul_pow]; change _ = Q^(t+2)*_; rw [pow_add]; ring

/-- The critical Dirichlet coefficient with the Euler factors at the level
and above two removed. The ray character may have any finite modulus. -/
def hilbertCriticalRayTerm {d : Ideal (𝓞 F)} {hd : d ≠ 0}
    (n : Ideal (𝓞 F)) (k : ℕ) (twist : RayIdealClass F d hd →* ℂ)
    (a : Ideal (𝓞 F) → ℂ) (m : {m : Ideal (𝓞 F) // m ≠ 0}) : ℂ :=
  (if IsCoprime m.val (n * primeProduct (above F 2)) then rayWeight twist m.val else 0) *
    a m.val / (m.val.absNorm : ℂ)^(k-1)

/-- At sufficiently large parallel weights the twisted Dirichlet series of
the normalized cusp at the critical integer k−1 is nonzero after deletion of
the level and dyadic Euler factors. The weight threshold depends only on the
base field. A normalized multiplier bounded by the ideal norm allows the
weight-one Eisenstein divisor coefficients in the Rankin convolution. -/
theorem hilbert_localized_high_weight_twisted_nonzero (F : Type)
    [Field F] [NumberField F] [IsTotallyReal F] :
    ∃ B : ℕ, ∀ {k : ℕ}, B < k → ∀ {n : Ideal (𝓞 F)} {hn : n ≠ 0}
      {ι : PadicAlgCl 2 →+* ℂ} {η χ : RayIdealClass F n hn →* PadicAlgCl 2}
      {a : Ideal (𝓞 F) → PadicAlgCl 2}, localizedPoint ι 2 k η χ a →
      ∀ (A : Ideal (𝓞 F) → ℂ), A 1 = 1 → (∀ m, m ≠ 0 → ‖A m‖ ≤ (m.absNorm : ℝ)) →
      ∀ {d : Ideal (𝓞 F)} {hd : d ≠ 0} (twist : RayIdealClass F d hd →* ℂ),
        let term := hilbertCriticalRayTerm n k twist (fun m ↦ ι (a m) * A m)
        Summable term ∧ ‖(∑' m, term m) - 1‖ < 1 ∧ (∑' m, term m) ≠ 0 := by
  let I := {m : Ideal (𝓞 F) // m ≠ 0}
  let z (m : I) := ((m.val.absNorm : ℝ)^2)⁻¹
  have Z : Summable z := by
    apply ((summable_absNorm_rpow (K := F) (s := 2) (by norm_num)).comp_injective
      (Subtype.val_injective (p := fun m : Ideal (𝓞 F) ↦ m ≠ 0))).congr
    intro m
    simp only [Function.comp_apply,z,Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_two]
  obtain ⟨M,hM⟩ := exists_nat_gt (∑' m, z m)
  have small : (∑' m, z m) < (2 : ℝ)^M :=
    hM.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := M)))
  refine ⟨2*(M+6),fun {k} big {n} {hn} {ι} {η} {χ} {a} loc A unitA boundA {d} {hd} twist ↦ ?_⟩
  let ξ (m : Ideal (𝓞 F)) := if IsCoprime m (n * primeProduct (above F 2)) then rayWeight twist m else 0
  have atOne : ξ 1 = 1 := by simp only [ξ,ite_eq_left isCoprime_one_left,map_one]
  have normTwist (m : Ideal (𝓞 F)) : ‖ξ m‖ ≤ 1 := by
    dsimp only [ξ]
    split_ifs
    · exact norm_rayWeight_le_one twist m
    · simp
  have support (m : Ideal (𝓞 F)) (h : ξ m ≠ 0) (v : FinPlace F) (div : v.asIdeal ∣ m) :
      ¬v.asIdeal ∣ n ∧ v.asIdeal ∉ above F 2 := by
    have cp : IsCoprime m (n * primeProduct (above F 2)) := by
      by_contra hc
      exact h (ite_eq_right hc)
    have away (dv : v.asIdeal ∣ n * primeProduct (above F 2)) := v.prime.not_isUnit (cp.isUnit_of_dvd' div dv)
    exact ⟨fun h ↦ away (dvd_mul_of_dvd_left h _),fun h ↦
      away (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id h) _)⟩
  obtain ⟨N,hN,H,lev,_⟩ := hilbert_localized_adelic_eigenform loc
  let term (m : I) := ξ m.val * (ι (a m.val) * A m.val) / (m.val.absNorm : ℂ)^(k-1)
  let u : I := ⟨1,one_ne_zero⟩
  let rest (m : I) := if m = u then 0 else term m
  let base (m : I) := ((2 : ℝ)^M)⁻¹ * z m
  have bound (m : I) : ‖rest m‖ ≤ base m := by
    have nonneg : 0 ≤ base m := by dsimp [base,z]; positivity
    by_cases eq : m = u
    · simpa only [rest,ite_eq_left eq,norm_zero] using nonneg
    rw [show rest m = term m from ite_eq_right eq]
    by_cases zero : ξ m.val = 0
    · simpa only [term,zero,zero_mul,zero_div,norm_zero] using nonneg
    have normCoeff := hilbert_stabilized_good_coefficient_bound η H hN (by omega) m.val m.property
      (fun v hv ↦ hilbert_stabilized_good_level lev (support _ zero v hv).1 (support _ zero v hv).2)
    let q := (m.val.absNorm : ℝ)
    have ge : 2 ≤ q := by
      have nz := Ideal.absNorm_eq_zero_iff.not.mpr m.property
      have ne : m.val.absNorm ≠ 1 := fun h ↦ eq (Subtype.ext ((Ideal.absNorm_eq_one_iff.mp h).trans Ideal.one_eq_top.symm))
      dsimp only [q]
      exact_mod_cast (show 2 ≤ m.val.absNorm by omega)
    have pos : 0 < q := by linarith
    have den : (2 : ℝ)^M*q^2*q^(k/2+3) ≤ q^(k-1) := calc
      _ ≤ q^M*q^2*q^(k/2+3) := by gcongr
      _ = q^(M+2+(k/2+3)) := by simp only [pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
    change ‖ξ m.val * (ι (a m.val) * A m.val) / (m.val.absNorm : ℂ)^(k-1)‖ ≤ ((2 : ℝ)^M)⁻¹ * (q^2)⁻¹
    rw [norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
    apply (div_le_iff₀ (pow_pos pos _)).mpr
    calc
      _ ≤ q^(k/2+2) * q :=
        (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (normTwist m.val)).trans
          (mul_le_mul normCoeff (boundA _ m.property) (norm_nonneg _) (by positivity))
      _ = q^(k/2+3) := (pow_succ q (k/2+2)).symm
      _ ≤ _ := by
        rw [←mul_inv,inv_mul_eq_div]
        exact (le_div_iff₀ (by positivity)).mpr (by linarith only [den,show q^(k/2+3)*((2 : ℝ)^M*q^2) = (2 : ℝ)^M*q^2*q^(k/2+3) by ring])
  have bs : Summable base := Z.mul_left _
  have rs : Summable (fun m ↦ ‖rest m‖) := bs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) bound
  have close : ‖∑' m, rest m‖ < 1 := by
    apply (norm_tsum_le_tsum_norm rs).trans_lt
    apply (rs.tsum_le_tsum bound bs).trans_lt
    rw [show (∑' m, base m) = ((2 : ℝ)^M)⁻¹*(∑' m, z m) from tsum_mul_left,inv_mul_eq_div]
    exact (div_lt_one (by positivity)).mpr small
  have first : term u = 1 := by
    change ξ 1 * (ι (a 1) * A 1) / ((Ideal.absNorm (1 : Ideal (𝓞 F)) : ℂ)^(k-1)) = 1
    rw [atOne,H.1,map_one,unitA,one_mul,one_mul,map_one,Nat.cast_one,one_pow,div_one]
  have part : HasSum term (1 + ∑' m, rest m) := by
    have head : HasSum (fun m : I ↦ if m = u then (1 : ℂ) else 0) 1 := hasSum_ite_eq _ _
    exact (head.add rs.of_norm.hasSum).congr_fun fun m ↦ by
      by_cases eq : m = u <;> simp [rest,eq,first]
  change Summable term ∧ ‖(∑' m, term m) - 1‖ < 1 ∧ (∑' m, term m) ≠ 0
  rw [show (∑' m, term m) = 1 + ∑' m, rest m from part.tsum_eq]
  refine ⟨part.summable,by simpa using close,?_⟩
  intro zero
  have er : (∑' m, rest m) = -1 := by linear_combination zero
  simp only [er,norm_neg,norm_one,lt_self_iff_false] at close

open DedekindZetaZeroFree.LargeSieve
open private factorPairs mem_factorPairs from New.BrumerStark.EisensteinCoefficients

/-- The ideal coefficient of the product of the two ray-character Dirichlet
series used in Wiles 1.4.1. Each character is extended by zero at its own modulus. -/
def hilbertRankinDivisorCoeff {d₁ d₂ : Ideal (𝓞 F)} {hd₁ : d₁ ≠ 0} {hd₂ : d₂ ≠ 0}
    (ψ₁ : RayIdealClass F d₁ hd₁ →* ℂ) (ψ₂ : RayIdealClass F d₂ hd₂ →* ℂ)
    (m : Ideal (𝓞 F)) : ℂ :=
  ∑ t ∈ factorPairs 1 m, rayWeight ψ₁ t.1 * rayWeight ψ₂ t.2

omit [IsTotallyReal F] in
/-- Both ray conductors can vary independently in the weight-one
coefficient estimate, including at the dyadic places. -/
theorem hilbert_rankin_divisor_bound {d₁ d₂ : Ideal (𝓞 F)} {hd₁ : d₁ ≠ 0} {hd₂ : d₂ ≠ 0}
    (ψ₁ : RayIdealClass F d₁ hd₁ →* ℂ) (ψ₂ : RayIdealClass F d₂ hd₂ →* ℂ) :
    hilbertRankinDivisorCoeff ψ₁ ψ₂ 1 = 1 ∧ ∀ m : Ideal (𝓞 F), m ≠ 0 →
      ‖hilbertRankinDivisorCoeff ψ₁ ψ₂ m‖ ≤ (m.absNorm : ℝ) := by
  constructor
  · have onePair : factorPairs (1 : Ideal (𝓞 F)) 1 = {(1,1)} := by
      ext ⟨x,y⟩
      simp only [factorPairs,Ideal.one_eq_top,idealDivisors_top,Finset.mem_filter,
        Finset.mem_product,Finset.mem_singleton,Prod.mk.injEq]
      constructor
      · exact And.left
      · rintro ⟨rfl,rfl⟩
        simp
    simp only [hilbertRankinDivisorCoeff,onePair,Finset.sum_singleton,map_one,mul_one]
  · intro m hm
    have factors {x : Ideal (𝓞 F) × Ideal (𝓞 F)} (hx : x ∈ factorPairs 1 m) :
        x.1 * x.2 = m := by simpa only [one_mul] using (mem_factorPairs hm).mp hx
    have left {x : Ideal (𝓞 F) × Ideal (𝓞 F)} (hx : x ∈ factorPairs 1 m) : x.1 ∈ idealDivisors m :=
      (mem_idealDivisors hm).mpr ⟨x.2,(factors hx).symm⟩
    have cardinal : (factorPairs 1 m).card ≤ m.absNorm := by
      refine (Finset.card_le_card_of_injOn Prod.fst (fun x hx ↦ left hx) ?_).trans (divisors_card_le_norm m hm)
      rintro ⟨x,y⟩ hxy ⟨w,z⟩ hwz eq
      change x = w at eq
      subst w
      exact Prod.ext rfl (mul_left_cancel₀ (ne_bot_of_mem_idealDivisors (left hxy))
        ((factors hxy).trans (factors hwz).symm))
    calc
      _ ≤ ∑ t ∈ factorPairs 1 m, ‖rayWeight ψ₁ t.1 * rayWeight ψ₂ t.2‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ factorPairs 1 m, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_rayWeight_le_one ψ₁ t.1)).trans
          (norm_rayWeight_le_one ψ₂ t.2)
      _ = ((factorPairs 1 m).card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast cardinal

end ERH.DKRibet
