import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerA

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy

/-!
Window lower bound Case A (`xc * Q β l ≤ p ≤ η * V (torus l)`):
completes Chapter 30 §2 of LUOLINGc325/EDGE-Public
papers/quantum-ferromagnets-cycles-diffusion/V08/paper.md.
-/

namespace FerroHelix

section LowerA5

/-- Complex lattice Heisenberg Hamiltonian `HC ψ A = ∑ e, (ψ A - ψ (exchange e A))`. -/
noncomputable def HC {l : ℕ} (ψ : CState l) : CState l :=
  fun A => ∑ e : E (torus l), (ψ A - ψ (exchange e A))

lemma hFormC_eq_cdot_HC {l : ℕ} (ψ : CState l) :
    hFormC ψ = (1 / 2 : ℝ) * (cdot ψ (HC ψ)).re := by
  unfold hFormC cdot HC
  have h1 : ∀ e : E (torus l),
      ∑ A : Config (torus l), ‖ψ (exchange e A) - ψ A‖ ^ 2 =
      2 * ∑ A : Config (torus l), (star (ψ A) * (ψ A - ψ (exchange e A))).re := fun e => by
    have hsw : ∑ A : Config (torus l), (star (ψ (exchange e A)) * (ψ (exchange e A) - ψ A)).re =
        ∑ A : Config (torus l), (star (ψ A) * (ψ A - ψ (exchange e A))).re :=
      Fintype.sum_equiv
        { toFun := exchange e, invFun := exchange e
          left_inv := exchange_inv e, right_inv := exchange_inv e } _ _ fun A => by
        change (star (ψ (exchange e A)) * (ψ (exchange e A) - ψ A)).re =
          (star (ψ (exchange e A)) * (ψ (exchange e A) - ψ (exchange e (exchange e A)))).re
        rw [exchange_inv]
    have hadd : ∑ A : Config (torus l), ‖ψ (exchange e A) - ψ A‖ ^ 2 =
        ∑ A : Config (torus l), (star (ψ A) * (ψ A - ψ (exchange e A))).re +
        ∑ A : Config (torus l), (star (ψ (exchange e A)) * (ψ (exchange e A) - ψ A)).re := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Complex.add_re, ← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
        Complex.normSq_eq_conj_mul_self]
      congr 1; simp only [Complex.star_def, map_sub]; ring
    linarith only [hadd, hsw]
  simp_rw [h1, ← Finset.mul_sum]
  have hre : (∑ A : Config (torus l), star (ψ A) * ∑ e : E (torus l), (ψ A - ψ (exchange e A))).re =
      ∑ e : E (torus l), ∑ A : Config (torus l), (star (ψ A) * (ψ A - ψ (exchange e A))).re := by
    rw [Complex.re_sum]
    simp_rw [Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_comm
  rw [hre]; ring

lemma exchange_erase_eq {l : ℕ} (e : E (torus l)) (A : Config (torus l)) (y : X (torus l)) :
    (exchange e A).erase (Equiv.swap e.1 (tip e) y) = exchange e (A.erase y) := by
  ext z; simp only [exchange, Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hne, w, hw, rfl⟩
    refine ⟨w, ⟨?_, hw⟩, rfl⟩
    intro he; exact hne (congrArg (Equiv.swap e.1 (tip e)) he)
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
    exact ⟨fun he => hw1 ((Equiv.swap e.1 (tip e)).injective he), w, hw2, rfl⟩

lemma HC_LmC_comm {l : ℕ} (ψ : CState l) : HC (LmC ψ) = LmC (HC ψ) := by
  funext A; unfold HC LmC
  have h1 : ∀ e : E (torus l), ∑ x ∈ exchange e A, ψ ((exchange e A).erase x) =
      ∑ y ∈ A, ψ (exchange e (A.erase y)) := fun e => by
    refine (Finset.sum_bij (s := A) (t := exchange e A) (fun y _ => Equiv.swap e.1 (tip e) y)
      (fun y hy => Finset.mem_image_of_mem _ hy)
      (fun _ _ _ _ he => (Equiv.swap e.1 (tip e)).injective he)
      (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨y, hy, rfl⟩)
      (fun y _ => (congrArg ψ (exchange_erase_eq e A y)).symm)).symm
  simp_rw [h1, Finset.sum_sub_distrib]
  congr 1 <;> exact Finset.sum_comm

lemma HC_supp {l p : ℕ} {ψ : CState l} (hsupp : ∀ A, A.card ≠ p → ψ A = 0) :
    ∀ A, A.card ≠ p → HC ψ A = 0 := fun A hA =>
  Finset.sum_eq_zero fun e _ => by
    have hc : (exchange e A).card = A.card := Finset.card_image_of_injective _ (Equiv.swap e.1 (tip e)).injective
    rw [hsupp A hA, hsupp _ (by omega), sub_self]

lemma cdot_LmC_pow_top {l d r : ℕ} {a b : CState l}
    (ha : ∀ A, A.card ≠ d → a A = 0) (htop : LpC a = 0) :
    cdot (LmC^[r] a) (LmC^[r] b) = (chainNormSq (V (torus l)) d r : ℂ) * cdot a b := by
  induction r with
  | zero => simp [chainNormSq]
  | succ r' ih =>
    have hconj : ∀ x y : CState l, cdot x y = star (cdot y x) := fun x y => by
      unfold cdot; rw [star_sum]; exact Finset.sum_congr rfl fun A _ => by simp [star_mul, mul_comm]
    have hsm : ∀ (c : ℂ) (x y : CState l), cdot x (c • y) = c * cdot x y := fun c x y => by
      unfold cdot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun A _ => by simp; ring
    rw [hconj (LmC^[r' + 1] a), Function.iterate_succ_apply', Function.iterate_succ_apply',
      cdot_LmC_LpC, ← Function.iterate_succ_apply' LmC r' a, LpC_LmC_pow_top ha htop]
    simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
    rw [hsm, star_mul', ← hconj, ih]
    conv_rhs => rw [chainNormSq, Finset.prod_range_succ]
    unfold chainNormSq; push_cast
    simp only [Complex.star_def, map_mul, map_sub, map_add, map_one, Complex.conj_natCast, map_ofNat]
    ring

lemma hFormC_LmC_pow_top {l d h : ℕ} {φ : CState l}
    (hsupp : ∀ A, A.card ≠ d → φ A = 0) (htop : LpC φ = 0) :
    hFormC (LmC^[h] φ) = chainNormSq (V (torus l)) d h * hFormC φ := by
  have hcomm : ∀ k (u : CState l), HC (LmC^[k] u) = LmC^[k] (HC u) := fun k u => by
    induction k with
    | zero => rfl
    | succ k' ih => rw [Function.iterate_succ_apply', HC_LmC_comm, ih, Function.iterate_succ_apply']
  rw [hFormC_eq_cdot_HC, hFormC_eq_cdot_HC, hcomm, cdot_LmC_pow_top hsupp htop,
    Complex.re_ofReal_mul]; ring

private lemma hFormC_smul {l : ℕ} (a : ℂ) (ψ : CState l) :
    hFormC (a • ψ) = ‖a‖ ^ 2 * hFormC ψ := by
  unfold hFormC; simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, mul_pow,
    ← Finset.mul_sum]; ring

private lemma cnormSq_projTopC_eq {l d : ℕ} (v : CState l) :
    cnormSq (projTopC l d v) =
      ∑ j : Fin (kDim (torus l) d),
        ‖∑ B : HSec (torus l) d, ((kBasis (torus l) d j).1.ofLp B : ℂ) * v B.1‖ ^ 2 := by
  unfold cnormSq projTopC
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun A : Config (torus l) => A.card = d))
    (fun A _ hna => by simp [show A.card ≠ d from fun h' => hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)])]
  have heq : ∑ A ∈ Finset.univ.filter (fun A : Config (torus l) => A.card = d),
        ‖∑ j, (∑ B, ((kBasis (torus l) d j).1.ofLp B : ℂ) * v B.1) *
          (if h' : A.card = d then ((kBasis (torus l) d j).1.ofLp ⟨A, h'⟩ : ℂ) else 0)‖ ^ 2 =
      ∑ A : HSec (torus l) d, ‖∑ j, (∑ B, ((kBasis (torus l) d j).1.ofLp B : ℂ) * v B.1) *
          ((kBasis (torus l) d j).1.ofLp A : ℂ)‖ ^ 2 :=
    (Finset.sum_bij (fun A _ => A.1) (fun A _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩)
      (fun _ _ _ _ e => Subtype.ext e)
      (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
      (fun A _ => by simp [A.2])).symm
  rw [heq]
  have hor_real : ∀ j1 j2 : Fin (kDim (torus l) d),
      ∑ A : HSec (torus l) d, (kBasis (torus l) d j1).1.ofLp A * (kBasis (torus l) d j2).1.ofLp A =
      if j1 = j2 then 1 else 0 := fun j1 j2 => by
    by_cases h : j1 = j2
    · subst h; rw [ite_eq_left rfl]
      have h1 := (kBasis (torus l) d).orthonormal.1 j1
      have h2 := euc_norm_sq_eq_dot (kBasis (torus l) d j1).1
      change ‖kBasis (torus l) d j1‖ ^ 2 = _ at h2
      rw [h1, one_pow] at h2; exact h2.symm
    · rw [ite_eq_right h]
      have h1 := (kBasis (torus l) d).orthonormal.2 h
      change inner ℝ (kBasis (torus l) d j1).1 (kBasis (torus l) d j2).1 = 0 at h1
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h1
  let e : Fin (kDim (torus l) d) → ℂ := fun j => ∑ B : HSec (torus l) d, ((kBasis (torus l) d j).1.ofLp B : ℂ) * v B.1
  have hC : (∑ A : HSec (torus l) d, ((‖∑ j, e j * ((kBasis (torus l) d j).1.ofLp A : ℂ)‖ ^ 2 : ℝ) : ℂ)) =
      ∑ j, ((‖e j‖ ^ 2 : ℝ) : ℂ) := by
    have hn : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hn, star_sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j1 _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single j1]
    · have hor : ∑ A : HSec (torus l) d, ((kBasis (torus l) d j1).1.ofLp A : ℂ) * ((kBasis (torus l) d j1).1.ofLp A : ℂ) = 1 := by
        have := hor_real j1 j1; rw [ite_eq_left rfl] at this; exact_mod_cast this
      calc ∑ A, star (e j1 * ((kBasis (torus l) d j1).1.ofLp A : ℂ)) * (e j1 * ((kBasis (torus l) d j1).1.ofLp A : ℂ))
          = (star (e j1) * e j1) * ∑ A, ((kBasis (torus l) d j1).1.ofLp A : ℂ) * ((kBasis (torus l) d j1).1.ofLp A : ℂ) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [star_mul]; ring
        _ = star (e j1) * e j1 := by rw [hor, mul_one]
    · intro j2 _ hne
      have ho : ∑ A : HSec (torus l) d, ((kBasis (torus l) d j1).1.ofLp A : ℂ) * ((kBasis (torus l) d j2).1.ofLp A : ℂ) = 0 := by
        have := hor_real j1 j2; rw [ite_eq_right (Ne.symm hne)] at this; exact_mod_cast this
      calc ∑ A, star (e j1 * ((kBasis (torus l) d j1).1.ofLp A : ℂ)) * (e j2 * ((kBasis (torus l) d j2).1.ofLp A : ℂ))
          = (star (e j1) * e j2) * ∑ A, ((kBasis (torus l) d j1).1.ofLp A : ℂ) * ((kBasis (torus l) d j2).1.ofLp A : ℂ) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [star_mul]; ring
        _ = 0 := by rw [ho, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ j1) hm
  have hre := congrArg Complex.re hC
  simp only [Complex.re_sum, Complex.ofReal_re] at hre
  exact hre

/-- Bessel inequality preserved by `twistC ω ∘ (chainNormSq^{-1/2} • LmC^[h])` on `ker LpC ∩ HSec d`. -/
lemma bessel_twist_LmC_pow {l d h : ℕ} (hdh : 2 * d + h ≤ V (torus l))
    (ω : X (torus l) → ℂ) (hω : ∀ x, ‖ω x‖ = 1)
    {I : Type} [Fintype I] (φ : I → CState l)
    (hsupp : ∀ i A, A.card ≠ d → φ i A = 0)
    (htop : ∀ i, LpC (φ i) = 0)
    (hbess : ∀ w : CState l, ∑ i : I, ‖cdot w (φ i)‖ ^ 2 ≤ cnormSq w)
    (w : CState l) :
    let ψ : I → CState l := fun i =>
      twistC ω (((Real.sqrt (chainNormSq (V (torus l)) d h))⁻¹ : ℂ) • LmC^[h] (φ i))
    ∑ i : I, ‖cdot w (ψ i)‖ ^ 2 ≤ cnormSq w := by
  intro ψ
  have hCpos : 0 < chainNormSq (V (torus l)) d h := chainNormSq_pos hdh
  let u : CState l := twistC (fun x => star (ω x)) w
  have hu_norm : cnormSq u = cnormSq w := by
    unfold cnormSq u twistC
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [norm_mul, norm_prod, Finset.prod_eq_one fun x _ => by rw [norm_star, hω x], one_mul]
  have hdot_u : ∀ i, cdot w (ψ i) =
      ((Real.sqrt (chainNormSq (V (torus l)) d h))⁻¹ : ℂ) * cdot (LpC^[h] u) (φ i) := fun i => by
    have htw : ∀ (a b : CState l), cdot a (twistC ω b) = cdot (twistC (fun x => star (ω x)) a) b :=
      fun a b => by
        unfold cdot twistC
        refine Finset.sum_congr rfl fun A _ => ?_
        simp only [star_mul, star_prod, star_star]; ring
    have hsc : ∀ (c : ℂ) (a b : CState l), cdot a (c • b) = c * cdot a b := fun c a b => by
      unfold cdot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun A _ => by simp; ring
    have hadj : ∀ k (a b : CState l), cdot a (LmC^[k] b) = cdot (LpC^[k] a) b := fun k a b => by
      induction k generalizing a with
      | zero => rfl
      | succ k' ih =>
        rw [Function.iterate_succ_apply', (cdot_LpC_LmC a _).symm, ih, Function.iterate_succ_apply]
    dsimp [ψ]; rw [htw, hsc, hadj]
  have hP_proj : ∀ i, cdot (LpC^[h] u) (φ i) = cdot (projTopC l d (LpC^[h] u)) (φ i) := fun i => by
    let v := LpC^[h] u
    have hφ_exp : ∀ A : HSec (torus l) d,
        φ i A.1 = ∑ j : Fin (kDim (torus l) d),
          (∑ B : HSec (torus l) d, ((kBasis (torus l) d j).1.ofLp B : ℂ) * φ i B.1) *
          ((kBasis (torus l) d j).1.ofLp A : ℂ) := fun A => by
      have hre_k : ∀ (r : HSec (torus l) d → ℝ),
          toEuc (torus l) d r ∈ KEuc (torus l) d →
          ∀ B : HSec (torus l) d, r B = ∑ j, (∑ C, (kBasis (torus l) d j).1.ofLp C * r C) *
            (kBasis (torus l) d j).1.ofLp B := fun r hr B => by
        have hm := (kBasis (torus l) d).sum_repr' ⟨toEuc (torus l) d r, hr⟩
        have hb := congrArg (fun z : KEuc (torus l) d => z.1.ofLp B) hm
        change (↑(∑ i, inner ℝ (kBasis (torus l) d i) ⟨toEuc (torus l) d r, hr⟩ • (kBasis (torus l) d i)) : EuclideanSpace ℝ (HSec (torus l) d)).ofLp B = r B at hb
        rw [← hb]; simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower,
          WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ => congrArg (· * (kBasis (torus l) d j).1.ofLp B) ?_
        change inner ℝ (kBasis (torus l) d j).1 (toEuc (torus l) d r) = _
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        unfold dotProduct
        exact Finset.sum_congr rfl fun C _ => by change r C * (kBasis (torus l) d j).1.ofLp C = _; ring
      have htop_part : ∀ (proj : ℂ → ℝ), (∀ a b : ℂ, proj (a + b) = proj a + proj b) → proj 0 = 0 →
          toEuc (torus l) d (fun B => proj (φ i B.1)) ∈ KEuc (torus l) d := fun proj hpa hp0 => by
        cases d with
        | zero => exact ⟨fun B => proj (φ i B.1), Submodule.mem_top, rfl⟩
        | succ q =>
          refine ⟨fun B => proj (φ i B.1), ?_, rfl⟩
          change Sp (torus l) q (fun B => proj (φ i B.1)) = 0; funext A0
          dsimp [Sp]
          have ht0 : ∑ x : X (torus l), (if x ∈ A0.1 then (0 : ℂ) else φ i (insert x A0.1)) = 0 :=
            congr_fun (htop i) A0.1
          have hps : ∀ (s : Finset (X (torus l))) (g : X (torus l) → ℂ),
              proj (∑ x ∈ s, g x) = ∑ x ∈ s, proj (g x) := fun s g => by
            induction s using Finset.induction_on with
            | empty => simp [hp0]
            | insert x s' hx ih => rw [Finset.sum_insert hx, hpa, ih, Finset.sum_insert hx]
          have h0 : ∑ x : X (torus l), proj (if x ∈ A0.1 then (0 : ℂ) else φ i (insert x A0.1)) = 0 := by
            rw [← hps, ht0, hp0]
          have h1 : ∑ x ∈ Finset.univ.filter (fun x : X (torus l) => x ∉ A0.1),
              proj (φ i (insert x A0.1)) = 0 := by
            rw [← h0, Finset.sum_filter]; exact Finset.sum_congr rfl fun x _ => by
              by_cases hx : x ∈ A0.1 <;> simp [hx, hp0]
          exact (Finset.sum_bij (fun (x : {x : X (torus l) // x ∉ A0.1}) _ => x.1)
            (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
            (fun _ _ _ _ e => Subtype.ext e)
            (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)).trans h1
      have hre := hre_k _ (htop_part Complex.re Complex.add_re Complex.zero_re) A
      have him := hre_k _ (htop_part Complex.im Complex.add_im Complex.zero_im) A
      apply Complex.ext
      · rw [hre, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.re_sum]
        exact congrArg (· * _) (Finset.sum_congr rfl fun _ _ => by simp)
      · rw [him, Complex.im_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.im_sum]
        exact congrArg (· * _) (Finset.sum_congr rfl fun _ _ => by simp)
    have hsum_d : ∀ (a : CState l), cdot a (φ i) = ∑ A : HSec (torus l) d, star (a A.1) * φ i A.1 := fun a => by
      unfold cdot
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun A : Config (torus l) => A.card = d))
        (fun A _ hna => by simp [hsupp i A (fun h' => hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩))])]
      exact (Finset.sum_bij (fun A _ => A.1) (fun A _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩)
        (fun _ _ _ _ he => Subtype.ext he)
        (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)).symm
    rw [hsum_d v, hsum_d (projTopC l d v)]
    have hcoef : ∀ j : Fin (kDim (torus l) d),
        ∑ A : HSec (torus l) d, star (projTopC l d v A.1) * ((kBasis (torus l) d j).1.ofLp A : ℂ) =
        ∑ A : HSec (torus l) d, star (v A.1) * ((kBasis (torus l) d j).1.ofLp A : ℂ) := fun j => by
      have hpt : ∀ A : HSec (torus l) d, projTopC l d v A.1 =
          ∑ j' : Fin (kDim (torus l) d),
            (∑ B : HSec (torus l) d, ((kBasis (torus l) d j').1.ofLp B : ℂ) * v B.1) *
            ((kBasis (torus l) d j').1.ofLp A : ℂ) := fun A => by
        unfold projTopC; exact Finset.sum_congr rfl fun j' _ => by
          have hd : A.1.card = d := A.2; simp only [hd, dite_true]
      let eK : Fin (kDim (torus l) d) → HSec (torus l) d → ℂ := fun j' A => ((kBasis (torus l) d j').1.ofLp A : ℂ)
      let cK : Fin (kDim (torus l) d) → ℂ := fun j' => ∑ B : HSec (torus l) d, eK j' B * v B.1
      have hpull : ∀ j' : Fin (kDim (torus l) d),
          ∑ A : HSec (torus l) d, star (cK j' * eK j' A) * eK j A =
          star (cK j') * ∑ A : HSec (torus l) d, eK j' A * eK j A := fun j' => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ => ?_
        dsimp only [eK]; rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
      change ∑ A : HSec (torus l) d, star (projTopC l d v A.1) * eK j A = ∑ B, star (v B.1) * eK j B
      simp_rw [show ∀ A : HSec (torus l) d, projTopC l d v A.1 = ∑ j', cK j' * eK j' A from hpt,
        star_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [hpull]
      rw [Finset.sum_eq_single j]
      · have hor : ∑ A : HSec (torus l) d, eK j A * eK j A = 1 := by
          have hm : inner ℝ (kBasis (torus l) d j) (kBasis (torus l) d j) = 1 := by
            rw [real_inner_self_eq_norm_sq, (kBasis (torus l) d).orthonormal.1 j, one_pow]
          have hdot : ∑ A : HSec (torus l) d, (kBasis (torus l) d j).1.ofLp A * (kBasis (torus l) d j).1.ofLp A = 1 := by
            change inner ℝ (kBasis (torus l) d j).1 (kBasis (torus l) d j).1 = 1 at hm
            rw [EuclideanSpace.inner_eq_star_dotProduct] at hm
            simpa only [dotProduct, star_trivial] using hm
          rw [← Complex.ofReal_one, ← hdot, Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun _ _ => (Complex.ofReal_mul _ _).symm
        rw [hor, mul_one]; dsimp only [cK, eK]; rw [star_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [star_mul, Complex.star_def, Complex.conj_ofReal]
      · intro j' _ hne
        have ho : ∑ A : HSec (torus l) d, eK j' A * eK j A = 0 := by
          have hm := (kBasis (torus l) d).orthonormal.2 hne
          change inner ℝ (kBasis (torus l) d j').1 (kBasis (torus l) d j).1 = 0 at hm
          rw [EuclideanSpace.inner_eq_star_dotProduct] at hm
          have h0 : ∑ A : HSec (torus l) d, (kBasis (torus l) d j').1.ofLp A * (kBasis (torus l) d j).1.ofLp A = 0 := by
            simpa only [dotProduct, star_trivial, mul_comm] using hm
          rw [← Complex.ofReal_zero, ← h0, Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun _ _ => (Complex.ofReal_mul _ _).symm
        rw [ho, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    conv_lhs => arg 2; ext A; rw [hφ_exp A, Finset.mul_sum]
    conv_rhs => arg 2; ext A; rw [hφ_exp A, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hL : ∑ A : HSec (torus l) d, star (v A.1) *
        ((∑ B, ((kBasis (torus l) d j).1.ofLp B : ℂ) * φ i B.1) * ((kBasis (torus l) d j).1.ofLp A : ℂ)) =
        (∑ B, ((kBasis (torus l) d j).1.ofLp B : ℂ) * φ i B.1) *
        ∑ A, star (v A.1) * ((kBasis (torus l) d j).1.ofLp A : ℂ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hR : ∑ A : HSec (torus l) d, star (projTopC l d v A.1) *
        ((∑ B, ((kBasis (torus l) d j).1.ofLp B : ℂ) * φ i B.1) * ((kBasis (torus l) d j).1.ofLp A : ℂ)) =
        (∑ B, ((kBasis (torus l) d j).1.ofLp B : ℂ) * φ i B.1) *
        ∑ A, star (projTopC l d v A.1) * ((kBasis (torus l) d j).1.ofLp A : ℂ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hL, hR, hcoef j]
  have hP_norm : cnormSq (projTopC l d (LpC^[h] u)) / chainNormSq (V (torus l)) d h ≤ cnormSq u := by
    let kb : Fin (kDim (torus l) d) → CState l := fun j A =>
      if h' : A.card = d then ((kBasis (torus l) d j).1.ofLp ⟨A, h'⟩ : ℂ) else 0
    have hkb_supp : ∀ j A, A.card ≠ d → kb j A = 0 := fun j A hA => by simp [kb, hA]
    have hkb_top : ∀ j, LpC (kb j) = 0 := fun j => funext fun A => by
      change (∑ x : X (torus l), if x ∈ A then (0 : ℂ) else kb j (insert x A)) = 0
      by_cases hA : A.card = d - 1
      · cases d with
        | zero =>
          exact Finset.sum_eq_zero fun x _ => by
            by_cases hx : x ∈ A
            · simp [hx]
            · rw [ite_eq_right hx, hkb_supp j (insert x A) (by simp)]
        | succ q =>
          obtain ⟨r, hr, he⟩ := (kBasis (torus l) (q + 1) j).2
          have h0 := congr_fun (show Sp (torus l) q r = 0 from hr) ⟨A, hA⟩
          dsimp [Sp] at h0
          have hsub : ∑ x : X (torus l), (if x ∈ A then (0 : ℂ) else kb j (insert x A)) =
              ∑ x ∈ Finset.univ.filter (fun x : X (torus l) => x ∉ A), kb j (insert x A) := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ A <;> simp [hx]
          rw [hsub]
          have heq : ∑ x ∈ Finset.univ.filter (fun x : X (torus l) => x ∉ A), kb j (insert x A) =
              ((∑ x : {x : X (torus l) // x ∉ A},
                r ⟨insert x.1 A, by rw [Finset.card_insert_of_notMem x.2, hA]; omega⟩ : ℝ) : ℂ) := by
            rw [Complex.ofReal_sum]
            exact (Finset.sum_bij (fun (x : {x : X (torus l) // x ∉ A}) _ => x.1)
              (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
              (fun _ _ _ _ e => Subtype.ext e)
              (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
              (fun x _ => by
                have hc : (insert x.1 A).card = q + 1 := by rw [Finset.card_insert_of_notMem x.2, hA]; omega
                simp only [kb, hc, dite_true]
                exact congrArg Complex.ofReal (congr_fun (congrArg WithLp.ofLp he) ⟨insert x.1 A, hc⟩))).symm
          rw [heq, h0, Complex.ofReal_zero]
      · exact Finset.sum_eq_zero fun x _ => by
          by_cases hx : x ∈ A
          · simp [hx]
          · rw [ite_eq_right hx, hkb_supp j (insert x A) (by rw [Finset.card_insert_of_notMem hx]; omega)]
    let vj : Fin (kDim (torus l) d) → CState l := fun j =>
      ((Real.sqrt (chainNormSq (V (torus l)) d h))⁻¹ : ℂ) • LmC^[h] (kb j)
    have hvj_on : ∀ j1 j2, cdot (vj j1) (vj j2) = if j1 = j2 then 1 else 0 := fun j1 j2 => by
      dsimp [vj]
      have hsc : ∀ (a b : ℂ) (x y : CState l), cdot (a • x) (b • y) = star a * b * cdot x y :=
        fun a b x y => by unfold cdot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun A _ => by simp [star_mul]; ring
      rw [hsc, cdot_LmC_pow_top (hkb_supp j1) (hkb_top j1)]
      have hmul : star ((Real.sqrt (chainNormSq (V (torus l)) d h))⁻¹ : ℂ) *
          ((Real.sqrt (chainNormSq (V (torus l)) d h))⁻¹ : ℂ) *
          (chainNormSq (V (torus l)) d h : ℂ) = 1 := by
        rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← Complex.ofReal_inv,
          ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        norm_cast; rw [← sq, inv_pow, Real.sq_sqrt hCpos.le, inv_mul_cancel₀ hCpos.ne']
      rw [← mul_assoc, hmul, one_mul]
      unfold cdot
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun A : Config (torus l) => A.card = d))
        (fun A _ hna => by simp [kb, show A.card ≠ d from fun h' => hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)])]
      have hreal_o : ∑ A : HSec (torus l) d,
          (kBasis (torus l) d j1).1.ofLp A * (kBasis (torus l) d j2).1.ofLp A =
          if j1 = j2 then 1 else 0 := by
        by_cases he : j1 = j2
        · subst he; simp only [ite_true]
          have hm : inner ℝ (kBasis (torus l) d j1) (kBasis (torus l) d j1) = 1 := by
            rw [real_inner_self_eq_norm_sq, (kBasis (torus l) d).orthonormal.1 j1, one_pow]
          change inner ℝ (kBasis (torus l) d j1).1 (kBasis (torus l) d j1).1 = 1 at hm
          rw [EuclideanSpace.inner_eq_star_dotProduct] at hm
          exact hm
        · simp only [he, ite_false]
          have hm := (kBasis (torus l) d).orthonormal.2 he
          change inner ℝ (kBasis (torus l) d j1).1 (kBasis (torus l) d j2).1 = 0 at hm
          rw [EuclideanSpace.inner_eq_star_dotProduct] at hm
          simpa only [dotProduct, star_trivial, mul_comm] using hm
      have hbij : ∑ x ∈ Finset.univ.filter (fun x : Config (torus l) => x.card = d),
            star (kb j1 x) * kb j2 x =
          ∑ A : HSec (torus l) d,
            ((kBasis (torus l) d j1).1.ofLp A : ℂ) * ((kBasis (torus l) d j2).1.ofLp A : ℂ) :=
        Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ e => congrArg Subtype.val e)
          (fun A _ => ⟨A.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩, rfl⟩)
          (fun x hx => by
            have hd : x.card = d := (Finset.mem_filter.mp hx).2
            simp only [kb, hd, dite_true, Complex.star_def, Complex.conj_ofReal])
      rw [hbij, show (∑ A : HSec (torus l) d,
          ((kBasis (torus l) d j1).1.ofLp A : ℂ) * ((kBasis (torus l) d j2).1.ofLp A : ℂ)) =
          ((∑ A : HSec (torus l) d,
            (kBasis (torus l) d j1).1.ofLp A * (kBasis (torus l) d j2).1.ofLp A : ℝ) : ℂ) by
        push_cast; rfl, hreal_o]
      split_ifs <;> simp
    have hbess_on : ∑ j, ‖cdot (vj j) u‖ ^ 2 ≤ cnormSq u := by
      let rem : CState l := u - fun A => ∑ j, cdot (vj j) u * vj j A
      have hge0 : 0 ≤ cnormSq rem := cnormSq_nonneg rem
      have hexp : cnormSq rem = cnormSq u - ∑ j, ‖cdot (vj j) u‖ ^ 2 := by
        rw [← Complex.ofReal_inj, ← cdot_self_eq, Complex.ofReal_sub, ← cdot_self_eq]
        have h1 : cdot rem rem = cdot u u - ∑ j, star (cdot (vj j) u) * cdot (vj j) u := by
          unfold cdot rem
          have hA1 : ∀ A, star (u A - ∑ j, cdot (vj j) u * vj j A) * (u A - ∑ j, cdot (vj j) u * vj j A) =
              star (u A) * u A - ∑ j, cdot (vj j) u * (star (u A) * vj j A) -
              ∑ j, star (cdot (vj j) u) * (star (vj j A) * u A) +
              ∑ j1, ∑ j2, star (cdot (vj j1) u) * cdot (vj j2) u * (star (vj j1 A) * vj j2 A) := fun A => by
            rw [star_sub, sub_mul, mul_sub, mul_sub, star_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            have hs1 : ∑ j, star (u A) * (cdot (vj j) u * vj j A) =
                ∑ j, cdot (vj j) u * (star (u A) * vj j A) :=
              Finset.sum_congr rfl fun _ _ => by ring
            have hs2 : ∑ j, star (cdot (vj j) u * vj j A) * u A =
                ∑ j, star (cdot (vj j) u) * (star (vj j A) * u A) :=
              Finset.sum_congr rfl fun _ _ => by rw [star_mul]; ring
            have hs3 : ∑ j1, star (cdot (vj j1) u * vj j1 A) * ∑ j2, cdot (vj j2) u * vj j2 A =
                ∑ j1, ∑ j2, star (cdot (vj j1) u) * cdot (vj j2) u * (star (vj j1 A) * vj j2 A) :=
              Finset.sum_congr rfl fun _ _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [star_mul]; ring
            rw [hs1, hs2, hs3]; ring
          have hsumA : ∑ A, star (u A - ∑ j, cdot (vj j) u * vj j A) * (u A - ∑ j, cdot (vj j) u * vj j A) =
              ∑ A, (star (u A) * u A - ∑ j, cdot (vj j) u * (star (u A) * vj j A) -
              ∑ j, star (cdot (vj j) u) * (star (vj j A) * u A) +
              ∑ j1, ∑ j2, star (cdot (vj j1) u) * cdot (vj j2) u * (star (vj j1 A) * vj j2 A)) :=
            Finset.sum_congr rfl fun A _ => hA1 A
          dsimp only [rem, Pi.sub_apply]
          rw [hsumA]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have hT1 : ∑ A, ∑ j, cdot (vj j) u * (star (u A) * vj j A) =
              ∑ j, cdot (vj j) u * star (cdot (vj j) u) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.mul_sum]; congr 1; unfold cdot; simp [star_sum, mul_comm]
          have hT2 : ∑ A, ∑ j, star (cdot (vj j) u) * (star (vj j A) * u A) =
              ∑ j, star (cdot (vj j) u) * cdot (vj j) u := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
          have hT3 : ∑ A, ∑ j1, ∑ j2, star (cdot (vj j1) u) * cdot (vj j2) u * (star (vj j1 A) * vj j2 A) =
              ∑ j, star (cdot (vj j) u) * cdot (vj j) u := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j1 _ => ?_
            rw [Finset.sum_comm, Finset.sum_eq_single j1]
            · rw [← Finset.mul_sum]; change _ * cdot (vj j1) (vj j1) = _; rw [hvj_on j1 j1, ite_eq_left rfl, mul_one]
            · intro j2 _ hne; rw [← Finset.mul_sum]; change _ * cdot (vj j1) (vj j2) = _
              rw [hvj_on j1 j2, ite_eq_right (Ne.symm hne), mul_zero]
            · intro hm; exact absurd (Finset.mem_univ j1) hm
          rw [hT1, hT2, hT3]
          have hc : ∑ j, cdot (vj j) u * star (cdot (vj j) u) = ∑ j, star (cdot (vj j) u) * cdot (vj j) u :=
            Finset.sum_congr rfl fun _ _ => mul_comm _ _
          rw [hc, sub_add_cancel]; rfl
        rw [h1, Complex.ofReal_sum]; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show cdot (vj j) u = ∑ A, star (vj j A) * u A from rfl,
          Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      linarith only [hge0, hexp]
    have hcoeff : ∀ j, ‖cdot (vj j) u‖ ^ 2 =
        ‖∑ B : HSec (torus l) d, ((kBasis (torus l) d j).1.ofLp B : ℂ) * LpC^[h] u B.1‖ ^ 2 /
        chainNormSq (V (torus l)) d h := fun j => by
      have hadj : ∀ k (a b : CState l), cdot (LmC^[k] a) b = cdot a (LpC^[k] b) := fun k a b => by
        induction k generalizing b with
        | zero => rfl
        | succ k' ih =>
          rw [Function.iterate_succ_apply', cdot_LmC_LpC, ih, Function.iterate_succ_apply]
      have hsc : ∀ (c : ℂ) (a b : CState l), cdot (c • a) b = star c * cdot a b := fun c a b => by
        unfold cdot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [star_mul]; ring
      dsimp [vj]; rw [hsc, hadj, norm_mul, mul_pow, norm_star, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hCpos.le, inv_mul_eq_div]
      refine congrArg (fun z : ℂ => ‖z‖ ^ 2 / chainNormSq (V (torus l)) d h) ?_
      unfold cdot
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun A : Config (torus l) => A.card = d))
        (fun A _ hna => by simp [kb, show A.card ≠ d from fun h' => hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)])]
      exact (Finset.sum_bij (fun (B : HSec (torus l) d) _ => B.1)
        (fun B _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.2⟩)
        (fun _ _ _ _ e => Subtype.ext e)
        (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
        (fun B _ => by simp only [kb, B.2, dite_true, Complex.star_def, Complex.conj_ofReal])).symm
    rw [cnormSq_projTopC_eq, Finset.sum_div]; simpa only [hcoeff] using hbess_on
  calc ∑ i : I, ‖cdot w (ψ i)‖ ^ 2
      = (∑ i : I, ‖cdot (projTopC l d (LpC^[h] u)) (φ i)‖ ^ 2) / chainNormSq (V (torus l)) d h := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [hdot_u i, hP_proj i, norm_mul, mul_pow, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hCpos.le, inv_mul_eq_div]
    _ ≤ cnormSq (projTopC l d (LpC^[h] u)) / chainNormSq (V (torus l)) d h :=
          div_le_div_of_nonneg_right (hbess _) hCpos.le
    _ ≤ cnormSq u := hP_norm
    _ = cnormSq w := hu_norm

/-- Pure-real cost bound extracted from `window_lower_A` to stay well under default heartbeats. -/
private lemma lowerA_cost_bd {βl EnAvg Pα δp cα ε0 Ql F Cmax z3 gap p η V : ℝ}
    (hβ : 0 < βl) (hP : 0 < Pα) (hδp : 0 < δp) (hδ1 : δp ≤ 1 / 4)
    (hEn_avg : EnAvg ≤ Pα * (cα / βl + gap * p))
    (hc_nn : 0 ≤ cα) (hc_hi : cα ≤ Cmax * z3) (hCmax : 0 ≤ Cmax)
    (hF : 0 < F) (hQp : 0 < Ql) (hz3 : z3 / Ql ≤ 2 / F ^ 3)
    (hδF : δp ≤ ε0 * F ^ 3 / (16 * (Cmax + 1)))
    (hδε : δp ≤ ε0 / 8) (hηε : η ≤ ε0 / 8) (hε0 : 0 < ε0) (hε0h : ε0 ≤ 1 / 2)
    (hVp : 0 < V) (hpη : p ≤ η * V) (hgnn : 0 ≤ gap) (hpnn : 0 ≤ p) :
    βl * (EnAvg / ((1 - δp) * Pα)) ≤
      cα + (ε0 / 4) * Ql + (1 + ε0) * ((βl * gap * p) * (1 - p / V)) := by
  have h1δ_pos : 0 < 1 - δp := by linarith only [hδ1]
  have h1 : βl * (EnAvg / ((1 - δp) * Pα)) ≤ (cα + βl * gap * p) / (1 - δp) := by
    have hmul := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hEn_avg (mul_pos h1δ_pos hP).le) hβ.le
    refine hmul.trans_eq ?_
    field_simp [hP.ne', hβ.ne', h1δ_pos.ne']
  have hinv : (1 - δp)⁻¹ ≤ 1 + 2 * δp := by
    rw [inv_le_iff_one_le_mul₀' h1δ_pos]; nlinarith only [hδ1, hδp]
  have h2δ_c : 2 * δp * cα ≤ (ε0 / 4) * Ql := by
    have hz2' : z3 ≤ (2 / F ^ 3) * Ql := (div_le_iff₀ hQp).mp hz3
    have hpos_z : 0 ≤ (2 / F ^ 3) * Ql := by positivity
    have hc1 : cα ≤ (Cmax + 1) * ((2 / F ^ 3) * Ql) := by
      have hm := mul_le_mul_of_nonneg_left hz2' hCmax
      linarith only [hc_hi, hm, hpos_z]
    have hprod := mul_le_mul_of_nonneg_left hc1 (show 0 ≤ 2 * δp by positivity)
    have hfac : 2 * δp * (Cmax + 1) * (2 / F ^ 3) ≤ ε0 / 4 := by
      have hm := mul_le_mul_of_nonneg_right hδF (show 0 ≤ 4 * (Cmax + 1) / F ^ 3 by positivity)
      have heq1 : δp * (4 * (Cmax + 1) / F ^ 3) = 2 * δp * (Cmax + 1) * (2 / F ^ 3) := by ring
      have heq2 : ε0 * F ^ 3 / (16 * (Cmax + 1)) * (4 * (Cmax + 1) / F ^ 3) = ε0 / 4 := by
        field_simp [hF.ne', (show Cmax + 1 ≠ 0 by linarith only [hCmax])]; ring
      linarith only [hm, heq1, heq2]
    have hq := mul_le_mul_of_nonneg_right hfac hQp.le
    linarith only [hprod, hq]
  have hB_fac : (1 + 2 * δp) * (βl * gap * p) ≤ (1 + ε0) * ((βl * gap * p) * (1 - p / V)) := by
    have h1η : 1 - η ≤ 1 - p / V := by
      have := (div_le_iff₀ hVp).mpr hpη; linarith only [this]
    have hcoef : 1 + 2 * δp ≤ (1 + ε0) * (1 - η) := by nlinarith only [hδε, hηε, hε0h, hε0]
    have hgp_nn : 0 ≤ βl * gap * p := mul_nonneg (mul_nonneg hβ.le hgnn) hpnn
    exact (mul_le_mul_of_nonneg_right hcoef hgp_nn).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1η (by linarith only [hε0])) hgp_nn).trans_eq (by ring))
  have hsplit : (cα + βl * gap * p) / (1 - δp) ≤ (1 + 2 * δp) * (cα + βl * gap * p) := by
    rw [div_eq_mul_inv, mul_comm]; refine mul_le_mul_of_nonneg_right hinv ?_
    exact add_nonneg hc_nn (mul_nonneg (mul_nonneg hβ.le hgnn) hpnn)
  have hexp : (1 + 2 * δp) * (cα + βl * gap * p) = cα + 2 * δp * cα + (1 + 2 * δp) * (βl * gap * p) := by ring
  linarith only [h1, hsplit, hexp, h2δ_c, hB_fac]

/-- Pure-real tail arithmetic extracted from `window_lower_A`. -/
private lemma lowerA_finish {z3 z1 d_r Ql u v xc bma ε0 ε Bv S_good S_all Wv : ℝ}
    (hQp : 0 < Ql) (hWv : 0 < Wv) (hBnn : 0 ≤ Bv) (hε0_le : ε0 ≤ ε)
    (hgood_w : 1 / 2 * S_all ≤ S_good)
    (hsum_w_lo : Real.exp (z3 * u + v * d_r) ≤ S_all)
    (hW_avg : 1 / 2 * S_good * Real.exp (-(ε0 / 4) * Ql - (1 + ε0) * Bv) ≤ Wv)
    (hd_ge_xc : xc * Ql - z1 * bma ≤ d_r) (hd_le_xc : d_r ≤ xc * Ql) (hzb_pos : 0 < z1 * bma)
    (hl_line : pressure 0 - 3 * ε0 / 4 < z3 / Ql * u + v * xc - z1 / Ql * (|v| * bma) - Real.log 8 / Ql) :
    Ql * (pressure 0 - ε) - (1 + ε) * Bv ≤ Real.log Wv := by
  have h8_eq : (1 / 8 : ℝ) = Real.exp (-Real.log 8) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8)]; norm_num
  have hW_exp : Real.exp (z3 * u + v * d_r - Real.log 8 - (ε0 / 4) * Ql - (1 + ε0) * Bv) ≤ Wv := by
    have h4 : (1 / 4 : ℝ) * Real.exp (z3 * u + v * d_r) ≤ (1 / 2 : ℝ) * S_good := by
      linarith only [hgood_w, hsum_w_lo]
    have h8 : (1 / 8 : ℝ) * Real.exp (z3 * u + v * d_r) ≤ (1 / 2 : ℝ) * S_good := by
      linarith only [h4, Real.exp_pos (z3 * u + v * d_r)]
    have hmul := mul_le_mul_of_nonneg_right h8 (Real.exp_pos (-(ε0 / 4) * Ql - (1 + ε0) * Bv)).le
    have hL : Real.exp (z3 * u + v * d_r - Real.log 8 - (ε0 / 4) * Ql - (1 + ε0) * Bv) =
        (1 / 8 : ℝ) * Real.exp (z3 * u + v * d_r) * Real.exp (-(ε0 / 4) * Ql - (1 + ε0) * Bv) := by
      rw [h8_eq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    exact (hL.trans_le hmul).trans hW_avg
  have hlog := Real.log_le_log (Real.exp_pos _) hW_exp
  rw [Real.log_exp] at hlog
  have hvd : v * (xc * Ql) - |v| * (z1 * bma) ≤ v * d_r := by
    have h1 : |v * (d_r - xc * Ql)| ≤ |v| * (z1 * bma) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith only [hd_ge_xc], by linarith only [hd_le_xc, hzb_pos]⟩) (abs_nonneg v)
    linarith only [(abs_le.mp h1).1]
  have hQ_line : (pressure 0 - 3 * ε0 / 4) * Ql ≤ z3 * u + v * d_r - Real.log 8 := by
    have h1 := mul_lt_mul_of_pos_right hl_line hQp
    have hLHS : (z3 / Ql * u + v * xc - z1 / Ql * (|v| * bma) - Real.log 8 / Ql) * Ql =
        z3 * u + v * (xc * Ql) - |v| * (z1 * bma) - Real.log 8 := by field_simp [hQp.ne']
    linarith only [h1, hLHS, hvd]
  nlinarith only [hlog, hQ_line, hBnn, hε0_le, hQp]

/-- Window lower bound Case A: `∃ η > 0`, for all large `l` and `xc * Q β l ≤ p ≤ η * V (torus l)`,
`Q β l * (pressure 0 - ε) - (1 + ε) * Bval l (β l) p ≤ Real.log (W (torus l) (β l) p)`. -/
theorem window_lower_A {β : ℕ → ℝ} (hp : ∀ l, 0 < β l)
    (hβ : Tendsto β atTop atTop) (hh : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ l in atTop, ∀ p : ℕ, 2 * p ≤ V (torus l) →
      xc * Q β l ≤ (p : ℝ) → (p : ℝ) ≤ η * V (torus l) →
      Q β l * (pressure 0 - ε) - (1 + ε) * Bval l (β l) p ≤ Real.log (W (torus l) (β l) p) := by
  set ε0 : ℝ := min ε (1 / 2)
  have hε0 : 0 < ε0 := lt_min hε (by norm_num)
  have hε0_le : ε0 ≤ ε := min_le_left _ _
  have hε0_half : ε0 ≤ 1 / 2 := min_le_right _ _
  have hy : pressure 0 - ε0 / 2 < entropy xc := by rw [entropy_eq_pressure_zero le_rfl]; linarith
  obtain ⟨F, a, b, u, v, hF, ha_lt, hb_gt, hab, hy_line, hAv_a, hAv_b⟩ := choose_line xc_pos.le hy
  have ha_lt' : (a : ℝ) < xc * F ^ 3 := by
    rcases ha_lt with rfl | h
    · push_cast; exact mul_pos xc_pos (pow_pos hF 3)
    · exact h
  let m : ℕ → ℕ := fun l => Nat.floor (F * Real.sqrt (β l))
  let z : ℕ → ℕ := fun l => Nat.floor (R l / (F * Real.sqrt (β l)))
  have hsqrt_β : Tendsto (fun l => Real.sqrt (β l)) atTop atTop := Real.tendsto_sqrt_atTop.comp hβ
  have hFsqrt : Tendsto (fun l => F * Real.sqrt (β l)) atTop atTop := hsqrt_β.const_mul_atTop hF
  have hm_top : Tendsto m atTop atTop := tendsto_nat_floor_atTop.comp hFsqrt
  have hratio_m : Tendsto (fun l => (m l : ℝ) / Real.sqrt (β l)) atTop (𝓝 F) := by
    have hlo : Tendsto (fun l => F - 1 / Real.sqrt (β l)) atTop (𝓝 F) := by
      simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsqrt_β)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · exact Eventually.of_forall fun l => by
        have hs : 0 < Real.sqrt (β l) := Real.sqrt_pos.mpr (hp l)
        have hf := Nat.sub_one_lt_floor (F * Real.sqrt (β l))
        rw [show F - 1 / Real.sqrt (β l) = (F * Real.sqrt (β l) - 1) / Real.sqrt (β l) by field_simp [hs.ne']]
        exact div_le_div_of_nonneg_right hf.le hs.le
    · exact Eventually.of_forall fun l => by
        have hs : 0 < Real.sqrt (β l) := Real.sqrt_pos.mpr (hp l)
        exact (div_le_iff₀ hs).mpr (Nat.floor_le (by positivity))
  have hsqrt_over_R : Tendsto (fun l => Real.sqrt (β l) / R l) atTop (𝓝 0) := by
    have h0 := Real.continuous_sqrt.continuousAt.tendsto.comp hh
    rw [Real.sqrt_zero] at h0
    refine h0.congr fun l => ?_
    dsimp only [Function.comp_apply]
    rw [Real.sqrt_div (hp l).le, Real.sqrt_sq (R_pos l).le]
  have hR_over_Fsqrt : Tendsto (fun l => R l / (F * Real.sqrt (β l))) atTop atTop := by
    have h0 : Tendsto (fun l => F * (Real.sqrt (β l) / R l)) atTop (𝓝 0) := by
      simpa using hsqrt_over_R.const_mul F
    have hpos : ∀ᶠ l in atTop, 0 < F * (Real.sqrt (β l) / R l) :=
      Eventually.of_forall fun l => mul_pos hF (div_pos (Real.sqrt_pos.mpr (hp l)) (R_pos l))
    refine (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 hpos)).congr fun l => ?_
    dsimp; field_simp
  have hz_top : Tendsto z atTop atTop := tendsto_nat_floor_atTop.comp hR_over_Fsqrt
  have hz_ratio : Tendsto (fun l => (z l : ℝ) ^ 3 / Q β l) atTop (𝓝 (1 / F ^ 3)) := by
    have h1 : Tendsto (fun l => (z l : ℝ) / (R l / (F * Real.sqrt (β l)))) atTop (𝓝 1) := by
      have hlo : Tendsto (fun l => 1 - (R l / (F * Real.sqrt (β l)))⁻¹) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hR_over_Fsqrt)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [hR_over_Fsqrt.eventually_gt_atTop 0] with l hl
        have hf := Nat.sub_one_lt_floor (R l / (F * Real.sqrt (β l)))
        rw [show 1 - (R l / (F * Real.sqrt (β l)))⁻¹ = (R l / (F * Real.sqrt (β l)) - 1) / (R l / (F * Real.sqrt (β l))) by
          have hRl := R_pos l; have hsb := Real.sqrt_pos.mpr (hp l); field_simp [hl.ne', hRl.ne', hsb.ne', hF.ne']]
        exact div_le_div_of_nonneg_right hf.le hl.le
      · filter_upwards [hR_over_Fsqrt.eventually_gt_atTop 0] with l hl
        exact (div_le_iff₀ hl).mpr (by simpa using Nat.floor_le hl.le)
    have h3 : Tendsto (fun l => ((z l : ℝ) / (R l / (F * Real.sqrt (β l)))) ^ 3 / F ^ 3) atTop (𝓝 (1 / F ^ 3)) := by
      simpa using (h1.pow 3).div_const (F ^ 3)
    refine h3.congr fun l => ?_
    have hbl := hp l; have hRl := R_pos l
    unfold Q; rw [V_eq_R_pow, div_pow, div_pow, mul_pow]
    have hsq3 : Real.sqrt (β l) ^ 3 = β l ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast (Real.sqrt (β l)) 3, Real.sqrt_eq_rpow, ← Real.rpow_mul hbl.le]; norm_num
    rw [hsq3]; field_simp [hF.ne', hRl.ne', (Real.rpow_pos_of_pos hbl _).ne']
    rw [mul_assoc, ← Real.rpow_add hbl]; norm_num
  obtain ⟨Ca, hCa_nn, hEa⟩ := box_available_bd hp hβ hm_top hF hratio_m hAv_a
  obtain ⟨Cb, hCb_nn, hEb⟩ := box_available_bd hp hβ hm_top hF hratio_m hAv_b
  set Cmax : ℝ := max Ca Cb
  have hCmax_nn : 0 ≤ Cmax := le_trans hCa_nn (le_max_left _ _)
  set δp : ℝ := min (ε0 / 8) (ε0 * F ^ 3 / (16 * (Cmax + 1)))
  have hδp_pos : 0 < δp := lt_min (by positivity) (by positivity)
  have hδp_le1 : δp ≤ 1 / 4 := (min_le_left _ _).trans (by linarith only [hε0_half])
  set η : ℝ := min (ε0 / 8) (Real.sqrt (δp / 32768))
  have hη_pos : 0 < η := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hη_sq : 2 * η ^ 2 ≤ δp / 16384 := by
    have h1 : η ≤ Real.sqrt (δp / 32768) := min_le_right _ _
    have h2 := pow_le_pow_left₀ hη_pos.le h1 2
    rw [Real.sq_sqrt (by positivity)] at h2; linarith only [h2]
  have hη_le4 : η ≤ 1 / 4 := (min_le_left _ _).trans (by linarith only [hε0_half])
  have hba_pos : 0 < b - a := by
    have : (a : ℝ) < b := lt_trans ha_lt' hb_gt; exact_mod_cast (by linarith : (0 : ℝ) < (b : ℝ) - a)
  refine ⟨η, hη_pos, ?_⟩
  have hmR0 : Tendsto (fun l => (m l : ℝ) / R l) atTop (𝓝 0) := by
    have h0 : Tendsto (fun l => F * (Real.sqrt (β l) / R l)) atTop (𝓝 0) := by
      simpa using hsqrt_over_R.const_mul F
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun l => div_nonneg (Nat.cast_nonneg _) (R_pos l).le) (Eventually.of_forall fun l => ?_)
    have := Nat.floor_le (show 0 ≤ F * Real.sqrt (β l) by positivity)
    exact (div_le_div_of_nonneg_right this (R_pos l).le).trans_eq (by ring)
  have hz3_div_V : Tendsto (fun l => (z l : ℝ) ^ 3 / (V (torus l) : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun l => ((m l : ℝ) ^ 3)⁻¹) atTop (𝓝 0) := by
      have h1 := (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hm_top)).pow 3
      rw [zero_pow (by decide : 3 ≠ 0)] at h1
      exact h1.congr fun l => by dsimp; rw [inv_pow]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (Nat.cast_nonneg _)) ?_
    filter_upwards [hm_top.eventually_ge_atTop 1] with l hml
    have hmp : (0 : ℝ) < m l := by exact_mod_cast hml
    have hzm : (z l : ℝ) * m l ≤ R l := by
      have h1 : (z l : ℝ) ≤ R l / (F * Real.sqrt (β l)) := Nat.floor_le (div_pos (R_pos l) (mul_pos hF (Real.sqrt_pos.mpr (hp l)))).le
      have h2 : (m l : ℝ) ≤ F * Real.sqrt (β l) := Nat.floor_le (mul_pos hF (Real.sqrt_pos.mpr (hp l))).le
      have h3 := mul_le_mul h1 h2 hmp.le (div_pos (R_pos l) (mul_pos hF (Real.sqrt_pos.mpr (hp l)))).le
      rwa [div_mul_cancel₀ _ (mul_pos hF (Real.sqrt_pos.mpr (hp l))).ne'] at h3
    rw [V_eq_R_pow, ← one_div, div_le_div_iff₀ (pow_pos (R_pos l) 3) (pow_pos hmp 3)]
    have hpow := pow_le_pow_left₀ (by positivity) hzm 3
    rw [mul_pow] at hpow; linarith only [hpow]
  have hz_div_Q : Tendsto (fun l => (z l : ℝ) / Q β l) atTop (𝓝 0) := by
    have h0 : Tendsto (fun l => ((z l : ℝ) ^ 3 / Q β l) / (z l : ℝ) ^ 2) atTop (𝓝 0) :=
      hz_ratio.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp hz_top))
    refine h0.congr' ?_
    filter_upwards [hz_top.eventually_ge_atTop 1] with l hzl
    have hzp : (0 : ℝ) < z l := by exact_mod_cast hzl
    field_simp [hzp.ne']
  have hQ_top : Tendsto (Q β) atTop atTop := by
    have h0' : Tendsto (fun l => (Real.sqrt (β l) / R l) ^ 3) atTop (𝓝 0) := by
      have h1 := hsqrt_over_R.pow 3; rwa [zero_pow (by decide : 3 ≠ 0)] at h1
    have h2 := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      h0' (Eventually.of_forall fun l => div_pos (pow_pos (Real.sqrt_pos.mpr (hp l)) 3) (pow_pos (R_pos l) 3)
        |> fun h => by rwa [div_pow]))
    refine h2.congr fun l => ?_
    have hbl := hp l; have hRl := R_pos l
    dsimp only [Function.comp_apply]
    unfold Q; rw [V_eq_R_pow, div_pow, inv_div]
    have hsq3 : Real.sqrt (β l) ^ 3 = β l ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast (Real.sqrt (β l)) 3, Real.sqrt_eq_rpow, ← Real.rpow_mul hbl.le]; norm_num
    rw [hsq3, show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hbl.le, div_eq_mul_inv]
  have hlog8_Q : Tendsto (fun l => Real.log 8 / Q β l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hQ_top
  filter_upwards [hEa, hEb,
    hm_top.eventually_ge_atTop 1, hz_top.eventually_ge_atTop 2,
    (hmR0.pow 2).eventually (gt_mem_nhds (by rw [zero_pow (by decide : 2 ≠ 0)]; positivity :
      (0 : ℝ) ^ 2 < δp / (16384 * (4 * Real.pi ^ 2 * (b : ℝ) + 1)))),
    (hmR0.pow 2).eventually (gt_mem_nhds (by rw [zero_pow (by decide : 2 ≠ 0)]; positivity :
      (0 : ℝ) ^ 2 < 1 / (4 * Real.pi ^ 2 * (b : ℝ) + 1))),
    hz3_div_V.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δp / (16384 * (200 * (b : ℝ) ^ 2 * η + 1)))),
    (hz_ratio.mul_const (a : ℝ)).eventually (Iio_mem_nhds (show (1 / F ^ 3) * (a : ℝ) < xc by
      rw [one_div_mul_eq_div]; exact (div_lt_iff₀ (pow_pos hF 3)).mpr ha_lt')),
    (hz_ratio.mul_const (b : ℝ)).eventually (Ioi_mem_nhds (show xc < (1 / F ^ 3) * (b : ℝ) by
      rw [one_div_mul_eq_div]; exact (lt_div_iff₀ (pow_pos hF 3)).mpr hb_gt)),
    hz_ratio.eventually (Iio_mem_nhds (show 1 / F ^ 3 < 2 / F ^ 3 by
      exact div_lt_div_of_pos_right (by norm_num) (pow_pos hF 3))),
    ((((hz_ratio.mul_const u).add (tendsto_const_nhds (x := v * xc))).sub
      (hz_div_Q.mul_const (|v| * ((b - a : ℕ) : ℝ)))).sub hlog8_Q).eventually
      (Ioi_mem_nhds (show pressure 0 - 3 * ε0 / 4 <
          (1 / F ^ 3) * u + v * xc - 0 * (|v| * ((b - a : ℕ) : ℝ)) - 0 by linarith only [hy_line, hε0]))]
    with l hEal hEbl hml hzl hmR_err hmR_U hz3V_err hz_lo hz_hi hz_2 hl_line
  intro p h2p hp_xc hp_η
  have hzm : z l * m l ≤ l + 3 := by
    have hFs_pos : 0 < F * Real.sqrt (β l) := mul_pos hF (Real.sqrt_pos.mpr (hp l))
    have h1 : (z l : ℝ) ≤ R l / (F * Real.sqrt (β l)) := Nat.floor_le (div_nonneg (R_pos l).le hFs_pos.le)
    have h2 : (m l : ℝ) ≤ F * Real.sqrt (β l) := Nat.floor_le hFs_pos.le
    have h3 : (z l : ℝ) * (m l : ℝ) ≤ R l := by
      have := mul_le_mul h1 h2 (Nat.cast_nonneg _) (div_nonneg (R_pos l).le hFs_pos.le)
      rwa [div_mul_cancel₀ _ hFs_pos.ne'] at this
    exact_mod_cast (show ((z l * m l : ℕ) : ℝ) ≤ ((l + 3 : ℕ) : ℝ) by simpa [R] using h3)
  have hmlt : m l < l + 3 := by
    have : 2 * m l ≤ z l * m l := Nat.mul_le_mul_right _ hzl; omega
  have hVp : (0 : ℝ) < V (torus l) := by rw [V_eq_R_pow]; exact pow_pos (R_pos l) 3
  have hQp : 0 < Q β l := Q_pos hp l
  have hV8 : 8 ≤ V (torus l) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (l + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = V (torus l) := rfl
  have hza_le : (z l : ℝ) ^ 3 * a ≤ xc * Q β l := by
    have h1 := mul_lt_mul_of_pos_right hz_lo hQp
    have hL : (z l : ℝ) ^ 3 / Q β l * (a : ℝ) * Q β l = (z l : ℝ) ^ 3 * (a : ℝ) := by
      field_simp [hQp.ne']
    linarith only [h1, hL]
  have hz3b_gt : xc * Q β l < (z l : ℝ) ^ 3 * b := by
    have h1 := mul_lt_mul_of_pos_right hz_hi hQp
    have hR : (z l : ℝ) ^ 3 / Q β l * (b : ℝ) * Q β l = (z l : ℝ) ^ 3 * (b : ℝ) := by
      field_simp [hQp.ne']
    linarith only [h1, hR]
  -- Pick `nb ≤ z^2` columns with `kcol = b`, rest `kcol = a`, so `d = z * (z^2 * a + (b - a) * nb) ≤ xc * Q ≤ p`.
  have hzd_pos : 0 < (z l : ℝ) * ((b - a : ℕ) : ℝ) :=
    mul_pos (by exact_mod_cast (by omega : 0 < z l)) (by exact_mod_cast hba_pos)
  let nb : ℕ := Nat.floor ((xc * Q β l - (z l : ℝ) ^ 3 * a) / ((z l : ℝ) * ((b - a : ℕ) : ℝ)))
  let d : ℕ := z l ^ 3 * a + z l * (b - a) * nb
  have hd_le_xc : (d : ℝ) ≤ xc * Q β l := by
    have hnb_le := (le_div_iff₀ hzd_pos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hza_le) hzd_pos.le))
    dsimp [d]; push_cast; linarith only [hnb_le]
  have hd_ge_xc : xc * Q β l - (z l : ℝ) * ((b - a : ℕ) : ℝ) ≤ (d : ℝ) := by
    have hnb_gt := Nat.sub_one_lt_floor ((xc * Q β l - (z l : ℝ) ^ 3 * a) / ((z l : ℝ) * ((b - a : ℕ) : ℝ)))
    have hmul := mul_lt_mul_of_pos_right hnb_gt hzd_pos
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hzd_pos.ne'] at hmul
    dsimp [d]; push_cast; linarith only [hmul]
  have hd_le_p : d ≤ p := by exact_mod_cast hd_le_xc.trans hp_xc
  let h : ℕ := p - d
  have hdp : d + h = p := Nat.add_sub_of_le hd_le_p
  have hnb_le_z2 : nb ≤ z l ^ 2 := by
    have h1 : (z l : ℝ) * ((b - a : ℕ) : ℝ) * nb < (z l : ℝ) ^ 3 * ((b - a : ℕ) : ℝ) := by
      have : (d : ℝ) < (z l : ℝ) ^ 3 * b := hd_le_xc.trans_lt hz3b_gt
      dsimp [d] at this; push_cast at this; rw [Nat.cast_sub hab] at this ⊢; linarith only [this]
    exact_mod_cast (by nlinarith only [h1, hzd_pos] : (nb : ℝ) < (z l : ℝ) ^ 2).le
  let colIdx : Fin (z l) × Fin (z l) → ℕ := fun c => c.1.val * z l + c.2.val
  let kcol : Fin (z l) × Fin (z l) → ℕ := fun c => if colIdx c < nb then b else a
  let kb : blkIdx (z l) → ℕ := fun blk => kcol (blk.2.1, blk.2.2)
  have hkb_le : ∀ blk, kb blk ≤ b := fun blk => by dsimp [kb, kcol]; split_ifs <;> omega
  have hkcol_le : ∀ c, kcol c ≤ b := fun c => by dsimp [kcol]; split_ifs <;> omega
  have hcnt_nb : (Finset.univ.filter fun c : Fin (z l) × Fin (z l) => colIdx c < nb).card = nb := by
    refine (Finset.card_bij (fun c hc => (⟨colIdx c, (Finset.mem_filter.mp hc).2⟩ : Fin nb))
      (fun _ _ => Finset.mem_univ _)
      (fun c1 _ c2 _ he => by
        have hv : c1.1.val * z l + c1.2.val = c2.1.val * z l + c2.2.val := congrArg Fin.val he
        have hz0 : 0 < z l := by omega
        have hd1 : (c1.1.val * z l + c1.2.val) / z l = c1.1.val := by
          have := Nat.div_eq_of_lt c1.2.isLt; rw [mul_comm c1.1.val (z l), Nat.mul_add_div hz0, this]; omega
        have hd2 : (c2.1.val * z l + c2.2.val) / z l = c2.1.val := by
          have := Nat.div_eq_of_lt c2.2.isLt; rw [mul_comm c2.1.val (z l), Nat.mul_add_div hz0, this]; omega
        have hm1 : (c1.1.val * z l + c1.2.val) % z l = c1.2.val := by
          rw [mul_comm c1.1.val (z l), Nat.mul_add_mod, Nat.mod_eq_of_lt c1.2.isLt]
        have hm2 : (c2.1.val * z l + c2.2.val) % z l = c2.2.val := by
          rw [mul_comm c2.1.val (z l), Nat.mul_add_mod, Nat.mod_eq_of_lt c2.2.isLt]
        exact Prod.ext (Fin.ext (by rw [← hd1, ← hd2, hv])) (Fin.ext (by rw [← hm1, ← hm2, hv])))
      (fun r _ => ⟨(⟨r.val / z l, Nat.div_lt_of_lt_mul (lt_of_lt_of_le r.isLt (by rwa [← sq]))⟩,
        ⟨r.val % z l, Nat.mod_lt _ (by omega)⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp [colIdx]; rw [mul_comm, Nat.div_add_mod]; exact r.isLt⟩,
        Fin.ext (by dsimp [colIdx]; rw [mul_comm, Nat.div_add_mod])⟩)).trans (by simp)
  have hsum_kb : ∑ blk : blkIdx (z l), kb blk = d := by
    have hsum_c : ∑ c : Fin (z l) × Fin (z l), kcol c = nb * b + (z l ^ 2 - nb) * a := by
      have : ∀ c : Fin (z l) × Fin (z l), kcol c = (if colIdx c < nb then b else 0) + (if ¬(colIdx c < nb) then a else 0) :=
        fun c => by dsimp [kcol]; split_ifs <;> simp
      simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hcnt_nb]
      congr 2
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun c : Fin (z l) × Fin (z l) => colIdx c < nb)
      rw [hcnt_nb, show (Finset.univ : Finset (Fin (z l) × Fin (z l))).card = z l ^ 2 by simp [sq]] at this
      omega
    change ∑ blk : Fin (z l) × Fin (z l) × Fin (z l), kcol (blk.2.1, blk.2.2) = d
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hconst : ∑ _x : Fin (z l), ∑ c1 : Fin (z l), ∑ c2 : Fin (z l), kcol (c1, c2) =
        z l * ∑ c : Fin (z l) × Fin (z l), kcol c := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Fintype.sum_prod_type]
    rw [hconst, hsum_c]; dsimp [d]; zify [hab, hnb_le_z2]; ring
  -- Extract `EarnB` families on `a` and `b` and restrict to positive-mass entries.
  obtain ⟨Ia, instIa, fa0, ca0, hta0, hba0, hca0, hfa0, hsum_a0⟩ := hEal
  obtain ⟨Ib, instIb, fb0, cb0, htb0, hbb0, hcb0, hfb0, hsum_b0⟩ := hEbl
  let Ia' := {i : Ia // 0 < mass (fa0 i)}
  let Ib' := {i : Ib // 0 < mass (fb0 i)}
  let I : blkIdx (z l) → Type := fun blk => if colIdx (blk.2.1, blk.2.2) < nb then Ib' else Ia'
  have : ∀ blk, Fintype (I blk) := fun blk => by dsimp [I]; split_ifs <;> infer_instance
  have hI_eq_b : ∀ blk, colIdx (blk.2.1, blk.2.2) < nb → I blk = Ib' := fun blk h' => ite_eq_left h'
  have hI_eq_a : ∀ blk, ¬(colIdx (blk.2.1, blk.2.2) < nb) → I blk = Ia' := fun blk h' => ite_eq_right h'
  let fblk : (blk : blkIdx (z l)) → I blk → Config (rectBox (fun _ => m l)) → ℝ :=
    fun blk i => if h' : colIdx (blk.2.1, blk.2.2) < nb then fb0 (Equiv.cast (hI_eq_b blk h') i).1
      else fa0 (Equiv.cast (hI_eq_a blk h') i).1
  let cblk : (blk : blkIdx (z l)) → I blk → ℝ :=
    fun blk i => if h' : colIdx (blk.2.1, blk.2.2) < nb then cb0 (Equiv.cast (hI_eq_b blk h') i).1
      else ca0 (Equiv.cast (hI_eq_a blk h') i).1
  have hblk_mass_pos : ∀ blk i, 0 < mass (fblk blk i) := fun blk i => by
    dsimp only [fblk]; by_cases h' : colIdx (blk.2.1, blk.2.2) < nb
    · rw [dite_eq_left h']; exact (Equiv.cast (hI_eq_b blk h') i).2
    · rw [dite_eq_right h']; exact (Equiv.cast (hI_eq_a blk h') i).2
  have hblk_top : ∀ blk i, Top (kb blk) (fblk blk i) := fun blk i => by
    dsimp [fblk, kb, kcol]; split_ifs with h'
    · exact htb0 _
    · exact hta0 _
  have hblk_c : ∀ blk i, 0 ≤ cblk blk i ∧ cblk blk i ≤ Cmax := fun blk i => by
    dsimp [cblk]; split_ifs with h'
    · exact ⟨(hcb0 _).1, (hcb0 _).2.trans (le_max_right _ _)⟩
    · exact ⟨(hca0 _).1, (hca0 _).2.trans (le_max_left _ _)⟩
  have hblk_en : ∀ blk i, form (rectBox (fun _ => m l)) (deficitWall (rectBox (fun _ => m l))) (β l) 0 (fblk blk i) ≤
      cblk blk i * mass (fblk blk i) := fun blk i => by
    dsimp [fblk, cblk]; split_ifs with h'
    · exact hfb0 _
    · exact hfa0 _
  have hblk_bess : ∀ blk w, ∑ i : I blk, dotProduct w (fblk blk i) ^ 2 ≤ mass w := fun blk w => by
    by_cases h' : colIdx (blk.2.1, blk.2.2) < nb
    · let e : I blk ≃ Ib' := Equiv.cast (hI_eq_b blk h')
      rw [← Equiv.sum_comp e.symm]
      have heq_f : ∀ i : Ib', dotProduct w (fblk blk (e.symm i)) ^ 2 = dotProduct w (fb0 i.1) ^ 2 := fun i => by
        dsimp only [fblk]; rw [dite_eq_left h']; congr 2; exact congrArg (fun x : Ib' => fb0 x.1) (e.apply_symm_apply i)
      refine (Finset.sum_congr rfl fun i _ => heq_f i).trans_le ?_
      rw [show (∑ i : Ib', dotProduct w (fb0 i.1) ^ 2) =
          ∑ i ∈ Finset.univ.filter (fun i : Ib => 0 < mass (fb0 i)), dotProduct w (fb0 i) ^ 2 from
        Finset.sum_bij (fun i _ => i.1) (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
          (fun _ _ _ _ he => Subtype.ext he)
          (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _).trans (hbb0 w)
    · let e : I blk ≃ Ia' := Equiv.cast (hI_eq_a blk h')
      rw [← Equiv.sum_comp e.symm]
      have heq_f : ∀ i : Ia', dotProduct w (fblk blk (e.symm i)) ^ 2 = dotProduct w (fa0 i.1) ^ 2 := fun i => by
        dsimp only [fblk]; rw [dite_eq_right h']; congr 2; exact congrArg (fun x : Ia' => fa0 x.1) (e.apply_symm_apply i)
      refine (Finset.sum_congr rfl fun i _ => heq_f i).trans_le ?_
      rw [show (∑ i : Ia', dotProduct w (fa0 i.1) ^ 2) =
          ∑ i ∈ Finset.univ.filter (fun i : Ia => 0 < mass (fa0 i)), dotProduct w (fa0 i) ^ 2 from
        Finset.sum_bij (fun i _ => i.1) (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
          (fun _ _ _ _ he => Subtype.ext he)
          (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _).trans (hba0 w)
  have hblk_sum : ∀ blk, Real.exp (u + v * (kb blk : ℝ)) ≤
      ∑ i : I blk, mass (fblk blk i) * Real.exp (-cblk blk i) := fun blk => by
    have hdrop : ∀ (J : Type) [Fintype J] (f : J → Config (rectBox (fun _ => m l)) → ℝ) (c : J → ℝ),
        ∑ i : J, mass (f i) * Real.exp (-c i) =
        ∑ i : {i : J // 0 < mass (f i)}, mass (f i.1) * Real.exp (-c i.1) := fun J _ f c => by
      have h1 : ∑ i : J, mass (f i) * Real.exp (-c i) =
          ∑ i ∈ Finset.univ.filter (fun i : J => 0 < mass (f i)), mass (f i) * Real.exp (-c i) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hni => ?_).symm
        have hle : mass (f i) ≤ 0 := not_lt.mp fun hpos => hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
        have hnn : 0 ≤ mass (f i) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        rw [le_antisymm hle hnn, zero_mul]
      rw [h1]
      exact (Finset.sum_bij (fun i _ => i.1) (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ he => Subtype.ext he)
        (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)).symm
    dsimp only [kb, kcol]; by_cases h' : colIdx (blk.2.1, blk.2.2) < nb
    · rw [ite_eq_left h']; let e : I blk ≃ Ib' := Equiv.cast (hI_eq_b blk h')
      refine hsum_b0.trans_eq ((hdrop Ib fb0 cb0).trans ?_)
      rw [← Equiv.sum_comp e.symm]
      exact Finset.sum_congr rfl fun i _ => by
        dsimp only [fblk, cblk]; rw [dite_eq_left h', dite_eq_left h']
        exact congrArg (fun x : Ib' => mass (fb0 x.1) * Real.exp (-cb0 x.1)) (e.apply_symm_apply i).symm
    · rw [ite_eq_right h']; let e : I blk ≃ Ia' := Equiv.cast (hI_eq_a blk h')
      refine hsum_a0.trans_eq ((hdrop Ia fa0 ca0).trans ?_)
      rw [← Equiv.sum_comp e.symm]
      exact Finset.sum_congr rfl fun i _ => by
        dsimp only [fblk, cblk]; rw [dite_eq_right h', dite_eq_right h']
        exact congrArg (fun x : Ia' => mass (fa0 x.1) * Real.exp (-ca0 x.1)) (e.apply_symm_apply i).symm
  -- Index set `Idx = ∀ blk, I blk`, normalized copies `gblk`, weights `Pα`, costs `cα`, `wα = Pα * exp(-cα)`.
  let Idx := ∀ blk : blkIdx (z l), I blk
  let gblk : (blk : blkIdx (z l)) → I blk → Config (rectBox (fun _ => m l)) → ℝ :=
    fun blk i A => (Real.sqrt (mass (fblk blk i)))⁻¹ * fblk blk i A
  have hg_mass : ∀ blk i, mass (gblk blk i) = 1 := fun blk i => by
    have hmp := hblk_mass_pos blk i
    unfold mass dotProduct gblk
    calc ∑ A, ((Real.sqrt (mass (fblk blk i)))⁻¹ * fblk blk i A) * ((Real.sqrt (mass (fblk blk i)))⁻¹ * fblk blk i A)
        = (Real.sqrt (mass (fblk blk i)))⁻¹ ^ 2 * ∑ A, fblk blk i A * fblk blk i A := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 1 := by
            change (Real.sqrt (mass (fblk blk i)))⁻¹ ^ 2 * mass (fblk blk i) = 1
            rw [inv_pow, Real.sq_sqrt hmp.le, inv_mul_cancel₀ hmp.ne']
  have hg_top : ∀ blk i, Top (kb blk) (gblk blk i) := fun blk i =>
    ⟨fun A hA => by dsimp [gblk]; rw [(hblk_top blk i).1 A hA, mul_zero],
     fun A => by
      dsimp [gblk]
      have h0 : ∑ x, (if x ∈ A then (0 : ℝ) else fblk blk i (insert x A)) = 0 := (hblk_top blk i).2 A
      have hpull : (∑ x, if x ∈ A then (0 : ℝ) else (Real.sqrt (mass (fblk blk i)))⁻¹ * fblk blk i (insert x A)) =
          (Real.sqrt (mass (fblk blk i)))⁻¹ * ∑ x, (if x ∈ A then (0 : ℝ) else fblk blk i (insert x A)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      rw [hpull, h0, mul_zero]⟩
  have hg_en : ∀ blk i, form (rectBox (fun _ => m l)) (deficitWall (rectBox (fun _ => m l))) (β l) 0 (gblk blk i) ≤
      cblk blk i := fun blk i => by
    have hmp := hblk_mass_pos blk i
    have hsc : form (rectBox (fun _ => m l)) (deficitWall (rectBox (fun _ => m l))) (β l) 0 (gblk blk i) =
        (mass (fblk blk i))⁻¹ * form (rectBox (fun _ => m l)) (deficitWall (rectBox (fun _ => m l))) (β l) 0 (fblk blk i) := by
      unfold form gblk; simp only [zero_mul, zero_add]
      have h1 : ∀ e A, ((Real.sqrt (mass (fblk blk i)))⁻¹ * fblk blk i (exchange e A) -
          (Real.sqrt (mass (fblk blk i)))⁻¹ * fblk blk i A) ^ 2 =
          (mass (fblk blk i))⁻¹ * (fblk blk i (exchange e A) - fblk blk i A) ^ 2 := fun e A => by
        rw [← mul_sub, mul_pow, inv_pow, Real.sq_sqrt hmp.le]
      have h2 : ∀ A, deficitWall (rectBox (fun _ => m l)) A *
          ((Real.sqrt (mass (fblk blk i)))⁻¹ * fblk blk i A) ^ 2 =
          (mass (fblk blk i))⁻¹ * (deficitWall (rectBox (fun _ => m l)) A * fblk blk i A ^ 2) := fun A => by
        rw [mul_pow, inv_pow, Real.sq_sqrt hmp.le]; ring
      have hsum_e : ∑ e, ∑ A, ((Real.sqrt (mass (fblk blk i)))⁻¹ * fblk blk i (exchange e A) -
            (Real.sqrt (mass (fblk blk i)))⁻¹ * fblk blk i A) ^ 2 =
          (mass (fblk blk i))⁻¹ * ∑ e, ∑ A, (fblk blk i (exchange e A) - fblk blk i A) ^ 2 := by
        simp_rw [h1, ← Finset.mul_sum]
      have hsum_w : ∑ A, β l * deficitWall (rectBox (fun _ => m l)) A *
            ((Real.sqrt (mass (fblk blk i)))⁻¹ * fblk blk i A) ^ 2 =
          (mass (fblk blk i))⁻¹ * ∑ A, β l * deficitWall (rectBox (fun _ => m l)) A * fblk blk i A ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ => ?_
        rw [mul_pow, inv_pow, Real.sq_sqrt hmp.le]; ring
      rw [hsum_e, hsum_w]; ring
    rw [hsc, inv_mul_le_iff₀ hmp]; linarith only [hblk_en blk i]
  let Pα : Idx → ℝ := fun α => ∏ blk, mass (fblk blk (α blk))
  let cα : Idx → ℝ := fun α => ∑ blk, cblk blk (α blk)
  let wα : Idx → ℝ := fun α => Pα α * Real.exp (-cα α)
  have hPα_pos : ∀ α, 0 < Pα α := fun α => Finset.prod_pos fun blk _ => hblk_mass_pos blk (α blk)
  have hwα_pos : ∀ α, 0 < wα α := fun α => mul_pos (hPα_pos α) (Real.exp_pos _)
  have hcα_bd : ∀ α, 0 ≤ cα α ∧ cα α ≤ Cmax * (z l : ℝ) ^ 3 := fun α => by
    refine ⟨Finset.sum_nonneg fun blk _ => (hblk_c blk (α blk)).1, ?_⟩
    calc ∑ blk : blkIdx (z l), cblk blk (α blk)
        ≤ ∑ _blk : blkIdx (z l), Cmax := Finset.sum_le_sum fun blk _ => (hblk_c blk (α blk)).2
      _ = (Fintype.card (blkIdx (z l)) : ℝ) * Cmax := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = Cmax * (z l : ℝ) ^ 3 := by
            have hc : Fintype.card (blkIdx (z l)) = z l ^ 3 := by
              change Fintype.card (Fin (z l) × Fin (z l) × Fin (z l)) = z l ^ 3
              simp only [Fintype.card_prod, Fintype.card_fin]; ring
            rw [hc]; push_cast; ring
  have hsum_w_lo : Real.exp ((z l : ℝ) ^ 3 * u + v * (d : ℝ)) ≤ ∑ α : Idx, wα α := by
    have hprod_eq : ∑ α : Idx, wα α = ∏ blk : blkIdx (z l), ∑ i : I blk, mass (fblk blk i) * Real.exp (-cblk blk i) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      dsimp [wα, Pα, cα]; rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
    have hsum_exp : (z l : ℝ) ^ 3 * u + v * (d : ℝ) = ∑ blk : blkIdx (z l), (u + v * (kb blk : ℝ)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ]
      have hc : Fintype.card (blkIdx (z l)) = z l ^ 3 := by
        change Fintype.card (Fin (z l) × Fin (z l) × Fin (z l)) = z l ^ 3
        simp only [Fintype.card_prod, Fintype.card_fin]; ring
      have hd_cast : ∑ blk : blkIdx (z l), (kb blk : ℝ) = (d : ℝ) := by exact_mod_cast hsum_kb
      rw [hc, hd_cast, nsmul_eq_mul]; push_cast; ring
    rw [hprod_eq, hsum_exp, Real.exp_sum]
    have hprod_le : ∀ s : Finset (blkIdx (z l)),
        ∏ blk ∈ s, Real.exp (u + v * (kb blk : ℝ)) ≤
        ∏ blk ∈ s, ∑ i : I blk, mass (fblk blk i) * Real.exp (-cblk blk i) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hblk_sum a) ih
          (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
          (Finset.sum_nonneg fun i _ => mul_nonneg (hblk_mass_pos a i).le (Real.exp_pos _).le)
    exact hprod_le Finset.univ
  -- Define longitudinal twist phases `ω₊, ω₋` and error functional `errFn s α`.
  let ωs : Bool → X (torus l) → ℂ := fun sgn x =>
    Complex.exp ((if sgn then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * ((x 0).val : ℂ) / R l))
  have hω_norm : ∀ sgn x, ‖ωs sgn x‖ = 1 := fun sgn x => by
    dsimp only [ωs]
    cases sgn
    · rw [show (if false = true then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * ((x 0).val : ℂ) / R l) =
          Complex.I * ((-(2 * Real.pi * ((x 0).val : ℝ) / R l) : ℝ) : ℂ) by
          simp only [Bool.false_eq_true, ite_false, neg_mul, one_mul, Complex.ofReal_neg, Complex.ofReal_mul,
            Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_natCast]; ring,
        Complex.norm_exp_I_mul_ofReal]
    · rw [show (if true = true then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * ((x 0).val : ℂ) / R l) =
          Complex.I * ((2 * Real.pi * ((x 0).val : ℝ) / R l : ℝ) : ℂ) by
          simp only [ite_true, one_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
            Complex.ofReal_natCast]; ring,
        Complex.norm_exp_I_mul_ofReal]
  have hω_p : ωs true = fun x => Complex.exp (2 * Real.pi * Complex.I * ((x 0).val : ℂ) / R l) := by
    funext x; simp [ωs]
  have hω_m : ωs false = fun x => Complex.exp (-(2 * Real.pi * Complex.I * ((x 0).val : ℂ) / R l)) := by
    funext x; simp [ωs]
  let φg : (Fin (z l) × Fin (z l) → ZMod (l + 3)) → Idx → CState l :=
    fun s α => prodBlocks (by omega) hzm s (fun blk => gblk blk (α blk))
  let φf : (Fin (z l) × Fin (z l) → ZMod (l + 3)) → Idx → CState l :=
    fun s α => prodBlocks (by omega) hzm s (fun blk => fblk blk (α blk))
  let ψg : (Fin (z l) × Fin (z l) → ZMod (l + 3)) → Idx → CState l :=
    fun s α => ((Real.sqrt (chainNormSq (V (torus l)) d h))⁻¹ : ℂ) • LmC^[h] (φg s α)
  let ψf : (Fin (z l) × Fin (z l) → ZMod (l + 3)) → Idx → CState l :=
    fun s α => ((Real.sqrt (chainNormSq (V (torus l)) d h))⁻¹ : ℂ) • LmC^[h] (φf s α)
  have hCpos : 0 < chainNormSq (V (torus l)) d h := chainNormSq_pos (by omega)
  have hφf_eq : ∀ s α, φf s α = (Real.sqrt (Pα α) : ℂ) • φg s α := fun s α => by
    funext A; simp only [Pi.smul_apply, smul_eq_mul]; dsimp [φf, φg, prodBlocks]
    split_ifs
    · have hsr : Real.sqrt (Pα α) = ∏ blk, Real.sqrt (mass (fblk blk (α blk))) :=
        Real.sqrt_prod _ fun blk _ => (hblk_mass_pos blk (α blk)).le
      rw [hsr, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun blk _ => ?_
      dsimp [gblk]; push_cast
      have hne : (Real.sqrt (mass (fblk blk (α blk))) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (hblk_mass_pos blk (α blk))).ne'
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    all_goals first | (exfalso; exact ‹¬ _› ‹_›) | ring
  have hψf_eq : ∀ s α, ψf s α = (Real.sqrt (Pα α) : ℂ) • ψg s α := fun s α => by
    funext A; dsimp [ψf, ψg]; rw [hφf_eq, LmC_pow_smul]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hψg_norm : ∀ s α, cnormSq (ψg s α) = 1 := fun s α => by
    dsimp [ψg]
    have hsp : ∀ A : Config (torus l), A.card ≠ d → φg s α A = 0 := fun A hA =>
      prodBlocks_supp (by omega) hzm s kb _ (fun blk => hg_top blk (α blk)) A (by rwa [hsum_kb])
    have htp : LpC (φg s α) = 0 :=
      prodBlocks_top (by omega) hzm s kb _ (fun blk => hg_top blk (α blk))
    rw [cnormSq_smul, cnormSq_LmC_pow hsp htp,
      prodBlocks_cnormSq, Finset.prod_eq_one fun blk _ => hg_mass blk (α blk), mul_one,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hCpos.le, inv_mul_cancel₀ hCpos.ne']
  have hψg_en : ∀ s α, β l * hFormC (ψg s α) ≤ cα α := fun s α => by
    dsimp [ψg]
    have hsp : ∀ A : Config (torus l), A.card ≠ d → φg s α A = 0 := fun A hA =>
      prodBlocks_supp (by omega) hzm s kb _ (fun blk => hg_top blk (α blk)) A (by rwa [hsum_kb])
    have htp : LpC (φg s α) = 0 :=
      prodBlocks_top (by omega) hzm s kb _ (fun blk => hg_top blk (α blk))
    have hfeq : hFormC (LmC^[h] (φg s α)) = chainNormSq (V (torus l)) d h * hFormC (φg s α) :=
      hFormC_LmC_pow_top hsp htp
    rw [hFormC_smul, hfeq,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hCpos.le, ← mul_assoc (chainNormSq (V (torus l)) d h)⁻¹,
      inv_mul_cancel₀ hCpos.ne', one_mul]
    refine (prodBlocks_energy (by omega) hmlt hzm s kb _ (fun blk => hg_top blk (α blk)) (hp l).le).trans ?_
    refine Finset.sum_le_sum fun blk _ => ?_
    rw [Finset.prod_eq_one fun blk' _ => hg_mass blk' (α blk'), mul_one]
    exact hg_en blk (α blk)
  -- Error bound averaged over all column shifts `s`.
  let errFn : (Fin (z l) × Fin (z l) → ZMod (l + 3)) → Idx → ℝ := fun s α =>
    2 * (cnormSq (TC (ωs true) (ψg s α)) / (V (torus l) : ℝ) +
         cnormSq (TC (ωs false) (ψg s α)) / (V (torus l) : ℝ))
  have herr_avg : ∀ α, (∑ s : Fin (z l) × Fin (z l) → ZMod (l + 3), errFn s α) /
      ((l + 3 : ℝ) ^ (z l ^ 2)) ≤ δp / 2 := fun α => by
    have hsmU : 4 * Real.pi ^ 2 * (b : ℝ) * ((m l : ℝ) / R l) ^ 2 ≤ 1 := by
      have : (m l : ℝ) ^ 2 / R l ^ 2 < 1 / (4 * Real.pi ^ 2 * (b : ℝ) + 1) := by
        simpa [div_pow] using hmR_U
      have h1 := mul_lt_mul_of_pos_left this (show 0 < 4 * Real.pi ^ 2 * (b : ℝ) + 1 by positivity)
      rw [mul_one_div_cancel (by positivity)] at h1
      have hsq_nn : 0 ≤ (m l : ℝ) ^ 2 / R l ^ 2 := by positivity
      rw [div_pow]
      have hle : 4 * Real.pi ^ 2 * (b : ℝ) * ((m l : ℝ) ^ 2 / R l ^ 2) ≤
          (4 * Real.pi ^ 2 * (b : ℝ) + 1) * ((m l : ℝ) ^ 2 / R l ^ 2) := by
        linarith only [hsq_nn]
      exact hle.trans h1.le
    have hper_sgn : ∀ sgn : Bool,
        (∑ s : Fin (z l) × Fin (z l) → ZMod (l + 3), cnormSq (TC (ωs sgn) (ψg s α)) / (V (torus l) : ℝ)) /
        ((l + 3 : ℝ) ^ (z l ^ 2)) ≤ δp / 16 := fun sgn => by
      have hpt : ∀ s, cnormSq (TC (ωs sgn) (ψg s α)) / (V (torus l) : ℝ) ≤
          256 * (4 * Real.pi ^ 2 * (b : ℝ) * ((m l : ℝ) / R l) ^ 2 +
            η * (cnormSq (ZC (ωs sgn) (φg s α)) / (V (torus l) : ℝ)) +
            2 * η ^ 2) := fun s => by
        have h6 := ex6_bound (ωs sgn)
          (fun A hA => prodBlocks_supp (by omega) hzm s kb _ (fun blk => hg_top blk (α blk)) A (by rwa [hsum_kb]))
          (prodBlocks_top (by omega) hzm s kb _ (fun blk => hg_top blk (α blk)))
          (by
            have h4p : 4 * (p : ℝ) ≤ (V (torus l) : ℝ) := by
              have h1 := mul_le_mul_of_nonneg_left hη_le4 (Nat.cast_nonneg (α := ℝ) (V (torus l)))
              linarith only [hp_η, h1]
            exact_mod_cast (show ((4 * (d + h) : ℕ) : ℝ) ≤ (V (torus l) : ℝ) by rw [hdp]; push_cast; exact h4p))
          hV8
        have hT := ex5_T_bound (by omega) hzm s kb hkb_le (fun blk => gblk blk (α blk))
          (fun blk => hg_top blk (α blk)) sgn
        have hU := ex5_U_bound (by omega) hzm s kb hkb_le (fun blk => gblk blk (α blk))
          (fun blk => hg_top blk (α blk)) sgn hsmU
        have hφn : cnormSq (φg s α) = 1 := by
          rw [prodBlocks_cnormSq]; exact Finset.prod_eq_one fun blk _ => hg_mass blk (α blk)
        dsimp only at hT hU; rw [hφn, mul_one] at hT hU
        have hhN : (h : ℝ) / (V (torus l) : ℝ) ≤ η := by
          have : (h : ℝ) ≤ p := by exact_mod_cast (by omega : h ≤ p)
          exact (div_le_iff₀ hVp).mpr (this.trans hp_η)
        have hhh : 0 ≤ (h : ℝ) / (V (torus l) : ℝ) := by positivity
        have hZnn : 0 ≤ cnormSq (ZC (ωs sgn) (φg s α)) / (V (torus l) : ℝ) :=
          div_nonneg (cnormSq_nonneg _) hVp.le
        have hh_sq : ((h : ℝ) / (V (torus l) : ℝ)) ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hhh hhN 2
        have h1_u : (h : ℝ) / (V (torus l) : ℝ) * (cnormSq (ZC (ωs sgn) (φg s α)) / (V (torus l) : ℝ)) ≤
            η * (cnormSq (ZC (ωs sgn) (φg s α)) / (V (torus l) : ℝ)) :=
          mul_le_mul_of_nonneg_right hhN hZnn
        have hT_eq : cnormSq (TC (ωs sgn) (ψg s α)) / (V (torus l) : ℝ) ≤
            256 * (cnormSq (TC (ωs sgn) (φg s α)) / (V (torus l) : ℝ) +
              (h : ℝ) / (V (torus l) : ℝ) * (cnormSq (ZC (ωs sgn) (φg s α)) / (V (torus l) : ℝ)) +
              2 * ((h : ℝ) / (V (torus l) : ℝ)) ^ 2) := by
          have h2 : ((h : ℝ) / (V (torus l) : ℝ)) ^ 2 *
                (cnormSq (UC (ωs sgn) (φg s α)) / (V (torus l) : ℝ)) ≤
              2 * ((h : ℝ) / (V (torus l) : ℝ)) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hU (sq_nonneg ((h : ℝ) / (V (torus l) : ℝ)))
            exact this.trans_eq (mul_comm _ _)
          have h6' : cnormSq (TC (ωs sgn) (ψg s α)) / (V (torus l) : ℝ) ≤
              256 * (cnormSq (TC (ωs sgn) (φg s α)) / (V (torus l) : ℝ) +
                (h : ℝ) / (V (torus l) : ℝ) * (cnormSq (ZC (ωs sgn) (φg s α)) / (V (torus l) : ℝ)) +
                ((h : ℝ) / (V (torus l) : ℝ)) ^ 2 *
                  (cnormSq (UC (ωs sgn) (φg s α)) / (V (torus l) : ℝ))) := h6
          linarith only [h6', h2]
        have hT' : cnormSq (TC (ωs sgn) (φg s α)) / (V (torus l) : ℝ) ≤ 4 * Real.pi ^ 2 * (b : ℝ) * ((m l : ℝ) / R l) ^ 2 := hT
        have hsm_le : cnormSq (TC (ωs sgn) (φg s α)) / (V (torus l) : ℝ) +
            (h : ℝ) / (V (torus l) : ℝ) * (cnormSq (ZC (ωs sgn) (φg s α)) / (V (torus l) : ℝ)) +
            2 * ((h : ℝ) / (V (torus l) : ℝ)) ^ 2 ≤
            4 * Real.pi ^ 2 * (b : ℝ) * ((m l : ℝ) / R l) ^ 2 +
            η * (cnormSq (ZC (ωs sgn) (φg s α)) / (V (torus l) : ℝ)) + 2 * η ^ 2 := by
          linarith only [hT', h1_u, hh_sq]
        have hsm256 := mul_le_mul_of_nonneg_left hsm_le (by norm_num : (0 : ℝ) ≤ 256)
        have hT_eq' : cnormSq (TC (ωs sgn) (ψg s α)) / (V (torus l) : ℝ) ≤
            256 * (cnormSq (TC (ωs sgn) (φg s α)) / (V (torus l) : ℝ) +
              (h : ℝ) / (V (torus l) : ℝ) * (cnormSq (ZC (ωs sgn) (φg s α)) / (V (torus l) : ℝ)) +
              2 * ((h : ℝ) / (V (torus l) : ℝ)) ^ 2) := hT_eq
        exact hT_eq'.trans hsm256
      have hZavg := ex5_Z_avg_bound hzl hml hzm kcol hkcol_le (fun blk => gblk blk (α blk))
        (fun blk => hg_top blk (α blk)) (fun blk => hg_mass blk (α blk)) sgn
      have hcard_s : (Finset.univ : Finset (Fin (z l) × Fin (z l) → ZMod (l + 3))).card = (l + 3) ^ (z l ^ 2) := by
        simp [ZMod.card, Fintype.card_prod, sq]
      have hsum_bd := div_le_div_of_nonneg_right (Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hpt s)
        (by positivity : (0 : ℝ) ≤ (l + 3 : ℝ) ^ (z l ^ 2))
      rw [← Finset.mul_sum, mul_div_assoc] at hsum_bd
      have hinner : (∑ s : Fin (z l) × Fin (z l) → ZMod (l + 3),
            (4 * Real.pi ^ 2 * (b : ℝ) * ((m l : ℝ) / R l) ^ 2 +
             η * (cnormSq (ZC (ωs sgn) (φg s α)) / (V (torus l) : ℝ)) + 2 * η ^ 2)) /
          ((l + 3 : ℝ) ^ (z l ^ 2)) ≤
          4 * Real.pi ^ 2 * (b : ℝ) * ((m l : ℝ) / R l) ^ 2 +
          η * (200 * (b : ℝ) ^ 2 * (z l : ℝ) ^ 3 / (V (torus l) : ℝ)) + 2 * η ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
          hcard_s, nsmul_eq_mul, nsmul_eq_mul, add_div, add_div]
        have hcard_r : (((l + 3) ^ (z l ^ 2) : ℕ) : ℝ) = (l + 3 : ℝ) ^ (z l ^ 2) := by push_cast; rfl
        rw [hcard_r, mul_div_cancel_left₀ _ (by positivity), mul_div_cancel_left₀ _ (by positivity)]
        have hZterm : (∑ s, η * (cnormSq (ZC (ωs sgn) (φg s α)) / (V (torus l) : ℝ))) /
            ((l + 3 : ℝ) ^ (z l ^ 2)) ≤
            η * (200 * (b : ℝ) ^ 2 * (z l : ℝ) ^ 3 / (V (torus l) : ℝ)) := by
          rw [← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc, div_right_comm]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hZavg hVp.le) hη_pos.le
        linarith only [hZterm]
      have hT1 : 4 * Real.pi ^ 2 * (b : ℝ) * ((m l : ℝ) / R l) ^ 2 ≤ δp / 16384 := by
        have h1 := mul_lt_mul_of_pos_left hmR_err (show 0 < 4 * Real.pi ^ 2 * (b : ℝ) + 1 by positivity)
        rw [show (4 * Real.pi ^ 2 * (b : ℝ) + 1) * (δp / (16384 * (4 * Real.pi ^ 2 * (b : ℝ) + 1))) = δp / 16384 by field_simp] at h1
        have hsq_nn : 0 ≤ ((m l : ℝ) / R l) ^ 2 := by positivity
        linarith only [h1, hsq_nn]
      have hT2 : η * (200 * (b : ℝ) ^ 2 * (z l : ℝ) ^ 3 / (V (torus l) : ℝ)) ≤ δp / 16384 := by
        have h1 := mul_lt_mul_of_pos_left hz3V_err (show 0 < 200 * (b : ℝ) ^ 2 * η + 1 by positivity)
        rw [show (200 * (b : ℝ) ^ 2 * η + 1) * (δp / (16384 * (200 * (b : ℝ) ^ 2 * η + 1))) = δp / 16384 by field_simp] at h1
        have hz3nn : 0 ≤ (z l : ℝ) ^ 3 / (V (torus l) : ℝ) := by positivity
        have heq : η * (200 * (b : ℝ) ^ 2 * (z l : ℝ) ^ 3 / (V (torus l) : ℝ)) =
            (200 * (b : ℝ) ^ 2 * η) * ((z l : ℝ) ^ 3 / (V (torus l) : ℝ)) := by ring
        rw [heq]; linarith only [h1, hz3nn]
      linarith only [hsum_bd, hinner, hT1, hT2, hη_sq, hδp_pos]
    dsimp [errFn]; rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_div_assoc, add_div]
    linarith only [hper_sgn true, hper_sgn false, hδp_pos]
  -- Pick `s0` minimizing `∑ α, wα α * errFn s α`.
  have hS_ne : (Finset.univ : Finset (Fin (z l) × Fin (z l) → ZMod (l + 3))).Nonempty :=
    ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨s0, _, hs0_min⟩ := Finset.exists_min_image Finset.univ
    (fun s => ∑ α : Idx, wα α * errFn s α) hS_ne
  have hs0_bd : ∑ α : Idx, wα α * errFn s0 α ≤ (δp / 2) * ∑ α : Idx, wα α := by
    have hcard_s : ((Finset.univ : Finset (Fin (z l) × Fin (z l) → ZMod (l + 3))).card : ℝ) =
        (l + 3 : ℝ) ^ (z l ^ 2) := by
      have hc : (Finset.univ : Finset (Fin (z l) × Fin (z l) → ZMod (l + 3))).card = (l + 3) ^ (z l ^ 2) := by
        simp [ZMod.card, Fintype.card_prod, sq]
      rw [hc]; push_cast; rfl
    have hsum_min : (l + 3 : ℝ) ^ (z l ^ 2) * ∑ α : Idx, wα α * errFn s0 α ≤
        ∑ s, ∑ α : Idx, wα α * errFn s α := by
      rw [← hcard_s, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun s hs => hs0_min s hs
    have havg : (∑ s, ∑ α : Idx, wα α * errFn s α) / ((l + 3 : ℝ) ^ (z l ^ 2)) ≤
        (δp / 2) * ∑ α : Idx, wα α := by
      rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_le_sum fun α _ => ?_
      rw [← Finset.mul_sum, mul_div_assoc, mul_comm (δp / 2)]
      exact mul_le_mul_of_nonneg_left (herr_avg α) (hwα_pos α).le
    have hpos : (0 : ℝ) < (l + 3 : ℝ) ^ (z l ^ 2) := by positivity
    have h1 := (div_le_div_of_nonneg_right hsum_min hpos.le).trans havg
    rwa [mul_div_cancel_left₀ _ hpos.ne'] at h1
  -- Markov split: `good = {α | errFn s0 α ≤ δp}` carries at least half the weight!
  let good : Finset Idx := Finset.univ.filter fun α => errFn s0 α ≤ δp
  have hgood_w : (1 / 2 : ℝ) * ∑ α : Idx, wα α ≤ ∑ α ∈ good, wα α := by
    have hbad : δp * ∑ α ∈ goodᶜ, wα α ≤ ∑ α : Idx, wα α * errFn s0 α := by
      rw [Finset.mul_sum]
      calc ∑ α ∈ goodᶜ, δp * wα α
          ≤ ∑ α ∈ goodᶜ, wα α * errFn s0 α := Finset.sum_le_sum fun α hα => by
              have hgt : δp < errFn s0 α := not_le.mp fun hle => (Finset.mem_compl.mp hα) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
              nlinarith only [hgt, hwα_pos α]
        _ ≤ ∑ α : Idx, wα α * errFn s0 α :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun α _ _ =>
                mul_nonneg (hwα_pos α).le (by
                  dsimp [errFn]
                  exact mul_nonneg (by norm_num) (add_nonneg
                    (div_nonneg (cnormSq_nonneg _) hVp.le)
                    (div_nonneg (cnormSq_nonneg _) hVp.le)))
    have htot := Finset.sum_add_sum_compl good wα
    have htot' : δp * ∑ α ∈ good, wα α + δp * ∑ α ∈ goodᶜ, wα α = δp * ∑ α : Idx, wα α := by
      rw [← mul_add, htot]
    have h2 : δp * ((1 / 2 : ℝ) * ∑ α : Idx, wα α) ≤ δp * ∑ α ∈ good, wα α := by
      linarith only [hbad, hs0_bd, htot']
    exact le_of_mul_le_mul_left h2 hδp_pos
  -- Apply `top_proj_W_lower` to both twists `ω_+` and `ω_-` and average!
  let ψp : Idx → CState l := fun α => twistC (ωs true) (ψf s0 α)
  let ψm : Idx → CState l := fun α => twistC (ωs false) (ψf s0 α)
  have hsupp_f : ∀ α A, A.card ≠ p → ψf s0 α A = 0 := fun α A hA => by
    dsimp [ψf]
    have hsp0 : ∀ B : Config (torus l), B.card ≠ d → φf s0 α B = 0 := fun B hB =>
      prodBlocks_supp (by omega) hzm s0 kb _ (fun blk => hblk_top blk (α blk)) B (by rwa [hsum_kb])
    rw [LmC_pow_supp hsp0 A (by rwa [hdp]), mul_zero]
  have hsupp_tw : ∀ sgn α A, A.card ≠ p → twistC (ωs sgn) (ψf s0 α) A = 0 := fun sgn α A hA => by
    unfold twistC; rw [hsupp_f α A hA, mul_zero]
  have hbess_f : ∀ w : CState l, ∑ α : Idx, ‖cdot w (φf s0 α)‖ ^ 2 ≤ cnormSq w :=
    prodBlocks_bessel (by omega) hzm s0 I fblk hblk_bess
  have hWp := top_proj_W_lower h2p (hp l).le ψp (hsupp_tw true)
    (bessel_twist_LmC_pow (by omega) (ωs true) (hω_norm true) (φf s0)
      (fun α A hA => prodBlocks_supp (by omega) hzm s0 kb _ (fun blk => hblk_top blk (α blk)) A (by rwa [hsum_kb]))
      (fun α => prodBlocks_top (by omega) hzm s0 kb _ (fun blk => hblk_top blk (α blk)))
      hbess_f)
  have hWm := top_proj_W_lower h2p (hp l).le ψm (hsupp_tw false)
    (bessel_twist_LmC_pow (by omega) (ωs false) (hω_norm false) (φf s0)
      (fun α A hA => prodBlocks_supp (by omega) hzm s0 kb _ (fun blk => hblk_top blk (α blk)) A (by rwa [hsum_kb]))
      (fun α => prodBlocks_top (by omega) hzm s0 kb _ (fun blk => hblk_top blk (α blk)))
      hbess_f)
  -- On every `α ∈ good`, lower-bound the average of the two terms via 2-point convexity of `exp`.
  have hα_good : ∀ α ∈ good,
      (1 / 2 : ℝ) * wα α * Real.exp (-(ε0 / 4) * Q β l - (1 + ε0) * Bval l (β l) p) ≤
      ((if cnormSq (projTopC l p (ψp α)) = 0 then (0 : ℝ) else
          cnormSq (projTopC l p (ψp α)) * Real.exp (-β l * (hFormC (ψp α) / cnormSq (projTopC l p (ψp α))))) +
       (if cnormSq (projTopC l p (ψm α)) = 0 then (0 : ℝ) else
          cnormSq (projTopC l p (ψm α)) * Real.exp (-β l * (hFormC (ψm α) / cnormSq (projTopC l p (ψm α)))))) / 2 := by
    intro α hα
    have herr_le : errFn s0 α ≤ δp := (Finset.mem_filter.mp hα).2
    have hnorm_tw : ∀ sgn, cnormSq (twistC (ωs sgn) (ψf s0 α)) = Pα α := fun sgn => by
      have h1 : cnormSq (twistC (ωs sgn) (ψf s0 α)) = cnormSq (ψf s0 α) := by
        unfold cnormSq twistC; refine Finset.sum_congr rfl fun A _ => ?_
        rw [norm_mul, norm_prod, Finset.prod_eq_one fun x _ => hω_norm sgn x, one_mul]
      rw [h1, hψf_eq, cnormSq_smul, hψg_norm, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hPα_pos α).le]
    have hden_ge : (V (torus l) : ℝ) / 2 ≤ (V (torus l) : ℝ) - 2 * p + 2 := by
      have : (p : ℝ) ≤ η * V (torus l) := hp_η; nlinarith only [this, hη_le4, hVp]
    have hperp_le : ∀ sgn, cnormSq (projTopC l p (twistC (ωs sgn) (ψf s0 α))) ≥ (1 - δp) * Pα α := fun sgn => by
      have hpp := proj_perp_le h2p (hsupp_tw sgn α)
      rw [hnorm_tw sgn] at hpp
      have hLp_tw : cnormSq (LpC (twistC (ωs sgn) (ψf s0 α))) = Pα α * cnormSq (TC (ωs sgn) (ψg s0 α)) := by
        rw [LpC_twistC]
        have h1 : ∀ u : CState l, cnormSq (twistC (ωs sgn) u) = cnormSq u := fun u => by
          unfold cnormSq twistC; refine Finset.sum_congr rfl fun A _ => ?_
          rw [norm_mul, norm_prod, Finset.prod_eq_one fun x _ => hω_norm sgn x, one_mul]
        rw [h1, hψf_eq]
        have hTC_sc : ∀ (a : ℂ) (u : CState l), TC (ωs sgn) (a • u) = a • TC (ωs sgn) u := fun a u =>
          funext fun A => by unfold TC; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp [mul_left_comm]
        rw [hTC_sc, cnormSq_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (hPα_pos α).le]
      rw [hLp_tw] at hpp
      have hbd : Pα α * cnormSq (TC (ωs sgn) (ψg s0 α)) / ((V (torus l) : ℝ) - 2 * p + 2) ≤
          Pα α * (2 * (cnormSq (TC (ωs sgn) (ψg s0 α)) / (V (torus l) : ℝ))) := by
        rw [mul_div_assoc]; refine mul_le_mul_of_nonneg_left ?_ (hPα_pos α).le
        rw [show 2 * (cnormSq (TC (ωs sgn) (ψg s0 α)) / (V (torus l) : ℝ)) =
            cnormSq (TC (ωs sgn) (ψg s0 α)) / ((V (torus l) : ℝ) / 2) by field_simp [hVp.ne']]
        exact div_le_div_of_nonneg_left (cnormSq_nonneg _) (by positivity) hden_ge
      have hle_err : 2 * (cnormSq (TC (ωs sgn) (ψg s0 α)) / (V (torus l) : ℝ)) ≤ errFn s0 α := by
        cases sgn
        · dsimp [errFn]; linarith only [div_nonneg (cnormSq_nonneg (TC (ωs true) (ψg s0 α))) hVp.le,
            div_nonneg (cnormSq_nonneg (TC (ωs false) (ψg s0 α))) hVp.le]
        · dsimp [errFn]; linarith only [div_nonneg (cnormSq_nonneg (TC (ωs true) (ψg s0 α))) hVp.le,
            div_nonneg (cnormSq_nonneg (TC (ωs false) (ψg s0 α))) hVp.le]
      nlinarith only [hpp, hbd, hle_err, herr_le, hPα_pos α]
    have hmp : (1 - δp) * Pα α ≤ cnormSq (projTopC l p (ψp α)) := hperp_le true
    have hmm : (1 - δp) * Pα α ≤ cnormSq (projTopC l p (ψm α)) := hperp_le false
    have h1δ_pos : 0 < 1 - δp := by linarith only [hδp_le1]
    have hmp_pos : 0 < cnormSq (projTopC l p (ψp α)) := lt_of_lt_of_le (mul_pos h1δ_pos (hPα_pos α)) hmp
    have hmm_pos : 0 < cnormSq (projTopC l p (ψm α)) := lt_of_lt_of_le (mul_pos h1δ_pos (hPα_pos α)) hmm
    rw [ite_eq_right hmp_pos.ne', ite_eq_right hmm_pos.ne']
    have hEn_avg : (hFormC (ψp α) + hFormC (ψm α)) / 2 ≤ Pα α * (cα α / β l + FerroSpinGap.gap l * (p : ℝ)) := by
      have htw := twistC_energy_avg (hsupp_f α)
      rw [← hω_p, ← hω_m] at htw
      have hnorm_f : cnormSq (ψf s0 α) = Pα α := by
        rw [hψf_eq, cnormSq_smul, hψg_norm, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hPα_pos α).le]
      have hEn_f : hFormC (ψf s0 α) ≤ Pα α * (cα α / β l) := by
        rw [hψf_eq, hFormC_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (hPα_pos α).le]
        exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (hp l)).mpr (by linarith only [hψg_en s0 α])) (hPα_pos α).le
      rw [hnorm_f] at htw; linarith only [htw, hEn_f]
    have hEn_p_nn : 0 ≤ hFormC (ψp α) := by unfold hFormC; positivity
    have hEn_m_nn : 0 ≤ hFormC (ψm α) := by unfold hFormC; positivity
    have h2pt : ∀ (a' b' : ℝ), Real.exp ((a' + b') / 2) ≤ (Real.exp a' + Real.exp b') / 2 := fun a' b' => by
      have := convexOn_exp.2 (Set.mem_univ a') (Set.mem_univ b')
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      simp only [smul_eq_mul] at this
      rw [show (a' + b') / 2 = 1 / 2 * a' + 1 / 2 * b' by ring,
          show (Real.exp a' + Real.exp b') / 2 = 1 / 2 * Real.exp a' + 1 / 2 * Real.exp b' by ring]
      exact this
    have hexp_p : Real.exp (-β l * (hFormC (ψp α) / ((1 - δp) * Pα α))) ≤
        Real.exp (-β l * (hFormC (ψp α) / cnormSq (projTopC l p (ψp α)))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (div_le_div_of_nonneg_left hEn_p_nn (mul_pos h1δ_pos (hPα_pos α)) hmp) (by linarith [hp l]))
    have hexp_m : Real.exp (-β l * (hFormC (ψm α) / ((1 - δp) * Pα α))) ≤
        Real.exp (-β l * (hFormC (ψm α) / cnormSq (projTopC l p (ψm α)))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (div_le_div_of_nonneg_left hEn_m_nn (mul_pos h1δ_pos (hPα_pos α)) hmm) (by linarith [hp l]))
    have hcost_bd : β l * ((hFormC (ψp α) + hFormC (ψm α)) / 2 / ((1 - δp) * Pα α)) ≤
        cα α + (ε0 / 4) * Q β l + (1 + ε0) * Bval l (β l) p :=
      lowerA_cost_bd (hp l) (hPα_pos α) hδp_pos hδp_le1 hEn_avg (hcα_bd α).1 (hcα_bd α).2
        hCmax_nn hF hQp hz_2.le (min_le_right _ _) (min_le_left _ _) (min_le_left _ _) hε0 hε0_half
        hVp hp_η (le_trans (by positivity) (gap_bounds l).1) (Nat.cast_nonneg _)
    calc (1 / 2 : ℝ) * wα α * Real.exp (-(ε0 / 4) * Q β l - (1 + ε0) * Bval l (β l) p)
        = (1 / 2 : ℝ) * Pα α * Real.exp (-(cα α + (ε0 / 4) * Q β l + (1 + ε0) * Bval l (β l) p)) := by
            dsimp [wα]
            rw [show (1 / 2 : ℝ) * (Pα α * Real.exp (-cα α)) *
                  Real.exp (-(ε0 / 4) * Q β l - (1 + ε0) * Bval l (β l) p) =
                (1 / 2 : ℝ) * Pα α * (Real.exp (-cα α) *
                  Real.exp (-(ε0 / 4) * Q β l - (1 + ε0) * Bval l (β l) p)) by ring, ← Real.exp_add]
            congr 2; ring
      _ ≤ (1 - δp) * Pα α * Real.exp (-β l * ((hFormC (ψp α) + hFormC (ψm α)) / 2 / ((1 - δp) * Pα α))) :=
            mul_le_mul (by nlinarith only [hδp_le1, hPα_pos α])
              (Real.exp_le_exp.mpr (by linarith only [hcost_bd])) (Real.exp_pos _).le (by nlinarith only [hδp_le1, hPα_pos α])
      _ ≤ (1 - δp) * Pα α * ((Real.exp (-β l * (hFormC (ψp α) / ((1 - δp) * Pα α))) +
            Real.exp (-β l * (hFormC (ψm α) / ((1 - δp) * Pα α)))) / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by nlinarith only [hδp_le1, hPα_pos α])
            have heq : (-β l * (hFormC (ψp α) / ((1 - δp) * Pα α)) + -β l * (hFormC (ψm α) / ((1 - δp) * Pα α))) / 2 =
                -β l * ((hFormC (ψp α) + hFormC (ψm α)) / 2 / ((1 - δp) * Pα α)) := by ring
            rw [← heq]; exact h2pt _ _
      _ ≤ (cnormSq (projTopC l p (ψp α)) * Real.exp (-β l * (hFormC (ψp α) / cnormSq (projTopC l p (ψp α)))) +
           cnormSq (projTopC l p (ψm α)) * Real.exp (-β l * (hFormC (ψm α) / cnormSq (projTopC l p (ψm α))))) / 2 := by
            have h1 := mul_le_mul hmp hexp_p (Real.exp_pos _).le hmp_pos.le
            have h2 := mul_le_mul hmm hexp_m (Real.exp_pos _).le hmm_pos.le
            linarith only [h1, h2]
  have hW_avg : (∑ α ∈ good, (1 / 2 : ℝ) * wα α * Real.exp (-(ε0 / 4) * Q β l - (1 + ε0) * Bval l (β l) p)) ≤
      W (torus l) (β l) p := by
    calc _ ≤ ∑ α ∈ good, ((if cnormSq (projTopC l p (ψp α)) = 0 then (0 : ℝ) else
              cnormSq (projTopC l p (ψp α)) * Real.exp (-β l * (hFormC (ψp α) / cnormSq (projTopC l p (ψp α))))) +
            (if cnormSq (projTopC l p (ψm α)) = 0 then (0 : ℝ) else
              cnormSq (projTopC l p (ψm α)) * Real.exp (-β l * (hFormC (ψm α) / cnormSq (projTopC l p (ψm α)))))) / 2 :=
            Finset.sum_le_sum hα_good
      _ ≤ ∑ α : Idx, ((if cnormSq (projTopC l p (ψp α)) = 0 then (0 : ℝ) else
              cnormSq (projTopC l p (ψp α)) * Real.exp (-β l * (hFormC (ψp α) / cnormSq (projTopC l p (ψp α))))) +
            (if cnormSq (projTopC l p (ψm α)) = 0 then (0 : ℝ) else
              cnormSq (projTopC l p (ψm α)) * Real.exp (-β l * (hFormC (ψm α) / cnormSq (projTopC l p (ψm α)))))) / 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun α _ _ => by
              have hnn : ∀ (c : ℝ) (e : ℝ), 0 ≤ c → 0 ≤ (if c = 0 then (0 : ℝ) else c * Real.exp e) :=
                fun c e hc => by split_ifs; exact le_rfl; exact mul_nonneg hc (Real.exp_pos _).le
              exact div_nonneg (add_nonneg (hnn _ _ (cnormSq_nonneg _)) (hnn _ _ (cnormSq_nonneg _))) (by norm_num)
      _ ≤ (W (torus l) (β l) p + W (torus l) (β l) p) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
            exact div_le_div_of_nonneg_right (by linarith only [hWp, hWm]) (by norm_num)
      _ = W (torus l) (β l) p := by ring
  have hfac_sum : (1 / 2 : ℝ) * (∑ α ∈ good, wα α) *
        Real.exp (-(ε0 / 4) * Q β l - (1 + ε0) * Bval l (β l) p) ≤ W (torus l) (β l) p := by
    have heq : (1 / 2 : ℝ) * (∑ α ∈ good, wα α) *
          Real.exp (-(ε0 / 4) * Q β l - (1 + ε0) * Bval l (β l) p) =
        ∑ α ∈ good, (1 / 2 : ℝ) * wα α * Real.exp (-(ε0 / 4) * Q β l - (1 + ε0) * Bval l (β l) p) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    exact heq.trans_le hW_avg
  exact lowerA_finish hQp (W_pos h2p (β l)) (Bval_nonneg (hp l).le h2p) hε0_le
    hgood_w hsum_w_lo hfac_sum hd_ge_xc hd_le_xc hzd_pos hl_line

end LowerA5

end FerroHelix
