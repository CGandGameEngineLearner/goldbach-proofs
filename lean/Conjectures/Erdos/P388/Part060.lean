import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Residual.HassePower
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
import Conjectures.Erdos.P388.Part036
import Conjectures.Erdos.P388.Part041
import Conjectures.Erdos.P388.Part059

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.CRTPieces
section FileCRTPieces
section
noncomputable section
namespace Consecutive.WittGrid.CRT
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]
open CSym
variable {t Q : ℕ} {dx dy E : ℝ} {f : WP Bool s K}

structure Bounds (p : ℕ) (dx dy E : ℝ) (f : WP Bool s K) : Prop where
  x : Deg (row p false) dx f
  y : Deg (row p true) dy f
  en : Deg (energy p) E f

omit [NeZero s] [Fact p.Prime] in
theorem Bounds.keep (h : Bounds p dx dy E f) (c : (Bool × Fin s →₀ ℕ) → Prop) :
    Bounds p dx dy E (keep c f) :=
  ⟨h.x.keep _, h.y.keep _, h.en.keep _⟩

omit [NeZero s] [Fact p.Prime] in
theorem Bounds.submonomial (h : Bounds p dx dy E f) {m q : Bool × Fin s →₀ ℕ}
    (hm : m ∈ f.support) (hq : q ≤ m) (a : K) :
    Bounds p dx dy E (monomial q a) := by
  have hn (b : Bool) : ∀ i : Bool × Fin s, 0 ≤ row p b i :=
    scaledWt_nonneg _ (by intro i; split <;> simp)
  exact ⟨Deg.monomial ((weight_monotone (hn false) hq).trans (h.x _ hm)),
    Deg.monomial ((weight_monotone (hn true) hq).trans (h.y _ hm)),
    Deg.monomial ((weight_monotone (energy_nonneg _) hq).trans (h.en _ hm))⟩

omit [Fact p.Prime] in
theorem base_exponents (m : Bool × Fin s →₀ ℕ) :
    weight (wt p) m ≤ (m (false,0) : ℝ) + m (true,0) + weight (energy p) m := by
  let h : Bool × Fin s → ℝ := Pi.single (false,0) 1 + Pi.single (true,0) 1 + energy p
  have hi : ∀ i : Bool × Fin s, wt p i ≤ h i := by
    rintro ⟨b,j⟩
    by_cases hj : j = 0
    · subst j; cases b <;> simp [h, wt, energy]
    · have hp : 1 ≤ (j.val : ℝ) :=
        Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (fun e => hj (Fin.ext e)))
      simpa [h, Pi.single_apply, hj, energy] using
        (le_mul_of_one_le_left (wt_nonneg p (b,j)) hp)
  simpa only [h, weight_add, Finsupp.weight_single_index, nsmul_eq_mul, mul_one]
    using weight_mono hi m

theorem raw_base_power (b : Bool) (t : ℕ) :
    Low (charge p) t (raw p ((X (b,0) : WP Bool s K) ^ t)) := by
  rw [map_pow]
  have hz : Low (charge p) 1 (raw p (X (b,0) : WP Bool s K)) := by
    rw [raw, waeval_X, ← W.base_apply, map_add, map_mul, base_wx, base_wx, base_wx]
    exact Low.add ((Low.X (by simp [charge] : (1:ℝ) ≤ charge p (divisor, (0 : Fin s)))).mul_right
      charge_nonneg) (Low.X (by simp [charge]; linarith [Nat.cast_nonneg (α := ℝ) s]))
  simpa only [mul_one] using hz.pow t

theorem large_piece (hf : Bounds p dx dy E f) (ht : t + E ≤ (Q:ℝ))
    {m : Bool × Fin s →₀ ℕ} (hm : m ∈ f.support)
    (hbig : (Q:ℝ) < weight (wt p) m) (c : K) :
    ∃ u v : WP Bool s K, monomial m c = u * v ∧ Bounds p dx dy E u ∧
      Homog (wt p) t v ∧ Low (charge p) t (raw p v) := by
  have he : weight (energy p) m ≤ E := hf.en m hm
  have ht' : t ≤ m (false,0) + m (true,0) := by
    have : (t:ℝ) ≤ (m (false,0) : ℝ) + m (true,0) := by
      linarith only [ht, he, hbig, base_exponents (p := p) m]
    exact_mod_cast this
  let a := min t (m (false,0))
  let b := t - a
  have hab : a + b = t := by unfold b a; omega
  let q := Finsupp.single (false,(0 : Fin s)) a + Finsupp.single (true,(0 : Fin s)) b
  have hq : q ≤ m := by
    rintro ⟨i,j⟩
    by_cases hj : j = 0
    · subst j; cases i <;> simp [q, b, a]; omega
    · simp [q, hj]
  refine ⟨monomial (m-q) c, X (false,0)^a * X (true,0)^b, ?_,
    hf.submonomial hm tsub_le_self _, ?_, ?_⟩
  · rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, monomial_mul_monomial]
    change monomial m c = monomial (m-q+q) _
    rw [tsub_add_cancel_of_le hq, mul_one, mul_one]
  · have h (i : Bool) : Homog (wt p) 1 (X (i,0) : WP Bool s K) := Homog.X (by simp [wt])
    simpa only [mul_one, ← Nat.cast_add, hab] using
      ((h false).pow a).mul ((h true).pow b)
  · rw [map_mul]
    simpa only [← Nat.cast_add, hab] using
      (raw_base_power (p := p) (s := s) (K := K) false a).mul (raw_base_power true b)

omit [NeZero s] [Fact p.Prime] in
theorem pieces_sum (p : ℕ) (f : WP Bool s K) :
    (∑ n ∈ f.support.image (order p),
      keep (fun m => weight (wt p) m = (n:ℝ)) f) = f := by
  classical
  ext m
  rw [coeff_sum, sum_eq_single (order p m)]
  · rw [coeff_keep, order_cast, ite_eq_left rfl]
  · intro n _ hn
    rw [coeff_keep, ite_eq_right]
    exact fun he => hn (Nat.cast_injective (R := ℝ) (he.symm.trans (order_cast m).symm))
  · intro hm
    have hm' : m ∉ f.support := fun h => hm (mem_image_of_mem _ h)
    rw [coeff_keep, notMem_support_iff.mp hm']
    simp

theorem pieces_induction (hf : Bounds p dx dy E f) (ht : t + E ≤ (Q:ℝ))
    (hx : 0 ≤ dx) (hy : 0 ≤ dy) (he : 0 ≤ E) (hl : Low (charge p) t (raw p f))
    (P : WP Bool s K → Prop) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hpiece : ∀ (u v : WP Bool s K) (n : ℕ), n ≤ Q → Bounds p dx dy E u →
      Homog (wt p) n v → Low (charge p) t (raw p v) → P (u * v)) :
    P f := by
  classical
  have hsum {ι : Type} {I : Finset ι} {g : ι → WP Bool s K}
      (h : ∀ i ∈ I, P (g i)) : P (∑ i ∈ I, g i) := by
    induction I using Finset.induction_on with
    | empty => simpa using h0
    | @insert i I hi ih =>
      rw [sum_insert hi]
      exact hadd _ _ (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))
  rw [← pieces_sum p f]
  refine hsum fun n _ => ?_
  let c := fun m : Bool × Fin s →₀ ℕ => weight (wt p) m = (n:ℝ)
  by_cases hn : n ≤ Q
  · rw [← one_mul (keep c f)]
    refine hpiece _ _ n hn ⟨Deg.one hx, Deg.one hy, Deg.one he⟩ (onSupp_keep _ _) ?_
    rw [raw_keep]
    exact hl.keep _
  · rw [(keep c f).as_sum]
    refine hsum fun m hm => ?_
    have hh : (Q:ℝ) < weight (wt p) m := by
      rw [(mem_support_keep.mp hm).2]
      exact Nat.cast_lt.mpr (lt_of_not_ge hn)
    obtain ⟨u,v,huv,hu,hv,hlow⟩ :=
      large_piece (hf.keep c) ht hm hh ((keep c f).coeff m)
    rw [huv]
    exact hpiece _ _ t (Nat.cast_le (α := ℝ) |>.mp
      ((le_add_of_nonneg_right he).trans ht)) hu hv hlow

end Consecutive.WittGrid.CRT
end
end
end FileCRTPieces

-- Runs.CRTProbeNorm
section FileCRTProbeNorm
section
noncomputable section
namespace Consecutive.IntegerProbe
open Consecutive.Decode
open Real OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {σ : Type} {w : σ → ℝ} {z z' : σ → ℤ} {m : σ →₀ ℕ}
variable {L H d e : ℝ} {j T J : ℕ}

def radii (w : σ → ℝ) (H : ℝ) (i : σ) : ℝ≥0 := ⟨exp (w i * H), (exp_pos _).le⟩

theorem radius_weight (w : σ → ℝ) (H : ℝ) (m : σ →₀ ℕ) :
    radiusWeight (radii w H) m = exp (weight w m * H) := by
  rw [radiusWeight, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, exp_sum]
  unfold Finsupp.prod
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [nsmul_eq_mul, mul_assoc, exp_nat_mul]
  rfl

theorem weighted_translate {f : MvPolynomial σ ℤ} (hf : Deg w L f)
    (hH : 0 ≤ H) (hz : ∀ i, |(z i : ℝ)| + 1 ≤ exp (w i*H)) :
    ‖translate z f‖ ≤ ‖f‖ * exp (L*H) := by
  let v := SeminormedRing.toRingSeminorm ℤ
  let u := SeminormedRing.toRingSeminorm (MvPolynomial σ ℤ)
  have hx (i : σ) : ‖C (z i) + X i‖ ≤ (radii w H i : ℝ) := by
    refine (norm_add_le ..).trans ?_
    rw [norm_X, norm_C, Int.norm_eq_abs]
    exact hz i
  refine (eval₂Hom_le_l1 (v := v) (w := u) (φ := C) (x := fun i => C (z i) + X i)
    (r := radii w H) (fun _ => (norm_C _).le) hx f).trans ?_
  exact l1_le_of_radiusWeight_le v fun i hi =>
    (radius_weight _ _ _).trans_le (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hf i hi) hH))

theorem translate_power {f : MvPolynomial σ ℤ}
    (hf : ‖translate z f‖ ≤ exp d) (T : ℕ) :
    ‖translate z (f ^ T)‖ ≤ exp (T*d) := by
  rw [map_pow, exp_nat_mul]
  exact (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) hf _)

theorem translate_multiply {f g : MvPolynomial σ ℤ}
    (hf : ‖translate z f‖ ≤ exp d) (hg : ‖translate z g‖ ≤ exp e) :
    ‖translate z (f * g)‖ ≤ exp (d+e) := by
  rw [map_mul, exp_add]
  exact (norm_mul_le ..).trans (mul_le_mul hf hg (norm_nonneg _) (exp_pos _).le)

theorem translate_monomial_bound (hm : weight w m ≤ L)
    (hH : 0 ≤ H) (hz : ∀ i, |(z i : ℝ)| + 1 ≤ exp (w i*H)) :
    ‖translate z (monomial m 1)‖ ≤ exp (L*H) := by
  simpa only [norm_monomial, norm_one, one_mul] using
    weighted_translate (f := monomial m 1) (Deg.monomial hm) hH hz

theorem translate_bound {f : MvPolynomial σ ℤ} (hf : Deg w L f)
    (hH : 0 ≤ H) (hz : ∀ i, |(z i : ℝ)| + 1 ≤ exp (w i*H))
    (h : ‖f‖ ≤ exp d) : ‖translate z f‖ ≤ exp (d + L * H) := by
  rw [exp_add]
  exact (weighted_translate hf hH hz).trans (mul_le_mul_of_nonneg_right h (exp_pos _).le)

theorem translate_coeff_bound {f : MvPolynomial σ ℤ} (h : ‖translate z f‖ ≤ exp d)
    (m : σ →₀ ℕ) :
    |(↑(coeff m (translate z f)) : ℝ)| ≤ exp d := by
  rw [← Int.norm_eq_abs]
  exact (norm_coeff_le ..).trans h

theorem multiplier_dvd {B : ℤ} {f : MvPolynomial σ ℤ} (h : B ∣ eval z f)
    (g : MvPolynomial σ ℤ) (m : Mon σ j) (T J : ℕ) :
    B ^ (T - (2*J+j)) ∣ coeff m.val (translate z (f ^ (T-2*J) * g)) := by
  rw [map_mul, map_pow, ← Nat.sub_sub]
  refine (pow_dvd_pow_of_dvd h _).trans ?_
  simpa only [Finset.prod_singleton, constantCoeff_translate] using
    OAI.NumberTheory.ABC.Residual.dvd_coeff_prod_pow_mul ({()} : Finset Unit)
      (fun _ => translate z f) (fun _ => T-2*J) (translate z g) m.val m.le

theorem translate_coeff_congr {N : ℕ} (hz : ∀ i, z i ≡ z' i [ZMOD N])
    (f : MvPolynomial σ ℤ) (m : σ →₀ ℕ) :
    coeff m (translate z f) ≡ coeff m (translate z' f) [ZMOD N] := by
  let φ : ℤ →+* ZMod N := Int.castRingHom _
  have he : φ ∘ z = φ ∘ z' := funext fun i =>
    (ZMod.intCast_eq_intCast_iff _ _ N).mpr (hz i)
  have hh : MvPolynomial.map φ (translate z f) = MvPolynomial.map φ (translate z' f) := by
    rw [map_translate, map_translate, he]
  rw [← ZMod.intCast_eq_intCast_iff]
  simpa only [coeff_map_apply, φ, Int.coe_castRingHom] using congrArg (coeff m) hh

end Consecutive.IntegerProbe
end
end
end FileCRTProbeNorm

-- Runs.CRTProbeRows
section FileCRTProbeRows
section
noncomputable section
namespace Consecutive.IntegerProbe
open Consecutive.Decode
open Real OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {σ : Type} {w : σ → ℝ} {z z' : σ → ℤ} {m : σ →₀ ℕ}
variable {L H d e : ℝ} {j T J : ℕ}
variable {Λ V : Type} {I : Bool → Finset (σ →₀ ℕ)} {f : MvPolynomial σ ℤ}
variable {x y : Λ → σ → ℤ} {tag : V → MvPolynomial σ ℤ} {B : ℤ}

def factor (f : MvPolynomial σ ℤ) (T J : ℕ) (a : Bool) : MvPolynomial σ ℤ :=
  if a then f ^ (T-2*J) else 1

def row (I : Bool → Finset (σ →₀ ℕ)) (f : MvPolynomial σ ℤ)
    (T J : ℕ) (a : Bool) (r : Row I) : MvPolynomial σ ℤ :=
  if r.1 = a then factor f T J a * monomial r.2.val 1 else 0

def coupled (I : Bool → Finset (σ →₀ ℕ)) (f : MvPolynomial σ ℤ) (T J j : ℕ)
    (x : Λ → σ → ℤ) (tag : V → MvPolynomial σ ℤ) (a : Bool) :
    Label.Probe Λ (Mon σ j) V (Row I) ℤ :=
  Label.jetProbe j x tag (fun _ => row I f T J a)

theorem ordinary (l : Λ) (a : Bool) (r : Row I) (m : Mon σ j) :
    coupled I f T J j x (fun _ : Unit => 1) a l m () () r =
      probe j I (factor f T J) (x l) a r m := by
  simp only [coupled, Label.jetProbe, one_mul, row, probe, Matrix.of_apply]
  split <;> simp

theorem coupled_dvd (hB : ∀ l, B ∣ eval (x l) f)
    (T J : ℕ) (tag : V → MvPolynomial σ ℤ) (l : Λ)
    (m : Mon σ j) (v v' : V) (r : Row I) :
    B ^ (T - (2*J+j)) ∣ coupled I f T J j x tag true l m v v' r := by
  simp only [coupled, Label.jetProbe, row, factor, ite_true]
  split
  · rw [mul_left_comm]
    exact multiplier_dvd (hB l) _ _ _ _
  · simp

theorem coupled_congr {N : ℕ} (hx : ∀ l i, x l i ≡ y l i [ZMOD N])
    (f : MvPolynomial σ ℤ) (T J : ℕ) (tag : V → MvPolynomial σ ℤ)
    (a : Bool) (l : Λ) (m : Mon σ j) (v v' : V) (r : Row I) :
    coupled I f T J j x tag a l m v v' r ≡
    coupled I f T J j y tag a l m v v' r [ZMOD N] :=
  translate_coeff_congr (hx l) _ _

theorem difference_congr {N : ℕ} (hx : ∀ l i, x l i ≡ y l i [ZMOD N])
    (f : MvPolynomial σ ℤ) (T J : ℕ) (tag : V → MvPolynomial σ ℤ)
    (l : Λ) (m : Mon σ j) (v v' : V) (r : Row I) :
    coupled I f T J j x tag false l m v v' r -
      coupled I f T J j x tag true l m v v' r ≡
    coupled I f T J j y tag false l m v v' r -
      coupled I f T J j y tag true l m v v' r [ZMOD N] :=
  (coupled_congr hx f T J tag false l m v v' r).sub
    (coupled_congr hx f T J tag true l m v v' r)

theorem ordinary_congr {N : ℕ} (hz : ∀ i, z i ≡ z' i [ZMOD N])
    (f : MvPolynomial σ ℤ) (T J : ℕ) (a : Bool) (m : Mon σ j) (r : Row I) :
    probe j I (factor f T J) z a r m ≡
      probe j I (factor f T J) z' a r m [ZMOD N] := by
  simp only [probe, Matrix.of_apply]
  split
  · exact translate_coeff_congr hz _ _
  · rfl

theorem row_norm {budget : Bool → ℝ} (hI : ∀ a, ∀ t ∈ I a, weight w t ≤ budget a)
    (hH : 0 ≤ H) (hz : ∀ i, |(z i : ℝ)| + 1 ≤ exp (w i*H))
    (hf : ‖translate z f‖ ≤ exp d) (T J : ℕ) (a : Bool) (r : Row I) :
    ‖translate z (row I f T J a r)‖ ≤
      exp ((if a then ((T-2*J:ℕ):ℝ) * d else 0) + budget a * H) := by
  rcases r with ⟨b,r⟩
  dsimp only [row]
  by_cases h : b = a
  · subst b
    rw [ite_eq_left rfl]
    refine translate_multiply ?_ (translate_monomial_bound (hI a r.val r.property) hH hz)
    cases a
    · simp [factor]
    · exact translate_power hf _
  · rw [ite_eq_right h, map_zero, norm_zero]
    exact (exp_pos _).le

def cost (T J : ℕ) (budget : Bool → ℝ) (H d e : ℝ) (a : Bool) :=
  e + e + ((if a then ((T-2*J:ℕ):ℝ) * d else 0) + budget a * H)

theorem coupled_bound {budget : Bool → ℝ}
    (hI : ∀ a, ∀ t ∈ I a, weight w t ≤ budget a)
    (hH : 0 ≤ H) (hx : ∀ l i, |(x l i : ℝ)| + 1 ≤ exp (w i*H))
    (hf : ∀ l, ‖translate (x l) f‖ ≤ exp d)
    (htag : ∀ l v, ‖translate (x l) (tag v)‖ ≤ exp e)
    (T J : ℕ) (a : Bool) (l : Λ) (m : Mon σ j) (v v' : V) (r : Row I) :
    |(↑(coupled I f T J j x tag a l m v v' r) : ℝ)| ≤ exp (cost T J budget H d e a) :=
  translate_coeff_bound (translate_multiply (translate_multiply (htag l v) (htag l v'))
    (row_norm hI hH (hx l) (hf l) T J a r)) _

theorem rowset_budget [Finite σ] (hw : ∀ i, 0 < w i) (budget : Bool → ℝ) :
    ∀ a, ∀ t ∈ rowset hw (budget a), weight w t ≤ budget a :=
  fun _ _ ht => (mem_rowset hw).mp ht

theorem grid_tag {X Y : MvPolynomial σ ℤ} (hX : ‖translate z X‖ ≤ exp d)
    (hY : ‖translate z Y‖ ≤ exp e) (hd : 0 ≤ d) (he : 0 ≤ e)
    {a b : ℕ} (v : Label.Box a b) :
    ‖translate z (Label.grid X Y v)‖ ≤ exp (a*d + b*e) := by
  refine (translate_multiply (translate_power hX v.1.val) (translate_power hY v.2.val)).trans ?_
  exact exp_le_exp.mpr (add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr v.1.isLt.le) hd)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr v.2.isLt.le) he))

end Consecutive.IntegerProbe
end
end
end FileCRTProbeRows

-- Runs.CRTProbeSaving
section FileCRTProbeSaving
section
noncomputable section
namespace Consecutive.IntegerProbe
open Consecutive.Decode
open Real OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {σ : Type} {w : σ → ℝ} {z z' : σ → ℤ} {m : σ →₀ ℕ}
variable {L H d e : ℝ} {j T J : ℕ}
variable {Λ V : Type} {I : Bool → Finset (σ →₀ ℕ)} {f : MvPolynomial σ ℤ}
variable {x y : Λ → σ → ℤ} {B : ℤ}

structure Prices (T J : ℕ) where
  M : ℝ
  H : ℝ
  tilt : ℝ
  Γ : ℝ
  g : ℝ
  D : ℝ
  R : ℝ
  ζ : ℝ
  main_pos : 0 < M
  tilt_nonneg : 0 ≤ tilt
  tilt_small : tilt ≤ M
  tilt_budget : D * tilt ≤ g * M / 4
  slack_pos : 0 < g
  slack_le : 8*g ≤ Γ
  price_le : Γ ≤ D
  rows_pos : 0 ≤ R
  observer : (2*D + R + 2) * M ≤ H
  truncation : 3*(J:ℝ)*D ≤ g*T
  gap_pos : 0 < ζ
  gap_le : ζ * H ≤ g * M

namespace Prices
variable (P : Prices T J)

def wide : ℝ := P.M + P.tilt
def tag : ℝ := 3/8 * P.g * T * P.M
def multiplier : ℝ := P.D * P.wide + P.M
def budget (a : Bool) : ℝ := if a then P.R * T else (P.Γ - 4*P.g)*T
def first : ℝ := (P.Γ - 3*P.g) * T * P.M
def divisor (B : ℤ) (T J j : ℕ) : ℤ := B ^ (T - (2*J+j))

theorem wide_nonneg : 0 ≤ P.wide := add_nonneg P.main_pos.le P.tilt_nonneg

theorem tag_nonneg : 0 ≤ P.tag := by
  have := P.main_pos
  have := P.slack_pos
  unfold tag
  positivity

theorem price_pos : 0 < P.D := by
  linarith only [P.price_le, P.slack_le, P.slack_pos]

theorem first_cost :
    cost T J P.budget P.wide P.multiplier P.tag false ≤ P.first := by
  simp only [cost, budget, first, tag, wide, Bool.false_eq_true, ite_false, zero_add]
  have h : (P.Γ - 4*P.g)*P.tilt ≤ P.g * P.M / 4 :=
    (mul_le_mul_of_nonneg_right
      ((sub_le_self _ (by linarith only [P.slack_pos])).trans P.price_le)
      P.tilt_nonneg).trans P.tilt_budget
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) T)]

theorem first_upper : P.first ≤ 3 * T * P.H := by
  have hx : (P.Γ - 3*P.g)*P.M ≤ 3 * P.H := by
    have hh : P.Γ - 3*P.g ≤ 3*(2*P.D + P.R + 2) := by
      linarith only [P.price_le, P.price_pos, P.rows_pos, P.slack_pos]
    linarith only [mul_le_mul_of_nonneg_right hh P.main_pos.le, P.observer]
  unfold first
  linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) T)]

theorem second_cost :
    cost T J P.budget P.wide P.multiplier P.tag true ≤ 3 * T * P.H := by
  simp only [cost, budget, tag, ite_true]
  have hm : P.multiplier ≤ (2*P.D+1)*P.M := by
    unfold multiplier wide
    linarith only [mul_le_mul_of_nonneg_left P.tilt_small P.price_pos.le]
  have hh : P.R * P.wide ≤ 2 * P.R * P.M := by
    unfold wide
    linarith only [mul_le_mul_of_nonneg_left P.tilt_small P.rows_pos]
  have hb : 3/4 * P.g + (2*P.D+1) + 2*P.R ≤ 3*(2*P.D+P.R+2) := by
    linarith only [P.price_le, P.slack_le, P.slack_pos, P.rows_pos]
  have hp := P.price_pos
  have hw := P.wide_nonneg
  have hm' := P.main_pos
  have hT : ((T-2*J:ℕ):ℝ) * P.multiplier ≤ T * ((2*P.D+1)*P.M) :=
    mul_le_mul (Nat.cast_le.mpr (Nat.sub_le ..)) hm
      (by unfold multiplier; positivity) (Nat.cast_nonneg _)
  have hc : (3/4 * P.g + (2*P.D+1) + 2*P.R) * P.M ≤ 3*P.H := by
    linarith only [mul_le_mul_of_nonneg_right hb P.main_pos.le, P.observer]
  linarith only [hT, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) T),
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) T)]

theorem upper (a : Bool) : cost T J P.budget P.wide P.multiplier P.tag a ≤ 3 * T * P.H := by
  cases a
  · exact P.first_cost.trans P.first_upper
  · exact P.second_cost

theorem divisor_positive (hB : 0 < B) (T J j : ℕ) : 0 < divisor B T J j :=
  pow_pos hB _

theorem gain (hj : j ≤ J) (hB : (P.Γ - P.g)*P.M ≤ log |(B:ℝ)|) :
    P.first + P.ζ * (T * P.H) ≤ log |((divisor B T J j : ℤ) : ℝ)| := by
  rw [divisor, Int.cast_pow, abs_pow, log_pow]
  have step : P.first + P.ζ * (T * P.H) ≤ (P.Γ - 2*P.g)*T*P.M := by
    unfold first
    linarith only [mul_le_mul_of_nonneg_left P.gap_le (Nat.cast_nonneg (α := ℝ) T)]
  apply step.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _))
  have hJ : (T:ℝ) - 3*J ≤ ((T - (2*J+j) : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (by omega : T ≤ T - (2*J+j) + 3*J)
  have h1 : (P.Γ - 2*P.g)*T ≤ (T - 3*(J:ℝ))*(P.Γ-P.g) := by
    linarith only [P.truncation, mul_le_mul_of_nonneg_left
      (show P.Γ - P.g ≤ P.D from by linarith only [P.price_le, P.slack_pos])
      (Nat.cast_nonneg (α := ℝ) J)]
  have h2 := mul_le_mul_of_nonneg_right hJ
    (show 0 ≤ P.Γ-P.g from by linarith only [P.slack_le, P.slack_pos])
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h1.trans h2) P.main_pos.le

end Prices

end Consecutive.IntegerProbe
end
end
end FileCRTProbeSaving

-- Runs.CRTProbeBounds
section FileCRTProbeBounds
section
noncomputable section
namespace Consecutive.IntegerProbe
open Consecutive.Decode
open Real OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {σ : Type} {w : σ → ℝ} {z z' : σ → ℤ} {m : σ →₀ ℕ}
variable {L H d e : ℝ} {j T J : ℕ}
variable {Λ V : Type} {I : Bool → Finset (σ →₀ ℕ)} {f : MvPolynomial σ ℤ}
variable {x y : Λ → σ → ℤ} {tag : V → MvPolynomial σ ℤ} {B : ℤ}
open Prices
variable {P : Prices T J}

structure Saving {Λ Ω : Type} (S : Bool → Λ → Ω → ℤ) (P : Prices T J)
    (g : ℤ) : Prop where
  positive : 0 < g
  gain : P.first + P.ζ * (T * P.H) ≤ log |(g:ℝ)|
  arch : ∀ l k, |(S false l k : ℝ)| ≤ exp P.first
  finite : ∀ l k, g ∣ S true l k
  upper : ∀ a l k, |(S a l k : ℝ)| ≤ exp (3 * T * P.H)

structure Input (P : Prices T J) (I : Bool → Finset (σ →₀ ℕ)) (w : σ → ℝ)
    (f : MvPolynomial σ ℤ) (x : Λ → σ → ℤ) (B : ℤ) : Prop where
  allowed : ∀ a, ∀ t ∈ I a, weight w t ≤ P.budget a
  height : ∀ l i, |(x l i : ℝ)| + 1 ≤ exp (w i*P.wide)
  degree : Deg w P.D f
  coeff : ‖f‖ ≤ exp P.M
  positive : 0 < B
  div : ∀ l, B ∣ eval (x l) f
  mass : (P.Γ - P.g)*P.M ≤ log |(B:ℝ)|

theorem Input.norm (h : Input P I w f x B) (l : Λ) :
    ‖translate (x l) f‖ ≤ exp P.multiplier := by
  unfold Prices.multiplier
  rw [add_comm]
  exact translate_bound h.degree P.wide_nonneg (h.height l) h.coeff

theorem Input.coupled_saving (h : Input P I w f x B)
    (hj : j ≤ J) (htags : ∀ l v, ‖translate (x l) (tag v)‖ ≤ exp P.tag) :
    Saving (Ω := Mon σ j × V × V × Row I)
      (fun a l k => coupled I f T J j x tag a l k.1 k.2.1 k.2.2.1 k.2.2.2)
      P (divisor B T J j) := by
  have hb := coupled_bound (j := j) h.allowed P.wide_nonneg h.height h.norm htags T J
  refine ⟨divisor_positive h.positive _ _ _, P.gain hj h.mass,
    fun l k => (hb false l _ _ _ _).trans (exp_le_exp.mpr P.first_cost),
    fun l k => coupled_dvd h.div _ _ _ l _ _ _ _,
    fun a l k => (hb a l _ _ _ _).trans (exp_le_exp.mpr (P.upper a))⟩

theorem Input.ordinary_saving (h : Input P I w f x B) (hj : j ≤ J) :
    Saving (Ω := Row I × Mon σ j)
      (fun a l k => probe j I (factor f T J) (x l) a k.1 k.2)
      P (divisor B T J j) := by
  have hs := h.coupled_saving (tag := fun _ : Unit => 1) hj
    (fun _ _ => by simpa using one_le_exp P.tag_nonneg)
  refine ⟨hs.positive, hs.gain, ?_, ?_, ?_⟩
  · intro l k; simpa only [ordinary] using hs.arch l (k.2, (), (), k.1)
  · intro l k; simpa only [ordinary] using hs.finite l (k.2, (), (), k.1)
  · intro a l k; simpa only [ordinary] using hs.upper a l (k.2, (), (), k.1)

theorem Input.grid_saving (h : Input P I w f x B)
    {X Y : MvPolynomial σ ℤ} {a b : ℕ} (hj : j ≤ J)
    (hX : ∀ l, ‖translate (x l) X‖ ≤ exp d)
    (hY : ∀ l, ‖translate (x l) Y‖ ≤ exp e)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hsize : a*d + b*e ≤ P.tag) :
    Saving (Ω := Mon σ j × Label.Box a b × Label.Box a b × Row I)
      (fun q l k => coupled I f T J j x (Label.grid X Y) q l k.1 k.2.1 k.2.2.1 k.2.2.2)
      P (divisor B T J j) :=
  h.coupled_saving hj fun l v =>
    (grid_tag (hX l) (hY l) hd he v).trans (exp_le_exp.mpr hsize)

theorem helper_bound {budget : Bool → ℝ}
    (hI : ∀ a, ∀ t ∈ I a, weight w t ≤ budget a)
    (hH : 0 ≤ H) (hx : ∀ l i, |(x l i : ℝ)| + 1 ≤ exp (w i*H))
    (hf : ∀ l, ‖translate (x l) f‖ ≤ exp d)
    (htag : ∀ l v, ‖translate (x l) (tag v)‖ ≤ exp e)
    {R : ℝ} (hb : ∀ a, cost T J budget H d e a ≤ R)
    (l : Λ) (m : Mon σ j) (v v' : V) (r : Row I) :
    |(↑(coupled I f T J j x tag false l m v v' r -
         coupled I f T J j x tag true l m v v' r) : ℝ)| ≤ exp R := by
  have hw (a : Bool) :
      |(↑(coupled I f T J j x tag a l m v v' r) : ℝ)| ≤ exp R :=
    (coupled_bound hI hH hx hf htag T J a l m v v' r).trans
      (exp_le_exp.mpr (hb a))
  cases hr : r.1
  · have ht : coupled I f T J j x tag true l m v v' r = 0 := by
      simp [coupled, Label.jetProbe, row, hr]
    rw [ht, sub_zero]
    exact hw false
  · have ht : coupled I f T J j x tag false l m v v' r = 0 := by
      simp [coupled, Label.jetProbe, row, hr]
    rw [ht, zero_sub, Int.cast_neg, abs_neg]
    exact hw true

end Consecutive.IntegerProbe
end
end
end FileCRTProbeBounds

-- Runs.CRTProbeCoordinates
section FileCRTProbeCoordinates
section
noncomputable section
namespace Consecutive.IntegerProbe
open Consecutive.Decode
open Real OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {σ : Type} {w : σ → ℝ} {z z' : σ → ℤ} {m : σ →₀ ℕ}
variable {L H d e : ℝ} {j T J : ℕ}
variable {Λ V : Type} {I : Bool → Finset (σ →₀ ℕ)} {f : MvPolynomial σ ℤ}
variable {x y : Λ → σ → ℤ} {tag : V → MvPolynomial σ ℤ} {B : ℤ}
open Prices
variable {P : Prices T J} {A Bx : ℕ} {u v : σ}

theorem coordinate_tag {A B : ℕ} {u v : σ} (hw : ∀ i, 0 ≤ w i)
    (hH : 0 ≤ H) (hz : ∀ i, |(z i : ℝ)| + 1 ≤ exp (w i*H))
    (k : Label.Box (A*(j+1)) (B*(j+1))) :
    ‖translate z (Label.grid (X u) (X v) k)‖ ≤
      exp (((j:ℝ)+1) * (A*w u + B*w v) * H) := by
  have hx (i : σ) : ‖translate z (X i)‖ ≤ exp (w i * H) := by
    rw [translate_X]
    refine (norm_add_le ..).trans ?_
    rw [norm_C, norm_X, Int.norm_eq_abs]
    linarith only [hz i]
  refine (grid_tag (hx u) (hx v) (mul_nonneg (hw _) hH) (mul_nonneg (hw _) hH) k).trans ?_
  rw [exp_le_exp]
  push_cast
  exact le_of_eq (by ring)

theorem tag_cost (P : Prices T J) (hJ : 8 ≤ J) (hj : 2*j ≤ J)
    (ht : 5*P.tilt ≤ P.M)
    (hc : 0 ≤ d) (hd : 2 * J * d ≤ P.g * T) :
    ((j:ℝ)+1) * d * P.wide ≤ P.tag := by
  have hJ' : 8 ≤ (J:ℝ) := by exact_mod_cast hJ
  have hj' : 2*(j:ℝ) ≤ J := by exact_mod_cast hj
  have h1 : (j:ℝ)+1 ≤ 5/8 * J := by linarith only [hJ',hj']
  have h2 : P.wide ≤ 6/5 * P.M := by unfold wide; linarith only [ht]
  have h3 := P.main_pos
  calc
    _ ≤ 5/8 * J * d * (6/5 * P.M) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hc) h2 P.wide_nonneg (by positivity)
    _ ≤ _ := by
      unfold tag
      linarith only [mul_le_mul_of_nonneg_right hd h3.le]

def coupledGrid (I : Bool → Finset (σ →₀ ℕ)) (f : MvPolynomial σ ℤ) (T J j : ℕ)
    (x : Λ → σ → ℤ) (u v : σ) (A B : ℕ) (a : Bool) (l : Λ)
    (k : Mon σ j × Label.Box (A*(j+1)) (B*(j+1)) ×
      Label.Box (A*(j+1)) (B*(j+1)) × Row I) : ℤ :=
  coupled I f T J j x (Label.grid (X u) (X v)) a l k.1 k.2.1 k.2.2.1 k.2.2.2

theorem Input.coordinate_saving (h : Input P I w f x B) (hw : ∀ i, 0 ≤ w i)
    (hJ : 8 ≤ J) (hj : 2*j ≤ J) (ht : 5*P.tilt ≤ P.M)
    (hc : 2 * J * (A*w u + Bx*w v) ≤ P.g * T) :
    Saving (coupledGrid I f T J j x u v A Bx) P (divisor B T J j) := by
  have hp : 0 ≤ A*w u + Bx*w v := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw _)) (mul_nonneg (Nat.cast_nonneg _) (hw _))
  exact h.coupled_saving (by omega : j ≤ J) fun l k =>
    (coordinate_tag hw P.wide_nonneg (h.height l) k).trans
      (exp_le_exp.mpr (tag_cost P hJ hj ht hp hc))

def helperPrice (P : Prices T J) (H : ℝ) :=
  (P.g + (1+P.D) + (P.D+P.R)) * T * H

theorem helper_cost (P : Prices T J) (hH : 0 ≤ H) (a : Bool) :
    cost T J P.budget H (H + P.D*H) (P.g*T/2 * H) a ≤ helperPrice P H := by
  have htr : ((T-2*J:ℕ):ℝ) ≤ T := Nat.cast_le.mpr (Nat.sub_le ..)
  have hp := P.price_pos
  have hro := P.rows_pos
  have hw : (↑(T-2*J) : ℝ) * (H + P.D * H) ≤ T * (H + P.D * H) :=
    mul_le_mul_of_nonneg_right htr (by positivity)
  unfold cost Prices.budget helperPrice
  cases a
  · simp only [Bool.false_eq_true, ite_false]
    have h1 : P.Γ - 4*P.g ≤ 1+P.D+(P.D+P.R) := by
      linarith only [P.price_le, P.slack_pos, hp, hro]
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) T)) hH]
  · simp only [ite_true]
    linarith only [hw, show 0 ≤ P.D*T*H from by positivity]

theorem helper_tags (P : Prices T J) (hH : 0 ≤ H) (hw : ∀ i, 0 ≤ w i)
    (hz : ∀ i, |(z i : ℝ)| + 1 ≤ exp (w i*H))
    (hJ : 8 ≤ J) (hj : 2*j ≤ J)
    (hc : 2 * J * (A*w u + Bx*w v) ≤ P.g * T)
    (k : Label.Box (A*(j+1)) (Bx*(j+1))) :
    ‖translate z (Label.grid (X u) (X v) k)‖ ≤ exp (P.g*T/2 * H) := by
  have hq : (j:ℝ) + 1 ≤ J := by exact_mod_cast (show j+1 ≤ J by omega)
  have hp : 0 ≤ A*w u + Bx*w v := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw _)) (mul_nonneg (Nat.cast_nonneg _) (hw _))
  refine (coordinate_tag hw hH hz k).trans (exp_le_exp.mpr ?_)
  apply mul_le_mul_of_nonneg_right _ hH
  linarith only [hc, mul_le_mul_of_nonneg_right hq hp]

theorem Input.helper (h : Input P I w f x B) (hw : ∀ i, 0 ≤ w i)
    (hJ : 8 ≤ J) (hj : 2*j ≤ J) (hc : 2 * J * (A*w u + Bx*w v) ≤ P.g * T)
    (hH : 0 ≤ H) (hy : ∀ l i, |(y l i : ℝ)| + 1 ≤ exp (w i*H))
    (hf : ‖f‖ ≤ exp H) (l : Λ)
    (k : Mon σ j × Label.Box (A*(j+1)) (Bx*(j+1)) ×
      Label.Box (A*(j+1)) (Bx*(j+1)) × Row I) :
    |(↑(coupledGrid I f T J j y u v A Bx false l k -
         coupledGrid I f T J j y u v A Bx true l k) : ℝ)| ≤ exp (helperPrice P H) :=
  helper_bound h.allowed hH hy (fun t => translate_bound h.degree hH (hy t) hf)
    (fun t => helper_tags P hH hw (hy t) hJ hj hc) (helper_cost P hH) l
    k.1 k.2.1 k.2.2.1 k.2.2.2

theorem Input.helper_ordinary (h : Input P I w f x B)
    (hH : 0 ≤ H) (hy : ∀ l i, |(y l i : ℝ)| + 1 ≤ exp (w i*H))
    (hf : ‖f‖ ≤ exp H) (l : Λ) (k : Mon σ j) (r : Row I) :
    |(↑(probe j I (factor f T J) (y l) false r k -
         probe j I (factor f T J) (y l) true r k) : ℝ)| ≤ exp (helperPrice P H) := by
  have hgp := P.slack_pos
  have htag : ∀ t (_ : Unit), ‖translate (y t) (1: MvPolynomial σ ℤ)‖ ≤ exp (P.g*T/2*H) := by
    intro t _
    simpa only [map_one, norm_one] using one_le_exp (show 0 ≤ P.g*T/2*H from by positivity)
  simpa only [ordinary] using
    helper_bound (tag := fun _ : Unit => 1) h.allowed hH hy
      (fun t => translate_bound h.degree hH (hy t) hf) htag (helper_cost P hH) l k () () r

end Consecutive.IntegerProbe
end
end
end FileCRTProbeCoordinates
