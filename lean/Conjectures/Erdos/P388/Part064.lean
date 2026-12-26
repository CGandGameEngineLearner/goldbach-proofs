import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.TranslateBounds
import Conjectures.Erdos.P388.Part062
import Conjectures.Erdos.P388.Part063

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

-- Runs.CRTNumerator
section FileCRTNumerator
section
noncomputable section
namespace Consecutive.Decode
open Consecutive.WittGrid.CRT
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {σ K : Type} [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {z : σ → W p s K} {μ : W p s K} {d radius : ℝ}
namespace Projective

variable {D : ℕ}

def scale (σ : Type) (s : ℕ) [NeZero s] (K : Type) [Field K] : WP (Option σ) s K :=
  X (none, 0) ^ s

def numerator (p s : ℕ) [Fact p.Prime] [NeZero s] (K : Type) [Field K] (i : σ) :
    W p s (WP (Option σ) s K) :=
  inverseNumerator (wx none) * wx (some i)

def homogeneous (p : ℕ) [Fact p.Prime] (D : ℕ) (f : WP σ s K) : WP (Option σ) s K :=
  ∑ m ∈ f.support, scale σ s K ^ (D - order p m) *
    waeval (numerator p s K) (monomial m (f.coeff m))

omit [Fact p.Prime] in
theorem scale_degree : Deg (wt p) s (scale σ s K) := by
  have h : Deg (wt p) 1 (X (none,0) : WP (Option σ) s K) := Deg.X (by simp [wt])
  simpa [scale] using h.pow s

theorem numerator_degree (i : σ) :
    WDeg (wt p) s (numerator p s K i) := by
  let A : W p s (WP (Option σ) s K) := wx none
  have hA : WDeg (wt p) 1 A := WDeg.wx
  have ht : WDeg (wt p) 1 (W.teich (p := p) (s := s) (W.base A)) :=
    WDeg.teich hA.slot_zero
  have hn : WDeg (wt p) ((s:ℝ) - 1) (inverseNumerator A) := by
    refine WDeg.sum fun j hj => ((ht.pow j).mul ((ht.sub hA).pow _)).mono ?_
    rw [mul_one, mul_one, ← Nat.cast_add, le_sub_iff_add_le]
    have := mem_range.mp hj
    exact_mod_cast (show j + (s-1-j) + 1 ≤ s by omega)
  exact (hn.mul WDeg.wx).mono (by linarith)

omit [Fact p.Prime] [NeZero s] in
theorem order_le {f : WP σ s K} (hf : Deg (wt p) D f)
    {m : σ × Fin s →₀ ℕ} (hm : m ∈ f.support) : order p m ≤ D :=
  Nat.cast_le (α := ℝ) |>.mp ((order_cast m).trans_le (hf m hm))

theorem homogeneous_degree {f : WP σ s K} (hf : Deg (wt p) D f) :
    Deg (wt p) (s * (D:ℝ)) (homogeneous p D f) := by
  refine Deg.sum fun m hm => ?_
  have hh : Deg (scaledWt p (fun _ => (s:ℝ))) ((s:ℝ) * order p m)
      (monomial m (f.coeff m)) := by
    refine Deg.monomial ?_
    rw [order_cast, ← weight_smul]
    exact le_rfl
  refine ((scale_degree.pow (D - order p m)).mul
    (hh.waeval_scaled (numerator_degree (p := p)))).mono ?_
  rw [Nat.cast_sub (order_le hf hm)]
  exact le_of_eq (by ring)

variable [CharP K p]

theorem numerator_test {ν : W p s K} (hν : μ * ν = 1)
    {n : ℕ} (hn : radius < n) {A : Type} [CommRing A] [CharP A p] [Algebra K A]
    {x : Option σ → W p s A}
    (hx : ∀ f g : WP (Option σ) s K, Jet (lift μ z) radius f g → waeval x f = waeval x g)
    (i : σ) :
    W.map (waeval x) (numerator p s K i) =
      W.teich (waeval x (scale σ s K)) * W.map (waeval x) (expandW (quotientAt ν n i)) := by
  have hh : W.teich (waeval x (scale σ s K)) =
      W.map (waeval x) (inverseNumerator (wx (p := p) (s := s) (R := K) (σ := Option σ) none) * wx none) := by
    rw [inverse_mul, W.map_teich, base_wx]
    rfl
  rw [hh, numerator, quotientAt, map_mul, map_mul, map_mul, map_mul, map_waeval_wx,
    map_waeval_wx, expandW_X, map_waeval_wx]
  rw [mul_assoc, ← mul_assoc (x none), inverseAt_test hν hn hx, one_mul]

theorem homogeneous_jet {ν : W p s K} (hν : μ * ν = 1)
    {n : ℕ} (hn : radius < n) (z : σ → W p s K)
    {f : WP σ s K} (hf : Deg (wt p) D f) :
    Jet (lift μ z) radius (homogeneous p D f)
      (scale σ s K ^ D * waeval (fun i => expandW (quotientAt ν n i)) f) := by
  apply jet_test
  intro A _ _ _ x hx
  conv_rhs => rw [f.as_sum, map_sum, map_mul, map_sum, map_pow, Finset.mul_sum]
  rw [homogeneous, map_sum]
  refine sum_congr rfl fun m hm => ?_
  have hh : Homog (wt p) (order p m) (monomial m (f.coeff m)) :=
    Homog.monomial (order_cast m).symm
  rw [map_mul, map_pow, algHom_waeval, algHom_waeval (waeval x)
    (fun i => expandW (quotientAt ν n i))]
  simp_rw [numerator_test hν hn hx]
  rw [aeval_teich hh, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (order_le hf hm)]

end Projective
end Consecutive.Decode
end
end
end FileCRTNumerator

-- Runs.CRTEntries
section FileCRTEntries
section
noncomputable section
namespace Consecutive.IntegerProbe
open NumberField OAI.NumberTheory.Transcendence.Arith
open Consecutive.IntegerProxy Consecutive.Price
open Consecutive.Decode
open Real OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

variable {P : ProbeParameters} {K : Type} [Field K] {T J j : ℕ}
variable {σ V H O : Type}
variable {E : P.I → ℕ → 𝓞 K → 𝓞 K → Prop} {primes : Finset ℕ}
variable [Fintype σ]
variable {x : P.I × P.Target → σ → ℤ}
variable {I : Bool → Finset (σ →₀ ℕ)} {f : MvPolynomial σ ℤ}
variable {tag : V → MvPolynomial σ ℤ}
variable {G : Readout.Tags P (Mon σ J) V (𝓞 K)}
variable {S : Readout.Rows P (Row I) (Mon σ J) (𝓞 K)}
variable {D : Prices T J} {B : ℤ} {w : σ → ℝ}

theorem abs_cast (v : InfinitePlace K) (c : ℤ) :
    v (((c : 𝓞 K) : K)) = |(c:ℝ)| := by
  change v (Readout.coefficient (c:𝓞 K)) = _
  rw [map_intCast, v.map_intCast, Int.norm_eq_abs]

theorem OnGrid.entries (hg : OnGrid j G S f T x tag)
    (hH : D.H = P.H) (hζ : P.σ.zeta ≤ D.ζ) (hT : 0 ≤ P.H)
    (hj : j ≤ J)
    (hi : Input D I w f (fun l => x (P.star,l)) B)
    (ht : ∀ l v, ‖translate (x (P.star,l)) (tag v)‖ ≤ exp D.tag)
    (hh : ∀ i : Readout.Helpers P, ∀ l o u v r,
      |(↑(coupled I f T J J (fun l => x (i.val,l)) tag false l o u v r -
        coupled I f T J J (fun l => x (i.val,l)) tag true l o u v r) : ℝ)| ≤
        exp (exp (-140 * P.X) * Readout.weight P T)) :
    Readout.Entries T G S D.first (Prices.divisor B T J j) := by
  have hs := hi.coupled_saving hj ht
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro v l o u u' r
    rw [hg.target,abs_cast,pad]
    split
    · exact hs.arch l (⟨o.val, by assumption⟩, u, u', r)
    · simp [(exp_pos _).le]
  · intro l o u u' r
    rw [hg.target,pad]
    split
    · exact map_dvd (Int.castRingHom (𝓞 K)) (hs.finite l (⟨o.val, by assumption⟩, u, u', r))
    · simp
  · intro v l o u u' r
    simp only [Readout.delta, Pi.sub_apply, hg.target, ← Int.cast_sub, abs_cast, pad]
    split
    · rename_i ho
      refine (helper_bound hi.allowed D.wide_nonneg hi.height hi.norm ht D.upper l
        (⟨o.val,ho⟩ : Mon σ j) u u' r).trans ?_
      rw [exp_le_exp, hH, Readout.weight]
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) T) hT]
    · simp [(exp_pos _).le]
  · intro i v l o u u' r
    simp only [Readout.delta, Pi.sub_apply, hg.helper i, ← Int.cast_sub, abs_cast]
    exact hh i l o u u' r
  · rw [Readout.weight, ← hH, ← mul_assoc]
    exact D.first_upper
  · refine le_trans ?_ hs.gain
    rw [Readout.weight, hH]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_right hζ (mul_nonneg (Nat.cast_nonneg _) hT)) _

variable {A Bx : ℕ} {u v : σ}

theorem OnGrid.grid_entries
    {G : Readout.Tags P (Mon σ J) (Label.Box (A*(j+1)) (Bx*(j+1))) (𝓞 K)}
    (hg : OnGrid j G S f T x (Label.grid (X u) (X v)))
    (hH : D.H = P.H) (hζ : P.σ.zeta ≤ D.ζ) (hT : 0 ≤ P.H)
    (hJ : 8 ≤ J) (hj : 2*j ≤ J) (hw : ∀ i, 0 ≤ w i)
    (hi : Input D I w f (fun l => x (P.star,l)) B)
    (ht : 5 * D.tilt ≤ D.M)
    (hc : 2 * J * (A*w u + Bx*w v) ≤ D.g * T)
    {E' : ℝ} (hE : 0 ≤ E')
    (hy : ∀ i : Readout.Helpers P, ∀ l k, |(x (i.val,l) k : ℝ)| + 1 ≤ exp (w k * E'))
    (hf : ‖f‖ ≤ exp E')
    (he : helperPrice D E' ≤ exp (-140 * P.X) * Readout.weight P T) :
    Readout.Entries T G S D.first (Prices.divisor B T J j) := by
  have hp : 0 ≤ A*w u + Bx*w v := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw _)) (mul_nonneg (Nat.cast_nonneg _) (hw _))
  refine hg.entries hH hζ hT (by omega) hi (fun l a =>
    (coordinate_tag hw D.wide_nonneg (hi.height l) a).trans
      (exp_le_exp.mpr (tag_cost D hJ hj ht hp hc))) ?_
  intro i l o a b r
  exact (helper_bound hi.allowed hE (hy i) (fun t => translate_bound hi.degree hE (hy i t) hf)
    (fun t => helper_tags D hE hw (hy i t) hJ hj hc) (helper_cost D hE) l o a b r).trans
      (exp_le_exp.mpr he)

end Consecutive.IntegerProbe
end
end
end FileCRTEntries

-- Runs.CRTCleared
section FileCRTCleared
section
noncomputable section
namespace Consecutive.WittGrid.CRT
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

open Five
variable {p s m b C : ℕ} [Fact p.Prime] {K : Type} [Field K]
variable {I J : Finset ℤ} {i j : ℤ} {dx dy : ℝ}

theorem inv_energy {σ : Type} {d : ℝ} {f : WP σ s K}
    (h : Deg (energy p) d f) (a : σ × Fin s →₀ ℕ) :
    Deg (energy p) d (invDeriv p a f) := by
  have hh : Deg (Sum.elim (energy p) (energy p)) d (coadd p f) := by
    refine h.waeval_energy fun i => ?_
    apply WEnergy.add <;> intro j <;> rw [W.slot_map, slot_wx, rename_X] <;> exact Deg.X le_rfl
  exact (hh.coeffL a).mono (sub_le_self _ (weight_nonneg (energy_nonneg p) _))

theorem Bounds.translated {E : ℝ} {f : WP Bool s K} (h : Bounds p dx dy E f)
    (a : Bool × Fin s →₀ ℕ) (z : Bool → W p s K) :
    Bounds p dx dy E (shift z (invDeriv p a f)) := by
  have aux {d : ℝ} {t : Bool} (ht : Deg (row p t) d f) :
      Deg (row p t) d (shift z (invDeriv p a f)) := by
    have hv : ∀ i : Bool, 0 ≤ (if i = t then (1:ℝ) else 0) := by intro i; split <;> norm_num
    exact ((ht.invDeriv_scaled a).mono (sub_le_self _
      (weight_nonneg (scaledWt_nonneg p hv) _))).shift_scaled hv z
  exact ⟨aux h.x, aux h.y, (inv_energy h.en a).shift_energy z⟩

def two {α : Type} (x y : α) (i : Bool) : α := if i then y else x

theorem mark_shift (i j : ℤ) (f : WP Bool s K) :
    waeval (mark (p := p) (K := K) (s := s) (two i j)) (shift (point p s K i j) f) =
      waeval (p := p) (fun k => wx (coord k)) f := by
  rw [waeval_shift]
  exact waeval_congr (fun k => by
    cases k <;> simp [point, mark, two]) _

theorem scaleFactor_eq [NeZero s] (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] (I J : Finset ℤ) (i j : ℤ) :
    scaleFactor (K := K) (s := s) (p := p) (two I J) (two i j) =
      (Polynomial.aeval (X (coord false, (0 : Fin s))) (cofactor I (Int.cast : ℤ → K) i) *
       Polynomial.aeval (X (coord true, (0 : Fin s))) (cofactor J (Int.cast : ℤ → K) j)) ^ s := by
  simp only [scaleFactor, pairProd, map_mul, depleted, cofactor_base, base_wx]
  rfl

def cut (s b C : ℕ) := b + (s + 2) + C

def exponent (p m b C : ℕ) := (m+1) * (cut (m+1) b C * p^m)

def bound (m b C : ℕ) := C + (4*(m+1)+6) * cut (m+1) b C

structure Cleared (b C : ℕ) (dx dy : ℝ) (I J : Finset ℤ) (i j : ℤ) (f : WP Bool (m+1) K)
    (a : Bool × Fin (m+1) →₀ ℕ) (L : WP Five (m+1) K) : Prop where
  deg : ∀ v, (∀ i, 0 ≤ v i) → Deg (scaledWt p v)
    (dx*(p:ℝ)^m * v (coord false) + dy*(p:ℝ)^m * v (coord true) +
      3 * ((cut (m+1) b C * p^m : ℕ) : ℝ) * price (two I J) (m+1) v) L
  en : Deg (energy p)
    (C * (p:ℝ)^m + 2 * ((m+1:ℕ):ℝ) * ((cut (m+1) b C * p^m : ℕ) : ℝ)) L
  jet : ∀ z : Five → W p (m+1) K,
    block I (z (coord false)) = z common * z (aux false) →
    block J (z (coord true)) = z common * z (aux true) →
    Jet z ((p:ℝ)^m)
      ((Polynomial.aeval (X (coord false, 0)) (cofactor I (Int.cast : ℤ → K) i) *
        Polynomial.aeval (X (coord true, 0)) (cofactor J (Int.cast : ℤ → K) j)) ^
        exponent p m b C * waeval (p:=p) (fun k => wx (coord k)) (invDeriv p a f))
      (X (common,0)^(b*p^m) * L)

theorem clear_pair [CharP K p] (hi : i ∈ I) (hj : j ∈ J)
    {f : WP Bool (m+1) K} (hx : 0 ≤ dx) (hy : 0 ≤ dy)
    (hf : Bounds p (dx * (p:ℝ)^m) (dy * (p:ℝ)^m) (C * (p:ℝ)^m) f)
    (hl : Local p b (point p (m+1) K i j) f)
    {a : Bool × Fin (m+1) →₀ ℕ} (ha : weight (wt p) a ≤ 4 * (m+1:ℕ) * (p:ℝ)^m) :
    ∃ L, Cleared (p := p) b C dx dy I J i j f a L := by
  let S := setup (p := p) (s := m+1) (K := K) (two I J) (two i j)
    (by intro k; cases k; exact hi; exact hj)
  let P := (p:ℝ)^m
  let t := (b + ((m+1) + 2)) * p^m
  let Q := cut (m+1) b C * p^m
  have hT : (t:ℝ) = ((b*p^m:ℕ):ℝ) + (((m+1:ℕ):ℝ) + 2) * P := by
    simp only [t,P,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow, add_mul]
  have ht : (t:ℝ) + C * P ≤ Q := by
    simp only [t,Q,cut,P,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow, add_mul, le_refl]
  have hl' := raw_low hl ha
  have hle : (t:ℝ) ≤ (b + ((m+1:ℕ) + (2:ℝ)) + 1) * (p:ℝ)^((m+1)-1) := by
    rw [Nat.add_sub_cancel]
    unfold t
    push_cast
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  obtain ⟨L,hdeg,hen,hjet⟩ :=
    transfer S (hf.translated a (point p (m+1) K i j)) hT ht
      (by positivity) (by positivity) (by positivity) (hl'.mono hle)
  refine ⟨L, hdeg, hen, ?_⟩
  intro z hz hz'
  have h0 : S.center z := by intro k; cases k; exact hz; exact hz'
  have hh := hjet z h0
  change Jet z P (scaleFactor (p := p) (two I J) (two i j) ^ Q *
    waeval (mark (two i j)) (shift (point p (m+1) K i j) (invDeriv p a f))) _ at hh
  rw [mark_shift, scaleFactor_eq, ← pow_mul] at hh
  exact hh

end Consecutive.WittGrid.CRT
end
end
end FileCRTCleared

-- Runs.CRTContact
section FileCRTContact
section
noncomputable section
namespace Consecutive.WittGrid.CRT
open Finset MvPolynomial OAI.NumberTheory.ABC.Witt
open Finsupp (weight)

open Five
variable {p m b C : ℕ} [Fact p.Prime] {K : Type} [Field K]
variable {I J : Finset ℤ} {dx dy : ℝ}

omit [Fact p.Prime] in
theorem degree_bound (hI : I.Nonempty) (hJ : J.Nonempty) (v : Five → ℝ) (hv : ∀ i, 0 ≤ v i) :
    exponent p m b C * v (coord false) + exponent p m b C * v (coord true) +
      (dx*(p:ℝ)^m * v (coord false) + dy*(p:ℝ)^m * v (coord true) +
        3 * ((cut (m+1) b C * p^m : ℕ) : ℝ) * price (two I J) (m+1) v) ≤
    ((dx + bound m b C * I.card) * v (coord false) +
      (dy + bound m b C * J.card) * v (coord true) +
        bound m b C * (v common + v (aux false) + v (aux true))) * (p:ℝ)^m := by
  let T := sides (two I J) v
  let P := (p:ℝ)^m
  let q := (cut (m+1) b C : ℝ)
  let s := ((m+1:ℕ):ℝ)
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hP : 0 ≤ P := pow_nonneg (Nat.cast_nonneg _) _
  have hT : 0 ≤ T := sides_nn (two I J) hv
  have hr := rest_nn hv
  have h : v (coord false) + v (coord true) ≤ T := add_le_add (le_mul_of_one_le_left (hv _) (Nat.one_le_cast.mpr (card_pos.mpr hI)))
      (le_mul_of_one_le_left (hv _) (Nat.one_le_cast.mpr (card_pos.mpr hJ)))
  have hdiff : 0 ≤ s*q*P*(T - (v (coord false) + v (coord true))) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr h)
  have hR : 0 ≤ (C + (4*s+3)*q) * P * rest v := by positivity
  have hS : 0 ≤ C * P * T := by positivity
  simp only [bound, exponent, price, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  unfold T at hS hdiff
  simp only [sides, two, rest, Bool.false_eq_true, ite_false, ite_true] at hR hS hdiff ⊢
  unfold P q s at hR hdiff
  unfold P at hS
  push_cast at hR hdiff ⊢
  linarith only [hdiff,hR,hS]

omit [Fact p.Prime] in
theorem energy_bound :
    C * (p:ℝ)^m + 2 * ((m+1:ℕ):ℝ) * ((cut (m+1) b C * p^m : ℕ) : ℝ) ≤
      bound m b C * (p:ℝ)^m := by
  simp only [bound, Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow]
  rw [add_mul, ← mul_assoc]
  gcongr
  linarith only [Nat.cast_nonneg (α:=ℝ) m, Nat.cast_nonneg (α:=ℝ) 1]

omit [Fact p.Prime] in
theorem exponent_positive (hp : 0 < p) : 0 < exponent p m b C := by
  unfold exponent cut
  positivity

theorem contact [CharP K p] (hI : I.Nonempty) (hJ : J.Nonempty)
    (hu : Set.InjOn (Int.cast : ℤ → K) ↑I) (hv : Set.InjOn (Int.cast : ℤ → K) ↑J)
    {f : WP Bool (m+1) K} (hx : 0 ≤ dx) (hy : 0 ≤ dy)
    (hf : Bounds p (dx * (p:ℝ)^m) (dy * (p:ℝ)^m) (C * (p:ℝ)^m) f)
    (hl : ∀ i ∈ I, ∀ j ∈ J, Local p b (point p (m+1) K i j) f)
    {a : Bool × Fin (m+1) →₀ ℕ} (ha : weight (wt p) a ≤ 4 * (m+1:ℕ) * (p:ℝ)^m) :
    ∃ L, Contact (p := p) b (bound m b C) dx dy I J f a L := by
  have hc : ∀ i ∈ I, ∀ j ∈ J, ∃ L, Cleared (p := p) b C dx dy I J i j f a L :=
    fun i hi j hj => clear_pair hi hj hx hy hf (hl i hi j hj) ha
  choose! L hL using hc
  have hpos : 0 < exponent p m b C := exponent_positive (Fact.out : p.Prime).pos
  let A := partition hI hu hpos
  let B := partition hJ hv hpos
  let M := combine A B (X (coord false, 0)) (X (coord true, 0)) L
  refine ⟨M, ?_, ?_, ?_⟩
  · intro v h
    exact (combine_scaled A B (L := L) (h (coord false)) (h (coord true))
      (fun i hi j hj => (hL i hi j hj).deg v h)).mono (degree_bound hI hJ v h)
  · exact (combine_energy A B (L := L) (x := coord false) (y := coord true)
      (fun i hi j hj => (hL i hi j hj).en)).mono energy_bound
  · intro z hz hz'
    exact assemble A B (L := L) (fun i hi j hj => (hL i hi j hj).jet z hz hz')

end Consecutive.WittGrid.CRT
end
end
end FileCRTContact
