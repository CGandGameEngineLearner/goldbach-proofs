import Mathlib
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.PolynomialAveraging
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.ReductiveGroups

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs on GitHub (Goldbach contributors).
Verified source files and SHA-256 digests
lean/Conjectures/GeneralizedRamanujan/PureInnerClassFiniteness/InvariantCoordinates.lean 35eab1acd1d9542b0800262ad2a1a5ff2ae3aa749e9dc43e4c566f98454f1ce3
Modifications for this proof: renamed the overlapping C3, PI or InnerForms namespaces where applicable,
selected lemmas needed for this argument and adjusted their imports and references.
Licensed under Apache-2.0, see LICENSE in the root of goldbach-proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
section CQAvgGL

/-! Regular functions on GL, with entries of the matrix and its inverse as coordinates. -/

noncomputable section
namespace PIIntegral100.CQ
open MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

/-- The image of GL in the doubled matrix space is cut out by the two inverse equations. -/
theorem gl_closed (x : Slot n → K)
    (hx : x ∈ zeroLocus K (vanishingIdeal K (Set.range (@coord K _ n)))) :
    ∃ g : MatG n K, coord g = x := by
  let M (y : Slot n → K) (b : Bool) : Matrix (Fin n) (Fin n) K :=
    Matrix.of (fun i j => y (b,i,j))
  have hM (g : MatG n K) (b : Bool) : M (coord g) b * M (coord g) (!b) = 1 := by
    cases b
    · exact g.inv_val
    · exact g.val_inv
  have eqn (b : Bool) : M x b * M x (!b) = 1 := by
    ext i j
    let R : MvPolynomial (Slot n) K :=
      (∑ k : Fin n, X (b,i,k) * X (!b,k,j)) - C ((1 : Matrix (Fin n) (Fin n) K) i j)
    have hR (y : Slot n → K) :
        aeval y R = (M y b * M y (!b)) i j - (1 : Matrix (Fin n) (Fin n) K) i j := by
      simp only [R, M, map_sub, map_sum, map_mul, aeval_X, aeval_C, Algebra.algebraMap_self_apply,
        Matrix.mul_apply, Matrix.of_apply]
    have he : aeval x R = 0 := hx R (by
      rintro _ ⟨g, rfl⟩
      rw [hR, hM, sub_self])
    exact sub_eq_zero.mp ((hR x).symm.trans he)
  refine ⟨⟨M x true, M x false, eqn true, eqn false⟩, ?_⟩
  funext i
  rcases i with ⟨b, i, j⟩
  cases b <;> rfl

/-- A family of polynomials with no common zero generates the unit ideal modulo
the equations of GL. The family need not be finite. -/
theorem gl_span [IsAlgClosed K] {ι : Type} (P : ι → MvPolynomial (Slot n) K)
    (hn : ∀ g : MatG n K, ∃ i, eval (coord g) (P i) ≠ 0) :
    ∃ f ∈ Ideal.span (Set.range P), ∀ g : MatG n K, eval (coord g) f = 1 := by
  let I := Ideal.span (Set.range P)
  let J := vanishingIdeal K (Set.range (@coord K _ n))
  have htop : I ⊔ J = ⊤ := by
    by_contra ha
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (I ⊔ J) ha
    obtain ⟨x, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
    obtain ⟨hI,hJ⟩ := sup_le_iff.mp hle
    obtain ⟨g,rfl⟩ := gl_closed x (fun p hp =>
      (mem_vanishingIdeal_singleton_iff x p).mp (hJ hp))
    obtain ⟨i, hi⟩ := hn g
    exact hi ((mem_vanishingIdeal_singleton_iff _ _).mp
      (hI (Ideal.subset_span (Set.mem_range_self i))))
  have hu : (1 : MvPolynomial (Slot n) K) ∈ I ⊔ J := by rw [htop]; exact Submodule.mem_top
  obtain ⟨f, hf, r, hr, hfr⟩ := Submodule.mem_sup.mp hu
  refine ⟨f, hf, fun g => ?_⟩
  have hz : eval (coord g) r = 0 := hr (coord g) (Set.mem_range_self g)
  simpa only [map_add, map_one, hz, add_zero] using congrArg (eval (coord g)) hfr

/-- Finite Bézout over the matrix and inverse matrix coordinates. -/
theorem gl_bezout [IsAlgClosed K] {ι : Type} [Fintype ι] (P : ι → MvPolynomial (Slot n) K)
    (hn : ∀ g : MatG n K, ∃ i, eval (coord g) (P i) ≠ 0) :
    ∃ Q : ι → MvPolynomial (Slot n) K, ∀ g : MatG n K,
      ∑ i, eval (coord g) (Q i) * eval (coord g) (P i) = 1 := by
  obtain ⟨f,hf,he⟩ := gl_span P hn
  obtain ⟨Q,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hf
  exact ⟨Q, fun g => by simpa only [map_sum, map_mul] using he g⟩

end PIIntegral100.CQ
end

end CQAvgGL

section CQAvgLift

/-! Simultaneous averaging with formal coefficient variables.

The order of the factors matters here. To use right translation on H we
evaluate the original function at g h⁻¹. The extra factor w(h) allows
one-dimensional twists of this action. -/

noncomputable section
namespace PIIntegral100.CQ.Avg
open MvPolynomial
variable {K : Type} [Field K] {n : ℕ} {ι : Type}

abbrev GP (n : ℕ) (K : Type) [Field K] := MvPolynomial (Slot n) K
abbrev ev (g : MatG n K) (t : ι → K) : MvPolynomial ι (GP n K) →+* K :=
  eval₂Hom (eval (coord g)) t

private def pairCoord (s : Slot n) : MvPolynomial (Slot n) (GP n K) :=
  if s.1 then ∑ k : Fin n, C (X (true,s.2.1,k)) * X (false,k,s.2.2)
  else ∑ k : Fin n, X (true,s.2.1,k) * C (X (false,k,s.2.2))

private theorem ev_pairCoord (g h : MatG n K) (s : Slot n) :
    ev g (coord h) (pairCoord s) = coord (g * h⁻¹) s := by
  rcases s with ⟨b,i,j⟩
  cases b <;> simp only [pairCoord, ev, Bool.false_eq_true, ↓reduceIte,
    map_sum, map_mul, eval₂Hom_C, eval_X, eval₂Hom_X', coord, mul_inv_rev, inv_inv,
    Units.val_mul, Matrix.mul_apply]

private def shifted (p w : GP n K) : MvPolynomial (Slot n) (GP n K) :=
  MvPolynomial.map C w * eval₂Hom (C.comp C) pairCoord p

private theorem ev_shifted (g h : MatG n K) (p w : GP n K) :
    ev g (coord h) (shifted p w) = eval (coord h) w * eval (coord (g * h⁻¹)) p := by
  have h₁ : (eval (coord g)).comp C = RingHom.id K := RingHom.ext fun a => eval_C a
  have h₂ : (ev g (coord h)).comp (C.comp C) = RingHom.id K := by
    apply RingHom.ext
    intro a
    rw [RingHom.comp_apply, RingHom.comp_apply, ev, eval₂Hom_C, eval_C, RingHom.id_apply]
  rw [shifted, map_mul, map_eval₂Hom, h₂, show (fun s => ev g (coord h) (pairCoord s)) =
    coord (g * h⁻¹) from funext (ev_pairCoord g h)]
  rw [ev, eval₂Hom_map_hom, h₁]
  rfl

/-- The monomials of the second variables provide a single finite set for PLift. -/
private theorem span_family (H : Subgroup (MatG n K)) [Fintype ι]
    (B : ι → MvPolynomial (Slot n) (GP n K)) :
    ∃ s : Finset (GP n K), ∀ g : MatG n K, ∀ t : ι → K,
      (fun h : H => ∑ i, t i * ev g (coord h.val) (B i)) ∈
        Submodule.span K ((fun p (h : H) => eval (coord h.val) p) '' (s : Set _)) := by
  classical
  let M (d : Slot n →₀ ℕ) : GP n K := monomial d 1
  let s := Finset.univ.biUnion (fun i => (B i).support.image M)
  let W := Submodule.span K ((fun p (h : H) => eval (coord h.val) p) '' (s : Set _))
  refine ⟨s, fun g t => ?_⟩
  have hi (i : ι) : (fun h : H => ev g (coord h.val) (B i)) ∈ W := by
    have e : (fun h : H => ev g (coord h.val) (B i)) =
        ∑ d ∈ (B i).support, eval (coord g) ((B i).coeff d) •
          (fun h : H => eval (coord h.val) (M d)) := by
      funext h
      simp only [ev, coe_eval₂Hom, eval₂_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        M, eval_monomial, one_mul]
      rfl
    rw [e]
    refine W.sum_mem fun d hd => W.smul_mem _ (Submodule.subset_span ?_)
    exact ⟨M d, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem M hd⟩, rfl⟩
  have ht : (∑ i, t i • (fun h : H => ev g (coord h.val) (B i))) ∈ W :=
    W.sum_mem (fun i _ => W.smul_mem (t i) (hi i))
  convert ht using 1
  funext h
  rw [Finset.sum_apply]
  rfl

private theorem specialize (H : Subgroup (MatG n K)) [Fintype ι]
    (B : ι → MvPolynomial (Slot n) (GP n K)) (R : MvPolynomial H K) :
    ∃ F : MvPolynomial ι (GP n K), ∀ g : MatG n K, ∀ t : ι → K,
      ev g t F = eval (fun h : H => ∑ i, t i * ev g (coord h.val) (B i)) R := by
  let u (h : H) := ∑ i, X i * C (eval (fun s => C (coord h.val s)) (B i))
  refine ⟨eval₂Hom (C.comp C) u R, fun g t => ?_⟩
  have h₀ : (ev g t).comp (C.comp C) = RingHom.id K := by
    apply RingHom.ext
    intro a
    rw [RingHom.comp_apply, RingHom.comp_apply, ev, eval₂Hom_C, eval_C, RingHom.id_apply]
  have hu (h : H) : ev g t (u h) = ∑ i, t i * ev g (coord h.val) (B i) := by
    simp only [u, ev, map_sum, map_mul, eval₂Hom_X', eval₂Hom_C]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval₂_comp]
    simp only [Function.comp_def, eval_C, coe_eval₂Hom]
  rw [map_eval₂Hom, h₀, funext hu]
  rfl

/-- A polynomial average in formal variables, equivariant for a common
character. All parameters share the same normalized averaging polynomial. -/
theorem weighted (H : Subgroup (MatG n K)) (hlift : PLift (fun h : H => coord h.val))
    [Fintype ι] (Q : ι → GP n K) (w : GP n K) (χ : H → K)
    (hw : ∀ h k : H, eval (coord (h.val * k.val⁻¹)) w = χ k * eval (coord h.val) w) :
    ∃ F : MvPolynomial ι (GP n K),
      (∀ g : MatG n K, ev g (fun _ => 0) F = 0) ∧
      (∀ (g : MatG n K) (t : ι → K), (∀ h : H,
        ∑ i, t i * (eval (coord h.val) w * eval (coord (g * h.val⁻¹)) (Q i)) = 1) →
        ev g t F = 1) ∧
      (∀ (g : MatG n K) (k : H) (t : ι → K),
        ev (g * k.val) (fun i => χ k * t i) F = ev g t F) := by
  let B (i : ι) := shifted (Q i) w
  obtain ⟨s, hs⟩ := span_family H B
  obtain ⟨R,h₀,h₁,hR⟩ := hlift s
  obtain ⟨F,hF⟩ := specialize H B R
  refine ⟨F, ?_, ?_, ?_⟩
  · intro g
    simpa only [hF, zero_mul, Finset.sum_const_zero] using h₀
  · intro g t ht
    rw [hF]
    simp only [B, ev_shifted, ht]
    exact h₁
  · intro g k t
    rw [hF, hF, ← hR _ (hs g t) k⁻¹]
    apply congrArg (fun u : H → K => eval u R)
    funext h
    apply Finset.sum_congr rfl
    intro i _
    simp only [B, ev_shifted, Subgroup.coe_mul, Subgroup.coe_inv, hw, mul_inv_rev, inv_inv,
      mul_assoc]
    ring

/-- Subtracting the constant term puts the polynomial in the ideal of the
variables. Keeping the coefficient ring arbitrary preserves invariance. -/
theorem splitConstant {R : Type} [CommRing R] [Fintype ι] (F : MvPolynomial ι R) :
    ∃ U : ι → MvPolynomial ι R, ∑ i, U i * X i = F - C (constantCoeff F) := by
  apply Ideal.mem_span_range_iff_exists_fun.mp
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p i _ =>
    rw [map_mul, constantCoeff_X, mul_zero, map_zero, sub_zero]
    exact Ideal.mul_mem_left _ _ Ideal.mem_span_range_self

end PIIntegral100.CQ.Avg
end

end CQAvgLift

section CQAvgBez

/-! An invariant Bézout identity obtained by averaging with independent formal
variables and then specializing to the original invariant family. -/

noncomputable section
namespace PIIntegral100.CQ
open MvPolynomial Avg
variable {K : Type} [Field K] {n : ℕ} {ι : Type}

namespace Avg

/-- Polynomial representatives of regular H-invariants. -/
def fixed (H : Subgroup (MatG n K)) : Subring (GP n K) :=
  let S : Set (GP n K) := {p | ∀ g (h : H), eval (coord (g * h.val)) p = eval (coord g) p}
  let M : Submonoid (GP n K) :=
    ⟨⟨S, fun hp hq g h => by rw [map_mul, map_mul, hp g h, hq g h]⟩,
      fun _ _ => by rw [map_one, map_one]⟩
  let A : Subsemiring (GP n K) :=
    ⟨M, fun hp hq g h => by rw [map_add, map_add, hp g h, hq g h],
      fun _ _ => by rw [map_zero, map_zero]⟩
  ⟨A, fun hp g h => by rw [map_neg, map_neg, hp g h]⟩

private theorem descend [Infinite K] (H : Subgroup (MatG n K))
    (F : MvPolynomial ι (GP n K))
    (hF : ∀ (g : MatG n K) (h : H) (t : ι → K), ev (g * h.val) t F = ev g t F) :
    ∃ G : MvPolynomial ι (fixed H), MvPolynomial.map (fixed H).subtype G = F := by
  classical
  apply mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  obtain ⟨d,_,rfl⟩ := mem_coeffs_iff.mp hc
  refine ⟨⟨F.coeff d, ?_⟩, rfl⟩
  intro g h
  have eq : MvPolynomial.map (eval (coord (g * h.val))) F =
      MvPolynomial.map (eval (coord g)) F := by
    apply MvPolynomial.funext
    intro t
    rw [eval_map, eval_map]
    exact hF g h t
  rw [← coeff_map, ← coeff_map, eq]

theorem specialize_fixed [Infinite K] (H : Subgroup (MatG n K)) [Fintype ι]
    (P : ι → GP n K) (hP : ∀ i, P i ∈ fixed H)
    (F : MvPolynomial ι (GP n K))
    (hz : ∀ g : MatG n K, ev g (fun _ => 0) F = 0)
    (ho : ∀ g : MatG n K, ev g (fun i => eval (coord g) (P i)) F = 1)
    (hF : ∀ (g : MatG n K) (h : H) (t : ι → K), ev (g * h.val) t F = ev g t F) :
    ∃ Q : ι → GP n K, (∀ i, Q i ∈ fixed H) ∧
      ∀ g : MatG n K, ∑ i, eval (coord g) (Q i) * eval (coord g) (P i) = 1 := by
  obtain ⟨G,rfl⟩ := descend H F hF
  let p : ι → fixed H := fun i => ⟨P i, hP i⟩
  obtain ⟨U,hU⟩ := splitConstant G
  refine ⟨fun i => (eval p (U i)).val, fun i => (eval p (U i)).property, fun g => ?_⟩
  let f := (eval (coord g)).comp (fixed H).subtype
  have h₀ : f (constantCoeff G) = 0 := by
    have e := hz g
    rw [ev, eval₂Hom_map_hom, eval₂Hom_zero', RingHom.comp_apply] at e
    exact e
  have h₁ : eval₂Hom f (f ∘ p) G = 1 := by
    have e := ho g
    rw [ev, eval₂Hom_map_hom] at e
    exact e
  have hu := congrArg (eval₂Hom f (f ∘ p)) hU
  rw [map_sum, map_sub, h₁, eval₂Hom_C, h₀, sub_zero] at hu
  simp only [map_mul, eval₂Hom_X'] at hu
  change ∑ i, f (eval p (U i)) * (f ∘ p) i = 1
  simp only [eval₂_comp]
  exact hu

end Avg

/-- An invariant family with no common zero on GL generates 1 with invariant
coefficients. No linear averaging operator or division by group orders is used. -/
theorem invariant_bezout [IsAlgClosed K] (H : Subgroup (MatG n K))
    (hlift : PLift (fun h : H => coord h.val)) [Fintype ι]
    (P : ι → MvPolynomial (Slot n) K)
    (hi : ∀ i g (h : H), eval (coord (g * h.val)) (P i) = eval (coord g) (P i))
    (hn : ∀ g : MatG n K, ∃ i, eval (coord g) (P i) ≠ 0) :
    ∃ Q : ι → MvPolynomial (Slot n) K,
      (∀ i g (h : H), eval (coord (g * h.val)) (Q i) = eval (coord g) (Q i)) ∧
      ∀ g : MatG n K, ∑ i, eval (coord g) (Q i) * eval (coord g) (P i) = 1 := by
  obtain ⟨Q,hQ⟩ := gl_bezout P hn
  obtain ⟨F,h₀,h₁,hF⟩ := weighted H hlift Q 1 (fun _ => 1)
    (fun _ _ => by rw [map_one, map_one, one_mul])
  refine specialize_fixed H P hi F h₀ ?_ ?_
  · intro g
    apply h₁
    intro h
    rw [← hQ (g * h.val⁻¹)]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_one, one_mul, mul_comm]
    exact congrArg (eval (coord (g * h.val⁻¹)) (Q i) * ·) (hi i g h⁻¹).symm
  · intro g h t
    simpa only [one_mul] using hF g h t

end PIIntegral100.CQ
end

end CQAvgBez

section CQAvgTwist

/-! Construct the inverse character itself by factoring a formal parameter
before specializing it. This also works on the zero set of the given
semi-invariant. -/

noncomputable section
namespace PIIntegral100.CQ
open MvPolynomial Avg
variable {K : Type} [Field K] {n : ℕ}

namespace Avg

private theorem cancel_parameter [Infinite K] (V : MvPolynomial Unit (GP n K))
    (x y : MatG n K) (a : K)
    (h : ∀ t : Unit → K, ev y (fun i => a * t i) V * (a * t ()) = ev x t V * t ()) :
    ∀ t : Unit → K, a * ev y (fun i => a * t i) V = ev x t V := by
  let L := eval₂Hom (C.comp (eval (coord y))) (fun i : Unit => C a * X i) V
  let R := MvPolynomial.map (eval (coord x)) V
  have hL (t : Unit → K) : eval t L = ev y (fun i => a * t i) V := by
    have e : (eval t).comp (C.comp (eval (coord y))) = eval (coord y) := by
      apply RingHom.ext
      intro p
      rw [RingHom.comp_apply, RingHom.comp_apply, eval_C]
    simp only [L, map_eval₂Hom, e, map_mul, eval_C, eval_X, ev]
  have hR (t : Unit → K) : eval t R = ev x t V := eval_map _ _ _
  have he : C a * L * X () = R * X () := by
    apply MvPolynomial.funext
    intro t
    rw [map_mul, map_mul, map_mul, eval_X, eval_C, hL, hR, ← h]
    ring
  have eq := mul_right_cancel₀ (X_ne_zero ()) he
  intro t
  simpa only [map_mul, eval_C, hL, hR] using congrArg (eval t) eq

private theorem inv_regular (p : GP n K) :
    ∃ w : GP n K, ∀ g : MatG n K, eval (coord g) w = eval (coord g⁻¹) p := by
  let swap (s : Slot n) : Slot n := (!s.1,s.2)
  refine ⟨rename swap p, fun g => ?_⟩
  have eq : coord g ∘ swap = coord g⁻¹ := by
    funext s
    rcases s with ⟨b,i,j⟩
    cases b <;> simp [coord, swap]
  rw [eval_rename, eq]

theorem divide_formal [Infinite K] (H : Subgroup (MatG n K)) (χ : H → K)
    (p : GP n K) (hp : eval (coord 1) p = 1)
    (hs : ∀ g (h : H), eval (coord (g * h.val)) p = χ h * eval (coord g) p)
    (F : MvPolynomial Unit (GP n K))
    (hz : ∀ g : MatG n K, ev g (fun _ => 0) F = 0)
    (ho : ev 1 (fun _ => 1) F = 1)
    (hF : ∀ (g : MatG n K) (h : H) (t : Unit → K),
      ev (g * h.val) (fun i => χ h * t i) F = ev g t F) :
    ∃ q : GP n K, eval (coord 1) q = 1 ∧
      ∀ g (h : H), χ h * eval (coord (g * h.val)) q = eval (coord g) q := by
  obtain ⟨U,hU⟩ := splitConstant F
  let V := U ()
  have hV (g : MatG n K) (t : Unit → K) : ev g t V * t () = ev g t F := by
    have e : eval (coord g) (constantCoeff F) = 0 := by
      have eg := hz g
      rw [ev, eval₂Hom_zero', RingHom.comp_apply] at eg
      exact eg
    have hu := congrArg (ev g t) hU
    simpa only [Fintype.sum_unique, ev, map_mul, eval₂Hom_X', map_sub, eval₂Hom_C, e, sub_zero]
      using hu
  let q : GP n K := eval (fun _ => p) V
  have hq (g : MatG n K) : eval (coord g) q = ev g (fun _ => eval (coord g) p) V :=
    eval₂_comp _ _ _
  refine ⟨q, ?_, ?_⟩
  · rw [hq, hp]
    simpa only [mul_one] using (hV 1 (fun _ => 1)).trans ho
  · intro g h
    rw [hq, hq, hs]
    apply cancel_parameter V g (g * h.val) (χ h)
    intro t
    rw [hV (g * h.val) (fun i => χ h * t i), hV, hF]

end Avg

/-- A normalized semi-invariant admits a normalized partner of inverse
character. The conclusion does not require replacing the character by a power. -/
theorem inverse_character [Infinite K] (H : Subgroup (MatG n K))
    (hlift : PLift (fun h : H => coord h.val)) (χ : H → K)
    (p : MvPolynomial (Slot n) K) (hp : eval (coord 1) p = 1)
    (hs : ∀ g (h : H), eval (coord (g * h.val)) p = χ h * eval (coord g) p) :
    ∃ q : MvPolynomial (Slot n) K, eval (coord 1) q = 1 ∧
      ∀ g (h : H), χ h * eval (coord (g * h.val)) q = eval (coord g) q := by
  obtain ⟨w,hw⟩ := Avg.inv_regular p
  have hχ (h : H) : eval (coord h.val) p = χ h := by
    simpa only [one_mul, hp, mul_one] using hs 1 h
  have hwχ (h k : H) : eval (coord (h.val * k.val⁻¹)) w = χ k * eval (coord h.val) w := by
    rw [hw, hw, mul_inv_rev, inv_inv]
    change eval (coord (k.val * (h⁻¹ : H).val)) p = χ k * eval (coord (h⁻¹ : H).val) p
    rw [hs, hχ, hχ, mul_comm]
  obtain ⟨F,h₀,h₁,hF⟩ := weighted H hlift (fun _ : Unit => w) w χ hwχ
  refine divide_formal H χ p hp hs F h₀ (h₁ 1 (fun _ => 1) ?_) hF
  intro h
  simp only [Fintype.sum_unique, one_mul, hw, inv_inv, hχ h]
  rw [mul_comm, ← hs, inv_mul_cancel, hp]

end PIIntegral100.CQ
end

end CQAvgTwist

section CQMinOrbit

/-!
# Finite translation spaces in a coordinate ring

Split multiplication into a finite sum of products in the two arguments.
This gives both finite-dimensional translation hulls and regularity of
their matrix coefficients. The GL case permits entries of the inverse.
-/

noncomputable section
namespace PIIntegral100.CQ
open MvPolynomial
open scoped Classical

variable {K G : Type} [Field K]

namespace Minor

def point (A : Subalgebra K (G → K)) (x : G) : A →ₐ[K] K :=
  (Pi.evalAlgHom K (fun _ : G => K) x).comp A.val

theorem point_ext (A : Subalgebra K (G → K)) {f u : A}
    (h : ∀ x, point A x f = point A x u) : f = u :=
  Subtype.ext (funext h)

variable [Group G] {A : Subalgebra K (G → K)}

/-- The pullback under multiplication is a finite sum of pure tensors. -/
def Sep (f : A) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (u v : ι → A), ∀ x g : G,
    point A (x*g) f = ∑ i, point A x (u i) * point A g (v i)

theorem Sep.add {f p : A} (hf : Sep f) (hp : Sep p) : Sep (f+p) := by
  obtain ⟨ι,_,u,v,hu⟩ := hf
  obtain ⟨κ,_,a,b,ha⟩ := hp
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim u a, Sum.elim v b, ?_⟩
  intro x g
  simp only [map_add, hu, ha, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem Sep.mul {f p : A} (hf : Sep f) (hp : Sep p) : Sep (f*p) := by
  obtain ⟨ι,_,u,v,hu⟩ := hf
  obtain ⟨κ,_,a,b,ha⟩ := hp
  refine ⟨ι × κ, inferInstance, fun i => u i.1 * a i.2, fun i => v i.1 * b i.2, ?_⟩
  intro x g
  rw [map_mul, hu, ha, Finset.sum_mul, Fintype.sum_prod_type]
  simp only [map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

variable (D : ∀ f : A, Sep f)

theorem Sep.right {f : A} (hf : Sep f) (g : G) :
    ∃ y : A, ∀ x, point A x y = point A (x*g) f := by
  obtain ⟨ι,_,u,v,hu⟩ := hf
  refine ⟨∑ i, point A g (v i) • u i, ?_⟩
  intro x
  simp only [hu, map_sum, map_smul, smul_eq_mul, mul_comm]

def act (D : ∀ f : A, Sep f) (g : G) : A →ₗ[K] A where
  toFun f := ((D f).right g).choose
  map_add' f p := point_ext A fun x => by
    rw [((D _).right g).choose_spec, map_add, map_add,
        ((D _).right g).choose_spec, ((D _).right g).choose_spec]
  map_smul' c f := point_ext A fun x => by
    rw [RingHom.id_apply, ((D _).right g).choose_spec, map_smul, map_smul,
        ((D _).right g).choose_spec]

theorem act_eval (g x : G) (f : A) :
    point A x (act D g f) = point A (x*g) f :=
  ((D f).right g).choose_spec x

theorem act_mul (x g : G) (f : A) : act D (x*g) f = act D x (act D g f) := by
  apply point_ext A
  intro y
  simp only [act_eval, mul_assoc]

theorem act_one (f : A) : act D 1 f = f := by
  exact point_ext A fun x => by rw [act_eval, mul_one]

theorem act_sum {ι : Type} [Fintype ι] (f : A) (u v : ι → A)
    (h : ∀ x g : G, point A (x*g) f = ∑ i, point A x (u i) * point A g (v i)) (g : G) :
    act D g f = ∑ i, point A g (v i) • u i := by
  apply point_ext A
  intro x
  simp only [act_eval, h, map_sum, map_smul, smul_eq_mul, mul_comm]

theorem exists_coeff (L : A →ₗ[K] K) (f : A) :
    ∃ p : A, ∀ g, point A g p = L (act D g f) := by
  obtain ⟨ι,_,u,v,hu⟩ := D f
  refine ⟨∑ i, L (u i) • v i, ?_⟩
  intro g
  rw [act_sum D f u v hu]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

def cf (D : ∀ f : A, Sep f) (L : A →ₗ[K] K) (f : A) : A :=
  (exists_coeff D L f).choose

theorem cf_eval (L : A →ₗ[K] K) (f : A) (g : G) :
    point A g (cf D L f) = L (act D g f) :=
  (exists_coeff D L f).choose_spec g

def vanish (A : Subalgebra K (G → K)) (H : Subgroup G) : Ideal A :=
  RingHom.ker (AlgHom.pi fun h : H => point A h.val)

theorem mem_vanish {f : A} {H : Subgroup G} :
    f ∈ vanish A H ↔ ∀ h : H, point A h.val f = 0 := by
  change (fun h : H => point A h.val f) = (0 : H → K) ↔ _
  exact funext_iff

theorem orbit_finite {ι : Type} [Fintype ι] (s : ι → A) (H : Subgroup G) :
    Module.Finite K (Submodule.span K (Set.range fun i : ι × H => act D i.2.val (s i.1))) := by
  choose κ hk u v he using fun i => D (s i)
  let W := Submodule.span K (Set.range fun j : (Σ i, κ i) => u j.1 j.2)
  let V := Submodule.span K (Set.range fun i : ι × H => act D i.2.val (s i.1))
  have hle : V ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,h⟩,rfl⟩
    change act D h.val (s i) ∈ W
    rw [act_sum D (s i) (u i) (v i) (he i)]
    apply Submodule.sum_mem
    intro j _
    exact W.smul_mem _ (Submodule.subset_span ⟨⟨i,j⟩,rfl⟩)
  have hw : W.FG := Submodule.fg_span (Set.finite_range _)
  exact Module.Finite.of_fg (hw.of_le hle)

/-- A finite-dimensional H-stable subspace of the vanishing ideal which
generates it as an ideal of the entire coordinate ring. -/
theorem stable_hull [IsNoetherianRing A] (H : Subgroup G) :
    ∃ U : Submodule K A, Module.Finite K U ∧
      (∀ h : H, ∀ f ∈ U, act D h.val f ∈ U) ∧
      (∀ f ∈ U, f ∈ vanish A H) ∧ vanish A H ≤ Ideal.span (U : Set A) := by
  have ht : (vanish A H).FG := IsNoetherian.noetherian _
  obtain ⟨m,s,hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp ht
  let t := fun i : Fin m × H => act D i.2.val (s i.1)
  let U := Submodule.span K (Set.range t)
  have hsm (i) : s i ∈ vanish A H := by
    rw [← hs]
    exact Submodule.subset_span (Set.mem_range_self i)
  refine ⟨U, orbit_finite D s H, ?_, ?_, ?_⟩
  · intro h f hf
    induction hf using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨i,k⟩,rfl⟩ := hy
      change act D h.val (act D k.val (s i)) ∈ U
      rw [← act_mul]
      exact Submodule.subset_span ⟨(i,h*k),rfl⟩
    | zero => rw [map_zero]; exact U.zero_mem
    | add _ _ _ _ ha hb => rw [map_add]; exact U.add_mem ha hb
    | smul c _ _ ha => rw [map_smul]; exact U.smul_mem c ha
  · intro f hf
    rw [mem_vanish]
    intro h
    induction hf using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨i,k⟩,rfl⟩ := hy
      change point A h.val (act D k.val (s i)) = 0
      rw [act_eval]
      exact mem_vanish.mp (hsm i) (h*k)
    | zero => exact map_zero _
    | add _ _ _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul _ _ _ ha => rw [map_smul, ha, smul_zero]
  · rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Ideal.subset_span
    have hu : act D 1 (s i) ∈ U := Submodule.subset_span ⟨(i,1),rfl⟩
    rwa [act_one] at hu

end Minor
end PIIntegral100.CQ
end

end CQMinOrbit

section CQMinDet

/-!
# Determinantal equations for a subgroup

Take a basis of a finite-dimensional space of functions vanishing on H.
Apply tuples of linear forms to its translates, and take determinants.
The resulting coefficients have one common H-character. Replacing one
linear form by evaluation at the identity gives Cramer's numerators for
the original basis, over the coordinate ring itself.
-/

noncomputable section
namespace PIIntegral100.CQ.Minor

variable {K G : Type} [Field K] [Group G]
  {A : Subalgebra K (G → K)} (D : ∀ f : A, Sep f)
  {U : Submodule K A} {κ : Type}
  (b : Module.Basis κ K U)

def mat (L : κ → A →ₗ[K] K) : Matrix κ κ A :=
  Matrix.of fun i j => cf D (L j) (b i).val

variable [Fintype κ] [DecidableEq κ]

theorem mat_eval (L : κ → A →ₗ[K] K) (g : G) (i j : κ) :
    (point A g).mapMatrix (mat D b L) i j = L j (act D g (b i).val) :=
  cf_eval D _ _ _

def disc (L : κ → A →ₗ[K] K) : A := (mat D b L).det

theorem split_submodule {V : Type} [AddCommGroup V] [Module K V] (W : Submodule K V) :
    ∃ r : V →ₗ[K] W, ∀ w : W, r w.val = w := by
  obtain ⟨r,hr⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  exact ⟨r, fun w => DFunLike.congr_fun hr w⟩

theorem disc_one (g : G) : ∃ L, point A g (disc D b L) = 1 := by
  obtain ⟨r,hrv⟩ := split_submodule U
  let L : κ → A →ₗ[K] K := fun j => ((b.coord j).comp r).comp (act D g⁻¹)
  refine ⟨L, ?_⟩
  have hmat : (point A g).mapMatrix (mat D b L) = 1 := by
    apply Matrix.ext
    intro i j
    rw [mat_eval]
    change b.coord j (r (act D g⁻¹ (act D g (b i).val))) = _
    rw [← act_mul, inv_mul_cancel, act_one, hrv, Module.Basis.coord_apply,
        b.repr_self, Finsupp.single_apply, Matrix.one_apply]
  rw [disc, AlgHom.map_det, hmat, Matrix.det_one]

theorem disc_semi (H : Subgroup G) (hs : ∀ h : H, ∀ f ∈ U, act D h.val f ∈ U) :
    ∃ χ : H → K, ∀ g (h : H) L,
      point A (g*h.val) (disc D b L) = χ h * point A g (disc D b L) := by
  let w (h : H) (i : κ) : U := ⟨act D h.val (b i).val, hs h _ (b i).property⟩
  let T (h : H) : Matrix κ κ K := Matrix.of fun i j => b.repr (w h i) j
  have hw (h : H) (i : κ) :
      act D h.val (b i).val = ∑ j, T h i j • (b j).val := by
    have he := congrArg U.subtype (b.sum_repr (w h i)).symm
    rw [map_sum] at he
    simp only [map_smul] at he
    exact he
  refine ⟨fun h => (T h).det, ?_⟩
  intro g h L
  have he : (point A (g*h.val)).mapMatrix (mat D b L) =
      T h * (point A g).mapMatrix (mat D b L) := by
    apply Matrix.ext
    intro i j
    rw [mat_eval, act_mul, hw, Matrix.mul_apply]
    simp only [map_sum, map_smul, mat_eval, smul_eq_mul]
  rw [disc, AlgHom.map_det, AlgHom.map_det, he, Matrix.det_mul]

theorem cf_at_one (f : A) : cf D (point A 1).toLinearMap f = f := by
  apply point_ext A
  intro g
  rw [cf_eval]
  change point A 1 (act D g f) = _
  rw [act_eval, one_mul]

theorem disc_update (L : κ → A →ₗ[K] K) (j : κ) :
    disc D b (Function.update L j (point A 1).toLinearMap) =
      (mat D b L).cramer (fun i => (b i).val) j := by
  rw [disc, Matrix.cramer_apply]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i k
  rw [Matrix.updateCol_apply]
  by_cases hk : k = j
  · subst k
    simp only [mat, Matrix.of_apply, Function.update_self, ite_true, cf_at_one]
  · simp only [mat, Matrix.of_apply, Function.update_of_ne hk, ite_eq_right hk]

theorem disc_update_zero (hz : ∀ i, point A 1 (b i).val = 0)
    (L : κ → A →ₗ[K] K) (j : κ) :
    point A 1 (disc D b (Function.update L j (point A 1).toLinearMap)) = 0 := by
  rw [disc, AlgHom.map_det]
  apply Matrix.det_eq_zero_of_column_eq_zero j
  intro i
  rw [mat_eval, Function.update_self, act_one]
  exact hz i

theorem disc_mem (L : κ → A →ₗ[K] K) (J : Ideal A)
    (hm : ∀ j, disc D b (Function.update L j (point A 1).toLinearMap) ∈ J) (i : κ) :
    disc D b L * (b i).val ∈ J := by
  let M := mat D b L
  let v := fun j => (b j).val
  have hc (j) : M.cramer v j ∈ J := by
    have he := hm j
    rw [disc_update] at he
    exact he
  change (M.det • v) i ∈ J
  rw [← Matrix.mulVec_cramer, Matrix.mulVec_apply, dotProduct]
  exact J.sum_mem fun j _ => J.mul_mem_left _ (hc j)

omit [Group G] [DecidableEq κ] in
theorem span_of_basis_mem (J : Ideal A) (h : ∀ i, (b i).val ∈ J) :
    Ideal.span (U : Set A) ≤ J := by
  apply Ideal.span_le.mpr
  intro f hf
  let u : U := ⟨f,hf⟩
  have he : f = ∑ i, b.repr u i • (b i).val := by
    have hu := congrArg U.subtype (b.sum_repr u).symm
    rw [map_sum] at hu
    simp only [map_smul] at hu
    exact hu
  rw [he]
  apply J.sum_mem
  intro i _
  rw [Algebra.smul_def]
  exact J.mul_mem_left _ (h i)

end PIIntegral100.CQ.Minor
end

end CQMinDet

section CQMinGL

/-! The regular functions on GL form a Noetherian algebra with split multiplication.
A family of functions generating a proper ideal has a common zero. -/

noncomputable section
namespace PIIntegral100.CQ.Minor

open MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

def realise (n : ℕ) (K : Type) [Field K] :
    MvPolynomial (Slot n) K →ₐ[K] (MatG n K → K) :=
  AlgHom.pi fun g : MatG n K => aeval (coord g)

abbrev alg (n : ℕ) (K : Type) [Field K] := (realise n K).range

abbrev poly : MvPolynomial (Slot n) K →ₐ[K] alg n K :=
  (realise n K).rangeRestrict

theorem poly_surj : Function.Surjective (poly (n := n) (K := K)) :=
  (realise n K).rangeRestrict_surjective

theorem poly_eval (p : MvPolynomial (Slot n) K) (g : MatG n K) :
    point (alg n K) g (poly p) = eval (coord g) p := rfl

theorem alg_noeth : IsNoetherianRing (alg n K) :=
  isNoetherianRing_of_surjective _ _ poly.toRingHom poly_surj

theorem sep_X (i : Slot n) : Sep (poly (X i : MvPolynomial (Slot n) K)) := by
  rcases i with ⟨b,i,j⟩
  cases b
  · refine ⟨Fin n, inferInstance, fun k => poly (X (false,k,j)),
      fun k => poly (X (false,i,k)), ?_⟩
    intro x g
    simp only [poly_eval, eval_X]
    change ((x*g)⁻¹).val i j = ∑ k, (x⁻¹).val k j * (g⁻¹).val i k
    rw [mul_inv_rev, Units.val_mul, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · refine ⟨Fin n, inferInstance, fun k => poly (X (true,i,k)),
      fun k => poly (X (true,k,j)), ?_⟩
    intro x g
    simp only [poly_eval, eval_X]
    change (x*g).val i j = ∑ k, x.val i k * g.val k j
    rw [Units.val_mul, Matrix.mul_apply]

theorem alg_sep (f : alg n K) : Sep f := by
  obtain ⟨p,rfl⟩ := poly_surj f
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Unit, inferInstance, fun _ => poly (C a), fun _ => 1, ?_⟩
    intro x g
    simp only [poly_eval, eval_C, map_one, mul_one, Fintype.sum_unique]
  | add _ _ ha hb =>
    rw [map_add]
    exact ha.add hb
  | mul_X _ i ha =>
    rw [map_mul]
    exact ha.mul (sep_X i)

theorem alg_span [IsAlgClosed K] {ι : Type} (P : ι → alg n K)
    (hn : ∀ g, ∃ i, point (alg n K) g (P i) ≠ 0) :
    (1 : alg n K) ∈ Ideal.span (Set.range P) := by
  choose p hp using fun i => poly_surj (P i)
  have hh (g : MatG n K) : ∃ i, eval (coord g) (p i) ≠ 0 := by
    obtain ⟨i,hi⟩ := hn g
    exact ⟨i,by rwa [← poly_eval, hp]⟩
  obtain ⟨q,hq,he⟩ := gl_span p hh
  have h1 : poly q = 1 := by
    apply point_ext (alg n K)
    intro g
    rw [poly_eval, he, map_one]
  have hle : Ideal.span (Set.range p) ≤ (Ideal.span (Set.range P)).comap poly := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Ideal.subset_span ⟨i,(hp i).symm⟩
  rw [← h1]
  exact hle hq

end PIIntegral100.CQ.Minor
end

end CQMinGL

section CQMin

/-!
# A finite determinantal presentation of the subgroup ideal

For a subgroup H of GL over an algebraically closed field, produce a
base-point-free family of regular semi-invariants of common character.
Proportionality with their values at the identity generates the full
vanishing ideal of H in the coordinate ring of GL, without taking radicals.
-/

noncomputable section
namespace PIIntegral100.CQ
open MvPolynomial
open scoped Classical

variable {K G : Type} [Field K] [Group G]

namespace Minor

variable {A : Subalgebra K (G → K)}

def propEq {ι : Type} (P : ι → A) (j i : ι) : A :=
  P i - point A 1 (P i) • P j

theorem propEq_vanish {ι : Type} (P : ι → A) (j : ι) (H : Subgroup G) (χ : H → K)
    (hj : point A 1 (P j) = 1)
    (hs : ∀ g (h : H) i, point A (g*h.val) (P i) = χ h * point A g (P i)) :
    Ideal.span (Set.range (propEq P j)) ≤ vanish A H := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply mem_vanish.mpr
  intro h
  have he (a : ι) : point A h.val (P a) = χ h * point A 1 (P a) := by
    simpa only [one_mul] using hs 1 h a
  rw [propEq, map_sub, map_smul, smul_eq_mul, he i, he j, hj, mul_one, mul_comm, sub_self]

theorem finite_minors (D : ∀ f : A, Sep f) (H : Subgroup G)
    {U : Submodule K A} {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ K U)
    (hs : ∀ h : H, ∀ f ∈ U, act D h.val f ∈ U)
    (hz : ∀ f ∈ U, f ∈ vanish A H)
    (hgen : vanish A H ≤ Ideal.span (U : Set A))
    (hu : (1 : A) ∈ Ideal.span (Set.range (disc D b))) :
    ∃ (m : ℕ) (P : Fin m → A) (j : Fin m) (χ : H → K),
      point A 1 (P j) = 1 ∧
      (∀ g, ∃ i, point A g (P i) ≠ 0) ∧
      (∀ g (h : H) i, point A (g*h.val) (P i) = χ h * point A g (P i)) ∧
      vanish A H = Ideal.span (Set.range (propEq P j)) := by
  obtain ⟨c,hc⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hu
  change ∑ L ∈ c.support, c L * disc D b L = 1 at hc
  obtain ⟨t,ht⟩ := disc_one D b 1
  obtain ⟨χ,hχ⟩ := disc_semi D b H hs
  let T := Option (c.support × Option κ)
  let fam : T → κ → A →ₗ[K] K
    | none => t
    | some (L,none) => L.val
    | some (L,some i) => Function.update L.val i (point A 1).toLinearMap
  let e := Fintype.equivFin T
  let P := fun i => disc D b (fam (e.symm i))
  let j := e none
  have hv (k : T) : P (e k) = disc D b (fam k) := by
    simp only [P, e.symm_apply_apply]
  have hj : point A 1 (P j) = 1 := by rw [show j = e none from rfl, hv]; exact ht
  have hsemi (g : G) (h : H) (i) :
      point A (g*h.val) (P i) = χ h * point A g (P i) := hχ g h _
  refine ⟨_,P,j,χ,hj,?_,hsemi,le_antisymm ?_ (propEq_vanish P j H χ hj hsemi)⟩
  · intro g
    by_contra! hn
    have he : point A g (∑ L ∈ c.support, c L * disc D b L) = 0 := by
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro L hL
      have hl := hn (e (some (⟨L,hL⟩,none)))
      rw [hv] at hl
      change point A g (disc D b L) = 0 at hl
      rw [map_mul, hl, mul_zero]
    rw [hc, map_one] at he
    exact one_ne_zero he
  · let J := Ideal.span (Set.range (propEq P j))
    have hzero (i) : point A 1 (b i).val = 0 :=
      mem_vanish.mp (hz _ (b i).property) 1
    apply hgen.trans
    apply span_of_basis_mem b J
    intro i
    rw [← one_mul (b i).val, ← hc, Finset.sum_mul]
    apply J.sum_mem
    intro L hL
    rw [mul_assoc]
    apply J.mul_mem_left
    apply disc_mem D b L J _ i
    intro k
    let a : T := some (⟨L,hL⟩,some k)
    have ha : P (e a) = disc D b (Function.update L k (point A 1).toLinearMap) := hv a
    have hpa : propEq P j (e a) ∈ J := Ideal.subset_span (Set.mem_range_self _)
    rw [propEq, ha, disc_update_zero D b hzero, zero_smul, sub_zero] at hpa
    exact hpa

theorem finite_basis {V : Type} [AddCommGroup V] [Module K V]
    (U : Submodule K V) [Module.Finite K U] :
    ∃ d, Nonempty (Module.Basis (Fin d) K U) :=
  ⟨_, ⟨Module.finBasis K U⟩⟩

end Minor
open Minor

/-- The common multiplier of a normalized regular semi-invariant is a
character with values in units, regular on the subgroup. -/
theorem regular_character {n : ℕ} (H : Subgroup (MatG n K)) (χ : H → K)
    (p : MvPolynomial (Slot n) K) (hp : eval (coord 1) p = 1)
    (hs : ∀ g (h : H), eval (coord (g * h.val)) p = χ h * eval (coord g) p) :
    ∃ ψ : H →* Kˣ, ∀ h, (ψ h).val = χ h ∧ χ h = eval (coord h.val) p := by
  have he (h : H) : χ h = eval (coord h.val) p := by
    simpa only [one_mul, hp, mul_one] using (hs 1 h).symm
  let f : H →* K := {
    toFun := χ
    map_one' := (he 1).trans hp
    map_mul' x y := by
      rw [he (x*y)]
      change eval (coord (x.val * y.val)) p = _
      rw [hs, ← he x, mul_comm] }
  exact ⟨f.toHomUnits, fun h => ⟨rfl, he h⟩⟩

/-- The determinantal equations generate all regular functions on GL
vanishing on H. Closedness of H is not needed for this ideal statement. -/
theorem chevalley {n : ℕ} [IsAlgClosed K] (H : Subgroup (MatG n K)) :
    ∃ (m : ℕ) (P : Fin m → MvPolynomial (Slot n) K) (j : Fin m) (χ : H → K),
      eval (coord (1 : MatG n K)) (P j) = 1 ∧
      (∀ g : MatG n K, ∃ i, eval (coord g) (P i) ≠ 0) ∧
      (∀ g : MatG n K, ∀ (h : H) i,
        eval (coord (g*h.val)) (P i) = χ h * eval (coord g) (P i)) ∧
      (∀ p : MvPolynomial (Slot n) K, (∀ h : H, eval (coord h.val) p = 0) →
        ∃ Q : Fin m → MvPolynomial (Slot n) K, ∀ g : MatG n K,
          eval (coord g) p = ∑ i, eval (coord g) (Q i) *
            (eval (coord g) (P i) - eval (coord (1 : MatG n K)) (P i) * eval (coord g) (P j))) := by
  let D : ∀ f : alg n K, Sep f := alg_sep
  have : IsNoetherianRing (alg n K) := alg_noeth
  obtain ⟨U,hU,hs,hz,hgen⟩ := stable_hull D H
  obtain ⟨_,⟨b⟩⟩ := finite_basis U
  have hu : (1 : alg n K) ∈ Ideal.span (Set.range (disc D b)) := by
    apply alg_span
    intro g
    obtain ⟨L,hL⟩ := disc_one D b g
    exact ⟨L, hL ▸ one_ne_zero⟩
  obtain ⟨m,R,j,χ,hj,hn,he,hfull⟩ := finite_minors D H b hs hz hgen hu
  choose P hP using fun i => poly_surj (R i)
  have hval (g : MatG n K) (i) : eval (coord g) (P i) = point (alg n K) g (R i) :=
    by rw [← poly_eval, hP]
  refine ⟨m,P,j,χ,?_,?_,?_,?_⟩
  · rw [hval, hj]
  · intro g
    obtain ⟨i,hi⟩ := hn g
    exact ⟨i,by rwa [hval]⟩
  · intro g h i
    rw [hval, hval, he]
  · intro p hp
    have hv : poly p ∈ vanish (alg n K) H := mem_vanish.mpr hp
    rw [hfull] at hv
    obtain ⟨r,hr⟩ := Ideal.mem_span_range_iff_exists_fun.mp hv
    choose Q hQ using fun i => poly_surj (r i)
    refine ⟨Q,?_⟩
    intro g
    rw [← poly_eval p, ← hr, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, propEq, map_sub, map_smul, smul_eq_mul, ← poly_eval (Q i), hQ,
        hval, hval, hval]

end PIIntegral100.CQ
end

end CQMin

section CQAvg

/-! A common finite system of invariant equations for the identity fibre. -/

noncomputable section
namespace PIIntegral100.CQ
open MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

/-- The same finite invariant family generates the full vanishing ideal of H
in the coordinate ring of GL. In particular, the equations control infinitesimal
directions as well as ordinary points. -/
theorem invariant_span [IsAlgClosed K] (H : Subgroup (MatG n K))
    (hlift : PLift (fun h : H => coord h.val)) :
    ∃ (m : ℕ) (P : Fin m → MvPolynomial (Slot n) K),
      (∀ i g (h : H), eval (coord (g * h.val)) (P i) = eval (coord g) (P i)) ∧
      (∀ i, eval (coord (1 : MatG n K)) (P i) = 0) ∧
      (∀ p : MvPolynomial (Slot n) K, (∀ h : H, eval (coord h.val) p = 0) →
        ∃ Q : Fin m → MvPolynomial (Slot n) K, ∀ g : MatG n K,
          eval (coord g) p = ∑ i, eval (coord g) (Q i) * eval (coord g) (P i)) := by
  obtain ⟨m,P,j,χ,hj,_,hs,hgen⟩ := chevalley H
  obtain ⟨q,hq,hχ⟩ := inverse_character H hlift χ (P j) hj (fun g h => hs g h j)
  let c (i : Fin m) := eval (coord (1 : MatG n K)) (P i)
  let A (i : Fin m) := q * P i - C (c i)
  refine ⟨m, A, ?_, ?_, ?_⟩
  · intro i g h
    simp only [A, map_sub, map_mul, eval_C, hs]
    rw [← mul_assoc, mul_comm _ (χ h), hχ]
  · intro i
    simp only [A, c, map_sub, map_mul, eval_C, hq, one_mul, sub_self]
  · intro p hp
    obtain ⟨Q,hQ⟩ := hgen p hp
    let z := ∑ i, Q i * P i
    refine ⟨fun i => Q i * P j - if i = j then z else 0, fun g => ?_⟩
    have e (i : Fin m) : eval (coord g) (P i) - c i * eval (coord g) (P j) =
        eval (coord g) (P j) * eval (coord g) (A i) -
        eval (coord g) (P i) * eval (coord g) (A j) := by
      simp only [A, c, map_sub, eval_C, map_mul, hj]
      ring
    rw [hQ]
    simp only [map_sub, map_mul, apply_ite (eval (coord g)), map_zero, sub_mul, ite_mul,
      zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [show eval (coord g) z = ∑ i, eval (coord g) (Q i) * eval (coord g) (P i) by
      simp only [z, map_sum, map_mul], Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show eval (coord (1 : MatG n K)) (P i) = c i from rfl, e, mul_sub, mul_assoc, mul_assoc]

/-- The unit-ideal criterion for the full ring of regular invariants. No
finite generation hypothesis on the invariant ring or its ideal is required. -/
theorem invariant_ideal_top [IsAlgClosed K] (H : Subgroup (MatG n K))
    (hlift : PLift (fun h : H => coord h.val)) (A : Subalgebra K (MatG n K → K))
    (hA : ∀ f, f ∈ A ↔ RegOn coord f ∧ ∀ g (h : H), f (g * h.val) = f g)
    (J : Ideal A) (hn : ∀ g : MatG n K, ∃ f ∈ J, f.val g ≠ 0) : J = ⊤ := by
  classical
  choose P hP using fun i : J => ((hA _).mp i.val.property).1
  have hi (i : J) (g : MatG n K) (h : H) :
      eval (coord (g * h.val)) (P i) = eval (coord g) (P i) := by
    rw [← hP, ← hP]
    exact ((hA _).mp i.val.property).2 g h
  have hz (g : MatG n K) : ∃ i : J, eval (coord g) (P i) ≠ 0 := by
    obtain ⟨f,hf,hfg⟩ := hn g
    refine ⟨⟨f,hf⟩, ?_⟩
    rw [← hP]
    exact hfg
  obtain ⟨f,hf,h₁⟩ := gl_span P hz
  obtain ⟨a,ha⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hf
  change ∑ i ∈ a.support, a i * P i = f at ha
  have hs (g : MatG n K) : ∃ i : a.support, eval (coord g) (P i.val) ≠ 0 := by
    by_contra! he
    have e : eval (coord g) f = 0 := by
      rw [← ha, map_sum]
      apply Finset.sum_eq_zero
      intro i h
      rw [map_mul, show eval (coord g) (P i) = 0 from he ⟨i,h⟩, mul_zero]
    exact one_ne_zero ((h₁ g).symm.trans e)
  obtain ⟨Q,hQi,hQ⟩ := invariant_bezout H hlift (fun i : a.support => P i.val)
    (fun i => hi i.val) hs
  let b (i : a.support) : A := ⟨fun g => eval (coord g) (Q i),
    (hA _).mpr ⟨⟨Q i, fun _ => rfl⟩, hQi i⟩⟩
  have hu : ∑ i : a.support, b i * i.val.val = 1 := by
    apply Subtype.ext
    funext g
    change (A.val (∑ i : a.support, b i * i.val.val)) g = (A.val 1) g
    rw [map_sum, map_one, Finset.sum_apply, Pi.one_apply, ← hQ g]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, Pi.mul_apply, ← hP]
    rfl
  apply J.eq_top_iff_one.mpr
  rw [← hu]
  exact J.sum_mem fun i _ => J.mul_mem_left _ i.val.property

/-- Every K-valued point of the full invariant ring is evaluation on GL. -/
theorem invariant_point [IsAlgClosed K] (H : Subgroup (MatG n K))
    (hlift : PLift (fun h : H => coord h.val)) (A : Subalgebra K (MatG n K → K))
    (hA : ∀ f, f ∈ A ↔ RegOn coord f ∧ ∀ g (h : H), f (g * h.val) = f g)
    (φ : A →ₐ[K] K) : ∃ g : MatG n K, ∀ f : A, f.val g = φ f := by
  by_contra! h
  have hk : RingHom.ker φ = ⊤ := by
    apply invariant_ideal_top H hlift A hA
    intro g
    obtain ⟨f,hf⟩ := h g
    refine ⟨f - algebraMap K A (φ f), RingHom.mem_ker.mpr ?_, ?_⟩
    · rw [map_sub, φ.commutes, Algebra.algebraMap_self_apply, sub_self]
    · exact sub_ne_zero.mpr hf
  have he := RingHom.mem_ker.mp ((Ideal.eq_top_iff_one _).mp hk)
  rw [map_one] at he
  exact one_ne_zero he

end PIIntegral100.CQ
end

end CQAvg

section CQCover

/-! Finite invariant Bézout certificate on a covering of the image.

The chosen left translations need only give a linear action on the image.
The inverse identities on its closure follow from polynomial identities there. -/

noncomputable section
namespace PIIntegral100.CQ
open MvPolynomial
variable {K : Type} [Field K] {n : ℕ} {I : Type}

namespace Cover

private lemma eval_bind {J : Type} (x : I → K) (F : J → MvPolynomial I K)
    (p : MvPolynomial J K) : eval x (bind₁ F p) = eval (fun i => eval x (F i)) p := by
  simpa only [aeval_eq_eval] using aeval_bind₁ x F p

/-- Extract a finite covering of GL before applying the invariant Bézout lemma. -/
private theorem finite_family [IsAlgClosed K] {J : Type} (P : J → MvPolynomial (Slot n) K)
    (hn : ∀ g : MatG n K, ∃ j, eval (coord g) (P j) ≠ 0) :
    ∃ (m : ℕ) (s : Fin m → J), ∀ g : MatG n K, ∃ i, eval (coord g) (P (s i)) ≠ 0 := by
  classical
  obtain ⟨f,hf,h₁⟩ := gl_span P hn
  obtain ⟨a,ha⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hf
  change ∑ j ∈ a.support, a j * P j = f at ha
  let e := Fintype.equivFin a.support
  refine ⟨_, fun i => (e.symm i).val, fun g => ?_⟩
  by_contra! he
  have hz : eval (coord g) f = 0 := by
    rw [← ha, map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    have en := he (e ⟨j,hj⟩)
    rw [e.symm_apply_apply] at en
    rw [map_mul, en, mul_zero]
  exact one_ne_zero ((h₁ g).symm.trans hz)

private def inClosure (q : MatG n K → I → K) (z : I → K) : Prop :=
  ∀ p : MvPolynomial I K, (∀ g, eval (q g) p = 0) → eval z p = 0

/-- Inverting a translate on the orbit closure only requires identities
that are known on the original orbit. -/
private theorem translates [Fintype I] (q : MatG n K → I → K)
    (hst : ∀ a : MatG n K, ∀ i, ∃ c : I → K, ∀ g, q (a*g) i = ∑ j, c j * q g j)
    (p : MvPolynomial I K) (h₀ : ∃ g, eval (q g) p ≠ 0)
    (hp : ∀ z, inClosure q z → eval z p ≠ 0 → ∃ g, q g = z) :
    ∃ P : MatG n K → MvPolynomial I K,
      (∀ g, ∃ a, eval (q g) (P a) ≠ 0) ∧
      ∀ z, inClosure q z → ∀ a, eval z (P a) ≠ 0 → ∃ g, q g = z := by
  choose c hc using hst
  let L (a : MatG n K) (i : I) : MvPolynomial I K := ∑ j, C (c a i j) * X j
  let u (a : MatG n K) (z : I → K) (i : I) := eval z (L a i)
  have hu (a g : MatG n K) : u a (q g) = q (a*g) := by
    funext i
    simp only [u, L, map_sum, map_mul, eval_C, eval_X, hc]
  have he (a : MatG n K) (z : I → K) (r : MvPolynomial I K) :
      eval z (bind₁ (L a) r) = eval (u a z) r := eval_bind z _ _
  have hcl (a : MatG n K) (z : I → K) (hz : inClosure q z) : inClosure q (u a z) := by
    intro r hr
    rw [← he]
    exact hz _ fun g => by rw [he, hu, hr]
  have hinv (a : MatG n K) (z : I → K) (hz : inClosure q z) : u a⁻¹ (u a z) = z := by
    funext i
    have hzg := hz (bind₁ (L a) (L a⁻¹ i) - X i) (by
      intro g
      rw [map_sub, he, eval_X]
      change u a⁻¹ (u a (q g)) i - q g i = 0
      rw [hu, hu, inv_mul_cancel_left, sub_self])
    rw [map_sub, he, eval_X] at hzg
    exact sub_eq_zero.mp hzg
  refine ⟨fun a => bind₁ (L a) p, ?_, ?_⟩
  · intro g
    obtain ⟨g₀,hg₀⟩ := h₀
    refine ⟨g₀*g⁻¹, ?_⟩
    rw [he, hu, inv_mul_cancel_right]
    exact hg₀
  · intro z hz a ha
    rw [he] at ha
    obtain ⟨g,hg⟩ := hp _ (hcl a z hz) ha
    exact ⟨a⁻¹*g, by rw [← hu, hg, hinv a z hz]⟩

theorem from_principal [IsAlgClosed K] [Fintype I] (H : Subgroup (MatG n K))
    (hlift : PLift (fun h : H => coord h.val))
    (q : MatG n K → I → K) (hq : ∀ i, RegOn coord (fun g => q g i))
    (hi : ∀ g (h : H), q (g*h.val) = q g)
    (hst : ∀ a : MatG n K, ∀ i, ∃ c : I → K, ∀ g, q (a*g) i = ∑ j, c j * q g j)
    (p : MvPolynomial I K) (h₀ : ∃ g, eval (q g) p ≠ 0)
    (hp : ∀ z : I → K, (∀ r : MvPolynomial I K, (∀ g, eval (q g) r = 0) → eval z r = 0) →
      eval z p ≠ 0 → ∃ g, q g = z) :
    ∃ (m : ℕ) (P : Fin m → MvPolynomial I K) (Q : Fin m → MvPolynomial (Slot n) K),
      (∀ i g (h : H), eval (coord (g*h.val)) (Q i) = eval (coord g) (Q i)) ∧
      (∀ g : MatG n K, ∑ i, eval (coord g) (Q i) * eval (q g) (P i) = 1) ∧
      ∀ z : I → K, (∀ r : MvPolynomial I K, (∀ g, eval (q g) r = 0) → eval z r = 0) →
        (∃ i, eval z (P i) ≠ 0) → ∃ g, q g = z := by
  obtain ⟨R,hR,hz⟩ := translates q hst p h₀ hp
  choose F hF using hq
  let T (a : MatG n K) := bind₁ F (R a)
  have hT (g a : MatG n K) : eval (coord g) (T a) = eval (q g) (R a) := by
    unfold T
    rw [eval_bind, show (fun i => eval (coord g) (F i)) = q g from
      funext (fun i => (hF i g).symm)]
  obtain ⟨m,s,hs⟩ := finite_family T (by simpa only [hT] using hR)
  obtain ⟨Q,hQi,hQ⟩ := invariant_bezout H hlift (fun i => T (s i))
    (fun i g h => by rw [hT, hi, hT]) hs
  refine ⟨m, fun i => R (s i), Q, hQi, ?_, ?_⟩
  · simpa only [hT] using hQ
  · rintro z h ⟨i,hi⟩
    exact hz z h (s i) hi

end Cover

/-- A finite system of principal opens covering the orbit, with invariant
coefficients witnessing that the opens cover at every matrix. Each open cuts
the closure down to actual points of the orbit. -/
theorem orbit_cover {K : Type} [Field K] [IsAlgClosed K] {n : ℕ} {I : Type} [Fintype I]
    (H : Subgroup (MatG n K))
    (hlift : PLift (fun h : H => coord h.val))
    (q : MatG n K → I → K) (hq : ∀ i, RegOn coord (fun g => q g i))
    (hi : ∀ g (h : H), q (g*h.val) = q g)
    (hst : ∀ a : MatG n K, ∀ i, ∃ c : I → K, ∀ g, q (a*g) i = ∑ j, c j * q g j) :
    ∃ (m : ℕ) (P : Fin m → MvPolynomial I K) (Q : Fin m → MvPolynomial (Slot n) K),
      (∀ i g (h : H), eval (coord (g*h.val)) (Q i) = eval (coord g) (Q i)) ∧
      (∀ g : MatG n K, ∑ i, eval (coord g) (Q i) * eval (q g) (P i) = 1) ∧
      ∀ z : I → K, (∀ p : MvPolynomial I K, (∀ g, eval (q g) p = 0) → eval z p = 0) →
        (∃ i, eval z (P i) ≠ 0) → ∃ g, q g = z := by
  obtain ⟨p,h₀,hp⟩ := orbit_open q hq
  exact Cover.from_principal H hlift q hq hi hst p h₀ hp

end PIIntegral100.CQ
end

end CQCover
