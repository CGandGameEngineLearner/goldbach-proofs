import Mathlib
import Conjectures.ArxivProblems.QuadraticFlocks.Roots
import Conjectures.ArxivProblems.QuadraticFlocks.Transport

/-!
# Greatest extension and full completion of incomplete quadratic flocks

The question uses the odd-order quadratic cone in J. Bamberg,
M. Giudici and G. Royle, arXiv:0912.2574v1, §2.2. Compare the
completion ranges in P. Sziklai, Flocks of cones of higher degree,
J. Algebraic Combin. 25 (2007), Theorem 1. This independent argument
starts with the input family itself and uses no classification
or prior theorem about flocks.

First assemble the rational sections of the residual. In every
direction their rows, together with the original rows, cover the
whole field. Cardinality then supplies the required separation.
-/

/-! Descent from a single indeterminate direction. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

variable [Fintype K] {T : Finset (Pt K)} {D B : Ring3 K}

lemma odd_char (odd : Fintype.card K % 2 = 1) : (2 : K) ≠ 0 := by
  intro h
  have z := card_cast_zero (K:=K)
  rw [show Fintype.card K = 2*(Fintype.card K / 2)+1 by omega] at z
  simp [h] at z

/-- Modulo the central cone the residual is a product of affine linear factors
over the original field. The number of factors is at most the deficiency. -/
lemma factor_rational (hT : Admits T) (ha : 0 ∈ T)
    (d : Bound (Fintype.card K - T.card) D) (e : residual B = product T * D)
    (odd : Fintype.card K % 2 = 1) (small : 4*(Fintype.card K-T.card) < Fintype.card K+5)
    (p : Fintype.card K-T.card < ringChar K) :
    ∃ H : Finset (Pt K), H.card ≤ Fintype.card K - T.card ∧
      cone 0 ∣ D - C (point 0 D) * pieces H := by
  let F := FractionRing (Polynomial K)
  let L := AlgebraicClosure F
  let j := (algebraMap F L).comp (algebraMap (Polynomial K) F)
  have inj : Function.Injective j :=
    (algebraMap F L).injective.comp (IsFractionRing.injective _ _)
  have two : (2 : L) ≠ 0 := by
    have w := (map_ne_zero_iff (j.comp Polynomial.C) (j.comp Polynomial.C).injective).mpr
      (odd_char odd)
    rwa [map_ofNat] at w
  have nn := null_normal hT e d small odd
  have nz := unit_center e ha
  obtain ⟨hs,hd⟩ := simple_fiber j inj e ha d
  obtain ⟨S,sz,hS⟩ := root_list hs
  obtain ⟨H,le,hit⟩ := select_finite
    (fun t w => polar (fun b => dir (j Polynomial.X) b * t) (liftPt (j.comp Polynomial.C) w) = 1)
    (S:=S) (fun t ht => rational_root j inj two d p nn e nz (hS t ht).1 (hS t ht).2)
  rw [hd] at sz
  rw [sz] at le
  exact ⟨H,le,factor_pencil j inj d nz le sz (fun t ht => (hS t ht).1) hit⟩

end ConeFlocks

end

/-! Every direction is surjective after the new rows are added. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

variable {H T : Finset (Pt K)} {a : Pt K} {D : Ring3 K}

lemma cuts_hit (nz : point 0 D ≠ 0) (h : cone 0 ∣ D - C (point 0 D) * pieces H)
    {u : Option K} {z : K} (q : z ≠ 0) (hz : (sweep 0 u D).eval z⁻¹ = 0) :
    ∃ w ∈ H, view w u = z := by
  classical
  have d := map_dvd (sweep 0 u) h
  rw [sweep_self,zero_dvd_iff,map_sub,sub_eq_zero,map_mul,sweep_C] at d
  rw [d,Polynomial.eval_mul,Polynomial.eval_C,pieces,map_prod,Polynomial.eval_prod] at hz
  obtain ⟨w,hw,e⟩ := prod_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left nz)
  rw [project_cutting,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X,sub_eq_zero] at e
  exact ⟨w,hw,(mul_inv_eq_one₀ q).mp e.symm⟩

lemma cone_hit (h : Apart a 0) {u : Option K} {z : K} (q : z ≠ 0)
    (hz : (sweep 0 u (cone a)).eval z⁻¹ = 0) : view (invert a) u = z := by
  have hn : norm a ≠ 0 := by simpa only [sub_zero] using h.nonzero
  rw [sweep_cone,zero_sub,norm_neg,view_zero,Polynomial.eval_add,Polynomial.eval_C,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] at hz
  rw [view_invert,div_eq_iff hn]
  field_simp at hz
  linear_combination -hz

lemma row_coverage [DecidableEq K] [Fintype K] {B : Ring3 K}
    (hT : Centered T) (e : residual B = product T * D)
    (h : cone 0 ∣ D - C (point 0 D) * pieces H)
    (u : Option K) (z : K) : ∃ w ∈ T.image invert ∪ H, view w u = z := by
  rcases eq_or_ne z 0 with rfl | q
  · exact ⟨invert 0,mem_union_left _ (mem_image_of_mem invert hT.origin),by simp⟩
  have k := congrArg (Polynomial.eval z⁻¹) (complement 0 u (separate_center e hT.origin))
  rw [map_mul,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_pow,
    Polynomial.eval_X,FiniteField.pow_card_sub_one_eq_one _ (inv_ne_zero q),sub_self] at k
  rcases mul_eq_zero.mp k with x | y
  · rw [product,map_prod,Polynomial.eval_prod] at x
    obtain ⟨a,hb,ha⟩ := prod_eq_zero_iff.mp x
    obtain ⟨ne,hm⟩ := mem_erase.mp hb
    exact ⟨invert a,mem_union_left _ (mem_image_of_mem invert hm),cone_hit (hT.off hm ne) q ha⟩
  obtain ⟨w,hw,eq⟩ := cuts_hit (unit_center e hT.origin) h q y
  exact ⟨w,mem_union_right _ hw,eq⟩

end ConeFlocks

end

/-! Completion for families containing the zero row. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

variable [Fintype K] {T : Finset (Pt K)}

lemma complete_of_cover (k : T.card ≤ Fintype.card K)
    (h : ∀ u z, ∃ w ∈ T, view w u = z) : Admits T ∧ T.card = Fintype.card K := by
  classical
  have onto (u : Option K) : (T.image fun w => view w u).card = Fintype.card K := by
    have e : (T.image fun w => view w u) = univ := eq_univ_iff_forall.mpr
      fun z => mem_image.mpr (h u z)
    rw [e,card_univ]
  have hx : T.card = Fintype.card K := le_antisymm k ((onto none).symm.le.trans card_image_le)
  refine ⟨?_, hx⟩
  intro a ha b hb ne
  rw [view_apart]
  intro u he
  exact ne (card_image_iff.mp ((onto u).trans hx.symm) ha hb he)

lemma centered_extension (h : Centered T) (odd : Fintype.card K % 2 = 1)
    (small : 4*(Fintype.card K-T.card) < Fintype.card K+5)
    (p : Fintype.card K-T.card < ringChar K) :
    ∃ V, T ⊆ V ∧ Admits V ∧ V.card = Fintype.card K := by
  classical
  let U := T.image invert
  obtain ⟨hu,card⟩ := h.reverse
  change Centered U at hu
  have q : Fintype.card K = 2*(Fintype.card K / 2)+1 := by omega
  obtain ⟨B,f⟩ := glue q hu.valid
  obtain ⟨D,d,e⟩ := f.divide q
  obtain ⟨H,size,cut⟩ := factor_rational hu.valid hu.origin d e odd
    (by rw [card]; exact small) (by rw [card]; exact p)
  have sub : T ⊆ U.image invert ∪ H := by
    intro a ha
    exact mem_union_left _ (mem_image.mpr ⟨invert a,mem_image_of_mem invert ha,h.back ha⟩)
  have n := hu.valid.size
  refine ⟨_,sub,complete_of_cover ?_ (row_coverage hu e cut)⟩
  exact (card_union_le _ _).trans
    ((Nat.add_le_add card_image_le size).trans (Nat.add_sub_of_le n).le)

end ConeFlocks

end

/-! Completion and simultaneous extendability for arbitrary families of binary quadratics. -/

noncomputable section
namespace ConeFlocks

open MvPolynomial Finset

variable {K : Type*} [Field K]

variable {T : Finset (Pt K)}

lemma slide [DecidableEq K] (h : Admits T) (a : Pt K) :
    Admits (T.image (·-a)) ∧ (T.image (·-a)).card = T.card := by
  refine ⟨?_,card_image_of_injOn (fun _ _ _ _ e => sub_left_inj.mp e)⟩
  intro x hx y hy ne
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
  apply apart_of_nonsquare
  rw [sub_sub_sub_cancel_right]
  exact (h hb hc (fun e => ne (congrArg (·-a) e))).nonsquare

variable [Fintype K]

lemma full_extension (h : Admits T) (odd : Fintype.card K % 2 = 1)
    (small : 4*(Fintype.card K-T.card) < Fintype.card K+5)
    (p : Fintype.card K-T.card < ringChar K) :
    ∃ V, T ⊆ V ∧ Admits V ∧ V.card = Fintype.card K := by
  classical
  have := Fintype.one_lt_card (α:=K)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨hu,cu⟩ := slide h a
  have z : (0 : Pt K) ∈ T.image (·-a) := mem_image.mpr ⟨a,ha,sub_self a⟩
  obtain ⟨V,sub,hv,cv⟩ := centered_extension ⟨hu,z⟩ odd (cu.symm ▸ small) (cu.symm ▸ p)
  obtain ⟨hw,cw⟩ := slide hv (-a)
  refine ⟨_,?_,hw,cw.trans cv⟩
  intro w hw
  exact mem_image.mpr ⟨w-a,sub (mem_image_of_mem _ hw),by simp⟩

/-- The greatest extension exists already above half the field size.
A second, independent numerical threshold forces this extension to be full. -/
theorem quadratic_flocks (h : Admits T) (odd : Fintype.card K % 2 = 1)
    (majority : Fintype.card K < 2*T.card) :
    ∃ U, T ⊆ U ∧ Admits U ∧ (∀ V, T ⊆ V → Admits V → V ⊆ U) ∧
      (4*(Fintype.card K-T.card) < Fintype.card K+5 →
        Fintype.card K-T.card < ringChar K → U.card = Fintype.card K) := by
  have q : Fintype.card K = 2*(Fintype.card K / 2)+1 := by omega
  obtain ⟨U,su,hu,great⟩ := simultaneous q h (by omega)
  refine ⟨U,su,hu,great,fun small p => ?_⟩
  obtain ⟨V,sv,hv,qv⟩ := full_extension h odd small p
  exact le_antisymm hu.size (qv.symm.le.trans (card_le_card (great V sv hv)))

end ConeFlocks

end

theorem Conjectures.ArxivProblems.QuadraticFlocks :
  (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K] (T : Finset (K × K × K)),
    let admissible := fun A : Finset (K × K × K) =>
      (A : Set (K × K × K)).Pairwise (fun a b =>
        a.2.1 ≠ b.2.1 ∧ ∀ r : K,
          a.1 - a.2.1 * r ^ 2 + 2 * a.2.2 * r ≠
          b.1 - b.2.1 * r ^ 2 + 2 * b.2.2 * r)
    Fintype.card K % 2 = 1 → admissible T → Fintype.card K < 2 * T.card →
    ∃ U, T ⊆ U ∧ admissible U ∧ (∀ V, T ⊆ V → admissible V → V ⊆ U) ∧
      (4 * (Fintype.card K - T.card) < Fintype.card K + 5 →
        Fintype.card K - T.card < ringChar K → U.card = Fintype.card K)) := by
  intro K _ _ T admissible odd hT majority
  exact ConeFlocks.quadratic_flocks hT odd majority
