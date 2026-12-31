import Mathlib
import Conjectures.ArxivProblems.HyperellipticHeight.Examples
import Conjectures.ArxivProblems.GeneralizedPaleyStability
import Conjectures.ArxivProblems.PaleyCliqueOrbits

/-!
# A gap and rigidity at the two highest genera of extreme double covers

This answers a sharper upper-bound question related to the extremal
question of Borges and Reis, Maximal Curves with Few Automorphisms,
arXiv:2610.37777v1, Section 6. It also supplies a recognition criterion
for the cliques in Problem 4 of Goryainov, Masley and Shalaginov,
arXiv:2102.03822v3. Neither wider question is claimed solved in full.

The point bound is classical. Garcia and Tafazolian, Acta Arith.
135 (2008), Corollary 3.6, Theorems 6.1 and 6.3, give the ceiling
and classification at the top. The examples arise from classical
quotients. For a geometric route to the difference condition compare
Ohashi, arXiv:2606.10414v1, Proposition 2.4, on rational four-torsion.

Here an independent polynomial argument handles nonsplit inputs.
Use the approved PaleyCliqueGap and GeneralizedPaleyStability theorems
to constrain the normalized branch set. A separate complement estimate
excludes a large proper subset of a subline. At the second genus the
approved nonprime classification in PaleyCliqueOrbits leaves two
affine models which become a single projective type.

The statement counts the full character sum, with the point at
infinity. The two chart alternatives explicitly encode projectivities
sending the chosen branch to infinity. No novelty claim is needed for
the cited results or the individual examples.
-/

/-! Applying the approved generalized Paley stability theorem at index two. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {F : K[X]} {S T : Finset K}
  {q d k δ : ℕ} {a x y : K}

def Saturated (S : Finset K) : Prop :=
  Clique S ∧ ∀ T, Clique T → S ⊆ T → T=S

lemma maximal_clique (h : Clique S) : ∃ T, S ⊆ T ∧ Saturated T := by
  classical
  let U := univ.filter (fun T : Finset K => S ⊆ T ∧ Clique T)
  have hs : S ∈ U := mem_filter.mpr ⟨mem_univ _,Subset.rfl,h⟩
  obtain ⟨T,hT,ht⟩ := exists_max_image U Finset.card ⟨_,hs⟩
  obtain ⟨_,hi,hc⟩ := mem_filter.mp hT
  exact ⟨T,hi,hc,fun V hv he =>
    (eq_of_subset_of_card_le he (ht V (mem_filter.mpr ⟨mem_univ _,hi.trans he,hv⟩))).symm⟩

omit [Fintype K] [DecidableEq K] in
lemma power_two_iff (T : Finset K) :
    (∀ x ∈ T, ∀ y ∈ T, ∃ z : K, z^2=x-y) ↔ Clique T := by
  constructor
  · intro h x hx y hy _
    obtain ⟨z,hz⟩ := h x hx y hy
    exact hz ▸ IsSquare.sq z
  intro h x hx y hy
  by_cases he : x=y
  · exact ⟨0,by simp [he]⟩
  obtain ⟨z,hz⟩ := h _ hx _ hy he
  exact ⟨z,by rw [hz,sq]⟩

lemma full_subline {p n : ℕ} [Fact p.Prime] [CharP K p]
    (hK : Fintype.card K=(p^n)^2) (hd : 2*d=p^n+1) (hd' : 3 ≤ d)
    (hs : Saturated S) (h₀ : 0 ∈ S) (h₁ : 1 ∈ S) (hc : p^n ≤ S.card) :
    S=base K (p^n) := by
  have h := (Conjectures.ArxivProblems.GeneralizedPaleyStability K p n 2 d hK
    (by decide) hd' hd).2 S h₀ h₁
  simp only [power_two_iff] at h
  rcases h.mp ⟨hs.1,hs.2,by omega⟩ with H|⟨j,hj,H⟩
  · ext z
    rw [H.2,mem_base]
  have hl := SquareSupport.exceptional_small (d := d) (k := j) (n := n)
    (Fact.out : p.Prime).one_lt hj
  rw [H.1] at hc
  omega
end PaleyWeil

end

/-! The approved Paley gap now leaves exactly two alternatives at large support. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {S T : Finset K}
    {q d k p n : ℕ}

omit [DecidableEq K] in
lemma clique_range (hp : p.Prime) (hn : 1 ≤ n) (he : q=p^n)
    (hc : Fintype.card K=q*q) (ho : Odd q) (hs : Saturated S) :
    S.card ≤ (q+q % 4)/2 ∨ q ≤ S.card := by
  have hq : IsPrimePow q := ⟨p,n,hp.prime,hn,he.symm⟩
  have hw := Conjectures.ArxivProblems.PaleyCliqueGap K q hq ho
    (by rw [sq,hc]) S hs.1 hs.2
  omega

namespace SquareField

variable (L : SquareField K q d)

include L in
lemma dichotomy [Fact p.Prime] [CharP K p] (hn : 1 ≤ n) (he : q=p^n) (hq : 5 ≤ q)
    (h₀ : 0 ∈ S) (h₁ : 1 ∈ S) (hS : Clique S) (hN : S.card+1=k+k)
    (hs : (q+q % 4)/2 ≤ S.card) (hm : |total (branch S) 1|=bound q k) :
    S=base K q ∨ Saturated S ∧ S.card=(q+q % 4)/2 := by
  have hd := L.half
  have hodd : Odd q := ⟨d-1,by omega⟩
  have ho : d ≤ (q+q % 4)/2 := by omega
  obtain ⟨T,hst,ht⟩ := maximal_clique hS
  have hl := card_le_card hst
  rcases clique_range Fact.out hn he L.card hodd ht with h|h
  · have heq := eq_of_subset_of_card_le hst (show T.card ≤ S.card by omega)
    exact Or.inr ⟨heq.symm ▸ ht,by omega⟩
  have hb := full_subline (S := T) (p := p) (n := n) (d := d)
    (by rw [← he,sq,L.card]) (by omega) (by omega) ht (hst h₀) (hst h₁) (by omega)
  rw [← he] at hb
  rw [hb] at hst
  exact Or.inl (L.whole_line he hst hN (ho.trans hs) hm)

end SquareField
end PaleyWeil

end

/-! The two possible largest genera and the equality alternatives. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : K[X]} {p n q d k δ : ℕ}

namespace SquareField

variable (L : SquareField K q d)

include L in
lemma large_extreme [Fact p.Prime] [CharP K p] (hn : 1 ≤ n) (he : q=p^n) (hq : 5 ≤ q)
    (H : Shape F k δ) (hk : 3 ≤ k) (hm : |total F δ| = bound q k)
    (hs : (q+q % 4)/2+1 ≤ k+k) :
    F.Splits ∧ ∃ S T, Frame (zerosOf F) δ S ∧ Similar T S ∧ T.card+1=k+k ∧
      (T=base K q ∨ Saturated T ∧ T.card=(q+q % 4)/2) := by
  obtain ⟨hf,S,U,hS,hU,hc,hN,hE⟩ := L.normalize_extreme he H hk hm
  obtain ⟨T,ht,htc,h₀,h₁⟩ := hc.center (by omega)
  have ht' := ht.card
  have hnt : T.card+1=k+k := by omega
  exact ⟨hf,S,T,hS,ht.trans hU,hnt,L.dichotomy hn he hq h₀ h₁ htc hnt
    (by omega) (ht.total.trans hE)⟩

include L in
theorem gap [Fact p.Prime] [CharP K p] (hn : 1 ≤ n) (he : q=p^n) (hq : 5 ≤ q)
    (H : Shape F k δ) (hm : |total F δ|=bound q k) :
    k=(q+1)/2 ∨ k ≤ (q+1)/4+1 := by
  have hd := L.half
  by_cases h : k ≤ (q+1)/4+1
  · exact Or.inr h
  obtain ⟨_,S,T,_,_,hT,hb⟩ := L.large_extreme hn he hq H (by omega) hm (by omega)
  rcases hb with rfl|⟨_,h⟩
  · rw [(L.base_data he).1] at hT
    omega
  omega

end SquareField
end PaleyWeil

end

/-! Joining the two approved affine endpoint models into one projective class. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] [de : DecidableEq K] {F : K[X]} {S T : Finset K}
  {q d k δ : ℕ} {a x y : K}

open OrbitCompletion PaleyEdge

variable {p n : ℕ} {u : K}

omit [Fintype K] [DecidableEq K] in
lemma parity_sign (ho : ringChar K ≠ 2) :
    (-1:K)^d=1 ↔ d % 2=0 := by
  rcases Nat.even_or_odd d with hh|hh
  · simp only [hh.neg_one_pow,Nat.even_iff.mp hh]
  rw [hh.neg_one_pow]
  exact iff_of_false (Ring.neg_one_ne_one_of_char_ne_two ho)
    (by obtain ⟨j,hj⟩ := hh;omega)

lemma circular_image [Fact p.Prime] [CharP K p]
    (R : Data K p n 2 d) (ho : ringChar K ≠ 2) (hu : u^p^n ≠ u) :
    Similar (poles K d) (pivot (direct (p^n) d u) u) := by
  have hd : de = fun x y => Classical.propDecidable (x=y) := Subsingleton.elim _ _
  subst de
  classical
  have h : OrbitCompletion.roots K d = circle K d := by
    ext x
    rw [roots_iff]
    simp [circle]
  have hseed := R.seed_image hu
  rw [h] at hseed
  have hex : turn u 1 (u-u^p^n) (u^p^n)=0 := by
    simpa only [one_mul] using turn_extra hu 1
  refine ⟨1,u-u^p^n,sub_ne_zero.mpr hu.symm,?_⟩
  have hf : (fun x => 1+(u-u^p^n)*x) ∘ (fun z => (z-u)⁻¹) = turn u 1 (u-u^p^n) := by
    funext x
    rw [Function.comp_apply,turn,div_eq_mul_inv]
  rw [pivot,image_image,hf,direct,extendBy,poles]
  split
  next h₁ =>
    rw [ite_eq_left ((parity_sign ho).mpr h₁),image_insert,hex,hseed]
  next h₁ =>
    rw [ite_eq_right (mt (parity_sign ho).mp h₁),hseed]

omit [Fintype K] in
lemma similar_of_copy (hc : Copy S T) : Similar S T := by
  obtain ⟨b,c,hn,_,he⟩ := hc
  refine ⟨b,c,hn,?_⟩
  rw [he]
  ext x
  simp only [mem_image,sim]

omit [DecidableEq K] in
lemma direct_mem (u : K) (q d : ℕ) : u ∈ direct q d u := by
  unfold direct extendBy
  split <;> simp

lemma pivot_direct (u : K) (q d : ℕ) :
    curved q d u = pivot (direct q d u) u := by
  have h : turn u 0 1 = fun x => (x-u)⁻¹ := by funext x; simp [turn]
  rw [curved,pivot,h]
  ext x
  simp only [mem_image]
end PaleyWeil

end

/-! Both checked orbits give the same projective branch configuration. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

open PaleyEdge OrbitCompletion

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {q d δ p n : ℕ} {S T U : Finset K}

lemma from_endpoints [Fact p.Prime] [CharP K p]
    (R : Data K p n 2 d) (ho : ringChar K ≠ 2)
    (he : TwoModels K (p^n) d)
    (fr : Frame S δ U) (hs : Similar T U) (hT : Extremal (p^n) T) :
    ChartEq S δ (poles K d) := by
  obtain ⟨⟨u,hu⟩,H⟩ := he
  have hp := (circular_image R ho hu).symm
  rcases ((H u hu).1 T).mp hT with h|h
  · obtain ⟨b,hb,hp'⟩ := (hs.symm.trans (similar_of_copy h)).pivot (direct_mem u _ _)
    exact fr.replace hb (hp'.trans hp)
  rw [pivot_direct] at h
  exact fr.direct (hs.symm.trans ((similar_of_copy h).trans hp))

lemma endpoints [Fact p.Prime] [CharP K p]
    (hl : 3 ≤ p) (hn : 2 ≤ n) (hq : 25 ≤ p^n)
    (R : Data K p n 2 d) (ho : ringChar K ≠ 2)
    (fr : Frame S δ U) (hs : Similar T U)
    (hT : Saturated T) (hc : T.card=(p^n+p^n % 4)/2) :
    ChartEq S δ (poles K d) := by
  have models := nonprime_models Fact.out hl hn R.order hq R.split
  have ht : 2*T.card=p^n+p^n % 4 := by omega
  exact from_endpoints R ho models fr hs ⟨hT.1,hT.2,ht⟩
end PaleyWeil

end

/-! Complete projective branch classification at the two highest genera in the proved ranges. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : K[X]}
    {q d p n k δ : ℕ}

namespace SquareField

variable (L : SquareField K q d)

include L in
lemma highest [Fact p.Prime] [CharP K p] (hn : 1 ≤ n) (he : q=p^n)
    (hq : 5 ≤ q) (H : Shape F k δ) (hm : |total F δ|=bound q k)
    (ht : k=(q+1)/2) : ChartEq (zerosOf F) δ (base K q) := by
  have hd := L.half
  obtain ⟨_,S,T,hs,hT,hc,h⟩ := L.large_extreme hn he hq H (by omega) hm (by omega)
  rcases h with h|⟨_,h⟩
  · rw [h] at hT
    exact hs.direct hT.symm
  omega

include L in
lemma second [Fact p.Prime] [CharP K p] (hl : 3 ≤ p)
    (hn : 2 ≤ n) (he : q=p^n) (hq : 25 ≤ q)
    (H : Shape F k δ) (hm : |total F δ|=bound q k)
    (ht : k=(q+1)/4+1) : ChartEq (zerosOf F) δ (poles K d) := by
  have hd := L.half
  have hr : OrbitCompletion.Data K p n 2 d :=
    ⟨by rw [← he,sq,L.card],le_rfl,by omega,by omega⟩
  obtain ⟨_,S,T,hs,hT,hc,h⟩ := L.large_extreme (by omega) he (by omega)
    H (by omega) hm (by omega)
  rcases h with h|⟨hu,h⟩
  · rw [h,(L.base_data he).1] at hc
    omega
  rw [he] at h
  exact endpoints hl hn (by omega) hr L.odd hs hT hu h

end SquareField
end PaleyWeil

end

/-! The two largest genera at the extremes of the quadratic character bound. -/

namespace PaleyWeil

open Polynomial

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : K[X]} {q d g δ : ℕ}

lemma bound_at (g q : ℕ) : bound q (g+1) = 2*(g:ℤ)*q := by
  unfold bound
  push_cast
  ring

lemma both_signs (L : SquareField K q d) (H : Shape F (g+1) δ)
    (ht : total F δ=bound q (g+1)) :
    Squarefree F ∧ F.natDegree+δ=2*g+2 ∧ total F δ=2*(g:ℤ)*q ∧
      ∃ a : K, a ≠ 0 ∧ total (C a*F) δ= -(2*(g:ℤ)*q) := by
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one (F := K) L.odd
  have hn : a ≠ 0 := fun h => by rw [h,quadraticChar_zero] at ha;omega
  rw [bound_at] at ht
  exact ⟨H.free,by rw [H.degree];omega,ht,a,hn,by rw [total_scale,ha,ht,neg_one_mul]⟩

omit [Fintype K] in
lemma chart (U V : Finset K) (h : ChartEq U δ V) :
    (δ=1 ∧ Similar U V) ∨ ∃ a ∈ U,
      Similar ((if δ=1 then U else U.erase a).image fun x => (x-a)⁻¹) V := by
  by_cases he : δ=1 <;> simpa only [ChartEq,he,ite_true,ite_false,pivot,reciprocal] using h

end PaleyWeil

open PaleyWeil in
theorem Conjectures.ArxivProblems.HyperellipticHeight : (by
  classical
  exact ∀ p n : ℕ, p.Prime → 3 ≤ p → 1 ≤ n → 5 ≤ p^n →
    ∀ (E : Type) [Field E] [Fintype E], Fintype.card E = (p^n)^2 →
    let q := p^n
    let d := (q+1)/2
    let g₁ := (q-1)/2
    let g₂ := (q+1)/4
    let χ := quadraticChar E
    let S := fun (F : Polynomial E) (δ : ℕ) =>
      (∑ x : E, χ (F.eval x)) + if δ = 0 then χ F.leadingCoeff else 0
    let B := fun g : ℕ => 2*(g : ℤ)*q
    let Z := fun F : Polynomial E => Finset.univ.filter fun x : E => F.eval x = 0
    let A := fun U V : Finset E =>
      ∃ b c : E, c ≠ 0 ∧ U = V.image (fun x => b+c*x)
    let P := fun (U : Finset E) (δ : ℕ) (V : Finset E) =>
      (δ = 1 ∧ A U V) ∨ ∃ a ∈ U,
        A ((if δ = 1 then U else U.erase a).image fun x => (x-a)⁻¹) V
    let L := Finset.univ.filter fun x : E => x^q = x
    let D := Finset.univ.filter fun x : E => x^d = 1
    let M := if d % 2 = 0 then insert 0 D else D
    let T := fun (F : Polynomial E) (δ g : ℕ) =>
      Squarefree F ∧ F.natDegree + δ = 2*g+2 ∧ S F δ = B g ∧
        ∃ a : E, a ≠ 0 ∧ S (Polynomial.C a * F) δ = -(B g)
    (∀ (F : Polynomial E) (δ g : ℕ), δ ≤ 1 → Squarefree F →
      F.natDegree + δ = 2*g+2 →
        |S F δ| ≤ B g ∧ (|S F δ| = B g →
          (g = g₁ ∨ g ≤ g₂) ∧
          (2 ≤ g → F.Splits ∧ (δ = 1 →
            ∀ x ∈ Z F, ∀ y ∈ Z F, x ≠ y → ∀ z ∈ Z F, ∀ t ∈ Z F, z ≠ t →
              χ (x-y) = χ (z-t))) ∧
          (g = g₁ → P (Z F) δ L) ∧
          (2 ≤ n → 25 ≤ q → g = g₂ → P (Z F) δ M))) ∧
    T (Polynomial.X^(q+1)-1) 0 g₁ ∧
    T (if d % 2 = 0 then Polynomial.X*(Polynomial.X^d-1) else Polynomial.X^d-1) 1 g₂) := by
  intro p n hp hl hn hq E _ _ hc q d g₁ g₂ χ S B Z A P L D M T
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : CharP E p := charP_of_card_eq_prime_pow (f := n*2) (by rw [pow_mul];exact hc)
  have ho : ringChar E ≠ 2 := by rw [ringChar.eq E p];omega
  have hd : q+1=2*d := by
    obtain ⟨a,ha⟩ := (show Odd (p^n) from (hp.odd_of_ne_two (by omega)).pow)
    unfold d q
    omega
  have hg : g₁+1=d := by unfold g₁;omega
  let R : SquareField E q d := squareField (p:=p) (n:=n)
    (by rw [← sq];exact hc) ho (by unfold q;omega) hd rfl
  refine ⟨?_,?_,both_signs R R.model_maximal.1 R.model_maximal.2⟩
  · intro F δ g hδ hf hdeg
    have H : Shape F (g+1) δ := ⟨hf,by omega,hδ,by omega⟩
    have hb := R.point_bound H
    rw [bound_at] at hb
    refine ⟨hb,fun he => ?_⟩
    have hm : |total F δ|=bound q (g+1) := by rw [bound_at];exact he
    refine ⟨?_,fun h => R.branches (p:=p) (n:=n) rfl H (by omega) hm,?_,?_⟩
    · have he' := R.gap (p:=p) hn rfl hq H hm
      unfold g₂
      omega
    · intro h
      exact chart _ _ (R.highest (p:=p) hn rfl hq H hm (by omega))
    · intro hn' hb' h
      exact chart _ _ (R.second hl hn' rfl hb' H hm (by rw [h]))
  · have h₁ := R.norm_shape
    have h₂ := R.norm_maximal
    rw [← hg] at h₁ h₂
    exact both_signs R h₁ h₂
