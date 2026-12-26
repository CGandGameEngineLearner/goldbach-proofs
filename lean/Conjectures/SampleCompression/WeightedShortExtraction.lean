import Mathlib

namespace ShortDual

open Finset

/-- Separate the convex hull of the deficit vectors from the nonpositive orthant.
The separation argument adapts the finite incidence argument in IncidenceDual. -/
theorem dual {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    (g : I → J → ℝ) (c : ℝ)
    (h : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) →
      ∃ j, c * (∑ i, w i) ≤ ∑ i, w i * g i j) :
    ∃ q : J → ℝ, (∀ j, 0 ≤ q j) ∧ (∑ j, q j) = 1 ∧ ∀ i, c ≤ ∑ j, q j * g i j := by
  classical
  let D : J → I → ℝ := fun j i => c - g i j
  have inter : ¬ Disjoint (Set.Iic (0 : I → ℝ)) (convexHull ℝ (Set.range D)) := by
    intro hd
    obtain ⟨f,u,v,hu,huv,hv⟩ := geometric_hahn_banach_closed_compact
      (convex_Iic _) isClosed_Iic (convex_convexHull _ _)
      ((Set.finite_range D).isCompact_convexHull ℝ) hd
    have hu0 : 0 < u := by simpa using hu 0 (Set.mem_Iic.mpr le_rfl)
    let w : I → ℝ := fun i => f (Pi.single i 1)
    have hw (i : I) : 0 ≤ w i := by
      by_contra! hi
      let t := u / (-w i)
      have ht : 0 ≤ t := (div_pos hu0 (neg_pos.mpr hi)).le
      have hs : 0 ≤ (Pi.single i 1 : I → ℝ) := by
        intro b
        simp only [Pi.zero_apply, Pi.single_apply]
        split <;> norm_num
      have hb := hu (-(t • Pi.single i 1)) (neg_nonpos.mpr (smul_nonneg ht hs))
      rw [map_neg, map_smul, smul_eq_mul] at hb
      have eq : t * (-w i) = u := div_mul_cancel₀ u (neg_pos.mpr hi).ne'
      rw [mul_neg] at eq
      exact hb.ne eq
    obtain ⟨j,hj⟩ := h w hw
    have pos := (hu0.trans huv).trans (hv (D j) (subset_convexHull ℝ _ (Set.mem_range_self j)))
    have expand : D j = ∑ i, D j i • (Pi.single i 1 : I → ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [expand, map_sum] at pos
    have he : (∑ i, f (D j i • (Pi.single i 1 : I → ℝ))) =
        c * (∑ i, w i) - ∑ i, w i * g i j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
      change (c - g i j) * w i = _
      ring
    exact (sub_nonpos.mpr hj).not_gt (he ▸ pos)
  obtain ⟨z,hz,hull⟩ := Set.not_disjoint_iff.mp inter
  rw [convexHull_range_eq_exists_affineCombination] at hull
  obtain ⟨R,v,hv,h₁,eq⟩ := hull
  rw [Finset.affineCombination_eq_linear_combination _ _ _ h₁] at eq
  refine ⟨fun j => if j ∈ R then v j else 0, ?_, ?_, ?_⟩
  · intro j
    change 0 ≤ if j ∈ R then v j else 0
    split
    · exact hv _ ‹_›
    · exact le_rfl
  · simpa only [Finset.sum_ite_mem, Finset.univ_inter] using
      (show (∑ j ∈ R, v j) = 1 from h₁)
  · intro i
    have hi := (show z ≤ 0 from hz) i
    rw [← eq, Finset.sum_apply] at hi
    simp only [Pi.smul_apply, smul_eq_mul, D, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, h₁, one_mul, Pi.zero_apply] at hi
    simpa only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] using sub_nonpos.mp hi

end ShortDual

namespace ShortNum

theorem gap (a m : ℕ) (ha : 0 < a) (hm : 16 * a ≤ m) :
    let x := (m : ℝ) / (a:ℝ)
    ((((8 * a : ℕ) : ℝ) / (Real.exp 1 * (m:ℝ))) ^ (8*a) + (1 / x)^(8*a)) *
      (1+1/x)^m < (1 / (Real.exp 1 * x^3))^a := by
  intro x
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hx : 16 ≤ x := (le_div_iff₀ hp).mpr (by exact_mod_cast hm)
  have xp : 0 < x := by linarith only [hx]
  have eu : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
  have el : 8 ≤ 3 * Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hf : ((8 * a : ℕ) : ℝ) / (Real.exp 1 * (m:ℝ)) ≤ 3 / x := by
    push_cast
    unfold x
    field_simp
    rwa [mul_comm]
  have hg : (1 + 1/x)^m ≤ (3:ℝ)^a := by
    calc
      _ ≤ (Real.exp (1/x))^m := by
        rw [add_comm]
        exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = (Real.exp 1)^a := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1
        unfold x
        field_simp
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le eu _
  have hs : (2:ℝ) * (3/x)^8 * 3 < 1/(Real.exp 1 * x^3) := by
    refine lt_of_lt_of_le (b := 1/(3*x^3)) ?_ ?_
    · have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) hx 5
      field_simp
      linarith only [h]
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right eu (by positivity))
  calc
    _ ≤ ((3/x)^(8*a) + (3/x)^(8*a)) * 3^a := by
      exact mul_le_mul
        (add_le_add (pow_le_pow_left₀ (by positivity) hf _)
          (pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 3) xp.le) _))
        hg (by positivity) (by positivity)
    _ ≤ 2^a * (3/x)^(8*a) * 3^a := by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) ha.ne') (by positivity))
        (by positivity)
    _ = (2 * (3/x)^8 * 3)^a := by rw [mul_pow, mul_pow, ← pow_mul]
    _ < _ := pow_lt_pow_left₀ hs (by positivity) ha.ne'

end ShortNum

namespace ShortKey
noncomputable section
open scoped Classical
abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Table (X : Type) := Sample X → X → Bool
variable {X : Type} [Fintype X]

def fits (f : X → Bool) (S : Sample X) : Prop := ∀ x y, (x,y) ∈ S → f x = y
def score (D : Table X) (z : ℝ) (S : Sample X) : ℝ :=
  ∑ T ∈ S.powerset, if fits (D T) S then z ^ T.card else 0

def marginal (p : Table X → ℝ) (T : Sample X) (f : X → Bool) :=
  ∑ D, if D T = f then p D else 0

lemma marg_sum (p : Table X → ℝ) (T : Sample X) (f : (X → Bool) → ℝ) :
    ∑ g, marginal p T g * f g = ∑ D, p D * f (D T) := by
  unfold marginal
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

def hit (p : Table X → ℝ) (S T : Sample X) :=
  ∑ D, if fits (D T) S then p D else 0

lemma win (p : Table X → ℝ) (S T : Sample X) :
    (∑ f, if fits f S then marginal p T f else 0) = hit p S T := by
  simpa [hit] using marg_sum p T (fun f => if fits f S then 1 else 0)

lemma collapse (p : Table X → ℝ) (z : ℝ) (S : Sample X) :
    ∑ D, p D * score D z S = ∑ T ∈ S.powerset, hit p S T * z ^ T.card := by
  unfold score hit
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [Finset.sum_mul, ite_mul]


/-- Discount the contribution of long keys by one factor of z per item.
Summing the other factor over all subsets costs exactly (1+z)^m. -/
lemma extract (a m : ℕ) (ha : 0 < a) (hm : 16 * a ≤ m)
    (p : Table X → ℝ) (pn : ∀ D, 0 ≤ p D) (ps : ∑ D, p D = 1)
    (S : Sample X) (hs : S.card = m)
    (bound : let x := (m : ℝ) / (a : ℝ)
             (1 / (Real.exp 1 * x^3))^a ≤ ∑ D, p D * score D (1/x^2) S) :
    ∃ T : Sample X, T ⊆ S ∧ T.card ≤ 8*a ∧
      (((8*a : ℕ) : ℝ) / (Real.exp 1 * (m : ℝ)))^(8*a) ≤
        ∑ f, if fits f S then marginal p T f else 0 := by
  let x := (m : ℝ) / (a : ℝ)
  let z := 1/x
  let r := (((8*a : ℕ) : ℝ) / (Real.exp 1 * (m : ℝ)))^(8*a)
  have x1 : 1 ≤ x := by
    apply (le_div_iff₀ (by positivity : 0 < (a:ℝ))).mpr
    rw [one_mul]
    exact_mod_cast (by omega : a ≤ m)
  have xp : 0 < x := zero_lt_one.trans_le x1
  have nz : 0 ≤ z := by unfold z; positivity
  have lz : z ≤ 1 := (div_le_iff₀ xp).mpr (by simpa using x1)
  have nr : 0 ≤ r := by unfold r; positivity
  by_contra! bad
  have point (T : Sample X) (ht : T ∈ S.powerset) :
      hit p S T * (1/x^2)^T.card ≤ (r + z^(8*a)) * z^T.card := by
    rw [show 1/x^2 = z^2 by unfold z; ring, ← pow_mul, Nat.mul_comm 2, pow_mul, sq,
      ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg nz _)
    by_cases h : T.card ≤ 8*a
    · have e := bad T (Finset.mem_powerset.mp ht) h
      rw [win] at e
      exact (mul_le_mul_of_nonneg_right e.le (pow_nonneg nz _)).trans
        ((mul_le_of_le_one_right nr (pow_le_one₀ nz lz)).trans
          (le_add_of_nonneg_right (pow_nonneg nz _)))
    · have hit1 : hit p S T ≤ 1 := by
        unfold hit
        rw [← ps]
        exact Finset.sum_le_sum fun D _ => by split; exact le_rfl; exact pn _
      exact (mul_le_of_le_one_left (pow_nonneg nz _) hit1).trans
        ((pow_le_pow_of_le_one nz lz (by omega : 8*a ≤ T.card)).trans
          (le_add_of_nonneg_left nr))
  have tot : (∑ T ∈ S.powerset, z^T.card) = (1+z)^m := by
    simpa [hs] using (Finset.prod_one_add (f := fun _ => z) S).symm
  have hh : (1 / (Real.exp 1 * x^3))^a ≤
      ∑ T ∈ S.powerset, hit p S T * (1/x^2)^T.card := by
    rw [← collapse]
    exact bound
  have ub := hh.trans (Finset.sum_le_sum point)
  rw [← Finset.mul_sum, tot] at ub
  exact (ShortNum.gap a m ha hm).not_ge ub

end
end ShortKey

theorem Conjectures.SampleCompression.WeightedShortExtraction : (by
  classical
  let Sample (X : Type) := Finset (X × Bool)
  let fits {X : Type} (f : X → Bool) (S : Sample X) : Prop :=
    ∀ x y, (x,y) ∈ S → f x = y
  let vc {X : Type} (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let valid {X : Type} (H : Set (X → Bool)) (m : ℕ) (S : Sample X) : Prop :=
    (∃ h ∈ H, fits h S) ∧ S.card = m
  let Table (X : Type) := Sample X → X → Bool
  let score {X : Type} (D : Table X) (z : ℝ) (S : Sample X) : ℝ :=
    ∑ T ∈ S.powerset, if fits (D T) S then z ^ T.card else 0
  let WeightedBound (C : ℕ) : Prop :=
    ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d m : ℕ),
      0 < d → vc H d → 16*(C*d) ≤ m →
      let x := (m : ℝ) / (C*d : ℕ)
      ∀ (w : Sample X → ℝ), (∀ S, 0 ≤ w S) → (∀ S, ¬valid H m S → w S = 0) →
        ∃ D : Table X, (1 / (Real.exp 1 * x^3))^(C*d) * (∑ S, w S) ≤
          ∑ S, w S * score D (1/x^2) S
  let ShortAt (B : ℕ) : Prop :=
    ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d : ℕ),
      0 < d → vc H d → ∀ m : ℕ, 2*(B*d) ≤ m →
      ∃ q : Sample X → (X → Bool) → ℝ,
        ((∀ T f, 0 ≤ q T f) ∧ (∀ T, (∑ f, q T f) = 1)) ∧
        ∀ S, (∃ h ∈ H, fits h S) → S.card = m →
          ∃ T : Sample X, T ⊆ S ∧ T.card ≤ B*d ∧
            (((B*d : ℕ) : ℝ) / (Real.exp 1 * (m : ℝ))) ^ (B*d) ≤
              ∑ f : X → Bool, if fits f S then q T f else 0
  exact ∀ C : ℕ, 0 < C → WeightedBound C → ShortAt (8*C)) := by
  classical
  intro Sample fits vc valid Table score WeightedBound ShortAt C hc h X _ H d hd hv m hm
  let a := C*d
  have ha : 0 < a := Nat.mul_pos hc hd
  have hm' : 16*a ≤ m := by
    unfold a
    rw [Nat.mul_assoc 8 C d] at hm
    omega
  let x := (m : ℝ) / (a : ℝ)
  let c := (1 / (Real.exp 1 * x^3))^a
  let V := valid H m
  let g := fun (S : ShortKey.Sample X) (D : ShortKey.Table X) =>
    if V S then ShortKey.score D (1/x^2) S else c
  obtain ⟨p,pn,ps,good⟩ := ShortDual.dual g c (by
    intro w hw
    let w' := fun S => if V S then w S else 0
    obtain ⟨D,u⟩ := h X H d m hd hv hm' w'
      (fun S => by unfold w'; split; exact hw S; exact le_rfl)
      (fun S e => ite_eq_right e)
    refine ⟨D,?_⟩
    change c * (∑ S, w' S) ≤ ∑ S, w' S * ShortKey.score D (1/x^2) S at u
    rw [Finset.mul_sum] at u ⊢
    have rest : ∑ S, (w S * g S D - c * w S) =
        ∑ S, (w' S * ShortKey.score D (1/x^2) S - c * w' S) := by
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [g,w']
      split <;> ring
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at rest
    exact sub_nonneg.mp (rest.symm ▸ sub_nonneg.mpr u))
  refine ⟨ShortKey.marginal p, ⟨?_,?_⟩,?_⟩
  · intro T f
    exact Finset.sum_nonneg fun D _ => by split; exact pn D; exact le_rfl
  · intro T
    simpa [ps] using ShortKey.marg_sum p T (fun _ => 1)
  intro S hS hs
  have hV : V S := ⟨hS,hs⟩
  have u := good S
  simp only [g, ite_eq_left hV] at u
  rw [Nat.mul_assoc 8 C d]
  obtain ⟨T,ht,hk,hw⟩ := ShortKey.extract a m ha hm' p pn ps S hs u
  refine ⟨T,ht,hk,hw.trans_eq (Finset.sum_congr rfl fun f _ => ?_)⟩
  by_cases h : fits f S
  · rw [ite_eq_left (show ShortKey.fits f S from h), ite_eq_left h]
  · rw [ite_eq_right (show ¬ ShortKey.fits f S from h), ite_eq_right h]
