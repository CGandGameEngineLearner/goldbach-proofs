import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.Common.DPart3

/- OrbitDensity -/
section
section
open Polynomial Finset Filter
open scoped Classical

namespace GFGStep
noncomputable section
variable {K J : Type} [Field K] {n d k : ℕ}

open GFG Matrix
variable {F G : Type} [Field F] [Fintype F] [CommGroup G] [Fintype J] [DecidableEq J]

variable {c : ClassMap F G} {t I H : ℕ}

theorem poly_power (p : F[X]) (n : ℕ) :
    p.comp (X^(Fintype.card F ^ n)) = p^(Fintype.card F ^ n) := by
  have he : (eval₂RingHom (C : F →+* F[X]) (X^(Fintype.card F^n))) =
      (powerMap F F[X])^n := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [coe_eval₂RingHom,eval₂_C,iter_apply,← map_pow]
      have h : a ^ (Fintype.card F ^ n) = a := by
        rw [← frob_iterate (F := F)]
        exact (FiniteField.frobeniusAlgHom F F ^ n).commutes a
      rw [h]
    · rw [coe_eval₂RingHom,eval₂_X,iter_apply]
  change eval₂RingHom C _ p = _
  rw [he,iter_apply]

theorem read_double (u : Cover c J) (t : ℕ) :
    readVec u (t+t) = multProd u.M t *ᵥ (((powerMap F F[X])^t) ∘ readVec u t) := by
  have hw : ((powerMap F F[X])^t) ∘ (C ∘ u.w) = C ∘ u.w := by
    funext j
    rw [Function.comp_apply,Function.comp_apply,iter_apply,← map_pow]
    have he : u.w j ^ (Fintype.card F ^ t) = u.w j := by
      rw [← frob_iterate (F := F)]
      exact (FiniteField.frobeniusAlgHom F F ^ t).commutes (u.w j)
    rw [he]
  unfold readVec multProd
  rw [prod_add,map_vec,hw,mulVec_mulVec,RingHom.mapMatrix_apply]

theorem read_split (u : Cover c J) (t : ℕ) (g : G) (i : ℕ) (p : F[X]) :
    p.comp (X^(Fintype.card F ^ (t+t))) * X^i * components u (t+t) g =
    ∑ j, blockRow u t g i j * (readVec u t j)^(Fintype.card F^t) *
      p^(Fintype.card F^(t+t)) := by
  rw [poly_power,components,read_double,dotProduct_mulVec,dotProduct,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [blockRow,Pi.smul_apply,smul_eq_mul,Function.comp_apply,iter_apply]
  ring

theorem hasse_jet {R : Type} [Field R] {A B : R[X]} {x : R}
    (hk : k < d) (h : (X-C x)^d ∣ A-B) :
    (hasseDeriv k A).eval x = (hasseDeriv k B).eval x := by
  have hd : X^d ∣ taylor x (A-B) := by
    obtain ⟨p,hp⟩ := h
    rw [hp,taylor_apply,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
    exact dvd_mul_right _ _
  have hh := X_pow_dvd_iff.mp hd _ hk
  rwa [map_sub,coeff_sub,taylor_coeff,taylor_coeff,sub_eq_zero] at hh

theorem hasse_power (p f : F[X]) (x : AlgebraicClosure F) (hk : k < Fintype.card F ^ n) :
    aeval x (hasseDeriv k (p * f^(Fintype.card F^n))) =
      aeval x (hasseDeriv k p) * (aeval x f)^(Fintype.card F^n) := by
  let ι := algebraMap F (AlgebraicClosure F)
  rw [← eval_map_algebraMap,← eval_map_algebraMap (hasseDeriv k p),
    ← eval_map_algebraMap f,← hasseDeriv_map,← hasseDeriv_map,
    Polynomial.map_mul,Polynomial.map_pow]
  let A := (p.map ι)
  let B := (f.map ι)
  have hv := power_near B n x
  have he := hasse_jet hk (A := A * B^(Fintype.card F^n))
    (B := A * C ((B.eval x)^(Fintype.card F^n))) (x := x)
    (by rw [← mul_sub]; exact dvd_mul_of_dvd_right hv _)
  rw [he,mul_comm A,← smul_eq_C_mul,LinearMap.map_smul,smul_eq_C_mul,eval_mul,eval_C,
    mul_comm]

theorem point_fixed (p : F[X]) {x : AlgebraicClosure F} (hx : x ^ (Fintype.card F ^ n) = x) :
    aeval x p ^ (Fintype.card F ^ n) = aeval x p := by
  rw [← frob_iterate,← aeval_algHom_apply ((FiniteField.frobeniusAlgHom F (AlgebraicClosure F))^n),
    frob_iterate,hx]

theorem point_tail (u : Cover c J) {g : G} {x : AlgebraicClosure F}
    (h : atPeriod u.M (t+t) x = repLift u.ρ g) (j : J) :
    aeval x (blockCol u t g j) =
      (atPoint (multProd u.M t) x).det * (aeval x (readVec u t j))^(Fintype.card F^t) := by
  have he : (aeval x).toRingHom ∘ (C ∘ (u.ρ g *ᵥ u.w)) =
      (aeval x).toRingHom ∘ readVec u (t+t) := by
    have hc (w : J → F) :
        (aeval x).toRingHom ∘ (C ∘ w) = algebraMap F (AlgebraicClosure F) ∘ w :=
      funext fun _ => aeval_C ..
    rw [readVec,map_vec (aeval x : F[X] →ₐ[F] AlgebraicClosure F).toRingHom,hc,hc,map_vec (algebraMap F (AlgebraicClosure F))]
    change _ = atPoint (multProd u.M (t+t)) x *ᵥ _
    rw [point_multProd,h]
    rfl
  rw [read_double,map_vec (aeval x : F[X] →ₐ[F] AlgebraicClosure F).toRingHom] at he
  have hh := congrArg (fun v => (atPoint (multProd u.M t) x).adjugate *ᵥ v) he
  change _ = (atPoint (multProd u.M t) x).adjugate *ᵥ atPoint (multProd u.M t) x *ᵥ _ at hh
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec] at hh
  change (aeval x).toRingHom (((multProd u.M t).adjugate *ᵥ (C ∘ (u.ρ g *ᵥ u.w))) j) = _
  rw [RingHom.map_mulVec,← RingHom.mapMatrix_apply,RingHom.map_adjugate]
  change ((atPoint (multProd u.M t) x).adjugate *ᵥ _) j = _
  rw [hh,Pi.smul_apply,smul_eq_mul,Function.comp_apply,Function.comp_apply,iter_apply,map_pow]
  rfl

theorem point_det_ne (u : Cover c J) {g : G} {x : AlgebraicClosure F}
    (h : atPeriod u.M (t+t) x = repLift u.ρ g) :
    (atPoint (multProd u.M t) x).det ≠ 0 := by
  have h1 : (repLift u.ρ g).det ≠ 0 := by
    apply left_ne_zero_of_mul_eq_one (b := (repLift u.ρ g⁻¹).det)
    rw [← det_mul,← map_mul,mul_inv_cancel,map_one,det_one]
  rw [← h,atPeriod,prod_add,det_mul] at h1
  rw [point_multProd]
  exact left_ne_zero_of_mul h1

variable [Fintype G]

theorem constraint_eval (u : Cover c J) {g : G} {x : AlgebraicClosure F} (hx : x ∈ points F (t+t))
    (ht : 0 < t) (h : atPeriod u.M (t+t) x = repLift u.ρ g)
    (b : G × Fin I → Fin H → F) (hk : k < Fintype.card F ^ t) :
    (atPoint (multProd u.M t) x).det * aeval x (hasseDeriv k (aux u (t+t) b)) =
      aeval x (conditionPoly u t g b k) := by
  have hx' := (frob_period x (show 0 < t+t by omega)).mpr ((mem_points (by omega)).mp hx)
  have hkt : k < Fintype.card F ^ (t+t) :=
    hk.trans_le (Nat.pow_le_pow_right Fintype.card_pos (Nat.le_add_right t t))
  unfold aux probePoly conditionPoly
  simp only [read_split,map_sum,blockCoeff,map_mul]
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [hasse_power _ _ _ hkt,hasse_power _ _ _ hk,point_fixed _ hx',point_tail u h]
  ring

theorem high_multiplicity (u : Cover c J) {g : G} (ht : 0 < t)
    {b : G × Fin I → Fin H → F}
    (hb : ∀ r < Fintype.card F ^ t, conditionPoly u t g b r = 0)
    {x : AlgebraicClosure F} (hx : x ∈ points F (t+t)) (h : atPeriod u.M (t+t) x = repLift u.ρ g) :
    (X-C x)^(Fintype.card F ^ t) ∣ liftPoly F (aux u (t+t) b) := by
  apply dvd_pow_of_hasseDeriv_eq_zero
  intro r hr
  change eval x (hasseDeriv r (Polynomial.map (algebraMap F (AlgebraicClosure F)) _)) = 0
  rw [hasseDeriv_map,eval_map_algebraMap]
  apply (mul_eq_zero.mp _).resolve_left (point_det_ne u h)
  rw [constraint_eval u hx ht h b hr,hb r hr,map_zero]

end
end GFGStep

end

section
open Polynomial Finset Filter
open scoped Classical

namespace GFGStep
noncomputable section
variable {K J : Type} [Field K] {n d k : ℕ}

open GFG Matrix
variable {F G : Type} [Field F] [Fintype F] [CommGroup G] [Fintype J] [DecidableEq J]

variable {c : ClassMap F G} {a : AlgebraicClosure F} {e t I H : ℕ}

theorem many_roots (s : Finset K) {p : K[X]} (hp : p ≠ 0)
    (hd : ∀ x ∈ s, (X-C x)^d ∣ p) : d * s.card ≤ p.natDegree := by
  calc
    _ = ∑ _x ∈ s, d := by simp [mul_comm]
    _ ≤ ∑ x ∈ s, p.roots.count x := by
      apply sum_le_sum
      intro x hx
      rw [count_roots]
      exact (le_rootMultiplicity_iff hp).mpr (hd x hx)
    _ ≤ ∑ x ∈ (s ∪ p.roots.toFinset), p.roots.count x :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => Nat.zero_le _)
    _ = p.roots.card := Multiset.sum_count_eq_card (fun x hx =>
      mem_union_right _ (Multiset.mem_toFinset.mpr hx))
    _ ≤ _ := card_roots' _

theorem degree_components (u : Cover c J) (n : ℕ) (g : G) :
    (components u n g).natDegree ≤ Fintype.card F ^ n * totalHeight u.M := by
  refine le_trans ?_ (height_multProd u.M n)
  apply le_trans _ (Nat.le_add_right _ _)
  apply natDegree_sum_le_of_forall_le
  intro i _
  have hw : (readVec u n i).natDegree ≤ heightMat (multProd u.M n) := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact natDegree_mul_le.trans (by simpa using height_entry (multProd u.M n) i j)
  exact natDegree_mul_le.trans (by simpa using hw)

variable [Fintype G]

theorem degree_aux (u : Cover c J) (n : ℕ) (hH : 0 < H)
    (b : G × Fin I → Fin H → F) :
    (aux u n b).natDegree ≤ H * (Fintype.card F ^ n) + I +
      (Fintype.card F ^ n) * totalHeight u.M := by
  apply natDegree_sum_le_of_forall_le
  intro z _
  refine natDegree_mul_le_of_le (natDegree_mul_le_of_le ?_ ?_) (degree_components u n z.1)
  · rw [natDegree_comp,natDegree_X_pow]
    exact Nat.mul_le_mul_right _ (polyOfVec_natDegree_lt hH (b z)).le
  · exact (natDegree_X_pow _).le.trans z.2.isLt.le

def classSet (c : ClassMap F G) (n : ℕ) (g : G) :=
  (points F n).filter fun x => IsCoprime (minpoly F x) c.base ∧ c.tag (characteristic n x) = g

theorem class_bound (u : Cover c J) (he : 0 < e)
    (hc : (Nat.card G).Coprime e) (ha : a ∈ points F e)
    (hca : IsCoprime (minpoly F a) c.base)
    (ht : 0 < t) (het : e ∣ t)
    (hq : loss u.M a * (I+1) ≤ Fintype.card F ^ (t+t)) (hH : 0 < H)
    (hsize : Fintype.card F ^ t * (I+Fintype.card F ^ t*totalHeight u.M+H) <
      Fintype.card G * H * I) (g : G) :
    Fintype.card F ^ t * (classSet c (t+t) g).card ≤
      H * (Fintype.card F ^ (t+t)) + I +
        (Fintype.card F ^ (t+t)) * totalHeight u.M := by
  obtain ⟨b,hb,hv⟩ := auxiliary_vector u g hH hsize
  have hn := aux_nonzero u he hc ha hca (Nat.add_pos_left ht t) (dvd_add het het) hq hb
  have hd : (liftPoly F (aux u (t+t) b)).natDegree ≤ _ :=
    (natDegree_map (p := aux u (t+t) b) (algebraMap F (AlgebraicClosure F))).le.trans
      (degree_aux u (t+t) hH b)
  refine (many_roots _ (show liftPoly F (aux u (t+t) b) ≠ 0 from
    Polynomial.map_ne_zero hn) ?_).trans hd
  intro x hx
  obtain ⟨hx,hcx,hg⟩ := mem_filter.mp hx
  exact high_multiplicity u ht hv hx ((u.spec (Nat.add_pos_left ht t) hx hcx).trans (by rw [hg]))

end
end GFGStep

end

section
open Polynomial Finset Filter
open scoped Classical

namespace GFGStep
noncomputable section
variable {K J : Type} [Field K] {n d k : ℕ}

open GFG Matrix
variable {F G : Type} [Field F] [Fintype F] [CommGroup G] [Fintype J] [DecidableEq J]

def errorConst (E D : ℕ) := D * (8 * (E+2)^2 * D + E + 1)

theorem count_size {R E D z : ℕ} (hd : 2 ≤ D)
    (hb : 100 * (E+2)^2 * D^2 ≤ R) (E₀ E₁ : ℕ) (h₀ : E₀ ≤ E) (h₁ : E₁ ≤ E)
    (h : ∀ I H : ℕ, E₀ * (I+1) ≤ R*R → 0 < H →
      R*(I+R*E₁+H) < D*H*I → R*z ≤ H*(R*R) + I + (R*R)*E₁) :
    D*z ≤ R*R + errorConst E D * R := by
  let I := R * R / (4 * D * (E+2))
  let H := R / D + 8 * (E+2)^2 * D
  obtain ⟨hI,hH,hsize,_⟩ := stepanov_param_ineqs hd hb
  have hD : 0 < D := by omega
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hb
  have hI' : I * (4 * D * (E+2)) ≤ R*R := Nat.div_mul_le_self _ _
  have hq : E₀ * (I+1) ≤ R*R := by
    apply le_trans _ hI'
    have ht : I+1 ≤ 2*I := by unfold I; omega
    calc
      _ ≤ E * (2*I) := Nat.mul_le_mul h₀ ht
      _ = I * (2*E) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)
  have hu : R*z ≤ H*(R*R) + I + (R*R)*E₁ :=
    h I H hq hH ((Nat.mul_le_mul_left R (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left R h₁) I) H)).trans_lt hsize)
  have hi : I ≤ R*R := Nat.div_le_self _ _
  have hle : z ≤ (H+E+1)*R := by
    apply Nat.le_of_mul_le_mul_left _ hR
    refine hu.trans ?_
    calc
      _ ≤ H*(R*R) + R*R + (R*R)*E :=
        Nat.add_le_add (Nat.add_le_add_left hi _) (Nat.mul_le_mul_left _ h₁)
      _ = _ := by ring
  have hh : D*(R/D) ≤ R := Nat.mul_div_le R D
  calc
    _ ≤ D*((H+E+1)*R) := Nat.mul_le_mul_left D hle
    _ = D*(R/D)*R + errorConst E D * R := by unfold H errorConst; ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right R hh) _

variable {c : ClassMap F G} {a : AlgebraicClosure F} {e t : ℕ} [Fintype G]

theorem count_upper (u : Cover c J) (he : 0 < e)
    (hc : (Nat.card G).Coprime e) (ha : a ∈ points F e)
    (hca : IsCoprime (minpoly F a) c.base)
    (ht : 0 < t) (het : e ∣ t) (hd : 2 ≤ Fintype.card G)
    (hb : 100 * (loss u.M a + totalHeight u.M+2)^2 * Fintype.card G ^2 ≤ Fintype.card F ^ t)
    (g : G) :
    Fintype.card G * (classSet c (t+t) g).card ≤ Fintype.card F ^ (t+t) +
      errorConst (loss u.M a + totalHeight u.M) (Fintype.card G) * (Fintype.card F ^ t) := by
  rw [pow_add]
  apply count_size hd hb (loss u.M a) (totalHeight u.M) (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  intro I H hI hH h
  rw [← pow_add] at hI ⊢
  exact class_bound u he hc ha hca ht het hI hH h g

end
end GFGStep

end

section
open Polynomial Finset Filter
open scoped Classical

namespace GFGStep
noncomputable section
variable {K J : Type} [Field K] {n d k : ℕ}

open GFG Matrix
variable {F G : Type} [Field F] [Fintype F] [CommGroup G] [Fintype J] [DecidableEq J]

variable (c : ClassMap F G)

def unramified (n : ℕ) :=
  (points F n).filter fun x => IsCoprime (minpoly F x) c.base

theorem unramified_size (hn : 0 < n) :
    Fintype.card F ^ n ≤ (unramified c n).card + c.base.natDegree := by
  rw [← points_card F hn]
  let s := (liftPoly F c.base).roots.toFinset
  have h : points F n ⊆ unramified c n ∪ s := by
    intro x hx
    by_cases hh : IsCoprime (minpoly F x) c.base
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hh⟩)
    · apply mem_union_right
      have hi := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := F) x)
      rw [hi.coprime_iff_not_dvd,minpoly.dvd_iff,not_not] at hh
      exact Multiset.mem_toFinset.mpr ((mem_roots (show liftPoly F c.base ≠ 0 from
        Polynomial.map_ne_zero c.nz)).mpr ((eval_map_algebraMap _ _).trans hh))
  refine (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    (natDegree_map (p := c.base) (algebraMap F (AlgebraicClosure F))).le)

theorem good_period (D : ℕ) (hD : D ≠ 0) :
    ∃ e : ℕ, 0 < e ∧ D.Coprime e ∧ ∃ a : AlgebraicClosure F, a ∈ points F e ∧
      IsCoprime (minpoly F a) c.base := by
  let e := 1+c.base.natDegree*D
  have he : 0 < e := by unfold e;omega
  have hd : c.base.natDegree ≤ e :=
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hD)).trans (Nat.le_add_left _ _)
  have hs := unramified_size c he
  have ht : e < Fintype.card F ^ e := Nat.lt_pow_self Fintype.one_lt_card
  have hm : 0 < (unramified c e).card := by omega
  obtain ⟨a,ha⟩ := card_pos.mp hm
  obtain ⟨ha,hca⟩ := mem_filter.mp ha
  exact ⟨e,he,(Nat.coprime_add_mul_right_right D 1 _).mpr (Nat.coprime_one_right _),a,ha,hca⟩

variable [Fintype G]

theorem class_total (hn : 0 < n) :
    Fintype.card F ^ n ≤ (∑ g, (classSet c n g).card) + c.base.natDegree := by
  have hh : (∑ g, (classSet c n g).card) = (unramified c n).card := by
    simpa [classSet,unramified,filter_filter] using sum_fiberwise_of_maps_to
      (s := unramified c n) (t := (univ : Finset G))
      (g := fun x => c.tag (characteristic n x)) (fun _ _ => mem_univ _) (fun _ => (1:ℕ))
  rw [hh]
  exact unramified_size c hn

theorem log_classes {W : F[X] →* ℂ} {f : G → ℂ}
    (hw : ∀ p : F[X], p.Monic → W p = if IsCoprime p c.base then f (c.tag p) else 0)
    (hn : 0 < n) :
    logSum W n = ∑ g, ((classSet c n g).card : ℂ) * f g := by
  have h₁ (x : AlgebraicClosure F) (hx : x ∈ points F n) : IsCoprime (characteristic n x) c.base ↔
      IsCoprime (minpoly F x) c.base := by
    obtain ⟨_,_,hs⟩ := char_power hn hx
    exact ⟨fun h => h.of_isCoprime_of_dvd_left (dvd_pow_self _ hs.ne'), fun h => h.pow_left⟩
  have h₂ : logSum W n = ∑ x ∈ unramified c n, f (c.tag (characteristic n x)) := by
    rw [unramified,sum_filter,logSum]
    have he : (∑ x ∈ points F n, W (characteristic n x)) = ∑ x : layer F n,
        W (characteristic n (x : AlgebraicClosure F)) := by
      symm
      refine sum_bij' (fun x _ => x.1) (fun x hx => ⟨x, (mem_layer hn x).mpr hx⟩)
        (fun x _ => (mem_layer hn x.1).mp x.2) (fun _ _ => mem_univ _) ?_ ?_ ?_
      all_goals intros; rfl
    rw [weight_layer hn,← he]
    exact sum_congr rfl fun x hx => by rw [hw _ (mem_M.mp (char_mem hn hx)).monic,h₁ x hx]
  rw [h₂,← sum_fiberwise_of_maps_to (t := (univ : Finset G))
    (g := fun x => c.tag (characteristic n x)) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro g _
  rw [classSet,unramified,filter_filter]
  simp only [← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2.2]

theorem fiber_sum_bound (v : G → ℕ) (f : G → ℂ) (h0 : ∑ g, f g = 0)
    (hf : ∀ g, ‖f g‖ ≤ 1) {N D Q : ℕ} (h1 : Q ≤ (∑ g, v g) + D)
    (h2 : ∀ g, Fintype.card G * v g ≤ Q+N) :
    ‖∑ g, (v g : ℂ) * f g‖ ≤ N + (D:ℝ) := by
  have hp : 0 < (Fintype.card G : ℝ) := by positivity
  let a := ((Q:ℝ)+N)/Fintype.card G
  have ha (g : G) : (v g : ℝ) ≤ a := by
    unfold a
    rw [le_div_iff₀ hp,mul_comm]
    exact_mod_cast h2 g
  have he : -(∑ g, (v g : ℂ) * f g) = ∑ g, ((a-(v g:ℝ) : ℝ) : ℂ) * f g := by
    simp only [Complex.ofReal_sub,Complex.ofReal_natCast,sub_mul,sum_sub_distrib,← mul_sum,h0,
      mul_zero,zero_sub]
  rw [← norm_neg,he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ g, (a-(v g : ℝ)) := by
      apply sum_le_sum
      intro g _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (ha g))]
      exact mul_le_of_le_one_right (sub_nonneg.mpr (ha g)) (hf g)
    _ = (Q:ℝ)+N - ∑ g, (v g : ℝ) := by
      unfold a
      rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']
    _ ≤ _ := by
      have h3 : (Q:ℝ) ≤ (∑ g, (v g:ℝ)) + D := by exact_mod_cast h1
      linarith

end
end GFGStep

end

section
open Polynomial Finset Filter
open scoped Classical

namespace GFGStep
noncomputable section
variable {K J : Type} [Field K] {n d k : ℕ}

open GFG Matrix
variable {F G : Type} [Field F] [Fintype F] [CommGroup G] [Fintype J] [DecidableEq J]

variable {c : ClassMap F G} [Fintype G] {W : F[X] →* ℂ} {f : G → ℂ}

theorem class_power_bound (u : Cover c J) (hD : 2 ≤ Fintype.card G)
    (hw : ∀ p : F[X], p.Monic → W p = if IsCoprime p c.base then f (c.tag p) else 0)
    (h0 : ∑ g, f g = 0) (hf : ∀ g, ‖f g‖ ≤ 1)
    (αs : Multiset ℂ) (hα : ∀ i : ℕ, 0 < i →
      logSum W i = -(αs.map (fun z => z ^ i)).sum) :
    ∀ z ∈ αs, ‖z‖ ≤ Real.sqrt (q F) := by
  obtain ⟨e,he,hc,a,ha,hca⟩ := good_period c (Nat.card G) (Nat.card_pos.ne')
  let E := loss u.M a + totalHeight u.M
  let D := Fintype.card G
  let m := 100 * (E+2)^2 * D^2
  have hq : 0 < q F := by unfold q; positivity
  have hb : ∀ z ∈ αs.map (fun z => z^e), ‖z‖ ≤ Real.sqrt (q F ^ e) := by
    apply ray_limit_norm_le_sqrt _ (pow_pos hq _)
    refine ⟨m+1,(errorConst E D + c.base.natDegree : ℕ),by positivity,?_⟩
    intro k hk
    let t := e*k
    have ht : 0 < t := Nat.mul_pos he (by omega)
    have hdt : e ∣ t := dvd_mul_right _ _
    have hM : m ≤ Fintype.card F ^ t := by
      have h' : k ≤ t := Nat.le_mul_of_pos_left _ he
      exact (show m ≤ t by omega).trans (Nat.lt_pow_self Fintype.one_lt_card).le
    have hlarge := count_upper u he hc ha hca ht hdt hD hM
    have hn : 0 < t+t := by omega
    have hsum := fiber_sum_bound _ f h0 hf (class_total c hn) hlarge
    rw [← log_classes c hw hn,hα _ hn,norm_neg] at hsum
    rw [Multiset.map_map]
    have heq (z : ℂ) : (z^e)^(2*k) = z^(t+t) := by
      rw [← pow_mul,two_mul,mul_add]
    simp only [Function.comp_def,heq]
    refine hsum.trans ?_
    rw [← pow_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,add_mul]
    unfold q
    exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := F))))
  intro z hz
  have hh := hb _ (Multiset.mem_map_of_mem _ hz)
  have hsqrt (l : ℕ) : Real.sqrt (q F ^ l) = Real.sqrt (q F) ^ l := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
  rw [norm_pow,hsqrt] at hh
  exact le_of_pow_le_pow_left₀ he.ne' (Real.sqrt_nonneg _) hh

theorem class_polynomial (W : F[X] →* ℂ) (hv : ∀ i, d ≤ i → lCoeff W i = 0) :
    (lPolynomial W d : PowerSeries ℂ) = PowerSeries.mk (lCoeff W) := by
  apply PowerSeries.ext
  intro i
  rw [Polynomial.coeff_coe,PowerSeries.coeff_mk,lPolynomial_coeff]
  split
  · rfl
  · exact (hv _ (by omega)).symm

theorem class_roots (u : Cover c J) (hD : 2 ≤ Fintype.card G)
    (hw : ∀ p : F[X], p.Monic → W p = if IsCoprime p c.base then f (c.tag p) else 0)
    (h0 : ∑ g, f g = 0) (hf : ∀ g, ‖f g‖ ≤ 1)
    (hv : ∀ i, d ≤ i → lCoeff W i = 0) :
    let αs := (lPolynomial W d).roots.map (·⁻¹)
    αs.card ≤ d ∧ (∀ z ∈ αs, ‖z‖ ≤ Real.sqrt (q F)) ∧
      ∀ i : ℕ, 0 < i → logSum W i = -(αs.map (fun z => z ^ i)).sum := by
  let P := lPolynomial W d
  have hp : (P : PowerSeries ℂ) = PowerSeries.mk (lCoeff W) := class_polynomial W hv
  have h1 : P.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero,← Polynomial.coeff_coe,hp,PowerSeries.coeff_mk,lCoeff_zero]
  have ha (i : ℕ) (hi : 0 < i) :
      logSum W i = -((P.roots.map (·⁻¹)).map (fun z => z ^ i)).sum := by
    have he := log_polynomial P h1 hi
    rw [hp,← log_series W,PowerSeries.coeff_mk] at he
    exact he
  refine ⟨?_,class_power_bound u hD hw h0 hf _ ha,ha⟩
  rw [Multiset.card_map]
  exact (card_roots' _).trans (lPolynomial_degree _ _)

theorem class_estimate (u : Cover c J) (hD : 2 ≤ Fintype.card G)
    (hw : ∀ p : F[X], p.Monic → W p = if IsCoprime p c.base then f (c.tag p) else 0)
    (h0 : ∑ g, f g = 0) (hf : ∀ g, ‖f g‖ ≤ 1)
    (hv : ∀ i, d ≤ i → lCoeff W i = 0) (hn : 0 < n) :
    ‖logSum W n‖ ≤ (d : ℝ) * Real.sqrt (q F) ^ n ∧
      ‖muSum W n‖ ≤ (2:ℝ) ^ (d+n) * Real.sqrt (q F) ^ n := by
  let P := lPolynomial W d
  let αs := P.roots.map (·⁻¹)
  obtain ⟨hcard,hb,hα⟩ := class_roots u hD hw h0 hf hv
  constructor
  · rw [hα n hn,norm_neg]
    refine (norm_multiset_sum_le _).trans ?_
    rw [Multiset.map_map]
    have hh := Multiset.sum_map_le_sum_map (s := αs)
      ((fun z : ℂ => ‖z‖) ∘ fun z => z ^ n) (Function.const ℂ (Real.sqrt (q F)^n))
      (fun z hz => by
        simp only [Function.comp_apply,Function.const_apply,norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb z hz) _)
    rw [Multiset.map_const,Multiset.sum_replicate,nsmul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity))
  · have hp : (P : PowerSeries ℂ) = PowerSeries.mk (lCoeff W) := class_polynomial W hv
    have h1 : P.eval 0 = 1 := by
      rw [← coeff_zero_eq_eval_zero,← Polynomial.coeff_coe,hp,PowerSeries.coeff_mk,lCoeff_zero]
    have hf' : PowerSeries.mk (lCoeff W) =
        (αs.map (fun z => 1 - PowerSeries.C z * PowerSeries.X)).prod := by
      unfold αs
      rw [← hp,← Polynomial.coeToPowerSeries.ringHom_apply]
      conv_lhs => rw [poly_normalized_roots P h1]
      rw [map_multiset_prod,Multiset.map_map]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun z _ => ?_)
      simp [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_sub,Polynomial.coe_one,
        Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X]
    rw [← PowerSeries.coeff_mk n (muSum _),mu_series,hf']
    refine (reciprocal_estimate αs (Real.sqrt_nonneg _) hb n).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      (Nat.add_le_add_right hcard n)) (by positivity)

end
end GFGStep

end
end

/- RayRepresentation -/
section
section
open Polynomial Finset Filter
open scoped Classical

namespace GFGStep
noncomputable section
variable {K J : Type} [Field K] {n d k : ℕ}

open GFG Matrix
variable {F G : Type} [Field F] [Fintype F] [CommGroup G] [Fintype J] [DecidableEq J]

variable {R S I : Type} [CommRing R] [CommRing S] [Fintype I] [DecidableEq I]

def tensorM (I : Type) [Fintype I] [DecidableEq I] :
    Matrix J J R →* Matrix (I → J) (I → J) R where
  toFun U := of fun i j => ∏ a, U (i a) (j a)
  map_one' := by
    ext i j
    simp only [of_apply,Matrix.one_apply]
    split
    next he => subst j; simp
    next hne =>
      obtain ⟨a,ha⟩ : ∃ a, i a ≠ j a := Function.ne_iff.mp hne
      exact prod_eq_zero (mem_univ a) (by simp [ha])
  map_mul' := by
    intro U V
    ext i j
    simp only [Matrix.mul_apply,of_apply]
    rw [Fintype.prod_sum]
    simp only [prod_mul_distrib]

def tensorV (w : I → J → R) (j : I → J) : R := ∏ a, w a (j a)

theorem tensor_map (σ : R →+* S) (A : Matrix J J R) :
    σ.mapMatrix (tensorM I A) = tensorM I (σ.mapMatrix A) := by
  ext i j
  exact map_prod σ (fun a => A (i a) (j a)) univ

theorem tensor_prod (σ : R →+* R) (A : Matrix J J R) (n : ℕ) :
    orbProd σ (tensorM I A) n = tensorM I (orbProd σ A n) := by
  induction n with
  | zero => rw [orbProd,orbProd,map_one]
  | succ n ih => rw [orbProd.eq_2,ih,tensor_map,← map_mul,orbProd.eq_2]

theorem tensor_mul (A : Matrix J J R) (w : I → J → R) :
    tensorM I A *ᵥ tensorV w = tensorV (fun a => A *ᵥ w a) := by
  funext i
  simp only [mulVec,dotProduct,tensorV]
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]
  rfl

omit [DecidableEq J] in
theorem tensor_dot (v w : I → J → R) :
    tensorV v ⬝ᵥ tensorV w = ∏ a, v a ⬝ᵥ w a := by
  unfold dotProduct tensorV
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]

structure LinearModel (c : ClassMap F G) (J : Type) [Fintype J] [DecidableEq J] where
  ρ : G →* Matrix J J F
  M : Matrix J J F[X]
  comm : ∀ x y : AlgebraicClosure F, Commute (atPoint M x) (atPoint M y)
  spec : ∀ {s : ℕ} {x : AlgebraicClosure F}, 0 < s → x ∈ points F s →
    IsCoprime (minpoly F x) c.base → atPeriod M s x = repLift ρ (c.tag (characteristic s x))
  w : J → F
  one : J → F
  fixedOne : ∀ g, one ⬝ᵥ (ρ g *ᵥ w) = 1
  distinct : Function.Injective (fun g => ρ g *ᵥ w)

variable {c : ClassMap F G}

theorem separating (v : LinearModel c J) (g h : G) :
    ∃ r : J → F, r ⬝ᵥ (v.ρ g *ᵥ v.w) = 1 ∧ (g ≠ h → r ⬝ᵥ (v.ρ h *ᵥ v.w) = 0) := by
  by_cases hh : g = h
  · exact ⟨v.one,v.fixedOne _,fun h' => (h' hh).elim⟩
  let f := fun g => v.ρ g *ᵥ v.w
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (v.distinct.ne hh)
  let d := f g j - f h j
  have hd : d ≠ 0 := sub_ne_zero.mpr hj
  let r := d⁻¹ • (Pi.single j (1:F) - f h j • v.one)
  have hr (a : G) : r ⬝ᵥ f a = d⁻¹ * (f a j - f h j) := by
    unfold r
    rw [smul_dotProduct,sub_dotProduct,smul_dotProduct]
    simp [f,v.fixedOne]
  refine ⟨r,?_,?_⟩
  · change r ⬝ᵥ f g = 1
    rw [hr]
    exact inv_mul_cancel₀ hd
  · intro _
    change r ⬝ᵥ f h = 0
    rw [hr,sub_self,mul_zero]

theorem realize [Fintype G] (v : LinearModel c J) : Nonempty (Cover c (G → J)) := by
  choose r hr hr' using separating v
  refine ⟨⟨(tensorM G).comp v.ρ, tensorM G v.M, ?_, ?_,
    tensorV (fun _ : G => v.w),fun g => tensorV (r g),?_⟩⟩
  · intro x y
    unfold atPoint
    rw [tensor_map,tensor_map]
    exact (v.comm x y).map (tensorM G)
  · intro s x hs hx hc
    rw [atPeriod,atPoint,tensor_map,tensor_prod]
    have he := v.spec hs hx hc
    unfold atPeriod atPoint at he
    rw [he]
    exact (tensor_map (algebraMap F (AlgebraicClosure F)) _).symm
  · intro g h
    rw [MonoidHom.comp_apply,tensor_mul,tensor_dot]
    split
    next h' => subst h; simp [hr]
    next h' => exact prod_eq_zero (mem_univ h) (hr' g h h')

end
end GFGStep

end

section
open Polynomial Finset Filter
open scoped Classical

namespace GFGStep
noncomputable section
variable {K J : Type} [Field K] {n d k : ℕ}

open GFG Matrix
variable {F G : Type} [Field F] [Fintype F] [CommGroup G] [Fintype J] [DecidableEq J]

variable {R : Type} [Ring R] [Algebra K R]

def binaryForm (p : K[X]) (n : ℕ) (A B : R) := ∑ i ∈ range (n+1),
  p.coeff i • (A^i * B^(n-i))

theorem form_step {p : K[X]} (hp : p.natDegree ≤ n) {A B : R} (h : Commute A B)
    (b : K) : binaryForm ((X-C b)*p) (n+1) A B = binaryForm p n A B * (A-b • B) := by
  have hX : binaryForm (X*p) (n+1) A B = binaryForm p n A B * A := by
    rw [binaryForm,sum_range_succ',coeff_X_mul_zero,zero_smul,add_zero,binaryForm,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [coeff_X_mul,Nat.add_sub_add_right,pow_succ,smul_mul_assoc,mul_assoc,mul_assoc,
      (h.pow_right _).eq]
  have hC : binaryForm (C b*p) (n+1) A B = binaryForm p n A B * (b • B) := by
    rw [binaryForm,sum_range_succ,coeff_C_mul,coeff_eq_zero_of_natDegree_lt (show
      p.natDegree < n+1 by omega),mul_zero,zero_smul,add_zero,binaryForm,sum_mul]
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [coeff_C_mul,Nat.succ_sub hi',pow_succ,smul_mul_assoc,mul_smul_comm,mul_assoc,
      ← mul_smul,mul_comm b]
  rw [mul_sub,← hX,← hC,sub_mul]
  simp only [binaryForm,coeff_sub,sub_smul,sum_sub_distrib]

theorem normPoly_degree (x : AlgebraicClosure F) (n : ℕ) : (normPoly n x).natDegree = n := by
  induction n with
  | zero => simp [normPoly]
  | succ n ih =>
    have hh : normPoly (n+1) x = (X-C (x^(Fintype.card F^n))) * normPoly n x := by
      rw [normPoly,normPoly,prod_range_succ,mul_comm]
    have hne : normPoly n x ≠ 0 := prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
    rw [hh,natDegree_mul (X_sub_C_ne_zero _) hne,ih,natDegree_X_sub_C,Nat.add_comm]

def pencil (A B : Matrix J J F) : Matrix J J F[X] :=
  C.mapMatrix A - (X : F[X]) • C.mapMatrix B

def matrixExt (A : Matrix J J F) := (algebraMap F (AlgebraicClosure F)).mapMatrix A

omit [Fintype F] in
theorem point_pencil (A B : Matrix J J F) (x : AlgebraicClosure F) :
    atPoint (pencil A B) x = matrixExt A - x • matrixExt B := by
  ext i j
  rw [at_entry]
  change aeval x (C (A i j) - X * C (B i j)) =
    algebraMap F (AlgebraicClosure F) (A i j) - x * algebraMap F (AlgebraicClosure F) (B i j)
  rw [map_sub,map_mul,aeval_C,aeval_X,aeval_C]

omit [Fintype F] in
theorem pencil_commutes {A B : Matrix J J F} (h : Commute A B)
    (x y : AlgebraicClosure F) :
    Commute (atPoint (pencil A B) x) (atPoint (pencil A B) y) := by
  have h' : Commute (matrixExt A) (matrixExt B) :=
    h.map (algebraMap F (AlgebraicClosure F)).mapMatrix
  rw [point_pencil,point_pencil,commute_iff_eq]
  simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,h'.eq,smul_smul,mul_comm x y]
  abel

theorem period_form {A B : Matrix J J F} (h : Commute A B)
    (x : AlgebraicClosure F) (n : ℕ) :
    atPeriod (pencil A B) n x = binaryForm (normPoly n x) n (matrixExt A) (matrixExt B) := by
  have h' : Commute (matrixExt A) (matrixExt B) :=
    h.map (algebraMap F (AlgebraicClosure F)).mapMatrix
  induction n with
  | zero => simp [atPeriod,orbProd,binaryForm,normPoly]
  | succ n ih =>
    have hh : normPoly (n+1) x = (X-C (x^(Fintype.card F^n))) * normPoly n x := by
      rw [normPoly,normPoly,prod_range_succ,mul_comm]
    rw [hh,form_step (normPoly_degree x n).le h',← ih,atPeriod,prod_succ_right,at_map,
      point_pencil _ _ (x^(Fintype.card F^n))]
    rfl

end
end GFGStep

end

section
open Polynomial Finset Filter
open scoped Classical

namespace GFGStep
noncomputable section
variable {K J : Type} [Field K] {n d k : ℕ}

open GFG Matrix
variable {F G : Type} [Field F] [Fintype F] [CommGroup G] [Fintype J] [DecidableEq J]

omit [Fintype F] in
theorem matrix_ext_form (p : F[X]) (n : ℕ) (A B : Matrix J J F) :
    binaryForm (extend p) n (matrixExt A) (matrixExt B) =
      matrixExt (binaryForm p n A B) := by
  let ι := algebraMap F (AlgebraicClosure F)
  have hs (x : F) (U : Matrix J J F) :
      ι.mapMatrix (x • U) = ι x • ι.mapMatrix U := by
    ext i j
    exact map_mul ι x (U i j)
  unfold matrixExt binaryForm
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [extend,coeff_map]
  change ι (p.coeff i) • _ = ι.mapMatrix _
  rw [hs,map_mul,map_pow,map_pow]

variable {R : Type} [CommRing R] [Algebra F R] {c : ClassMap F G}

omit [Fintype F] in
theorem left_form (p : F[X]) (n : ℕ) (A B : R) (b : Module.Basis J F R) :
    binaryForm p n (Algebra.leftMulMatrix b A) (Algebra.leftMulMatrix b B) =
      Algebra.leftMulMatrix b (binaryForm p n A B) := by
  rw [binaryForm,binaryForm,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,map_mul,map_pow,map_pow]

theorem make_model (b : Module.Basis J F R) (A B : R)
    (ψ : G →* R) (hinj : Function.Injective ψ)
    (φ : R →ₗ[F] F) (hφ : ∀ g, φ (ψ g) = 1)
    (hc : ∀ p : F[X], p.Monic → IsCoprime p c.base →
      binaryForm p p.natDegree A B = ψ (c.tag p)) :
    Nonempty (LinearModel c J) := by
  let μ := Algebra.leftMulMatrix b
  have h : Commute (μ A) (μ B) := (Commute.all A B).map μ
  refine ⟨⟨μ.toMonoidHom.comp ψ,pencil (μ A) (μ B),pencil_commutes h,?_,
    b.repr 1,fun i => φ (b i),?_,?_⟩⟩
  · intro s x hs hx hcop
    have hp := mem_M.mp (char_mem hs hx)
    have hg := hc _ hp.monic (show IsCoprime (characteristic s x) c.base from hcop.pow_left)
    rw [hp.natDegree_eq] at hg
    rw [period_form h,← char_map hs hx]
    change binaryForm (extend _) _ _ _ = _
    rw [matrix_ext_form,left_form,hg]
    rfl
  · intro g
    change (fun i => φ (b i)) ⬝ᵥ (Algebra.leftMulMatrix b (ψ g) *ᵥ b.repr 1) = 1
    rw [Algebra.leftMulMatrix_mulVec_repr,mul_one,dotProduct]
    have he := congrArg φ (b.sum_repr (ψ g))
    rw [map_sum,hφ] at he
    simpa only [map_smul,smul_eq_mul,mul_comm] using he
  · intro g h hh
    change Algebra.leftMulMatrix b (ψ g) *ᵥ b.repr 1 =
      Algebra.leftMulMatrix b (ψ h) *ᵥ b.repr 1 at hh
    rw [Algebra.leftMulMatrix_mulVec_repr,Algebra.leftMulMatrix_mulVec_repr,mul_one,mul_one] at hh
    exact hinj (b.repr.injective (Finsupp.ext fun i => congrFun hh i))

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

def leadingProjection (F : Type) [Field F] (k : ℕ) :
    AdjoinRoot ((X : F[X])^(k+1)) →+* F :=
  AdjoinRoot.lift (RingHom.id F) 0 (by simp)

theorem projection_mk (k : ℕ) (p : F[X]) :
    leadingProjection F k (AdjoinRoot.mk ((X : F[X])^(k+1)) p) = p.coeff 0 := by
  rw [leadingProjection,AdjoinRoot.lift_mk,eval₂_id,coeff_zero_eq_eval_zero]

abbrev PrincipalUnits (F : Type) [Field F] (k : ℕ) :=
  (Units.map (leadingProjection F k).toMonoidHom).ker

abbrev RayGroup (D : F[X]) (k : ℕ) := (AdjoinRoot D)ˣ × PrincipalUnits F k

abbrev RayRing (D : F[X]) (k : ℕ) :=
  F × AdjoinRoot D × AdjoinRoot ((X : F[X])^(k+1))

def embedRay (D : F[X]) (k : ℕ) : RayGroup D k →* RayRing D k where
  toFun g := (1, g.1.val, g.2.val.val)
  map_one' := rfl
  map_mul' := fun g h => by simp

theorem embedRay_injective (D : F[X]) (k : ℕ) : Function.Injective (embedRay D k) := by
  intro b c h
  change ((1 : F), b.1.val, b.2.val.val) = ((1 : F), c.1.val, c.2.val.val) at h
  exact Prod.ext (Units.ext (congrArg (fun x => x.2.1) h))
    (Subtype.ext (Units.ext (congrArg (fun x => x.2.2) h)))

theorem residue_unit (h : IsCoprime p D) : IsUnit (AdjoinRoot.mk D p) := by
  have hh := h.map (AdjoinRoot.mk D)
  rwa [AdjoinRoot.mk_self,isCoprime_zero_right] at hh

theorem reverse_unit (hp : p.Monic) (k : ℕ) :
    IsUnit (AdjoinRoot.mk ((X : F[X])^(k+1)) p.reverse) := by
  apply residue_unit
  apply IsCoprime.pow_right
  apply IsCoprime.symm
  rw [irreducible_X.coprime_iff_not_dvd,X_dvd_iff,coeff_zero_reverse,hp.leadingCoeff]
  exact one_ne_zero

def rayTag (D : F[X]) (k : ℕ) (p : F[X]) : RayGroup D k :=
  if h : p.Monic ∧ IsCoprime p D then
    ⟨(residue_unit h.2).unit, ⟨(reverse_unit h.1 k).unit, by
      rw [MonoidHom.mem_ker]
      apply Units.ext
      change leadingProjection F k (AdjoinRoot.mk _ _) = 1
      rw [projection_mk,coeff_zero_reverse,h.1.leadingCoeff]⟩⟩
  else 1

theorem embed_tag (k : ℕ) (hp : p.Monic) (hc : IsCoprime p D) :
    embedRay D k (rayTag D k p) =
      (1, AdjoinRoot.mk D p, AdjoinRoot.mk ((X : F[X])^(k+1)) p.reverse) := by
  rw [rayTag,dite_eq_left ⟨hp,hc⟩]
  rfl

theorem ray_mul (k : ℕ) (hf : f.Monic) (hg : g.Monic)
    (hf' : IsCoprime f D) (hg' : IsCoprime g D) :
    rayTag D k (f*g) = rayTag D k f * rayTag D k g := by
  apply embedRay_injective D k
  rw [map_mul,embed_tag k (hf.mul hg) (hf'.mul_left hg'),
    embed_tag k hf hf',embed_tag k hg hg',reverse_mul (by simp [hf.leadingCoeff,hg.leadingCoeff])]
  simp

theorem ray_one (D : F[X]) (k : ℕ) : rayTag D k 1 = 1 := by
  have h := ray_mul (D := D) k monic_one monic_one isCoprime_one_left isCoprime_one_left
  rw [one_mul] at h
  exact (mul_right_cancel (h.symm.trans (one_mul _).symm))

theorem tag_eq (k : ℕ) (hf : f.Monic) (hg : g.Monic)
    (hf' : IsCoprime f D) (hg' : IsCoprime g D) :
    rayTag D k f = rayTag D k g ↔
      D ∣ f-g ∧ (X : F[X])^(k+1) ∣ f.reverse - g.reverse := by
  rw [← (embedRay_injective D k).eq_iff,embed_tag k hf hf',embed_tag k hg hg']
  simp only [Prod.mk.injEq,true_and,AdjoinRoot.mk_eq_mk]

theorem rayRing_finite (hD : D ≠ 0) (k : ℕ) : Module.Finite F (RayRing D k) := by
  have : Module.Finite F (AdjoinRoot D) := Module.Finite.of_basis (AdjoinRoot.powerBasis hD).basis
  have : Module.Finite F (AdjoinRoot ((X:F[X])^(k+1))) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis (pow_ne_zero _ X_ne_zero)).basis
  infer_instance

abbrev rayFintype [Fintype F] (hD : D ≠ 0) (k : ℕ) : Fintype (RayGroup D k) := by
  have := rayRing_finite hD k
  have : Finite (RayRing D k) := Module.finite_of_finite F
  have : Finite (RayGroup D k) := Finite.of_injective _ (embedRay_injective D k)
  exact Fintype.ofFinite _

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

theorem unit_lift (u : (AdjoinRoot D)ˣ) :
    ∃ p : F[X], IsCoprime p D ∧ AdjoinRoot.mk D p = u.val := by
  obtain ⟨p,hp⟩ := AdjoinRoot.mk_surjective u.val
  obtain ⟨b,hb⟩ := AdjoinRoot.mk_surjective u.inv
  have he : D ∣ b*p - 1 := by
    rw [← AdjoinRoot.mk_eq_mk,map_mul,hp,hb,map_one]
    exact u.inv_val
  obtain ⟨z,hz⟩ := he
  exact ⟨p,⟨b,-z,by linear_combination hz⟩,hp⟩

theorem leading_lift (v : PrincipalUnits F k) :
    ∃ p : F[X], p.coeff 0 = 1 ∧ p.natDegree ≤ k ∧
      AdjoinRoot.mk ((X:F[X])^(k+1)) p = v.val.val := by
  obtain ⟨p,hp⟩ := AdjoinRoot.mk_surjective v.val.val
  let D := (X : F[X]) ^ (k+1)
  have he : AdjoinRoot.mk D (p %ₘ D) = v.val.val :=
    (AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _)).trans hp
  refine ⟨p %ₘ D,?_,?_,he⟩
  · have hv := Units.ext_iff.mp (MonoidHom.mem_ker.mp v.property)
    change leadingProjection F k v.val.val = 1 at hv
    rwa [← he,projection_mk] at hv
  · have hn : D ≠ 1 := by
      intro h
      have hd := congrArg Polynomial.natDegree h
      unfold D at hd
      rw [natDegree_X_pow,natDegree_one] at hd
      omega
    have h := natDegree_modByMonic_lt p (monic_X_pow _) hn
    rwa [natDegree_X_pow,Nat.lt_succ_iff] at h

theorem interpolate_ray (hD : D.Monic) (hn : D.natDegree+k ≤ n)
    (u v : F[X]) (hv : v.coeff 0 = 1) (hd : v.natDegree ≤ k) :
    ∃ p : F[X], IsMonicOfDegree p n ∧ D ∣ p-u ∧ (X:F[X])^(k+1) ∣ p.reverse-v := by
  let y := reflect n v
  have hy : IsMonicOfDegree y n := by
    rw [isMonicOfDegree_iff]
    refine ⟨natDegree_reflect_le.trans (by omega),?_⟩
    rw [show y = reflect n v from rfl,coeff_reflect,revAt_le le_rfl,Nat.sub_self,hv]
  let z := (u-y) %ₘ D
  have hz : z.degree < ↑D.natDegree := by
    rw [← degree_eq_natDegree hD.ne_zero]
    exact degree_modByMonic_lt _ hD
  have hd' (i : ℕ) (hi : i ≤ k) : z.coeff (n-i) = 0 :=
    coeff_eq_zero_of_degree_lt (hz.trans_le (WithBot.coe_le_coe.mpr (show D.natDegree ≤ n-i by omega)))
  have hm : IsMonicOfDegree (y+z) n := by
    rw [isMonicOfDegree_iff]
    refine ⟨(natDegree_add_le_of_le hy.natDegree_eq.le
      (natDegree_le_iff_degree_le.mpr hz.le)).trans (by omega),?_⟩
    rw [coeff_add,(isMonicOfDegree_iff _ _).mp hy |>.2,show z.coeff n = 0 from hd' 0 (by omega)]
    simp
  refine ⟨y+z,hm,?_,?_⟩
  · rw [show y+z-u=z-(u-y) by ring]
    exact dvd_modByMonic_sub _ _
  · rw [X_pow_dvd_iff]
    intro i hi
    rw [coeff_sub,coeff_reverse,hm.natDegree_eq,revAt_le (by omega),coeff_add,hd' i (by omega),add_zero,
      show y = reflect n v from rfl,coeff_reflect,revAt_le (by omega),
      Nat.sub_sub_self (by omega),sub_self]

theorem cop_congr (hc : IsCoprime f D) (h : D ∣ g-f) : IsCoprime g D := by
  obtain ⟨t,ht⟩ := h
  rw [show g = f+D*t by rw [← ht]; ring]
  exact hc.add_mul_left_left _

theorem avoid_primes {B : F[X]} (hB : B ≠ 0) (D : F[X]) :
    ∃ T : F[X], T.Monic ∧ IsCoprime D T ∧ ∀ f : F[X],
      IsCoprime f D → IsCoprime f T → IsCoprime f B := by
  let t := (UniqueFactorizationMonoid.normalizedFactors B).toFinset.filter fun p => ¬p ∣ D
  have h (p : F[X]) (hp : p ∈ t) : Irreducible p ∧ p.Monic ∧ ¬p ∣ D := by
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hi,hm,_⟩ := (Polynomial.mem_normalizedFactors_iff hB).mp
      (Multiset.mem_toFinset.mp hp)
    exact ⟨hi,hm,hd⟩
  refine ⟨∏ p ∈ t, p,monic_prod_of_monic _ _ (fun p hp => (h p hp).2.1),
    IsCoprime.prod_right (fun p hp =>
      ((h p hp).1.coprime_iff_not_dvd.mpr (h p hp).2.2).symm),?_⟩
  intro f hD hT
  have hh (s : Multiset F[X])
      (hs : ∀ p ∈ s, p ∈ UniqueFactorizationMonoid.normalizedFactors B) :
      IsCoprime f s.prod := by
    induction s using Multiset.induction_on with
    | empty => exact isCoprime_one_right
    | cons p s ih =>
      rw [Multiset.prod_cons]
      refine IsCoprime.mul_right ?_ (ih fun p' hp' => hs p' (Multiset.mem_cons_of_mem hp'))
      by_cases hp : p ∣ D
      · exact hD.of_isCoprime_of_dvd_right hp
      · exact IsCoprime.prod_right_iff.mp hT p (mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr (hs p (by simp)),hp⟩)
  have hg := hh _ (fun _ hu => hu)
  rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq hB] at hg
  exact hg.of_isCoprime_of_dvd_right (normalize_associated B).dvd'

theorem ray_solution (hD : D.Monic) {T : F[X]} (hT : T.Monic) (h : IsCoprime D T)
    (hn : (D*T).natDegree+k ≤ n) (g : RayGroup D k) :
    ∃ p : F[X], IsMonicOfDegree p n ∧ IsCoprime p D ∧ IsCoprime p T ∧ rayTag D k p = g := by
  obtain ⟨f,hf,hf'⟩ := unit_lift g.1
  obtain ⟨v,hv,hv',hv''⟩ := leading_lift g.2
  obtain ⟨z,hz,hz'⟩ := crt_pair h f 1
  obtain ⟨p,hp,ht,ht'⟩ := interpolate_ray (hD.mul hT) hn z v hv hv'
  have he : D ∣ p-f := by
    rw [show p-f=(p-z)+(z-f) by ring]
    exact dvd_add ((dvd_mul_right _ _).trans ht) hz
  have he' : T ∣ p-1 := by
    rw [show p-1=(p-z)+(z-1) by ring]
    exact dvd_add ((dvd_mul_left _ _).trans ht) hz'
  have hc := cop_congr hf he
  refine ⟨p,hp,hc,cop_congr isCoprime_one_left he',?_⟩
  apply embedRay_injective D k
  rw [embed_tag k hp.monic hc,AdjoinRoot.mk_eq_mk.mpr he,
    AdjoinRoot.mk_eq_mk.mpr ht',hf',hv'']
  rfl

theorem ray_surjective (hD : D.Monic) (hn : D.natDegree+k ≤ n) (g : RayGroup D k) :
    ∃ p : F[X], IsMonicOfDegree p n ∧ IsCoprime p D ∧ rayTag D k p = g := by
  obtain ⟨p,hp,hc,_,he⟩ := ray_solution hD monic_one isCoprime_one_right (by simpa using hn) g
  exact ⟨p,hp,hc,he⟩

def hayesMap (hD : D.Monic) (k : ℕ) : ClassMap F (RayGroup D k) where
  base := D
  nz := hD.ne_zero
  tag := rayTag D k
  one := ray_one D k
  mul := ray_mul k
  full := by
    intro B hB
    obtain ⟨T,hm,h,he⟩ := avoid_primes hB D
    refine ⟨(D*T).natDegree+k,?_⟩
    intro g
    obtain ⟨p,hp,hc,ht,hg⟩ := ray_solution hD hm h le_rfl g
    exact ⟨p,hp,hc,he p hc ht,hg⟩

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable {R S : Type} [CommRing R] [Algebra F R] [CommRing S] [Algebra F S]

theorem binary_right (p : F[X]) (A : R) :
    binaryForm p p.natDegree A 1 = aeval A p := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_self p.natDegree)]
  simp [binaryForm]

theorem binary_left (p : F[X]) (B : R) :
    binaryForm p p.natDegree 1 B = aeval B p.reverse := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le p.reverse_natDegree_le)]
  unfold binaryForm
  rw [← sum_range_reflect (fun i => p.reverse.coeff i • B^i) (p.natDegree+1)]
  apply sum_congr rfl
  intro i hi
  rw [Nat.add_sub_cancel,coeff_reverse,revAt_le (Nat.sub_le _ _),
    Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi)),one_pow,one_mul]

theorem binary_pair (p : F[X]) (A B : R) (U V : S) :
    binaryForm p n (A,U) (B,V) = (binaryForm p n A B,binaryForm p n U V) := by
  ext <;> simp [binaryForm,Prod.fst_sum,Prod.snd_sum]

def leftElement (D : F[X]) (k : ℕ) : RayRing D k :=
  (1, AdjoinRoot.root D,1)

def rightElement (D : F[X]) (k : ℕ) : RayRing D k :=
  (0, 1,AdjoinRoot.root _)

theorem binary_ray (k : ℕ) (hp : p.Monic) (h : IsCoprime p D) :
    binaryForm p p.natDegree (leftElement D k) (rightElement D k) =
      embedRay D k (rayTag D k p) := by
  rw [leftElement,rightElement,embed_tag k hp h,binary_pair,binary_pair,binary_left,
    binary_right,binary_left,AdjoinRoot.aeval_eq,AdjoinRoot.aeval_eq]
  have he : aeval (0:F) p.reverse = 1 := by
    rw [← eval_map_algebraMap,Algebra.algebraMap_self,Polynomial.map_id,← coeff_zero_eq_eval_zero,coeff_zero_reverse,hp.leadingCoeff]
  rw [he]

theorem hayes_cover [Fintype F] (hD : D.Monic) (k : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J), Nonempty (Cover (hayesMap hD k) J) := by
  have := rayRing_finite hD.ne_zero k
  let _ := rayFintype hD.ne_zero k
  let b := Module.finBasis F (RayRing D k)
  let φ : RayRing D k →ₗ[F] F := (AlgHom.fst F F _).toLinearMap
  obtain ⟨v⟩ := make_model (c := hayesMap hD k) b (leftElement D k) (rightElement D k)
    (embedRay D k) (embedRay_injective D k) φ (fun _ => rfl) (fun _ hp h => binary_ray k hp h)
  exact ⟨_,_,_,realize v⟩

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F]

def rayFiber (D : F[X]) (n : ℕ) (g : RayGroup D k) :=
  (M F n).filter fun p => IsCoprime p D ∧ rayTag D k p = g

theorem degree_cancel {u v : F[X]} (hu : u ∈ M F n) (hv : v ∈ M F n) :
    (u-v).degree < ↑n := by
  by_cases hn : n = 0
  · subst n; simp only [M_zero,mem_singleton] at hu hv
    rw [hu,hv,sub_self,degree_zero]; exact WithBot.bot_lt_coe _
  have hd := (mem_M.mp hu).natDegree_sub_lt hn (mem_M.mp hv)
  by_cases hz : u-v = 0
  · rw [hz,degree_zero]; exact WithBot.bot_lt_coe _
  exact (natDegree_lt_iff_degree_lt hz).mp hd

theorem fiber_shift {b c : RayGroup D k} {u v f : F[X]}
    (hu : u ∈ rayFiber D n b) (hv : v ∈ rayFiber D n c) (hf : f ∈ rayFiber D n b) :
    f + (v-u) ∈ rayFiber D n c := by
  obtain ⟨hu,hu',hu''⟩ := mem_filter.mp hu
  obtain ⟨hv,hv',hv''⟩ := mem_filter.mp hv
  obtain ⟨hf,hf',hf''⟩ := mem_filter.mp hf
  have hm := translate_M hf (degree_cancel hv hu)
  have hh := (tag_eq k (mem_M.mp hf).monic (mem_M.mp hu).monic hf' hu').mp
    (hf''.trans hu''.symm)
  have hd : D ∣ f+(v-u)-v := by
    rw [show f+(v-u)-v = f-u by ring]
    exact hh.1
  have hc := cop_congr hv' hd
  refine mem_filter.mpr ⟨hm,hc,Eq.trans ?_ hv''⟩
  rw [tag_eq k (mem_M.mp hm).monic (mem_M.mp hv).monic hc hv']
  refine ⟨hd,?_⟩
  have hr := hh.2
  unfold Polynomial.reverse at hr ⊢
  rw [(mem_M.mp hf).natDegree_eq,(mem_M.mp hu).natDegree_eq] at hr
  rw [(mem_M.mp hm).natDegree_eq,(mem_M.mp hv).natDegree_eq,reflect_add,reflect_sub,
    show reflect n f + (reflect n v - reflect n u) - reflect n v =
      reflect n f - reflect n u by ring]
  exact hr

theorem rayFiber_card (hD : D.Monic) (hn : D.natDegree+k ≤ n) (b c : RayGroup D k) :
    (rayFiber D n b).card = (rayFiber D n c).card := by
  obtain ⟨u,hu,hu',hu''⟩ := ray_surjective hD hn b
  obtain ⟨v,hv,hv',hv''⟩ := ray_surjective hD hn c
  have hm : u ∈ rayFiber D n b := mem_filter.mpr ⟨mem_M.mpr hu,hu',hu''⟩
  have hm' : v ∈ rayFiber D n c := mem_filter.mpr ⟨mem_M.mpr hv,hv',hv''⟩
  apply card_bij' (fun f _ => f+(v-u)) (fun f _ => f+(u-v))
  · exact fun _ hf => fiber_shift hm hm' hf
  · exact fun _ hf => fiber_shift hm' hm hf
  · intro f _; ring
  · intro f _; ring

theorem ray_coeff_zero [Fintype (RayGroup D k)] (hD : D.Monic)
    {W : F[X] →* ℂ} {f : RayGroup D k → ℂ}
    (hw : ∀ p : F[X], p.Monic → W p = if IsCoprime p D then f (rayTag D k p) else 0)
    (h0 : ∑ g, f g = 0) (hn : D.natDegree+k ≤ n) :
    lCoeff W n = 0 := by
  have h : lCoeff W n = ∑ p ∈ M F n with IsCoprime p D, f (rayTag D k p) := by
    rw [lCoeff,sum_filter]
    exact sum_congr rfl fun p hp => hw p (mem_M.mp hp).monic
  rw [h,← sum_fiberwise_of_maps_to (t := (univ : Finset (RayGroup D k)))
    (g := rayTag D k) (fun _ _ => mem_univ _)]
  calc
    _ = ((rayFiber D n (1 : RayGroup D k)).card : ℂ) * ∑ g, f g := by
      rw [mul_sum]
      apply sum_congr rfl
      intro g _
      rw [rayFiber_card hD hn 1 g,rayFiber,filter_filter,← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2.2]
    _ = 0 := by rw [h0,mul_zero]

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

abbrev RayDual (D : F[X]) (k : ℕ) := AddChar (Additive (RayGroup D k)) ℂ

def rayWeight (χ : RayDual D k) : F[X] →* ℂ where
  toFun f := if f ≠ 0 ∧ IsCoprime f D then χ (Additive.ofMul (rayTag D k (normalize f)))
    else 0
  map_one' := by
    rw [ite_eq_left ⟨one_ne_zero,isCoprime_one_left⟩,normalize_one,ray_one]
    exact χ.map_zero_eq_one
  map_mul' := by
    intro f g
    simp only [mul_ne_zero_iff,IsCoprime.mul_left_iff,normalize_mul]
    by_cases hf : f ≠ 0 ∧ IsCoprime f D
    · by_cases hg : g ≠ 0 ∧ IsCoprime g D
      · have hc : IsCoprime (normalize f) D :=
          hf.2.of_isCoprime_of_dvd_left (normalize_associated f).dvd
        have hd : IsCoprime (normalize g) D :=
          hg.2.of_isCoprime_of_dvd_left (normalize_associated g).dvd
        rw [ite_eq_left hf,ite_eq_left hg,ite_eq_left ⟨⟨hf.1,hg.1⟩,hf.2,hg.2⟩,
          ray_mul k (monic_normalize hf.1) (monic_normalize hg.1) hc hd]
        exact χ.map_add_eq_mul _ _
      · rw [ite_eq_right hg,mul_zero,ite_eq_right (by tauto)]
    · rw [ite_eq_right hf,zero_mul,ite_eq_right (by tauto)]

theorem rayWeight_monic (χ : RayDual D k) (p : F[X]) (hp : p.Monic) :
    rayWeight χ p = if IsCoprime p D then χ (Additive.ofMul (rayTag D k p)) else 0 := by
  simp [rayWeight,hp.ne_zero,hp.normalize_eq_self]

variable [Fintype F] [Fintype (RayGroup D k)]

theorem ray_estimates (hD : D.Monic) {χ : RayDual D k} (hχ : χ ≠ 1) (hn : 0 < n) :
    ‖logSum (rayWeight χ) n‖ ≤ ((D.natDegree+k : ℕ) : ℝ) * Real.sqrt (q F) ^ n ∧
    ‖muSum (rayWeight χ) n‖ ≤ (2:ℝ) ^ (D.natDegree+k+n) * Real.sqrt (q F) ^ n := by
  let w := fun g : RayGroup D k => χ (Additive.ofMul g)
  have hz : ∑ g, w g = 0 := (Equiv.sum_comp Additive.ofMul χ).trans
    (AddChar.sum_eq_zero_of_ne_one hχ)
  have hd : 2 ≤ Fintype.card (RayGroup D k) := by
    have hi : Nontrivial (RayDual D k) := ⟨χ,1,hχ⟩
    have he : 1 < Fintype.card (RayDual D k) := Fintype.one_lt_card
    change 1 < Fintype.card (AddChar (Additive (RayGroup D k)) ℂ) at he
    rw [AddChar.card_eq,Fintype.card_congr Additive.ofMul.symm] at he
    exact he
  obtain ⟨J,hJ,hj,⟨u⟩⟩ := hayes_cover hD k
  exact class_estimate u hd (rayWeight_monic χ) hz
    (fun g => (AddChar.norm_apply χ (Additive.ofMul g)).le)
    (fun _ hu => ray_coeff_zero hD (rayWeight_monic χ) hz hu) hn

end
end GFGStep

end
end

/- AdditiveMu -/
section
section
open Finset
open scoped Classical

namespace GFG
noncomputable section
variable {I G : Type} [AddCommGroup G] [Fintype G]

def charSum (s : Finset I) (u : I → G) (W : I → ℂ) (χ : AddChar G ℂ) :=
  ∑ i ∈ s, W i * χ (u i)

theorem spectrum_inv (s : Finset I) (u : I → G) (W : I → ℂ) (x : G) :
    ∑ χ : AddChar G ℂ, charSum s u W χ * χ (-x) =
      (Fintype.card G : ℂ) * ∑ i ∈ s with u i = x, W i := by
  unfold charSum
  simp only [sum_mul,mul_assoc,← AddChar.map_add_eq_mul,← sub_eq_add_neg]
  rw [sum_comm,sum_filter,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,AddChar.sum_apply_eq_ite,sub_eq_zero]
  split <;> ring

theorem spectrum_sq (s : Finset I) (u : I → G) (W : I → ℂ)
    (hu : Set.InjOn u ↑s) :
    (∑ χ : AddChar G ℂ, ‖charSum s u W χ‖ ^ 2) =
      (Fintype.card G : ℝ) * ∑ i ∈ s, ‖W i‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,complex_sq,Complex.ofReal_mul,Complex.ofReal_natCast]
  have h (χ : AddChar G ℂ) : star (charSum s u W χ) = ∑ i ∈ s, χ (-(u i)) * star (W i) := by
    unfold charSum
    simp only [star_sum,star_mul,AddChar.map_neg_eq_conj]
    rfl
  simp_rw [h,mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← sum_mul,spectrum_inv]
  have hfi : s.filter (fun j => u j = u i) = {i} := by
    ext j
    rw [mem_filter,mem_singleton]
    exact ⟨fun h => hu h.1 hi h.2,by rintro rfl; exact ⟨hi,rfl⟩⟩
  rw [hfi,sum_singleton]

end
end GFG

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F]

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {Y R : F[X]} {A : F[X] → ℂ}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F]

theorem phase_norm (ψ : AddChar F[X] ℂ) (f : F[X]) : ‖ψ f‖ = 1 := by
  let ι := (AddMonoidHom.mulLeft f).comp (C : F →+* F[X]).toAddMonoidHom
  have h := AddChar.norm_apply (ψ.compAddMonoidHom ι) 1
  have hi : ι 1 = f := by change f * C (1:F) = f; simp
  rwa [AddChar.compAddMonoidHom_apply,hi] at h

end
end GFGStep

end
end

/- Squares -/
section
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical

namespace GFG

variable {F : Type} [Field F] {c Q h g a u v w p : F[X]} {k l : ℕ}

theorem cop_by_factors (hq : Q ≠ 0)
    (h : ∀ p ∈ (normalizedFactors Q).toFinset, ¬ p ∣ a) : IsCoprime Q a := by
  refine isCoprime_of_dvd _ _ (fun e => hq e.1) ?_
  intro z hn hz hd he
  obtain ⟨p,hp⟩ := Multiset.exists_mem_of_ne_zero
    (mt (normalizedFactors_eq_zero_iff hz).mp hn)
  obtain ⟨hi,hm,hz'⟩ := (Polynomial.mem_normalizedFactors_iff hz).mp hp
  exact h p (Multiset.mem_toFinset.mpr
    ((Polynomial.mem_normalizedFactors_iff hq).mpr ⟨hi,hm,hz'.trans hd⟩)) (hz'.trans he)

variable [Fintype F] {j : ℕ}

theorem odd_char (ho : Odd (Fintype.card F)) : ringChar F ≠ 2 := by
  intro he
  have h := FiniteField.even_card_of_char_two he
  rw [Nat.odd_iff.mp ho] at h
  contradiction

end GFG
end

/- AdditiveTail -/
section
section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}

open UniqueFactorizationMonoid

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFG
noncomputable section
variable {I G : Type} [AddCommGroup G] [Fintype G]

end
end GFG

open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}

variable [Fintype (RayGroup D k)]

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}

variable {N : F[X]}

def seriesCut (h : ℕ) (N : F[X]) :=
  ∑ j ∈ range (h+1), (j:ℝ) * mainSlice N j

theorem euler_initial {r : ℝ} (hr : 1 ≤ r) (hl : n ≤ 6*h+11) :
    r ^ n ≤ (Real.sqrt r) ^ h * r ^ (11 * ((n:ℝ)+1) / 12) := by
  have hp : 0 < r := by linarith
  have hh : (n : ℝ) ≤ 6 * h + 11 := by exact_mod_cast hl
  rw [← Real.rpow_natCast,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)

set_option maxRecDepth 4096 in
theorem euler_adapted (hr : Huge (q F)) (hl : n ≤ 6*h + 11) (hh : h ≤ n) (hN : IsMonicOfDegree N (n+1)) :
    |q F ^ n * (seriesCut h N + S N)| ≤ (3*Real.exp 8) * target (q F) n := by
  have h128 := large_field hr
  have h1 : 1 ≤ q F := le_trans (by norm_num) h128
  have hp : 0 < q F := zero_lt_one.trans_le h1
  have ht : |seriesCut h N + S N| * Real.sqrt (q F) ^ h ≤
      (2 * (h:ℝ) + 1) * Real.exp (↑(n+1 : ℕ) + 8) := by
    rw [seriesCut,prod_eq h128]
    simp_rw [slice_eq]
    simpa only [hN.natDegree_eq,GFGSeries.q,q] using GFGSeries.error h128 N hN.monic.ne_zero h
  have hc : (h:ℝ) ≤ n := by exact_mod_cast hh
  have hc' : 2 * (h:ℝ) + 1 ≤ 3 * ((n:ℝ)+1) := by linarith
  let a := q F ^ (11 * ((n:ℝ)+1) / 12)
  have ha : 0 ≤ a := by unfold a; positivity
  rw [abs_mul,abs_of_pos (pow_pos hp n),mul_comm]
  calc
    _ ≤ |seriesCut h N + S N| * (Real.sqrt (q F) ^ h * a) :=
      mul_le_mul_of_nonneg_left (euler_initial h1 hl) (abs_nonneg _)
    _ ≤ (3 * ((n:ℝ)+1) * (Real.exp 8 * 10 ^ (6*(n+1)))) * a := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (ht.trans (mul_le_mul hc' (exp_size _) (Real.exp_pos _).le (by positivity))) ha
    _ = (3 * Real.exp 8) * (((n:ℝ)+1)^1 * scale (q F) n) := by unfold a scale; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (scale_le hr n 1 (by decide)) (by positivity)

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}

variable {N : F[X]} {d : ℕ}

def deltaG (n : ℕ) (N : F[X]) := original n N - q F ^ n * S N

def HasUniformBound (F : Type) [Field F] [Fintype F] (U : ℕ → F[X] → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ N ∈ M F (n+1),
    |U n N| ≤ C * target (q F) n

end
end GFGStep

end
end

/- RestrictedClasses -/
section
section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}

variable {b : ℕ}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}

variable {N : F[X]}

def common (D N : F[X]) := normalize (GCDMonoid.gcd D N)

omit [Fintype F] in
theorem common_facts (hD : D.Monic) (N : F[X]) :
    (common D N).Monic ∧ common D N ∣ D ∧ common D N ∣ N ∧
      ∀ z, z ∣ D → z ∣ N → z ∣ common D N := by
  unfold common
  exact ⟨monic_normalize (ne_zero_of_dvd_ne_zero hD.ne_zero (gcd_dvd_left ..)),
    normalize_dvd_iff.mpr (gcd_dvd_left ..),normalize_dvd_iff.mpr (gcd_dvd_right ..),
    fun _ hu hv => dvd_normalize_iff.mpr (dvd_gcd hu hv)⟩

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}

theorem phi_lower (hc : c.Monic) (hsq : Squarefree c) :
    q F ^ c.natDegree ≤ 2^c.natDegree * GFGSeries.phi c := by
  obtain ⟨s,hs,rfl⟩ := GFGSeries.represent hc hsq
  rw [GFGSeries.phi_prod hs,hs.deg,← prod_pow_eq_pow_sum,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  have hq : 2 ≤ q F := by unfold q;exact_mod_cast Fintype.one_lt_card
  have hq1 : 1 ≤ q F := by linarith
  apply prod_le_prod₀
  · intro p _;exact pow_nonneg (by linarith) _
  intro p hp
  have h1 : 2 ≤ q F ^ p.natDegree := by
    refine hq.trans ?_
    exact le_self_pow₀ hq1 (hs p hp).pos.ne'
  have h2 : (2:ℝ) ≤ 2^p.natDegree := le_self_pow₀ (by norm_num) (hs p hp).pos.ne'
  change q F ^ p.natDegree ≤ _ * (q F ^ p.natDegree - 1)
  nlinarith

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}

open UniqueFactorizationMonoid

variable {N : F[X]} {d : ℕ}

omit [Fintype F] in
theorem number_factors (hN : IsMonicOfDegree N d) :
    (normalizedFactors N).card ≤ d := by
  have h (p : F[X]) (hp : p ∈ normalizedFactors N) := (support_valid hN.monic _ (Multiset.mem_toFinset.mpr hp))
  have ht := Multiset.sum_map_le_sum_map (s := normalizedFactors N) (fun _ => 1) natDegree
    (fun p hp => (h p hp).pos)
  rw [← natDegree_multiset_prod_of_monic _ (fun p hp => (h p hp).1),
    prod_normalizedFactors_eq hN.ne_zero,hN.monic.normalize_eq_self,hN.natDegree_eq] at ht
  simpa using ht

theorem divisor_number (hN : IsMonicOfDegree N d) :
    (monDiv d N).card ≤ 2 ^ d := by
  let S := (normalizedFactors N).powerset
  have hs : (monDiv d N).card ≤ S.toFinset.card := by
    apply card_le_card_of_injOn normalizedFactors
    · intro f hf
      obtain ⟨hm,hd⟩ := (mem_monDiv hN).mp hf
      exact Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr
        ((dvd_iff_normalizedFactors_le_normalizedFactors hm.ne_zero hN.ne_zero).mp hd))
    · intro f hf g hg he
      have hf' := ((mem_monDiv hN).mp hf).1
      have hg' := ((mem_monDiv hN).mp hg).1
      have hl := congrArg Multiset.prod he
      rwa [prod_normalizedFactors_eq hf'.ne_zero,prod_normalizedFactors_eq hg'.ne_zero,
        hf'.normalize_eq_self,hg'.normalize_eq_self] at hl
  refine hs.trans ((Multiset.toFinset_card_le _).trans ?_)
  unfold S
  rw [Multiset.card_powerset]
  exact Nat.pow_le_pow_right (by decide) (number_factors hN)

theorem divisor_mass (hc : c.Monic) (j : ℕ) :
    (∑ f ∈ M F j with c ∣ f, q F ^ c.natDegree) ≤ q F ^ j := by
  by_cases hj : c.natDegree ≤ j
  · rw [factor_sum hj (show IsMonicOfDegree c c.natDegree from ⟨rfl,hc⟩),sum_const,
      nsmul_eq_mul,card_M,Nat.cast_pow]
    unfold q
    rw [← pow_add,Nat.sub_add_cancel hj]
  · have hq : 0 < q F := by unfold q;positivity
    rw [sum_eq_zero]
    · positivity
    intro f hf
    obtain ⟨hf,hd⟩ := mem_filter.mp hf
    exact (hj ((natDegree_le_of_dvd hd (mem_M.mp hf).ne_zero).trans_eq
      (mem_M.mp hf).natDegree_eq)).elim

end
end GFGStep

end
end

/- DoubleTruncation -/
section
section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}

variable {N : F[X]} {d : ℕ}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}

variable {N : F[X]}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}

variable {N : F[X]}

theorem has_bound_of_diff {U V : ℕ → F[X] → ℝ} {A : ℝ} (ha : 0 ≤ A)
    (he : ∀ n : ℕ, 2 ≤ n → ∀ N ∈ M F (n+1), |U n N - V n N| ≤ A * target (q F) n)
    (hv : HasUniformBound F V) : HasUniformBound F U := by
  obtain ⟨C,hc,hv⟩ := hv
  refine ⟨A+C,by positivity,?_⟩
  intro n hn N hN
  rw [add_mul]
  exact (le_of_eq (by rw [sub_add_cancel])).trans
    ((abs_add_le ..).trans (add_le_add (he n hn N hN) (hv n hn N hN)))

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

def sliceMu (i : ℕ) (f : F[X]) := ∑ c ∈ M F i with c ∣ f, mu c

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

end
end GFGStep

end
end

/- ClassPairs -/
section
section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

def primesOf (D : F[X]) := (normalizedFactors D).toFinset

omit [Fintype F] in
theorem in_primes (hD : D.Monic) : p ∈ primesOf D ↔ GFGSeries.Good p ∧ p ∣ D := by
  rw [primesOf,Multiset.mem_toFinset,Polynomial.mem_normalizedFactors_iff hD.ne_zero]
  unfold GFGSeries.Good
  tauto

omit [Fintype F] in
theorem radical_dvd (hD : D.Monic) : prodP (primesOf D) ∣ D :=
  (support_valid hD).dvd.mpr (fun _ hp => ((in_primes hD).mp hp).2)

omit [Fintype F] in
theorem radical_cop (hD : D.Monic) (a : F[X]) :
    IsCoprime a (prodP (primesOf D)) ↔ IsCoprime a D := by
  refine ⟨fun hc => ?_,fun hc => hc.of_isCoprime_of_dvd_right (radical_dvd hD)⟩
  apply IsCoprime.symm
  apply cop_by_factors hD.ne_zero
  intro p hp
  have he := (IsCoprime.prod_right_iff.mp hc p hp).symm
  exact (support_valid hD p hp).2.coprime_iff_not_dvd.mp he

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

end
end GFGStep

end
end

/- SignTrace -/
section
open Finset Polynomial
open scoped Classical BigOperators Topology

namespace GFGStep
noncomputable section
open GFG TgfqtShortProof Filter Dwork
open UniqueFactorizationMonoid
open GFGSeries (Valid prodP)
variable {F K E : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Field E] [Fintype E]
variable {D f g N c z B Q P a b : F[X]} {j k l m n r t d s p A : ℕ}
variable {J I H : Type}

def muZ (f : F[X]) : ℤ := if Squarefree f then (-1)^((normalizedFactors f).card) else 0

omit [Fintype F] in
theorem muZ_cast (f : F[X]) : (muZ f : ℝ) = mu f := by
  simp [muZ,mu]

theorem distinct_support [DecidableEq F] (hf : f.Monic) : distinct f = primesOf f := by
  ext P
  rw [mem_distinct hf,in_primes hf]
  exact and_assoc.symm

omit [Fintype F] in
theorem primes_prod_eq (hf : f.Monic) (hs : Squarefree f) : prodP (primesOf f) = f := by
  obtain ⟨S,hS,h⟩ := GFGSeries.represent hf hs
  have he : primesOf f = S := by
    ext P
    rw [in_primes hf,← h]
    exact ⟨fun h => (hS.mem h.1).mp h.2,fun hp => ⟨hS _ hp,(hS.mem (hS _ hp)).mpr hp⟩⟩
  rw [he,h]

theorem distinct_eq_degree [DecidableEq F] (hf : f.Monic) :
    (∑ P ∈ distinct f, P.natDegree) = f.natDegree ↔ Squarefree f := by
  have hv : Valid (primesOf f) := support_valid hf
  rw [distinct_support hf,← hv.deg]
  refine ⟨fun hd => ?_,fun h => by rw [primes_prod_eq hf h]⟩
  exact (eq_of_monic_of_dvd_of_natDegree_le hv.mon hf (radical_dvd hf) hd.ge).symm ▸ hv.sq

omit [Fintype F] in
theorem primes_card (hf : f.Monic) (hs : Squarefree f) :
    (primesOf f).card = (normalizedFactors f).card := by
  rw [primesOf,Multiset.toFinset_card_of_nodup ((squarefree_iff_nodup_normalizedFactors hf.ne_zero).mp hs)]

theorem top_orbit [DecidableEq F] (hf : f.Monic) :
    (∏ P ∈ distinct f, (1-X^P.natDegree : ℤ[X])).coeff f.natDegree = muZ f := by
  let g := fun P : F[X] => (X^P.natDegree - Polynomial.C (1:ℤ))
  have hmon : ∀ P ∈ distinct f, (g P).Monic := by
    intro P hp
    obtain ⟨hm,hi,_⟩ := (mem_distinct hf).mp hp
    exact monic_X_pow_sub_C 1 (Nat.ne_of_gt (irred_degree_pos hm hi))
  have he : (∏ P ∈ distinct f, (1-X^P.natDegree : ℤ[X])) =
      Polynomial.C ((-1:ℤ)^(distinct f).card) * ∏ P ∈ distinct f, g P := by
    rw [map_pow,← prod_const,← prod_mul_distrib]
    exact prod_congr rfl (fun _ _ => by simp [g])
  rw [he,coeff_C_mul]
  have hd := natDegree_prod_of_monic (distinct f) g hmon
  simp only [g,natDegree_X_pow_sub_C] at hd
  by_cases hs : Squarefree f
  · have hdeg : (∏ P ∈ distinct f, g P).natDegree = f.natDegree :=
      hd.trans ((distinct_eq_degree hf).mpr hs)
    have hc : (∏ P ∈ distinct f,g P).coeff f.natDegree = 1 :=
      hdeg ▸ (monic_prod_of_monic _ _ hmon).coeff_natDegree
    rw [hc,mul_one,muZ,ite_eq_left hs,distinct_support hf,primes_card hf hs]
  · have hdeg : (∏ P ∈ distinct f,g P).natDegree < f.natDegree :=
      hd.trans_lt (lt_of_le_of_ne (distinct_deg hf) (mt (distinct_eq_degree hf).mp hs))
    rw [coeff_eq_zero_of_natDegree_lt hdeg,mul_zero,muZ,ite_eq_right hs]

theorem top_mobius [DecidableEq F] (hf : f.Monic) (hp : P ∈ distinct f) :
    (lambdaPoly f P).coeff (f.natDegree-1) = -muZ f := by
  have hn := lambdaPoly_degree hf hp
  have hx : (∏ Q ∈ distinct f, (1-X^Q.natDegree : ℤ[X])) = (1-X) * lambdaPoly f P := by
    rw [← Finset.mul_prod_erase _ _ hp,lambdaPoly,← mul_assoc,mul_comm (1-X),
      geom_sum_mul_neg]
  have h := top_orbit hf
  rw [hx,sub_mul,one_mul,coeff_sub,coeff_eq_zero_of_natDegree_lt hn,zero_sub] at h
  have he : f.natDegree - 1 + 1 = f.natDegree := by omega
  have hy := coeff_X_mul (lambdaPoly f P) (f.natDegree-1)
  rw [he] at hy
  rw [hy] at h
  exact neg_eq_iff_eq_neg.mp h

theorem top_pair [DecidableEq F] (hf : f.Monic) (hg : g.Monic)
    (ha : a ∈ distinct f) (hb : b ∈ distinct g) :
    (lambdaPoly f a * lambdaPoly g b).coeff (f.natDegree+g.natDegree-2) = muZ f * muZ g := by
  have h := lambdaPoly_degree hf ha
  have h' := lambdaPoly_degree hg hb
  rw [show f.natDegree+g.natDegree-2 = f.natDegree-1+(g.natDegree-1) by omega,
    coeff_mul_add_eq_of_natDegree_le (Nat.le_sub_one_of_lt h) (Nat.le_sub_one_of_lt h'),
    top_mobius hf ha, top_mobius hg hb, neg_mul_neg]

variable [Fact p.Prime]

theorem top_series [DecidableEq F] (p : ℕ) [Fact p.Prime] (hf : f.Monic) (hg : g.Monic)
    (ha : a ∈ distinct f) (hb : b ∈ distinct g) :
    PowerSeries.coeff (f.natDegree+g.natDegree-2)
      (localSeries p f a * localSeries p g b) = ((muZ f * muZ g:ℤ):ℂ_[p]) := by
  rw [localSeries,localSeries,← map_mul,← Polynomial.coe_mul,PowerSeries.coeff_map,
    Polynomial.coeff_coe,top_pair hf hg ha hb]
  rfl

variable [Fintype J]

theorem single_coeff_cap [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]
    [NeZero d] (U : Frame p d J I) (V : Frame p d J H) (hk : k ≤ n) :
    realCap (fun s => ∑ x : J → FExt p d s,
      PowerSeries.coeff k (rootSeries (U.period s x) (V.period s x)))
      (((p:ℝ)^(7*(n:ℝ)/12))^d)
        (((k:ℝ)+1) * Frame.allowance J n (U.bound * V.bound)) := by
  let a := Frame.allowance J n (U.bound * V.bound)
  let t := fun i s => (-1:ℂ_[p])^i * paramTrace (U.twin V i (k-i)) s
  have hw (i) (hi : i ∈ range (k+1)) : realCap (t i) (((p:ℝ)^(7*(n:ℝ)/12))^d) a := by
    exact (U.twin_cap V (a:=i) (b:=k-i) (by have := mem_range.mp hi; omega)).sign i
  have hh := realCap.sum _ t (fun _ => a) (Frame.radius_one _ _ _) hw
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hh
  refine hh.congr ?_
  intro s hs
  simp only [rootSeries_coeff,t,Frame.twin_eval _ _ _ _ _ hs,mul_sum]
  rw [Finset.sum_comm]

theorem compatible_trace [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]
    [i : DecidableEq (I ⊕ H)] (U : Frame p d J I) (V : Frame p d J H)
    (hs : 1 ≤ s) (hd : 1 ≤ d) (x : J → FExt p d s) (l : ℕ) :
    (((U.plus V).period s x)^l).trace =
      ((U.period s x)^l).trace + ((V.period s x)^l).trace := by
  let j : DecidableEq (I ⊕ H) := fun a b => instDecidableEqSum a b
  have hi : i = j := Subsingleton.elim _ _
  subst i
  exact U.plus_trace V hs hd x l

def pairSeries (U : LocalSystem p d J j) (V : LocalSystem p d J k)
    (x : J → FExt p d s) : PS ℂ_[p] :=
  rootSeries ((U.positive.plus V.positive).period s x)
    ((U.negative.plus V.negative).period s x)

theorem pairSeries_good (hd : 1 ≤ d) (hs : 1 ≤ s)
    (U : LocalSystem p d J j) (V : LocalSystem p d J k)
    (Y : Family p d J j) (Z : Family p d J k)
    (hU : ∀ b z x, Y.step r b z x = (freeze (U.B b) z).value x)
    (hV : ∀ b z x, Z.step r b z x = (freeze (V.B b) z).value x)
    (t : J → FExt p d s) :
    IsZeta (fun i => (1 - Y.approx r t i) + (1 - Z.approx r t i))
      (pairSeries U V t) := by
  apply (rootSeries_zeta _ _).alter
  intro i hi
  rw [U.mask_formula hd hs hi Y hU,V.mask_formula hd hs hi Z hV]
  rw [four_signs (fun A => U.maskResult A t i),four_signs (fun A => V.maskResult A t i)]
  rw [compatible_trace U.negative V.negative hs hd, compatible_trace U.positive V.positive hs hd]
  simp only [LocalSystem.positive,LocalSystem.negative,Frame.plus_trace _ _ hs hd,
    Frame.fixed_trace,LocalSystem.maskResult]
  ring

def traceCost (L n : ℕ) : ℝ :=
  ((n:ℝ)+1) * (2 * 2^L * (16:ℝ)^(7*(n:ℝ)/12) * (4^n*(4096 * 2^n)))

theorem pairSeries_cap [NeZero d] (U : LocalSystem p d J j) (V : LocalSystem p d J k)
    (h : j+k ≤ n) (hl : l ≤ n) :
    realCap (fun s => ∑ t : J → FExt p d s,
      PowerSeries.coeff l (pairSeries U V t))
      (((p:ℝ)^(7*(n:ℝ)/12))^d) (traceCost (Fintype.card J) n) := by
  refine (single_coeff_cap (U.positive.plus V.positive) (U.negative.plus V.negative) hl).mono ?_
  have h1 := U.positive.bound_pos
  have h2 := U.negative.bound_pos
  have h3 := V.positive.bound_pos
  have h4 := V.negative.bound_pos
  rw [Frame.plus_bound,Frame.plus_bound,mul_mul_mul_comm]
  have hb : U.positive.bound * U.negative.bound * (V.positive.bound * V.negative.bound) ≤
      4096 * 2^n := by
    apply (mul_le_mul U.estimate V.estimate (by positivity) (by positivity)).trans
    rw [mul_mul_mul_comm,← pow_add]
    exact mul_le_mul (by norm_num) (pow_le_pow_right₀ (by norm_num) h) (by positivity) (by norm_num)
  unfold traceCost Frame.allowance
  gcongr

def pairZ (f g : ∀ s : ℕ, (J → FExt p d s) → (FExt p d s)[X]) (s : ℕ) : ℤ :=
  ∑ t : J → FExt p d s, muZ (f s t) * muZ (g s t)

theorem pairSeries_limit (hd : 1 ≤ d) (hs : 1 ≤ s)
    (Y : Family p d J j) (Z : Family p d J k)
    (U : ℕ → LocalSystem p d J j) (V : ℕ → LocalSystem p d J k)
    (hU : ∀ r b z x, Y.step r b z x = (freeze ((U r).B b) z).value x)
    (hV : ∀ r b z x, Z.step r b z x = (freeze ((V r).B b) z).value x)
    (t : J → FExt p d s) (f g : (FExt p d s)[X])
    (hf : f.Monic) (hg : g.Monic) (h₁ : 1 ≤ f.natDegree) (h₂ : 1 ≤ g.natDegree)
    (hY : Y.realizes hd hs t f) (hZ : Z.realizes hd hs t g) :
    Tendsto (fun r => PowerSeries.coeff (f.natDegree+g.natDegree-2) (pairSeries (U r) (V r) t))
      atTop (𝓝 ((muZ f * muZ g : ℤ):ℂ_[p])) := by
  obtain ⟨a,ha⟩ := distinct_ne hf h₁
  obtain ⟨b,hb⟩ := distinct_ne hg h₂
  rw [← top_series p hf hg ha hb]
  exact zeta_limit (fun r => pairSeries_good hd hs (U r) (V r) Y Z (hU r) (hV r) t)
    ((localSeries_zeta p hf ha).mul (localSeries_zeta p hg hb))
    (fun _ hi => (tendsto_const_nhds.sub (Y.approx_limit hY hf hi)).add
      (tendsto_const_nhds.sub (Z.approx_limit hZ hg hi))) _

def FamilyMonic [NeZero d] (Y : Family p d J j)
    (f : ∀ s : ℕ, (J → FExt p d s) → (FExt p d s)[X]) : Prop :=
  1 ≤ j ∧ ∀ s (hs : 1 ≤ s) t,
    (f s t).Monic ∧ (f s t).natDegree = j ∧ Y.realizes (NeZero.pos d) hs t (f s t)

theorem pairZ_cap [NeZero d]
    {Y : Family p d J j} {Z : Family p d J k}
    {f g : ∀ s : ℕ, (J → FExt p d s) → (FExt p d s)[X]}
    (hY : FamilyMonic Y f) (hZ : FamilyMonic Z g) (hjk : j+k ≤ n) :
    capped (fun s => (pairZ f g s:ℂ_[p])) (((p:ℝ)^(7*(n:ℝ)/12))^d)
      ((((p:ℝ)^(7*(n:ℝ)/12))^d)^⌊traceCost (Fintype.card J) n⌋₊) := by
  choose U hU using Y.system
  choose V hV using Z.system
  apply realCap.limit (Frame.radius_one p n d)
    (fun i => pairSeries_cap (U i) (V i) hjk (show j+k-2 ≤ n by omega))
  intro s hs
  unfold pairZ
  rw [Int.cast_sum]
  refine tendsto_finsetSum _ fun t _ => ?_
  obtain ⟨hf,he,hf'⟩ := hY.2 s hs t
  obtain ⟨hg,hi,hg'⟩ := hZ.2 s hs t
  have ht := pairSeries_limit (NeZero.pos d) hs Y Z U V hU hV t _ _ hf hg
    (he.symm ▸ hY.1) (hi.symm ▸ hZ.1) hf' hg'
  rwa [he,hi] at ht

def sqCover {R : Type} [CommRing R] (P : MvPolynomial J R) :
    Unit → MvPolynomial (Option J) R := fun _ =>
  MvPolynomial.X none ^ 2 - MvPolynomial.rename some P

omit [Fintype F] in
theorem sqCover_count [DecidableEq K] (ι : F →+* K) (P : MvPolynomial J F) (hK : ringChar K ≠ 2) :
    (Nat.card (solutionSet ι (sqCover P)) : ℤ) =
      (∑ t : J → K, quadraticChar K (MvPolynomial.eval₂Hom ι t P)) +
        (Fintype.card (J → K):ℤ) := by
  let e : (Option J → K) ≃ K × (J → K) := Equiv.piOptionEquivProd
  let f := fun z : K × (J → K) =>
    if z.1^2 = MvPolynomial.eval₂Hom ι z.2 P then (1:ℤ) else 0
  unfold solutionSet
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← Finset.sum_boole]
  have he (x : Option J → K) :
      (if (∀ i : Unit, MvPolynomial.eval₂Hom ι x (sqCover P i) = 0) then (1:ℤ) else 0)
        = f (e x) := by
    simp [f,e,sqCover,MvPolynomial.eval₂_rename,sub_eq_zero,Function.comp_def]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  rw [Fintype.sum_equiv e _ _ he,Fintype.sum_prod_type,Finset.sum_comm]
  have hcard (t : J → K) : (∑ x : K, f (x,t)) = quadraticChar K (MvPolynomial.eval₂Hom ι t P) + 1 := by
    rw [← quadraticChar_card_sqrts hK]
    simp only [f,Finset.sum_boole]
    congr 2
    ext x
    simp only [Finset.mem_filter,mem_univ,true_and, Set.mem_toFinset,Set.mem_ofPred_eq]
  simp only [hcard,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem quad_integral (hd : 1 ≤ d) (ho : p ≠ 2) (P : MvPolynomial J (FExt p d 1)) :
    IntegralTrace (fun s => ∑ t : J → FExt p d s,
      quadraticChar (FExt p d s) (MvPolynomial.eval₂Hom (fqSubfieldIncl p d s) t P)) := by
  let W : Unit → MvPolynomial J (FExt p d 1) := fun _ => 0
  have h1 : IntegralTrace (geoCount (sqCover P)) := integral_zeta (geo_orbits _ hd)
  have h2 : IntegralTrace (geoCount W) := integral_zeta (geo_orbits _ hd)
  refine (h1.sub h2).congr (fun s _ => ?_)
  have hc : ringChar (FExt p d s) ≠ 2 := by rw [ringChar.eq _ p]; exact ho
  have hw : geoCount W s = (Fintype.card (J → FExt p d s):ℤ) := by
    unfold geoCount solutionSet
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp [W]
  rw [hw,geoCount,sqCover_count _ _ hc,add_sub_cancel_right]

def deltaPoly {R : Type} [CommRing R] (j : ℕ) (f : R[X]) : R :=
  (-1)^j.choose 2 * f.resultant (derivative f) j (j-1)

omit [Fintype K] in
theorem deltaPoly_map {R : Type} [CommRing R] (ι : R →+* K) (f : R[X])
    (hf : (f.map ι).Monic) (hd : (f.map ι).natDegree = j) :
    ι (deltaPoly j f) = delta (f.map ι) := by
  rw [deltaPoly,map_mul,map_pow,map_neg,map_one,← resultant_map_map,
    ← derivative_map,← hd,res_pad hf (natDegree_derivative_le _)]
  rfl

theorem muZ_delta (hc : ringChar F ≠ 2) (hf : f.Monic) (hg : g.Monic) :
    muZ f * muZ g = (-1:ℤ)^(f.natDegree + g.natDegree) *
      quadraticChar F (delta f * delta g) := by
  apply Int.cast_injective (α:=ℝ)
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,muZ_cast]
  rw [pellet hc hf,pellet hc hg,map_mul,Int.cast_mul,pow_add]
  unfold quad
  ring

theorem muZ_delta_any [i : DecidableEq F] (hc : ringChar F ≠ 2) (hf : f.Monic) (hg : g.Monic) :
    muZ f * muZ g = (-1:ℤ)^(f.natDegree + g.natDegree) *
      quadraticChar F (delta f * delta g) := by
  have hi : i = Classical.typeDecidableEq F := Subsingleton.elim _ _
  subst i
  exact muZ_delta hc hf hg

def DefinedFamily (f : ∀ s : ℕ, (J → FExt p d s) → (FExt p d s)[X]) : Prop :=
  ∃ Y : Polynomial (MvPolynomial J (FExt p d 1)), ∀ s, 1 ≤ s → ∀ t,
    Y.map (MvPolynomial.eval₂Hom (fqSubfieldIncl p d s) t) = f s t

theorem pairZ_integral [NeZero d] (ho : p ≠ 2)
    {f g : ∀ s : ℕ, (J → FExt p d s) → (FExt p d s)[X]}
    (hf : DefinedFamily f) (hg : DefinedFamily g)
    (hf' : ∀ s, 1 ≤ s → ∀ t, IsMonicOfDegree (f s t) j)
    (hg' : ∀ s, 1 ≤ s → ∀ t, IsMonicOfDegree (g s t) k) :
    IntegralTrace (pairZ f g) := by
  obtain ⟨Y,hY⟩ := hf
  obtain ⟨Z,hZ⟩ := hg
  let W := deltaPoly j Y * deltaPoly k Z
  have hh := quad_integral (NeZero.pos d) ho W
  let R := fun s => ∑ t : J → FExt p d s,
    quadraticChar (FExt p d s) (MvPolynomial.eval₂Hom (fqSubfieldIncl p d s) t W)
  have hR : IntegralTrace (fun i => (-1:ℤ)^(j+k) * R i) := by
    rcases sq_eq_one_iff.mp (show ((-1:ℤ)^(j+k))^2 = 1 by
      rw [← pow_mul,Nat.mul_comm,pow_mul,neg_one_sq,one_pow]) with h|h
    · simp only [h,one_mul]; exact hh
    · simp only [h,neg_one_mul]; exact hh.neg
  refine hR.congr (fun s hs => ?_)
  unfold R pairZ W
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have he := hf' s hs t
  have he' := hg' s hs t
  have h1 := hY s hs t
  have h2 := hZ s hs t
  have hc : ringChar (FExt p d s) ≠ 2 := by rw [ringChar.eq _ p]; exact ho
  rw [muZ_delta_any hc he.monic he'.monic,he.natDegree_eq,he'.natDegree_eq,
    map_mul (MvPolynomial.eval₂Hom (fqSubfieldIncl p d s) t),
    deltaPoly_map (MvPolynomial.eval₂Hom (fqSubfieldIncl p d s) t) Y (h1.symm ▸ he.monic) (h1.symm ▸ he.natDegree_eq),
    deltaPoly_map (MvPolynomial.eval₂Hom (fqSubfieldIncl p d s) t) Z (h2.symm ▸ he'.monic) (h2.symm ▸ he'.natDegree_eq),h1,h2]

theorem pairZ_real (f g : ∀ s : ℕ, (J → FExt p d s) → (FExt p d s)[X]) (s : ℕ) :
    (pairZ f g s:ℝ) = ∑ t : J → FExt p d s, mu (f s t) * mu (g s t) := by
  simp only [pairZ,Int.cast_sum,Int.cast_mul,muZ_cast]

theorem pairZ_arch [NeZero d]
    (f g : ∀ s : ℕ, (J → FExt p d s) → (FExt p d s)[X])
    (hq : (2:ℝ)^24 < (p:ℝ)^d) (hL : 2 * Fintype.card J ≤ n) (hs : 1 ≤ s) :
    |(pairZ f g s:ℝ)| ≤ ((archBase ((p:ℝ)^d)^n)^13)^s := by
  have hcard : (Fintype.card (J → FExt p d s) : ℝ) =
      (((p:ℝ)^d)^(Fintype.card J))^s := by
    rw [Fintype.card_fun,card_fqSubfield p d s (NeZero.pos d) hs,Nat.cast_pow,Nat.cast_pow,
      ← pow_mul,← pow_mul,← pow_mul]
    congr 1; ring
  have ha : 1 < archBase ((p:ℝ)^d) := lt_trans (by norm_num) (archBase_lb hq)
  have hp : 0 < (p:ℝ)^d := lt_trans (by norm_num) hq
  have he : archBase ((p:ℝ)^d) ^ 24 = (p:ℝ)^d := by
    rw [show 24 = 12*2 by decide,pow_mul,archBase_pow hp,Real.sq_sqrt hp.le]
  rw [pairZ_real]
  apply (abs_sum_card (by norm_num : (0:ℝ) ≤ 1) (show ((univ : Finset (J → FExt p d s)).card:ℝ) ≤ Fintype.card (J → FExt p d s) by simp) _).trans
  · rw [mul_one,hcard]
    apply pow_le_pow_left₀ (by positivity)
    conv_lhs => rw [← he,← pow_mul]
    rw [← pow_mul]
    exact pow_le_pow_right₀ ha.le (by omega)
  · intro t _
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mu_abs _)).trans (mu_abs _)

def signMass (L n : ℕ) : ℝ := 2 * (56 * (⌊traceCost L n⌋₊:ℝ) + 1)

theorem pairZ_mass [NeZero d] (ho : p ≠ 2)
    {Y : Family p d J j} {Z : Family p d J k}
    {f g : ∀ s : ℕ, (J → FExt p d s) → (FExt p d s)[X]}
    (hY : FamilyMonic Y f) (hZ : FamilyMonic Z g)
    (hf : DefinedFamily f) (hg : DefinedFamily g)
    (hjk : j+k ≤ n) (hL : 2*Fintype.card J ≤ n) (hq : (2:ℝ)^24 < (p:ℝ)^d) :
    expansion (fun s => (pairZ f g s:ℝ)) (signMass (Fintype.card J) n) := by
  have ht := pairZ_integral ho hf hg
    (fun s hs t => (show IsMonicOfDegree _ j from ⟨(hY.2 s hs t).2.1,(hY.2 s hs t).1⟩))
    (fun s hs t => (show IsMonicOfDegree _ k from ⟨(hZ.2 s hs t).2.1,(hZ.2 s hs t).1⟩))
  have hn : 2 ≤ n := by have := hY.1; have := hZ.1; omega
  have hs : 4 < archBase ((p:ℝ)^d)^n := by
    calc
      (4:ℝ) = 2^2 := by norm_num
      _ < archBase ((p:ℝ)^d)^2 :=
        pow_lt_pow_left₀ (archBase_lb hq) (by norm_num) (by norm_num)
      _ ≤ _ := pow_le_pow_right₀ (by linarith [archBase_lb hq]) hn
  have he : (archBase ((p:ℝ)^d)^n)^14 = ((p:ℝ)^(7*(n:ℝ)/12))^d := by
    change aptRadius _ n = _
    rw [aptRadius_eq (by positivity),← Real.rpow_natCast_mul (by positivity),
      ← Real.rpow_mul_natCast (by positivity),mul_comm (d:ℝ)]
  apply quantitative_expansion (p:=p) ht hs (fun _ hi => pairZ_arch f g hq hL hi)
  rw [he]
  exact pairZ_cap hY hZ hjk

def formAt (l : ℕ) (c Q : (FExt p d 1)[X]) (s : ℕ)
    (t : Fin l → FExt p d s) : (FExt p d s)[X] :=
  c.map (fqSubfieldIncl p d s) + Q.map (fqSubfieldIncl p d s) * polyOf l t

def FormDegree (l j : ℕ) (c Q : F[X]) : Prop :=
  1 ≤ j ∧ IsMonicOfDegree c j ∧ (Q = 0 ∨ Q.natDegree + l ≤ j)

omit [Fintype F] [Fintype K] in
theorem FormDegree.transmit (hc : FormDegree l j c Q) (ι : F →+* K) :
    FormDegree l j (c.map ι) (Q.map ι) := by
  refine ⟨hc.1,⟨by rw [natDegree_map,hc.2.1.natDegree_eq],hc.2.1.monic.map ι⟩,?_⟩
  simpa only [natDegree_map,Polynomial.map_eq_zero] using hc.2.2

omit [Fintype F] in
theorem FormDegree.stable (hc : FormDegree l j c Q) (t : Fin l → F) :
    IsMonicOfDegree (c + Q * polyOf l t) j := by
  obtain ⟨_,hc,hq⟩ := hc
  by_cases h0 : Q = 0
  · simpa [h0] using hc
  by_cases ht : polyOf l t = 0
  · simpa [ht] using hc
  have h1 : (polyOf l t).natDegree < l :=
    (natDegree_lt_iff_degree_lt ht).mpr (exists_polyOf.mp ⟨t,rfl⟩)
  have h2 : (Q * polyOf l t).degree < c.degree := by
    apply degree_lt_degree
    rw [natDegree_mul h0 ht,hc.natDegree_eq]
    exact (Nat.add_lt_add_left h1 _).trans_le (hq.resolve_left h0)
  exact ⟨(natDegree_add_eq_left_of_degree_lt h2).trans hc.natDegree_eq,
    hc.monic.add_of_left h2⟩

theorem form_defined (c Q : (FExt p d 1)[X]) (l : ℕ) : DefinedFamily (formAt l c Q) := by
  let ι : FExt p d 1 →+* MvPolynomial (Fin l) (FExt p d 1) := MvPolynomial.C
  refine ⟨c.map ι + Q.map ι * ∑ i : Fin l, Polynomial.monomial i.1 (MvPolynomial.X i),?_⟩
  intro s hs t
  have he : (MvPolynomial.eval₂Hom (fqSubfieldIncl p d s) t).comp ι = fqSubfieldIncl p d s :=
    RingHom.ext fun _ => MvPolynomial.eval₂Hom_C _ _ _
  simp only [formAt,polyOf,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map,he,
    Polynomial.map_sum,Polynomial.map_monomial,MvPolynomial.eval₂Hom_X']

def formBasis (c Q : F[X]) (u : Option (Fin l)) : F[X] :=
  match u with
  | none => c
  | some i => Q*X^i.val

omit [Fintype F] in
theorem formBasis_deg (hc : FormDegree l j c Q) (u : Option (Fin l)) :
    (formBasis c Q u).natDegree ≤ j := by
  cases u with
  | none => exact hc.2.1.natDegree_eq.le
  | some i =>
    rw [formBasis]
    rcases hc.2.2 with h|h
    · simp [h]
    · exact natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)

omit [Fintype F] [Fintype K] in
theorem formBasis_eval (ι : F →+* K) (c Q : F[X]) (t : Fin l → K) (x : K) :
    (∑ u : Option (Fin l), ((formBasis c Q u).map ι).eval x * parEval u t) =
      (c.map ι + Q.map ι * polyOf l t).eval x := by
  rw [Fintype.sum_option]
  simp only [formBasis,parEval,polyOf,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,eval_add,eval_mul,eval_finsetSum,eval_monomial,eval_X,
    eval_pow,mul_one,Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

def formFamily (l j : ℕ) (c Q : (FExt p d 1)[X]) : Family p d (Fin l) j where
  α := Option (Fin l) × Fin (j+1)
  u := univ
  c v := (formBasis c Q v.1).coeff v.2.val
  a v := v.2.val
  par v := v.1
  bound v _ := Nat.le_of_lt_succ v.2.isLt

theorem form_eval {c Q : (FExt p d 1)[X]} (hc : FormDegree l j c Q)
    (t : Fin l → FExt p d s) (x : FExt p d s) :
    (formFamily l j c Q).eval t x = (formAt l c Q s t).eval x := by
  unfold Family.eval formFamily formAt
  rw [Fintype.sum_prod_type,← formBasis_eval]
  refine sum_congr rfl fun u _ => ?_
  have hu : ((formBasis c Q u).map (fqSubfieldIncl p d s)).natDegree < j+1 := by
    rw [natDegree_map]
    exact Nat.lt_succ_of_le (formBasis_deg hc u)
  rw [Polynomial.eval_eq_sum_range' hu x, Finset.sum_mul,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by rw [coeff_map]; ring

theorem form_monic [NeZero d] {c Q : (FExt p d 1)[X]} (hc : FormDegree l j c Q) :
    FamilyMonic (formFamily l j c Q) (formAt l c Q) := by
  refine ⟨hc.1,fun s hs t => ?_⟩
  have hf := (hc.transmit (fqSubfieldIncl p d s)).stable t
  refine ⟨hf.monic,hf.natDegree_eq,?_⟩
  intro u hu x
  have h : (relIncl p (NeZero.pos d) hs hu).comp (fqSubfieldIncl p d s) =
      fqSubfieldIncl p d (s*u) := RingHom.ext fun _ => rfl
  rw [form_eval hc]
  simp only [formAt,polyOf,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map,h,
    Polynomial.map_sum,Polynomial.map_monomial,Function.comp_apply]

def signRun (l : ℕ) (c Q z B : F[X]) : ℝ :=
  ∑ w ∈ box F l, mu (c + Q*w) * mu (z + B*w)

def SignGrowth (l : ℕ) (c Q z B : F[X]) (ρ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type) [Field E] [Fintype E] (ι : F →+* E),
    |signRun l (c.map ι) (Q.map ι) (z.map ι) (B.map ι)| ≤ C * q E ^ ρ

theorem signRun_vec (l : ℕ) (c Q z B : F[X]) :
    signRun l c Q z B = ∑ t : Fin l → F,
      mu (c + Q * polyOf l t) * mu (z + B * polyOf l t) := by
  rw [signRun,GFG.box,Finset.sum_image (polyOf_inj l).injOn]

theorem quad_transfer (e : F ≃+* K) (a : F) : quad (e a) = quad a := by
  have h : IsSquare (e a) ↔ IsSquare a :=
    ⟨fun he => by simpa using he.map e.symm,IsSquare.map e⟩
  simp only [quad,quadraticChar_apply,quadraticCharFun,map_eq_zero_iff e e.injective,h]

theorem mu_transfer (e : F ≃+* K) (ho : ringChar F ≠ 2) (ho' : ringChar K ≠ 2)
    (hf : f.Monic) : mu (f.map e.toRingHom) = mu f := by
  rw [pellet ho' (hf.map _),natDegree_map,← map_delta,pellet ho hf]
  exact congrArg (_ * ·) (quad_transfer e (delta f))

theorem signRun_transfer (e : F ≃+* K) (ho : ringChar F ≠ 2) (ho' : ringChar K ≠ 2)
    (hc : FormDegree l j c Q) (hz : FormDegree l k z B) :
    signRun l (c.map e.toRingHom) (Q.map e.toRingHom) (z.map e.toRingHom) (B.map e.toRingHom) =
      signRun l c Q z B := by
  rw [signRun_vec,signRun_vec]
  symm
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => e.toEquiv) _ _ fun t => ?_
  rw [← mu_transfer e ho ho' (hc.stable t).monic,← mu_transfer e ho ho' (hz.stable t).monic]
  simp only [polyOf,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sum,Polynomial.map_monomial]
  rfl

theorem pairZ_forms (l : ℕ) (c Q z B : (FExt p d 1)[X]) (s : ℕ) :
    (pairZ (formAt l c Q) (formAt l z B) s:ℝ) =
      signRun l (c.map (fqSubfieldIncl p d s)) (Q.map (fqSubfieldIncl p d s))
        (z.map (fqSubfieldIncl p d s)) (B.map (fqSubfieldIncl p d s)) := by
  rw [signRun_vec,pairZ_real]
  exact sum_congr (by ext x; simp) (fun _ _ => rfl)

theorem signRun_bound (ho : Odd (Fintype.card F)) (hq : (2:ℝ)^24 < q F)
    (hc : FormDegree l j c Q) (hz : FormDegree l k z B)
    (hjk : j+k ≤ n) (hl : 2*l ≤ n) {ρ : ℝ} (h : SignGrowth l c Q z B ρ) :
    |signRun l c Q z B| ≤ signMass l n * q F ^ ρ := by
  let p := ringChar F
  obtain ⟨d,hp,hd⟩ := FiniteField.card F p
  let _ : Fact p.Prime := ⟨hp⟩
  let d₀ : ℕ := d
  have hd₀ : 1 ≤ d₀ := d.pos
  let _ : NeZero d₀ := ⟨by omega⟩
  have he : Fintype.card F = Fintype.card (FExt p d₀ 1) := by
    rw [card_fqSubfield p d₀ 1 hd₀ le_rfl,mul_one]
    exact hd
  have hq' : q F = (p:ℝ)^d₀ := by unfold q; rw [hd,Nat.cast_pow]
  have h₂ : p ≠ 2 := odd_char ho
  let e := FiniteField.ringEquivOfCardEq (K:=F) (K':=FExt p d₀ 1) he
  have hx := hc.transmit e.toRingHom
  have hy := hz.transmit e.toRingHom
  have ha := pairZ_mass h₂ (form_monic hx) (form_monic hy)
    (form_defined _ _ _) (form_defined _ _ _) hjk (by rw [Fintype.card_fin];exact hl)
    (hq'.symm ▸ hq : (2:ℝ)^24 < (p:ℝ)^d₀)
  obtain ⟨C,hC,hR⟩ := h
  have hp0 : 0 < q F := by unfold q; positivity
  have hh := ha.apply_poles hC (Real.rpow_pos_of_pos hp0 ρ) (by
    intro s hs
    have hb := hR (FExt p d₀ s) ((fqSubfieldIncl p d₀ s).comp e.toRingHom)
    have hs' : q (FExt p d₀ s) = q F ^ s := by
      rw [hq',q,card_fqSubfield p d₀ s hd₀ hs,Nat.cast_pow,pow_mul]
    rw [hs',← Real.rpow_natCast_mul hp0.le,mul_comm (s:ℝ) ρ,Real.rpow_mul_natCast hp0.le] at hb
    rw [pairZ_forms,Polynomial.map_map,Polynomial.map_map,Polynomial.map_map,Polynomial.map_map]
    exact hb)
  have he' : (fqSubfieldIncl p d₀ 1).comp e.toRingHom = e.toRingHom := RingHom.ext fun _ => rfl
  have h₂' : ringChar (FExt p d₀ 1) ≠ 2 := by rw [ringChar.eq _ p];exact h₂
  rw [pairZ_forms,Polynomial.map_map,Polynomial.map_map,Polynomial.map_map,Polynomial.map_map,
    he',signRun_transfer e h₂ h₂' hc hz,Fintype.card_fin] at hh
  exact hh

end
end GFGStep
end

/- ShortTrace -/
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D a b c z v w y f g p H : F[X]} {σ : Bool}
variable {j k l m n r t d : ℕ}
open UniqueFactorizationMonoid
variable {N Q B C₁ C₂ Z₁ Z₂ E U V A R x u : F[X]} {i h e : ℕ}
variable [Fintype F] {S : Finset F[X]}
variable {Y Z : Fin h → F[X]} {D₀ D₁ D₂ : F[X]}
variable {i₁ i₂ : Fin h} {s₀ : ℕ}
variable {ψ : AddChar F[X] ℂ} {W : F[X] → ℂ}
variable {α : AddChar (AdjoinRoot R) ℂ} {S₁ S₂ : Finset F[X]}
variable {W₁ W₂ : F[X] → ℂ} {a₀ b₀ : ℝ}
open GFGSeries (Valid prodP)
variable {ξ : AddChar F ℂ}
variable {η : AddChar (AdjoinRoot D) ℂ} {P : F[X]}
variable {L : ℕ} {A₀ B₀ W₀ : ℝ}
variable {ω : F[X] →* ℂ} {r₀ b₁ c₁ ε : ℝ}

variable {s : ℕ} {ζ : AddChar F ℂ} {T : F[X]}
open GFGSeries (Good)

def apBudget (n : ℕ) : ℝ := 32768 * ((n:ℝ) + 1)^2 * 2^(7*n)

theorem ap_mass_numeric (n D : ℕ) (hD : D ≤ n) {t : ℝ}
    (h : t = 128*(n:ℝ)^2*(2:ℝ)^((D:ℝ)+16*n/3)) :
    2 * ((56:ℝ)*(⌊t⌋₊ + ⌊t⌋₊ : ℕ)+1) ≤ apBudget n := by
  have ht : 0 ≤ t := by rw [h]; positivity
  have hDn : (D:ℝ) ≤ n := by exact_mod_cast hD
  have he : (2:ℝ)^((D:ℝ) + 16*n/3) ≤ 2^(7*n) := by
    rw [← Real.rpow_natCast (2:ℝ) (7*n)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have hs : ((n:ℝ)+1)^2 ≥ 1 := one_le_pow₀ (by simp)
  have hq : 1 ≤ (2:ℝ)^(7*n) := one_le_pow₀ (by norm_num)
  have hb : (⌊t⌋₊:ℝ) ≤ 128*((n:ℝ)+1)^2 * 2^(7*n) := by
    apply (Nat.floor_le ht).trans
    rw [h]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by norm_num)) he
        (by positivity) (by positivity)
  unfold apBudget
  push_cast
  linarith [one_le_mul_of_one_le_of_one_le hs hq]

theorem ap_to_piece (h1 : 1 ≤ q F) (hN : IsMonicOfDegree N (n+1))
    (hj : j ≤ n)
    (h : ∀ c : F[X], IsMonicOfDegree c j → Squarefree c → IsCoprime c N →
      |GFG.progression n N c - q F ^ n / GFGSeries.phi c| ≤
      apBudget n * (Real.sqrt (q F) * q F ^ (((n-j:ℕ):ℝ) / 2)) + (j:ℝ)) :
    |piece n N j - q F ^ n * mainSlice N j| ≤
      q F ^ j * (2 * ((n:ℝ)+1) +
        apBudget n * (Real.sqrt (q F) * q F ^ (((n-j:ℕ):ℝ) / 2))) := by
  have h0 : 0 < q F := zero_lt_one.trans_le h1
  have hp : 0 ≤ apBudget n := by unfold apBudget; positivity
  have hf : (((M F j).filter (fun c => IsCoprime c N)).card : ℝ) ≤ q F ^ j := by
    unfold q
    exact_mod_cast (card_filter_le _ _).trans_eq (card_M F j)
  rw [piece,mainSlice,mul_sum,← sum_sub_distrib]
  apply abs_sum_card (by positivity) hf
  intro c hc
  obtain ⟨hc',hg⟩ := mem_filter.mp hc
  rw [mul_div_left_comm, ← mul_sub]
  by_cases hs : Squarefree c
  · rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (mu_abs _)).trans ?_
    refine (abs_sub_le _ (progression n N c) _).trans ?_
    refine (add_le_add (drop_error hN c) (h c (mem_M.mp hc') hs hg)).trans ?_
    linarith [show (j:ℝ) ≤ n by exact_mod_cast hj]
  · rw [mu, ite_eq_right hs, zero_mul, abs_zero]
    positivity

theorem ap_link (n : ℕ) (N c : F[X]) :
    progression n N c = TgfqtShortProof.original n c N := by
  unfold TgfqtShortProof.original TgfqtShortProof.weight
  rw [finsum_eq_sum_of_support_subset _ (s := M F n)]
  · rw [progression,sum_filter]
    refine sum_congr rfl fun f hf => ?_
    obtain ⟨hd,hm⟩ := mem_M.mp hf
    by_cases he : c ∣ N-f
    · rw [ite_eq_left he,ite_eq_left ⟨⟨hm,hd⟩,dvd_sub_comm.mp he⟩,L_finsum]
    · rw [ite_eq_right he,ite_eq_right (fun h => he (dvd_sub_comm.mp h.2))]
  · intro f hf
    unfold Function.support at hf
    simp only [Set.mem_ofPred_eq, ne_eq] at hf
    by_contra hn
    exact hf (ite_eq_right (fun h => hn (mem_M.mpr ⟨h.1.2,h.1.1⟩)))

open TgfqtShortProof in
theorem ap_pair (ho : Odd (Fintype.card F)) (hq : (2:ℝ)^24 < q F)
    (hn : 2 ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n)
    (hc : IsMonicOfDegree c j) (hs : Squarefree c)
    (ha : IsCoprime a c) (hb : IsCoprime b c) :
    |ap n c a - ap n c b| ≤ apBudget n *
      (Real.sqrt (q F) * q F ^ (((n-j:ℕ):ℝ) / 2)) := by
  let p := ringChar F
  have hp : p.Prime := (FiniteField.card F p).choose_spec.1
  let _ : Fact p.Prime := ⟨hp⟩
  have hop : Odd p := hp.odd_of_ne_two (odd_char ho)
  obtain ⟨hm,hn'⟩ : 1 ≤ c.natDegree ∧ c.natDegree ≤ n := by
    rw [hc.natDegree_eq]; exact ⟨hj,hjn⟩
  obtain ⟨C,hC,hR⟩ := ProductFiber.weak_unconditional p hop hn hc.monic hs hm hn' ha hb
  have ht := pair_mass p hc.monic hs ha hb hm hn' hn hq
  have hr : 0 < radius (q F) (n-c.natDegree) :=
    Real.rpow_pos_of_pos (by unfold q; positivity) _
  have hy := ht.apply_poles hC hr hR
  rw [liftedAP_one _ _ hc.monic,liftedAP_one _ _ hc.monic,hc.natDegree_eq] at hy
  apply hy.trans
  have hq0 : 0 < q F := by unfold q; positivity
  have hcost : totalMass (n-j) n ≤ apBudget n :=
    ap_mass_numeric n _ (Nat.sub_le _ _) (cost_exact n (n-j))
  rw [hc.natDegree_eq] at hr
  refine (mul_le_mul_of_nonneg_right hcost hr.le).trans_eq ?_
  rw [radius_eq hq0,Real.rpow_div_two_eq_sqrt _ hq0.le,Real.rpow_natCast]

open TgfqtShortProof in
theorem ap_uniform (ho : Odd (Fintype.card F)) (hq : (2:ℝ)^24 < q F)
    (hn : 2 ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n)
    (hc : IsMonicOfDegree c j) (hs : Squarefree c) (ha : IsCoprime c N) :
    |GFG.progression n N c - q F ^ n / GFGSeries.phi c| ≤
      apBudget n * (Real.sqrt (q F) * q F ^ (((n-j:ℕ):ℝ) / 2)) + (j:ℝ) := by
  have he (b) (hb : b ∈ reps c) := ap_pair ho hq hn hj hjn hc hs
    ((rep_coprime c N).mpr ha.symm) ((mem_reps hc.monic).mp hb).2
  rw [ap_link]
  have h := error_le_of_pair (by omega : 1 ≤ n) hc.monic ha.symm he
  rw [hc.natDegree_eq] at h
  exact h

end
end GFGStep
end

/- AffineGrowth -/
section
open Finset Polynomial
open scoped Classical

namespace GFGStep
noncomputable section
open GFG UniqueFactorizationMonoid
open GFGSeries (Valid prodP)
variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
variable {D f g N c z B Q P a b w : F[X]} {j k l m n r t d : ℕ} {σ : Bool} {ρ : ℝ}

def screen (N : F[X]) : F[X] := prodP (primesOf N)

omit [Fintype F] [Fintype K] in
theorem map_factor_cop (ι : F →+* K) (a : K[X]) (S : Multiset F[X])
    (h : ∀ P ∈ S, IsCoprime a (P.map ι)) :
    IsCoprime a (S.prod.map ι) := by
  induction S using Multiset.induction_on with
  | empty => simp only [Multiset.prod_zero,Polynomial.map_one]; exact isCoprime_one_right
  | @cons b t ih =>
    rw [Multiset.prod_cons,Polynomial.map_mul]
    exact (h _ (Multiset.mem_cons_self ..)).mul_right (ih fun P hp => h P
      (Multiset.mem_cons_of_mem hp))

omit [Fintype F] [Fintype K] in
theorem screen_map_cop (ι : F →+* K) (hN : N.Monic) (a : K[X]) :
    IsCoprime a ((screen N).map ι) ↔ IsCoprime a (N.map ι) := by
  refine ⟨fun h => ?_,fun h => h.of_isCoprime_of_dvd_right
    (Polynomial.map_dvd ι (radical_dvd hN))⟩
  have he := (prod_normalizedFactors_eq hN.ne_zero).trans hN.normalize_eq_self
  have h' : ∀ P ∈ normalizedFactors N, IsCoprime a (P.map ι) := by
    intro P hp
    apply h.of_isCoprime_of_dvd_right
    have hp' : P ∈ (normalizedFactors N).toFinset := Multiset.mem_toFinset.mpr hp
    exact Polynomial.map_dvd ι (((support_valid hN).mem (support_valid hN _ hp')).mpr hp')
  simpa only [he] using map_factor_cop ι a _ h'

omit [Fintype F] in
theorem screen_props (hN : N.Monic) :
    (screen N).Monic ∧ Squarefree (screen N) ∧ (screen N).natDegree ≤ N.natDegree :=
  ⟨(support_valid hN).mon,(support_valid hN).sq,natDegree_le_of_dvd (radical_dvd hN) hN.ne_zero⟩

theorem screen_map_sq (ι : F →+* K) (hN : N.Monic) :
    Squarefree ((screen N).map ι) :=
  PerfectField.separable_iff_squarefree.mp
    (PerfectField.separable_iff_squarefree.mpr (screen_props hN).2.1).map

omit [Fintype F] in
theorem screen_mul_sign (hf : Squarefree f) : |mu f| = 1 := by
  simp [mu,hf,abs_pow]

theorem mul_screen (ho : ringChar F ≠ 2) (hf : f.Monic) (hD : D.Monic) :
    mu (D*f) = mu D * (if IsCoprime f D then mu f else 0) := by
  by_cases hg : IsCoprime f D
  · rw [ite_eq_left hg,mu_mul ho hD hf hg.symm]
  have hs : ¬ Squarefree (D*f) := fun h => hg ((squarefree_mul_iff.mp h).1.isCoprime.symm)
  rw [ite_eq_right hg,mul_zero,mu,ite_eq_right hs]

def otherBase (σ : Bool) (z : F[X]) : F[X] := if σ then z else X
def otherSlope (σ : Bool) (B : F[X]) : F[X] := if σ then -B else 0

omit [Fintype F] in
theorem other_degree (hz : FormDegree l m z (-B)) (σ : Bool) :
    FormDegree l (if σ then m else 1) (otherBase σ z) (otherSlope σ B) := by
  cases σ
  · exact ⟨le_rfl,⟨natDegree_X,monic_X⟩,Or.inl rfl⟩
  · exact hz

omit [Fintype F] in
theorem screen_degree (hN : N.Monic) (hc : FormDegree l j c Q) :
    FormDegree l ((screen N).natDegree+j) (screen N*c) (screen N*Q) := by
  have hm := (screen_props hN).1
  refine ⟨hc.1.trans (Nat.le_add_left _ _),IsMonicOfDegree.mul ⟨rfl,hm⟩ hc.2.1,?_⟩
  rcases hc.2.2 with h|h
  · exact Or.inl (by rw [h,mul_zero])
  · exact Or.inr ((Nat.add_le_add_right natDegree_mul_le _).trans (by rw [Nat.add_assoc]; omega))

theorem mu_X_abs (F : Type) [Field F] : |mu (X:F[X])| = 1 :=
  screen_mul_sign irreducible_X.squarefree

theorem signRun_screen (ho : ringChar F ≠ 2) (hD : D.Monic) (hs : Squarefree D)
    (hcop : ∀ f, IsCoprime f D ↔ IsCoprime f N) (hc : FormDegree l j c Q)
    (z B : F[X]) (σ : Bool) :
    |signRun l (D*c) (D*Q) (otherBase σ z) (otherSlope σ B)| =
      |affineSum l N Q B c z σ| := by
  let v : ℝ := if σ then 1 else mu (X:F[X])
  have hv : |v| = 1 := by unfold v; split <;> simp [mu_X_abs]
  have he : signRun l (D*c) (D*Q) (otherBase σ z) (otherSlope σ B) =
      mu D * v * affineSum l N Q B c z σ := by
    rw [signRun,affineSum,Finset.mul_sum]
    refine sum_congr rfl fun w hw => ?_
    obtain ⟨t,rfl⟩ := exists_polyOf.mpr (mem_box.mp hw)
    rw [mul_assoc D Q,← mul_add,mul_screen ho (hc.stable t).monic hD]
    by_cases hg : IsCoprime (c + Q*polyOf l t) N
    · rw [ite_eq_left ((hcop _).mpr hg),ite_eq_left hg]
      cases σ <;> simp [v,otherBase,otherSlope,sub_eq_add_neg] <;> ring
    · rw [ite_eq_right (mt (hcop _).mp hg),ite_eq_right hg]
      ring
  rw [he,abs_mul,abs_mul,screen_mul_sign hs,hv,one_mul,one_mul]

variable {H : ℝ}

theorem fourth_small (d : ℕ) : (d:ℝ)^4 ≤ 2^12 * (2:ℝ)^d := by
  let m := d/4
  have hl : d ≤ 4*2^m := calc
    _ ≤ 4*(m+1) := by unfold m;omega
    _ ≤ 4*2^m := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
  have ht : (d:ℝ) ≤ 4*2^m := by exact_mod_cast hl
  calc
    _ ≤ (4*(2:ℝ)^m)^4 := pow_le_pow_left₀ (by positivity) ht _
    _ ≤ _ := by
      rw [mul_pow,← pow_mul]
      exact mul_le_mul (by norm_num) (pow_le_pow_right₀ (by norm_num)
        (show m*4 ≤ d by unfold m;omega)) (by positivity) (by positivity)

end
end GFGStep
end

/- WaveClasses -/
section
section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

abbrev Tag (D : F[X]) (k : ℕ) := Additive (RayGroup D k)

def tagClass (D : F[X]) (d : ℕ) (x : Tag D k) := rayFiber D d x.toMul

def label (D : F[X]) (k : ℕ) (f : F[X]) : Tag D k := Additive.ofMul (rayTag D k f)

def unitBox (D : F[X]) (d : ℕ) := (M F d).filter fun f => IsCoprime f D

theorem mem_tagClass {x : Tag D k} :
    f ∈ tagClass D d x ↔ f ∈ unitBox D d ∧ label D k f = x := by
  simp only [tagClass,unitBox,rayFiber,mem_filter,label, and_assoc]
  rfl

variable [Fintype (RayGroup D k)]

theorem sum_together {K : Type} [AddCommMonoid K] (D : F[X]) (k : ℕ) [Fintype (RayGroup D k)]
    (d : ℕ) (W : F[X] → K) :
    ∑ x : Tag D k, ∑ f ∈ tagClass D d x, W f = ∑ f ∈ unitBox D d, W f := by
  rw [← sum_fiberwise_of_maps_to (t := (univ : Finset (Tag D k))) (g := label D k)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  ext f
  rw [mem_tagClass,mem_filter]

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable [Fintype (RayGroup D k)]

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

end
end GFGStep

end
end

/- ShiftAverages -/
section
section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}

variable {w : F[X]}
open GFGSeries (Good localF)

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}

variable {w : F[X]}
open GFGSeries (Good localF)

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}

variable {w : F[X]}
open GFGSeries (Good localF)

theorem box_factors (hD : D.Monic) (l : ℕ) :
    (box F l).filter (fun w => D ∣ w) =
      (box F (l-D.natDegree)).image fun v => D*v := by
  ext w
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨hw,v,rfl⟩
    refine ⟨v,?_,rfl⟩
    by_cases hv : v = 0
    · simp [hv]
    have he := (natDegree_lt_iff_degree_lt (mul_ne_zero hD.ne_zero hv)).mpr (mem_box.mp hw)
    rw [natDegree_mul hD.ne_zero hv] at he
    exact mem_box.mpr ((natDegree_lt_iff_degree_lt hv).mp (by omega))
  · rintro ⟨v,hv,rfl⟩
    refine ⟨?_,dvd_mul_right ..⟩
    by_cases he : v = 0
    · simp [he]
    have hu := (natDegree_lt_iff_degree_lt he).mpr (mem_box.mp hv)
    exact mem_box.mpr ((natDegree_lt_iff_degree_lt (mul_ne_zero hD.ne_zero he)).mp
      (by rw [natDegree_mul hD.ne_zero he];omega))

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}

variable {w : F[X]}
open GFGSeries (Good localF)

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}

variable {w : F[X]}
open GFGSeries (Good localF)

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}

variable {w : F[X]}
open GFGSeries (Good localF)

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}

variable {w : F[X]}
open GFGSeries (Good localF)

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}

variable {w : F[X]}
open GFGSeries (Good localF)

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}

variable {w : F[X]}
open GFGSeries (Good localF)
variable {x y z : AlgebraicClosure F}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}

variable {w : F[X]}
open GFGSeries (Good localF)
variable {x y z : AlgebraicClosure F}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}

variable {w : F[X]}
open GFGSeries (Good localF)
variable {x y z : AlgebraicClosure F}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}

variable {w : F[X]}
open GFGSeries (Good localF)
variable {x y z : AlgebraicClosure F}

end
end GFGStep

end
end

/- HankelKernels -/
section
section
section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

end
end GFGStep

end

end

section
section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

theorem box_add_mem (hu : U ∈ box F m) (hv : V ∈ box F m) : U+V ∈ box F m :=
  mem_box.mpr ((degree_add_le ..).trans_lt (max_lt (mem_box.mp hu) (mem_box.mp hv)))

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

end
end GFGStep

end

end

section
section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

omit [Fintype F] in
theorem subset_divides {b : Finset F[X]} (hN : N.Monic) (hb : b ∈ (primesOf N).powerset) :
    prodP b ∣ N :=
  dvd_trans (prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hb)) (radical_dvd hN)

end
end GFGStep

end

end

section
section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

end
end GFGStep

end

end
end

/- PrimePhase -/
section
section
section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

end
end GFGStep

end

end

section
section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

omit [Fintype F] in
theorem mu_le (f : F[X]) : ‖(mu f:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact mu_abs _

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

end
end GFGStep

end

end

section
section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

end
end GFGStep

end

section
open Polynomial Finset
open scoped Classical

namespace GFGStep
noncomputable section
open GFG
variable {F : Type} [Field F] {D p f g : F[X]} {m n j k : ℕ}

variable [Fintype F] {c Y v R : F[X]} {A : F[X] → ℂ} {i h : ℕ}
variable {N : F[X]}

open GFGSeries (Valid prodP phi)
open UniqueFactorizationMonoid

variable {a b : F[X]} {s : Finset F[X]} {d : ℕ}

variable {ψ : AddChar F[X] ℂ}

variable {l t : ℕ}
variable {r u v' : ℕ} {H P U V : F[X]}

open GFGSeries (Good)
variable {w : F[X]}

end
end GFGStep

end

end
end
