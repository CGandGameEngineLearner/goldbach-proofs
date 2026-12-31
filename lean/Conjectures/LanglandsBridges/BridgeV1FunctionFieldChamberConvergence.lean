import Mathlib

namespace Bound1328
variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V]

theorem compact (P C L : Subgroup G) (τ : Representation ℂ P V)
    (ℓ : V →ₗ[ℂ] ℂ) (size : P → ℝ) (b : ℝ) (hc : IsCompact (C : Set G))
    (hl : IsOpen (L : Set G)) (f : G → V) (hL : ∀ a, ∀ l ∈ L, f (a*l) = f a)
    (hv : ∀ v : V, ∃ A : ℝ, 0 < A ∧ ∀ p : P, ‖ℓ (τ p v)‖ ≤ A * Real.exp (b * size p)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c : C, ∀ p : P, ‖ℓ (τ p (f c.val))‖ ≤ K * Real.exp (b * size p) := by
  classical
  let U (z : C) := {x : G | z.val⁻¹ * x ∈ L}
  have ho (z : C) : IsOpen (U z) := hl.preimage (continuous_const.mul continuous_id)
  have cover : (C : Set G) ⊆ ⋃ z : C, U z := by
    intro c hc'
    refine Set.mem_iUnion.mpr ⟨⟨c,hc'⟩,?_⟩
    simp [U]
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U ho cover
  choose A hpos hA using hv
  refine ⟨∑ z ∈ t, A (f z.val),Finset.sum_nonneg (fun _ _ => (hpos _).le),?_⟩
  intro c p
  obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (ht c.property)
  obtain ⟨hzt,hcz⟩ := Set.mem_iUnion.mp hz
  have e : f c.val = f z.val := by
    simpa only [mul_inv_cancel_left] using hL z.val (z.val⁻¹*c.val) hcz
  rw [e]
  exact (hA _ p).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun z : C => A (f z.val)) (fun _ _ => (hpos _).le) hzt)
    (Real.exp_pos _).le)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
set_option maxHeartbeats 1300000 in
theorem convergence {D : Type} (P C : Subgroup G) (τ : Representation ℂ P V)
    (ℓ : V →ₗ[ℂ] ℂ) (size z : P → ℝ) (b B A t : ℝ) (H : D → ℕ) (u : D → G)
    (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hd : ∀ i, ∃ (p : P) (c : C), u i = p.val * c.val ∧
      (H i : ℝ) ≤ A + z p ∧ size p ≤ A + B * H i)
    (f : G → V) (w : P → ℂ) (hw : ∀ p, ‖w p‖ ≤ Real.exp (size p - t*z p))
    (hs : ∀ p : P, ∀ a, f (p.val*a) = w p • τ p (f a))
    (hk : ∃ K : ℝ, 0 ≤ K ∧ ∀ c : C, ∀ p : P, ‖ℓ (τ p (f c.val))‖ ≤ K * Real.exp (b * size p))
    (hsum : Summable (fun i => Real.exp (-(t - (1+b)*B) * (H i : ℝ)))) :
    Summable (fun i => ‖ℓ (f (u i))‖) ∧ Summable (fun i => ℓ (f (u i))) := by
  obtain ⟨K,hK,hbound⟩ := hk
  suffices h : Summable (fun i => ‖ℓ (f (u i))‖) from ⟨h,h.of_norm⟩
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      _ (hsum.mul_left (K * Real.exp ((1+b+t)*A)))
  intro i
  obtain ⟨p,c,e,hu,hz⟩ := hd i
  simp only [e,hs,map_smul,norm_smul]
  calc
    _ ≤ Real.exp (size p - t*z p) * (K * Real.exp (b * size p)) :=
      mul_le_mul (hw p) (hbound c p) (norm_nonneg _) (Real.exp_pos _).le
    _ = K * Real.exp ((size p - t*z p) + b * size p) := by rw [Real.exp_add]; ring
    _ ≤ K * Real.exp ((1+b+t)*A + (-(t-(1+b)*B) * (H i : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ hK
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hu ht, mul_le_mul_of_nonneg_left hz hb]
    _ = _ := by rw [Real.exp_add]; ring
end Bound1328

namespace Field1328

variable {K k S : Type} [Field K] [Field k]

set_option maxHeartbeats 1000000 in
theorem count [Fintype k] (div : K → S →₀ ℤ) (v₀ : S) (deg : ℕ) (ι : K →+* HahnSeries ℤ k)
    (hdeg : 0 < deg)
    (hsum : ∀ x, (div x).sum (fun _ z => z) = 0)
    (hord : ∀ x, div x v₀ = (deg : ℤ) * (ι x).order)
    (hsub : ∀ x y v, (-(div (x-y) v)).toNat ≤ (-(div x v)).toNat + (-(div y v)).toNat)
    {D : Type} {m : ℕ} (coord : D → Fin m → K) (inj : Function.Injective coord) :
    let pole := fun x : K => (div x).sum (fun _ z => (-z).toNat)
    let H := fun i => Finset.univ.sup (fun j => pole (coord i j))
    ∀ n : ℕ, Set.Finite {i | H i ≤ n} ∧
        Set.ncard {i | H i ≤ n} ≤ Fintype.card k ^ (m * (3*n + 1)) := by
  classical
  intro pole H n
  have bound (x : K) : -(pole x : ℤ) ≤ (ι x).order ∧ (ι x).order ≤ (pole x : ℤ) := by
    let A := insert v₀ (div x).support
    have hv : v₀ ∈ A := Finset.mem_insert_self _ _
    have hh : (div x).support ⊆ A := Finset.subset_insert _ _
    have hp : (pole x : ℤ) = ∑ v ∈ A, ((-(div x v)).toNat : ℤ) := by
      unfold pole
      rw [Finsupp.sum_of_support_subset _ hh _ (by simp)]
      push_cast
      rfl
    have hz := hsum x
    rw [Finsupp.sum_of_support_subset _ hh _ (by simp)] at hz
    have lo : ((-(div x v₀)).toNat : ℤ) ≤ (pole x : ℤ) := by
      rw [hp]
      exact Finset.single_le_sum (f := fun v => ((-(div x v)).toNat : ℤ)) (by intros; omega) hv
    have hi : div x v₀ + ((-(div x v₀)).toNat : ℤ) ≤ (pole x : ℤ) := by
      have h := Finset.single_le_sum (f := fun v => div x v + ((-(div x v)).toNat : ℤ))
        (fun v _ => by omega) hv
      rwa [Finset.sum_add_distrib,hz,zero_add,← hp] at h
    have hd : (1 : ℤ) ≤ deg := by omega
    rw [hord x] at lo hi
    constructor
    · by_contra! h
      nlinarith [show -((deg : ℤ) * (ι x).order) ≤ pole x by omega]
    · by_contra! h
      nlinarith [show (deg : ℤ) * (ι x).order ≤ pole x by omega]
  have sub (x y : K) : pole (x-y) ≤ pole x + pole y := by
    let A := (div (x-y)).support ∪ ((div x).support ∪ (div y).support)
    have hd : (div (x-y)).support ⊆ A := Finset.subset_union_left
    have hx : (div x).support ⊆ A := Finset.subset_union_left.trans Finset.subset_union_right
    have hy : (div y).support ⊆ A := Finset.subset_union_right.trans Finset.subset_union_right
    unfold pole
    rw [Finsupp.sum_of_support_subset _ hd _ (by simp),Finsupp.sum_of_support_subset _ hx _ (by simp),
      Finsupp.sum_of_support_subset _ hy _ (by simp),← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun v _ => hsub x y v)
  let R := {i | H i ≤ n}
  let code (i : R) (j : Fin m) (u : Fin (3*n+1)) := (ι (coord i.val j)).coeff ((u.val : ℤ) - n)
  have hc : Function.Injective code := by
    intro i j hij
    apply Subtype.ext
    apply inj
    funext l
    let x := coord i.val l
    let y := coord j.val l
    have hx : pole x ≤ n := (Finset.le_sup (f := fun a => pole (coord i.val a))
      (Finset.mem_univ l)).trans i.property
    have hy : pole y ≤ n := (Finset.le_sup (f := fun a => pole (coord j.val a))
      (Finset.mem_univ l)).trans j.property
    have hxy : (ι (x-y)).order ≤ 2 * (n : ℤ) := by
      have := (bound (x-y)).2
      have := sub x y
      omega
    apply sub_eq_zero.mp
    change x-y = 0
    apply ι.injective
    rw [map_zero,← HahnSeries.coeff_order_eq_zero]
    let z := (ι (x-y)).order
    change (ι (x-y)).coeff z = 0
    rw [map_sub,HahnSeries.coeff_sub,sub_eq_zero]
    by_cases h : z < -(n : ℤ)
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (x := ι x)
          (lt_of_lt_of_le (by omega) (bound x).1),
          HahnSeries.coeff_eq_zero_of_lt_order (x := ι y)
          (lt_of_lt_of_le (by omega) (bound y).1)]
    · let u : Fin (3*n+1) := ⟨(z+n).toNat, by dsimp [z]; omega⟩
      have hu : (u.val : ℤ) - n = z := by dsimp [u]; omega
      rw [← hu]
      exact congrFun (congrFun hij l) u
  letI : Fintype R := Fintype.ofInjective code hc
  refine ⟨Set.toFinite R,?_⟩
  rw [← Set.fintypeCard_eq_ncard R]
  have h := Fintype.card_le_of_injective code hc
  simpa only [Fintype.card_fun,Fintype.card_fin,← pow_mul, Nat.mul_comm (3*n+1) m] using h

end Field1328


theorem Field1328.summ {D : Type} (H : D → ℕ) (q m : ℕ)
    (hc : ∀ n : ℕ, Set.Finite {i | H i ≤ n} ∧ Set.ncard {i | H i ≤ n} ≤ q ^ (m * (3*n + 1))) :
    ∃ t₀ : ℝ, ∀ s : ℝ, t₀ < s → Summable (fun i => Real.exp (-s * H i)) := by
  classical
  let r : ℝ := (q : ℝ) ^ (m * 3)
  refine ⟨r, ?_⟩
  intro s hs
  have hge : 0 ≤ r * Real.exp (-s) := by unfold r; positivity
  have hlt : r * Real.exp (-s) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact hs.trans_le ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp s))
  let S := fun n => {i | H i = n}
  have sub (n : ℕ) : S n ⊆ {i | H i ≤ n} := fun _ h => le_of_eq h
  have fin (n : ℕ) : (S n).Finite := (hc n).1.subset (sub n)
  refine (summable_partition (s := S) (fun i => (Real.exp_pos _).le)
    (fun i => ⟨H i, rfl, fun _ e => Eq.symm e⟩)).2 ⟨?_, ?_⟩
  · intro n
    let := (fin n).fintype
    exact (hasSum_fintype _).summable
  refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => (Real.exp_pos _).le) ?_
    ((summable_geometric_of_lt_one hge hlt).mul_left ((q : ℝ) ^ m))
  intro n
  let := (fin n).fintype
  have hcard := (Set.ncard_le_ncard (sub n) (hc n).1).trans (hc n).2
  have bnd : ((S n).ncard : ℝ) ≤ (q : ℝ) ^ (m * (3*n + 1)) := by exact_mod_cast hcard
  have eq (i : S n) : H i = n := i.property
  rw [tsum_fintype]
  simp only [eq, Finset.sum_const, Finset.card_univ, Set.fintypeCard_eq_ncard, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right bnd (Real.exp_pos _).le).trans_eq
  rw [show m * (3*n + 1) = m + (m * 3) * n by ring, pow_add, pow_mul, mul_comm (-s),
    Real.exp_nat_mul, mul_pow, mul_assoc]

namespace FC1328
open Filter Topology

private theorem split {N : ℕ} {O : Type} [CommRing O] [Algebra ℂ O]
    (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (pt : O →ₐ[ℂ] ℂ) :
    let y := fun j : Fin N => pt (e (AddMonoidAlgebra.single (Pi.single j 1) 1))
    (∀ j, y j ≠ 0) ∧ ∀ v : Fin N → ℤ,
      pt (e (AddMonoidAlgebra.single v 1)) = ∏ j, y j ^ v j := by
  intro y
  let ψ := ((pt.comp e.toAlgHom).toMonoidHom.comp
    (AddMonoidAlgebra.of ℂ (Fin N → ℤ))).toHomUnits
  refine ⟨fun j => (ψ (Multiplicative.ofAdd (Pi.single j 1))).ne_zero, fun v => ?_⟩
  have hs : Multiplicative.ofAdd v =
      ∏ j, (Multiplicative.ofAdd (Pi.single j 1 : Fin N → ℤ)) ^ v j := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, toAdd_prod, toAdd_zpow]
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  change (ψ (Multiplicative.ofAdd v)).val = _
  rw [hs, map_prod]
  simp only [Units.coe_prod, map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

private theorem region {N : ℕ} (y : Fin N → ℂ) (hy : ∀ j, y j ≠ 0) (w : Fin N → ℝ) (t : ℝ) :
    let Ω := {x : Fin N → ℂ | ∀ j, x j ≠ 0 ∧ |Real.log ‖x j / y j‖ + t * w j| < 1}
    IsOpen Ω ∧ Ω.Nonempty := by
  intro Ω
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change ∀ᶠ z in 𝓝 x, ∀ j, z j ≠ 0 ∧ |Real.log ‖z j / y j‖ + t * w j| < 1
    refine eventually_all.mpr fun j => ?_
    have cx : ContinuousAt (fun z : Fin N → ℂ => z j) x := (continuous_apply j).continuousAt
    have cy : ContinuousAt (fun z : Fin N → ℂ => |Real.log ‖z j / y j‖ + t * w j|) x :=
      (((cx.div_const (y j)).norm.log (norm_ne_zero_iff.mpr
        (div_ne_zero (hx j).1 (hy j)))).add continuousAt_const).abs
    exact (cx.eventually_ne (hx j).1).and (cy.eventually (gt_mem_nhds (hx j).2))
  · refine ⟨fun j => (Real.exp (-(t*w j)) : ℂ) * y j, fun j => ?_⟩
    have hn : (Real.exp (-(t*w j)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    refine ⟨mul_ne_zero hn (hy j), ?_⟩
    rw [mul_div_cancel_right₀ _ (hy j), Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.log_exp, neg_add_cancel, abs_zero]
    exact zero_lt_one

theorem chamber {N : ℕ} {O : Type} [CommRing O] [Algebra ℂ O]
    (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (pt : O →ₐ[ℂ] ℂ)
    (w : Fin N → ℝ) (t : ℝ) :
    let y := fun j : Fin N => pt (e (AddMonoidAlgebra.single (Pi.single j 1) 1))
    let Ω := {x : Fin N → ℂ | ∀ j, x j ≠ 0 ∧ |Real.log ‖x j / y j‖ + t * w j| < 1}
    IsOpen Ω ∧ Ω.Nonempty ∧ ∃ ev : Ω → O →ₐ[ℂ] ℂ,
      (∀ (x : Ω) (v : Fin N → ℤ) (c : ℂ),
        ev x (e (AddMonoidAlgebra.single v c)) = c * ∏ j, x.val j ^ v j) ∧
      ∀ (x : Ω) (v : Fin N → ℤ),
        ‖ev x (e (AddMonoidAlgebra.single v 1)) / pt (e (AddMonoidAlgebra.single v 1))‖ ≤
          Real.exp ((∑ j, |(v j : ℝ)|) - t * ∑ j, w j * (v j : ℝ)) := by
  intro y Ω
  obtain ⟨hy, hpt⟩ := split e pt
  obtain ⟨ho, hne⟩ := region y hy w t
  let ψ (x : Ω) : Multiplicative (Fin N → ℤ) →* ℂ :=
    { toFun := fun z => ∏ j, x.val j ^ z.toAdd j
      map_one' := by simp
      map_mul' := by
        intro a b
        change (∏ j, x.val j ^ (a.toAdd j + b.toAdd j)) = _
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => zpow_add₀ (x.property j).1 _ _ }
  let ev (x : Ω) := (AddMonoidAlgebra.lift ℂ ℂ (Fin N → ℤ) (ψ x)).comp e.symm.toAlgHom
  have he (x : Ω) (v : Fin N → ℤ) (c : ℂ) :
      ev x (e (AddMonoidAlgebra.single v c)) = c * ∏ j, x.val j ^ v j := by
    simp only [ev, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
      AddMonoidAlgebra.lift_single, smul_eq_mul]
    rfl
  refine ⟨ho,hne,ev,he,?_⟩
  intro x v
  rw [he, hpt, one_mul, ← Finset.prod_div_distrib, norm_prod, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
  intro j _
  rw [← div_zpow, norm_zpow]
  have hp := norm_pos_iff.mpr (div_ne_zero (x.property j).1 (hy j))
  apply (Real.log_le_iff_le_exp (zpow_pos hp _)).mp
  rw [Real.log_zpow]
  have hx := (x.property j).2
  have hu := mul_le_mul_of_nonneg_left hx.le (abs_nonneg (v j : ℝ))
  rw [← abs_mul, mul_one] at hu
  change _ ≤ |(v j : ℝ)| - t * (w j * (v j : ℝ))
  nlinarith [le_trans (le_abs_self _) hu]
end FC1328

theorem Conjectures.LanglandsBridges.BridgeV1FunctionFieldChamberConvergence : (by
  classical
  exact
    ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [AddCommGroup V] [Module ℂ V] (P C L Γ : Subgroup G) (τ : Representation ℂ (↥P) V)
      (ℓ : V →ₗ[ℂ] ℂ) (N : ℕ) (O : Type)
      [CommRing O] [IsDomain O] [Algebra ℂ O]
      (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) 
      (pt : O →ₐ[ℂ] ℂ) (h : ↥P →* Multiplicative (Fin N → ℤ)),
      ∀ (K k : Type) [Field K] [Field k] [Fintype k] (S : Type)
        (div : K → S →₀ ℤ) (v₀ : S) (deg : ℕ) (ι : K →+* HahnSeries ℤ k),
      let pole := fun x : K => (div x).sum (fun _ z => (-z).toNat)
      0 < deg → div 0 = 0 →
      (∀ x, (div x).sum (fun _ z => z) = 0) →
      (∀ x, div x v₀ = (deg : ℤ) * (ι x).order) →
      (∀ x y v, (-(div (x-y) v)).toNat ≤ (-(div x v)).toNat + (-(div y v)).toNat) →
      IsCompact (C : Set G) → IsOpen (L : Set G) → L ≤ C →
      (∀ p : ↥P, p.val ∈ C → h p = 1) →
      ∀ (D : Type) (δ : D → ↥Γ) (m : ℕ) (coord : D → Fin m → K),
      (∀ γ : ↥Γ, ∃! i, γ.val * (δ i).val⁻¹ ∈ P) → Function.Injective coord →
      let H := fun i => Finset.univ.sup (fun j => pole (coord i j))
      let Z := fun p : ↥P => Multiplicative.toAdd (h p)
      let size := fun p : ↥P => ∑ j, |(Z p j : ℝ)|
      ∀ (w : Fin N → ℝ) (B b : ℝ), 0 ≤ B → 0 ≤ b →
      (∀ v : V, ∃ A : ℝ, 0 < A ∧ ∀ p : ↥P, ‖ℓ (τ p v)‖ ≤ A * Real.exp (b * size p)) →
      (∀ a : G, ∃ A : ℝ, 0 ≤ A ∧ ∀ i : D, ∃ (p : ↥P) (c : ↥C),
        (δ i).val * a = p.val * c.val ∧
        (H i : ℝ) ≤ A + ∑ j, w j * (Z p j : ℝ) ∧ size p ≤ A + B * H i) →
      let mon := fun p : ↥P => e (AddMonoidAlgebra.single (Z p) 1)
      let y := fun j : Fin N => pt (e (AddMonoidAlgebra.single (Pi.single j 1) 1))
      (∀ n : ℕ, Set.Finite {i | H i ≤ n} ∧
        Set.ncard {i | H i ≤ n} ≤ Fintype.card k ^ (m * (3*n + 1))) ∧
      ∃ T : ℝ, ∀ t : ℝ, T < t →
        let Ω := {x : Fin N → ℂ | ∀ j, x j ≠ 0 ∧ |Real.log ‖x j / y j‖ + t * w j| < 1}
        IsOpen Ω ∧ Ω.Nonempty ∧
        ∃ ev : Ω → O →ₐ[ℂ] ℂ,
        (∀ (x : Ω) (v : Fin N → ℤ) (c : ℂ),
          ev x (e (AddMonoidAlgebra.single v c)) = c * ∏ j, x.val j ^ v j) ∧
        ∀ (x : Ω) (f : G → V),
          (∀ p : ↥P, ∀ a, f (p.val * a) = (ev x (mon p) / pt (mon p)) • τ p (f a)) →
          (∀ a, ∀ l ∈ L, f (a*l) = f a) →
          ∀ a : G, Summable (fun i => ‖ℓ (f ((δ i).val * a))‖) ∧
            Summable (fun i => ℓ (f ((δ i).val * a)))) := by
  classical
  intro G V _ _ _ _ _ _ P C L Γ τ ℓ N O _ _ _ e pt h K k _ _ _ S div v₀ deg ι pole
    hdeg _ hsum hord hsub hc hl _ _ D δ m coord _ inj H Z size w B b _ hb hv hd mon y
  have hcount := Field1328.count div v₀ deg ι hdeg hsum hord hsub coord inj
  obtain ⟨t₀,hs⟩ := Field1328.summ H (Fintype.card k) m hcount
  refine ⟨hcount,max 0 (t₀+(1+b)*B),?_⟩
  intro t ht Ω
  obtain ⟨ho,hn,ev,he,hbnd⟩ := FC1328.chamber e pt w t
  refine ⟨ho,hn,ev,he,?_⟩
  intro x f hf hL a
  obtain ⟨A,_,hu⟩ := hd a
  obtain ⟨hpos,hlt⟩ := max_lt_iff.mp ht
  exact Bound1328.convergence P C τ ℓ size (fun p => ∑ j, w j * (Z p j : ℝ))
    b B A t H (fun i => (δ i).val * a) hb hpos.le hu f
    (fun p => ev x (mon p) / pt (mon p)) (fun p => hbnd x (Z p)) hf
    (Bound1328.compact P C L τ ℓ size b hc hl f hL hv)
    (hs _ (by linarith))
