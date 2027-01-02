import Conjectures.Langlands.LocalRamifiedUnitaryIntertwiningHigherRankV4.Rationality


/- Relative indices and changes of variables, adapted from the verified
   v2 Rationality and Plancherel sources. The contraction now uses level 2. -/
namespace HigherRank
section Continuation

open Polynomial

variable {q : ℕ} {Q : Polynomial ℂ} {F G : ℂ → ℂ}

set_option maxHeartbeats 3800000 in
theorem parameter_inj_nat (hq : 1 < q) :
    Function.Injective (fun n : ℕ => parameter q (n : ℂ)) := by
  intro m n h
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have he := congrArg norm h
  simp only [parameter, Complex.cpow_neg, Complex.cpow_natCast, norm_inv, norm_pow,
    Complex.norm_natCast, inv_inj] at he
  exact (pow_right_strictMono₀ hq').injective he

set_option maxHeartbeats 3800000 in
theorem parameter_infinite (hq : 1 < q) (R : ℝ) :
    Set.Infinite {x : ℂ | ∃ s : ℂ, R < s.re ∧ parameter q s = x} := by
  obtain ⟨m, hm⟩ := exists_nat_gt R
  let e := fun n : ℕ => parameter q ((↑(m+n : ℕ)) : ℂ)
  have hi : Function.Injective e := by
    intro i j h
    have he := parameter_inj_nat hq (show parameter q ((↑(m+i : ℕ)) : ℂ) =
      parameter q ((↑(m+j : ℕ)) : ℂ) from h)
    omega
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨↑(m+n : ℕ), ?_, rfl⟩
  rw [Complex.natCast_re]
  exact hm.trans_le (by exact_mod_cast Nat.le_add_right m n)

set_option maxHeartbeats 3800000 in
theorem WithDen.sub (hF : WithDen q Q F) (hG : WithDen q Q G) (hq : 1 < q) :
    WithDen q Q (fun s => F s - G s) := by
  obtain ⟨A, hA, he⟩ := hF
  obtain ⟨B, hB, he'⟩ := hG
  exact ⟨_, hA.sub hB hq, fun s hs => by simp only [he s hs, he' s hs, sub_div]⟩

set_option maxHeartbeats 3800000 in
theorem WithDen.mul_laurent (hF : WithDen q Q F) (hG : Laurent q G) (hq : 1 < q) :
    WithDen q Q (fun s => G s * F s) := by
  obtain ⟨A, hA, he⟩ := hF
  exact ⟨_, hG.mul hA hq, fun s hs => by simp only [he s hs, mul_div_assoc]⟩

set_option maxHeartbeats 3800000 in
theorem WithDen.vanish (hF : WithDen q Q F) (hq : 1 < q) (hQ : Q ≠ 0)
    (R : ℝ) (h : ∀ s : ℂ, R < s.re → F s = 0) :
    ∀ s, Q.eval (parameter q s) ≠ 0 → F s = 0 := by
  obtain ⟨A, ⟨j, P, hP⟩, he⟩ := hF
  have hPQ : P * Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (parameter_infinite hq R).mono ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [Set.mem_ofPred_eq, IsRoot.def, eval_mul]
    by_cases hz : Q.eval (parameter q s) = 0
    · rw [hz, mul_zero]
    have h₁ := h s hs
    rw [he s hz, hP] at h₁
    have h₂ := (div_eq_zero_iff.mp h₁).resolve_right hz
    rw [(mul_eq_zero.mp h₂).resolve_left (zpow_ne_zero _ (parameter_ne hq s)), zero_mul]
  have hp := (mul_eq_zero.mp hPQ).resolve_right hQ
  intro s hs
  rw [he s hs, hP, hp, eval_zero, mul_zero, zero_div]

set_option maxHeartbeats 3800000 in
theorem WithDen.agree (hF : WithDen q Q F) (hG : WithDen q Q G)
    (hq : 1 < q) (hQ : Q ≠ 0) (R : ℝ) (h : ∀ s : ℂ, R < s.re → F s = G s) :
    ∀ s, Q.eval (parameter q s) ≠ 0 → F s = G s := by
  intro s hs
  exact sub_eq_zero.mp ((hF.sub hG hq).vanish hq hQ R
    (fun t ht => sub_eq_zero.mpr (h t ht)) s hs)

end Continuation

end HigherRank

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
open HigherRank (fiber weight parameter parameter_zpow Laurent WithDen factor OpenAt)
section Volume

variable {G : Type} [Group G]

/- The relative volume of B when A has volume one. -/
set_option maxHeartbeats 3800000 in
noncomputable def ratio (A B : Subgroup G) : ℂ :=
  (A.relIndex B : ℂ) / (B.relIndex A : ℂ)

set_option maxHeartbeats 3800000 in
theorem ratio_self (A : Subgroup G) : ratio A A = 1 := by simp [ratio]

set_option maxHeartbeats 3800000 in
theorem ratio_ne {A B : Subgroup G} (h : A.Commensurable B) : ratio A B ≠ 0 :=
  div_ne_zero (Nat.cast_ne_zero.mpr h.1.relIndex_ne_zero)
    (Nat.cast_ne_zero.mpr h.2.relIndex_ne_zero)

set_option maxHeartbeats 3800000 in
theorem ratio_common {A B C : Subgroup G} (_h : A.Commensurable B)
    (hCA : C ≤ A) (hCB : C ≤ B) (hC : C.relIndex A ≠ 0) :
    ratio A B = (C.relIndex B : ℂ) / (C.relIndex A : ℂ) := by
  have ha : C.relIndex (A ⊓ B) * B.relIndex A = C.relIndex A := by
    rw [← Subgroup.inf_relIndex_left A B]
    exact Subgroup.relIndex_mul_relIndex _ _ _ (le_inf hCA hCB) inf_le_left
  have hb : C.relIndex (A ⊓ B) * A.relIndex B = C.relIndex B := by
    rw [← Subgroup.inf_relIndex_right A B]
    exact Subgroup.relIndex_mul_relIndex _ _ _ (le_inf hCA hCB) inf_le_right
  have hn := left_ne_zero_of_mul (ha.trans_ne hC)
  have hn' : (C.relIndex (A ⊓ B) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← ha, ← hb, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hn']
  rfl

set_option maxHeartbeats 3800000 in
theorem ratio_trans {A B C : Subgroup G} (hAB : A.Commensurable B)
    (hBC : B.Commensurable C) : ratio A B * ratio B C = ratio A C := by
  let D := (A ⊓ B) ⊓ C
  have hAC := hAB.trans hBC
  have hDA : D ≤ A := inf_le_left.trans inf_le_left
  have hDB : D ≤ B := inf_le_left.trans inf_le_right
  have hDC : D ≤ C := inf_le_right
  have hn : D.Commensurable B :=
    (hAB.inf_left (.refl B)).inf_left hBC.symm
  have hna := (hn.trans hAB.symm).1.relIndex_ne_zero
  have hnb := hn.1.relIndex_ne_zero
  have hb : (D.relIndex B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnb
  rw [ratio_common hAB hDA hDB hna, ratio_common hBC hDB hDC hnb,
    ratio_common hAC hDA hDC hna]
  field_simp

set_option maxHeartbeats 3800000 in
theorem ratio_map (A B : Subgroup G) (e : G ≃* G) :
    ratio (A.map e.toMonoidHom) (B.map e.toMonoidHom) = ratio A B := by
  unfold ratio
  rw [Subgroup.relIndex_map_map_of_injective _ _ e.injective,
    Subgroup.relIndex_map_map_of_injective _ _ e.injective]

set_option maxHeartbeats 3800000 in
theorem ratio_refine {A B C : Subgroup G} (hAB : A.Commensurable B)
    (hCB : C ≤ B) (hC : C.relIndex B ≠ 0) :
    ratio A C * (C.relIndex B : ℂ) = ratio A B := by
  have hCB' : C.Commensurable B := ⟨⟨hC⟩, ⟨by rw [Subgroup.relIndex_eq_one.mpr hCB]; decide⟩⟩
  have h := ratio_trans (hAB.trans hCB'.symm) hCB'
  simpa only [ratio, Subgroup.relIndex_eq_one.mpr hCB, Nat.cast_one, div_one] using h

set_option maxHeartbeats 3800000 in
theorem quotient_sum_refine {A B C : Subgroup G} (hAB : A.Commensurable B)
    (hCB : C ≤ B) (hC : C.relIndex B ≠ 0) (F : G → ℂ)
    (hF : ∀ x y : G, x⁻¹*y ∈ B → F x = F y) (z : ℂ) :
    HasSum (fun x : G ⧸ B => ratio A B * F (Quotient.out x)) z ↔
    HasSum (fun x : G ⧸ C => ratio A C * F (Quotient.out x)) z := by
  let I := B ⧸ C.subgroupOf B
  have hI : Nat.card I = C.relIndex B := rfl
  have : Finite I := Nat.finite_of_card_ne_zero (hI.trans_ne hC)
  let : Fintype I := Fintype.ofFinite I
  have hcard : Fintype.card I = C.relIndex B := by rw [← Nat.card_eq_fintype_card]; exact hI
  let E : (G ⧸ C) ≃ (G ⧸ B) × I := Subgroup.quotientEquivProdOfLE hCB
  let f := fun x : G ⧸ B => ratio A C * F x.out
  let g := fun y : (G ⧸ B) × I => f y.1
  have he : (fun x : G ⧸ C => ratio A C * F (Quotient.out x)) = g ∘ E := by
    funext x
    change ratio A C * F x.out = ratio A C * F ((E x).1.out)
    congr 1
    apply hF
    apply QuotientGroup.eq.mp
    rw [QuotientGroup.out_eq']
    have hh : (E ((x.out : G) : G ⧸ C)).1 = (x.out : G ⧸ B) := rfl
    rw [QuotientGroup.out_eq'] at hh
    exact hh.symm
  rw [he, E.hasSum_iff]
  have ht (x : G ⧸ B) : HasSum (fun i : I => g (x,i)) (ratio A B * F x.out) := by
    convert hasSum_fintype (fun i : I => g (x,i)) using 1
    simp only [g, f, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
      ← ratio_refine hAB hCB hC]
    ring
  constructor
  · intro hh
    have hne := ratio_ne hAB
    have hf : Summable f := by
      have hg := hh.summable.mul_left (ratio A C / ratio A B)
      convert hg using 1
      funext x
      unfold f
      field_simp
    have hg : Summable g := by
      have h := (summable_norm_iff.mpr hf).mul_of_nonneg
        (hasSum_fintype (fun _ : I => (1 : ℝ))).summable (fun _ => norm_nonneg _)
        (fun _ => zero_le_one)
      apply Summable.of_norm
      simpa only [g, mul_one] using h
    have hz : ∑' y, g y = z := by
      rw [hg.tsum_prod, ← hh.tsum_eq]
      exact tsum_congr fun x => (ht x).tsum_eq
    exact hz ▸ hg.hasSum
  · intro hh
    have hg : Summable (fun x => ∑' i : I, g (x,i)) := hh.summable.prod
    have heq : (fun x : G ⧸ B => ∑' i : I, g (x,i)) =
        (fun x : G ⧸ B => ratio A B * F x.out) := funext fun x => (ht x).tsum_eq
    rw [← heq]
    have hz := hh.summable.tsum_prod
    rw [hh.tsum_eq] at hz
    rw [hz]
    exact hg.hasSum

end Volume

section CompactIndex

variable {G : Type} [Group G]

set_option maxHeartbeats 3800000 in
theorem fiber_commensurable (C N L : Subgroup G) (hL : L ≤ C)
    (hi : (L.subgroupOf C).FiniteIndex) (g : G)
    (hg : C.Commensurable (C.map (MulAut.conj g).toMonoidHom)) :
    (C.comap N.subtype).Commensurable (fiber N L g) := by
  have h : C.Commensurable L := ⟨⟨by rw [Subgroup.relIndex_eq_one.mpr hL]; decide⟩, ⟨hi.index_ne_zero⟩⟩
  exact (hg.trans (h.map (MulAut.conj g).toMonoidHom)).comap N.subtype

set_option maxHeartbeats 3800000 in
theorem fiber_le {N L H : Subgroup G} (h : H ≤ L) (g : G) :
    fiber N H g ≤ fiber N L g := Subgroup.comap_mono (Subgroup.map_mono h)

set_option maxHeartbeats 3800000 in
theorem common_weight_sum {C N L B : Subgroup G} (g w : G)
    (hL : L ≤ C) (hi : (L.subgroupOf C).FiniteIndex)
    (hg : C.Commensurable (C.map (MulAut.conj g).toMonoidHom))
    (hB : B ≤ L) (hbi : (B.subgroupOf C).FiniteIndex)
    (F : G → ℂ) (hF : ∀ x, ∀ l ∈ L, F (x*l) = F x) (z : ℂ) :
    HasSum (fun i : N ⧸ fiber N L g => weight C N L g * F (w * (Quotient.out i).val * g)) z ↔
    HasSum (fun i : N ⧸ fiber N B g => weight C N B g * F (w * (Quotient.out i).val * g)) z := by
  have h := fiber_commensurable C N L hL hi g hg
  have h' := fiber_commensurable C N B (hB.trans hL) hbi g hg
  exact quotient_sum_refine h (fiber_le hB g) (h'.symm.trans h).1.relIndex_ne_zero
    (fun x => F (w*x.val*g)) (fun x y he => fiber_congr N L F hF w g x y (QuotientGroup.eq.mpr he)) z

end CompactIndex

section SmallConjugates

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

set_option maxHeartbeats 3800000 in
theorem close_conjugates (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (g : bigU σ n) (l : ℕ) :
    ∃ m : ℕ, ∀ u ∈ congruence σ n (tpow k K m), Near (tpow k K l) (g*u*g⁻¹) := by
  classical
  let f := fun p : (Fin (n+2) × Fin (n+2)) × (Fin (n+2) × Fin (n+2)) =>
    g.val.val p.1.1 p.1.2 * (g⁻¹).val.val p.2.1 p.2.2
  choose b hb using fun p => eventually_deep hdeg hσ (f p) l
  let m := Finset.univ.sup b
  refine ⟨m, ?_⟩
  intro u hu i j
  change Deep k _ ((g.val.val * u.val.val * (g⁻¹).val.val - 1) i j)
  rw [show g.val.val * u.val.val * (g⁻¹).val.val - 1 =
      g.val.val * (u.val.val - 1) * (g⁻¹).val.val by
    rw [mul_sub, mul_one, sub_mul, show g.val.val * (g⁻¹).val.val = 1 from g.val.val_inv],
    Matrix.mul_apply]
  apply deep_sum
  intro a _
  rw [Matrix.mul_apply, Finset.sum_mul]
  apply deep_sum
  intro c _
  obtain ⟨y, hy, he⟩ := hu.2 c a
  have hd := hb ((i,c),(a,j)) m (Finset.le_sup (f := b) (Finset.mem_univ _))
  rw [he]
  rw [show g.val.val i c * (tpow k K m * y) * (g⁻¹).val.val a j =
        tpow k K m * f ((i,c),(a,j)) * y by dsimp only [f];ring]
  exact hd.mul hy
set_option maxHeartbeats 3800000 in
theorem small_conjugate (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (g : bigU σ n) (l : ℕ) :
    ∃ m : ℕ, ∀ u ∈ congruence σ n (tpow k K m), g*u*g⁻¹ ∈ congruence σ n (tpow k K l) := by
  obtain ⟨m, hm⟩ := close_conjugates hdeg hσ g l
  refine ⟨m, fun u hu => ⟨?_, hm u hu⟩⟩
  let a := g*u*g⁻¹
  have ha : Near (tpow k K l) a := hm u hu
  have hb : Near (tpow k K l) a⁻¹ := by
    unfold a
    rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
    exact hm u⁻¹ ((congruence _ _ _).inv_mem hu)
  obtain ⟨v, hv, he⟩ := compact_matrix σ a.val.val (a⁻¹).val.val
    (near_integral (tpow_mem _ _ _) ha) (near_integral (tpow_mem _ _ _) hb)
    a.val.val_inv (preserves σ (form n K) a.property)
  have heq : v = a := Subtype.ext (Units.ext he)
  change a ∈ bigK σ n
  exact heq ▸ hv

set_option maxHeartbeats 3800000 in
theorem compact_commensurable (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (g : bigU σ n) :
    (bigK σ n).Commensurable ((bigK σ n).map (MulAut.conj g).toMonoidHom) := by
  let C := bigK σ n
  have h (v : bigU σ n) : C.relIndex (C.map (MulAut.conj v).toMonoidHom) ≠ 0 := by
    obtain ⟨m, hm⟩ := small_conjugate hdeg hσ v 0
    have hi := congruence_finite_index σ n (tpow_mem k K m) (tpow_ne k K m)
    let e := (MulAut.conj v).toMonoidHom
    have hsub : (congruence σ n (tpow k K m)).map e ≤ C := by
      rintro _ ⟨u, hu, rfl⟩; exact (hm u hu).1
    intro hz
    have h0 := Subgroup.relIndex_eq_zero_of_le_left hsub hz
    rw [Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj v).injective] at h0
    exact hi.index_ne_zero h0
  refine ⟨⟨h g⟩, ⟨?_⟩⟩
  have he : (C.map (MulAut.conj g).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom = C := by
    rw [Subgroup.map_map, show (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom =
      MonoidHom.id _ by apply MonoidHom.ext; intro x; change g⁻¹*(g*x*g⁻¹)*(g⁻¹)⁻¹=x; group, Subgroup.map_id]
  change (C.map (MulAut.conj g).toMonoidHom).relIndex C ≠ 0
  rw [← Subgroup.relIndex_map_map_of_injective _ _ (f := (MulAut.conj g⁻¹).toMonoidHom)
    (MulAut.conj g⁻¹).injective, he]
  exact h g⁻¹

end SmallConjugates

section Jacobian

variable {G : Type} [Group G] {N C L : Subgroup G}

set_option maxHeartbeats 3800000 in
theorem fiber_iff (N L : Subgroup G) (g : G) (x : N) :
    x ∈ fiber N L g ↔ g⁻¹ * x.val * g ∈ L := by
  constructor
  · rintro ⟨y, hy, he⟩
    change g*y*g⁻¹ = x.val at he
    rw [← he, show g⁻¹ * (g*y*g⁻¹) * g = y by group]
    exact hy
  · intro h
    refine ⟨_, h, ?_⟩
    change g * (g⁻¹*x.val*g) * g⁻¹ = x.val
    group

set_option maxHeartbeats 3800000 in
theorem fiber_compact_eq (N : Subgroup G) {v : G} (hv : v ∈ C) :
    fiber N C v = C.comap N.subtype := by
  ext x
  rw [fiber_iff, Subgroup.mem_comap]
  change v⁻¹*x.val*v ∈ C ↔ x.val ∈ C
  constructor
  · intro h
    have hh := C.mul_mem (C.mul_mem hv h) (C.inv_mem hv)
    rwa [show v * (v⁻¹*x.val*v) * v⁻¹ = x.val by group] at hh
  · exact fun h => C.mul_mem (C.mul_mem (C.inv_mem hv) h) hv

set_option maxHeartbeats 3800000 in
noncomputable def modulus (C N : Subgroup G) (g : G) : ℂ :=
  ratio (C.comap N.subtype) (fiber N C g)

set_option maxHeartbeats 3800000 in
theorem modulus_compact (N : Subgroup G) {v : G} (hv : v ∈ C) : modulus C N v = 1 := by
  rw [modulus, fiber_compact_eq N hv, ratio_self]

set_option maxHeartbeats 3800000 in
theorem fiber_map {v : G} (e : N ≃* N) (he : ∀ x, (e x).val = v*x.val*v⁻¹)
    (L : Subgroup G) (g : G) : (fiber N L g).map e.toMonoidHom = fiber N L (v*g) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [fiber_iff]
    change (v*g)⁻¹ * (e y).val * (v*g) ∈ L
    rw [he, show (v*g)⁻¹ * (v*y.val*v⁻¹) * (v*g) = g⁻¹*y.val*g by group]
    exact (fiber_iff _ _ _ _).mp hy
  · intro hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    have h := he (e.symm x)
    rw [e.apply_symm_apply] at h
    rw [fiber_iff, h, show (v*g)⁻¹ * (v*(e.symm x).val*v⁻¹) * (v*g) =
      g⁻¹*(e.symm x).val*g by group] at hx
    exact (fiber_iff _ _ _ _).mpr hx

set_option maxHeartbeats 3800000 in
theorem weight_shift (C N L : Subgroup G)
    (hcomm : ∀ g, C.Commensurable (C.map (MulAut.conj g).toMonoidHom))
    (hL : L ≤ C) (hi : (L.subgroupOf C).FiniteIndex)
    {v : G} (hv : v ∈ Subgroup.normalizer (N : Set G)) (g : G) :
    weight C N L (v*g) = modulus C N v * weight C N L g := by
  obtain ⟨e, he⟩ := normalizing_equiv hv
  let A := C.comap N.subtype
  have hv' : A.Commensurable (fiber N C v) := (hcomm v).comap N.subtype
  have hf : A.Commensurable (fiber N L g) := fiber_commensurable C N L hL hi g (hcomm g)
  have hmap : A.map e.toMonoidHom = fiber N C v := by
    have hh := fiber_map e he C 1
    rw [mul_one, fiber_compact_eq _ C.one_mem] at hh
    exact hh
  change ratio A (fiber N L (v*g)) = ratio A (fiber N C v) * ratio A (fiber N L g)
  rw [← fiber_map e he, ← ratio_map A (fiber N L g) e, hmap]
  exact (ratio_trans hv' (by rw [← hmap]; exact hf.map _)).symm

set_option maxHeartbeats 3800000 in
theorem modulus_mul (C N : Subgroup G)
    (hcomm : ∀ g, C.Commensurable (C.map (MulAut.conj g).toMonoidHom))
    {v : G} (hv : v ∈ Subgroup.normalizer (N : Set G)) (g : G) :
    modulus C N (v*g) = modulus C N v * modulus C N g := by
  have h : (C.subgroupOf C).FiniteIndex := by rw [Subgroup.subgroupOf_self]; infer_instance
  exact weight_shift C N C hcomm le_rfl h hv g

set_option maxHeartbeats 3800000 in
theorem modulus_ne (C N : Subgroup G)
    (hcomm : ∀ g, C.Commensurable (C.map (MulAut.conj g).toMonoidHom)) (g : G) :
    modulus C N g ≠ 0 := ratio_ne ((hcomm g).comap N.subtype)

set_option maxHeartbeats 3800000 in
theorem modulus_re_pos (C N : Subgroup G)
    (hcomm : ∀ g, C.Commensurable (C.map (MulAut.conj g).toMonoidHom)) (g : G) :
    0 < (modulus C N g).re := by
  have h := (hcomm g).comap N.subtype
  have h₁ := h.1.relIndex_ne_zero
  have h₂ := h.2.relIndex_ne_zero
  unfold modulus ratio fiber
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  positivity

end Jacobian

section Modulus

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

omit [Fintype k] [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K] in
set_option maxHeartbeats 3800000 in
theorem normalizer_of_equiv {G : Type} [Group G] {N : Subgroup G} {g : G}
    (e : N ≃* N) (he : ∀ x, (e x).val = g*x.val*g⁻¹) :
    g ∈ Subgroup.normalizer (N : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    exact (he ⟨x, hx⟩) ▸ (e ⟨x, hx⟩).property
  · intro hx
    let y : N := ⟨_, hx⟩
    have h := he (e.symm y)
    rw [e.apply_symm_apply] at h
    change g*x*g⁻¹ = _ at h
    have hy : x = (e.symm y).val := mul_left_cancel (mul_right_cancel h)
    rw [hy]; exact (e.symm y).property

set_option maxHeartbeats 3800000 in
theorem modulus_dilation (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl)
    {m : bigU σ n} {e : unip σ n ≃* unip σ n}
    (hem : ∀ u, (e u).val = m*u.val*m⁻¹) (he : Dilates e) :
    modulus (bigK σ n) (unip σ n) m =
      (((Fintype.card k ^ (2*(n+1)) : ℕ) : ℂ))⁻¹ := by
  let A := (bigK σ n).comap (unip σ n).subtype
  let D := rootLevel σ n 2
  let B := D.map e.toMonoidHom
  have hDA : D.Commensurable A := by
    have hfi := congruence_finite_index σ n (tpow_mem k K 2) (tpow_ne k K 2)
    have h : (congruence σ n (tpow k K 2)).Commensurable (bigK σ n) :=
      ⟨⟨hfi.index_ne_zero⟩, ⟨by rw [Subgroup.relIndex_eq_one.mpr (congruence_le _ _ _)]; decide⟩⟩
    exact h.comap (unip σ n).subtype
  have hmap : A.map e.toMonoidHom = fiber (unip σ n) (bigK σ n) m := by
    have hh := fiber_map e hem (bigK σ n) 1
    rw [mul_one, fiber_compact_eq _ (bigK σ n).one_mem] at hh
    exact hh
  have hA : A.Commensurable (A.map e.toMonoidHom) := by
    rw [hmap]
    exact (compact_commensurable hdeg hσ m).comap (unip σ n).subtype
  have hBD : B ≤ D := he.into 2
  have hi : B.relIndex D = Fintype.card k ^ (2*(n+1)) :=
    dilation_index ho hdeg hσ le_rfl he
  have hi0 : B.relIndex D ≠ 0 := hi.trans_ne (by positivity)
  have h₁ := ratio_refine hDA.symm hBD hi0
  have h₂ := ratio_trans hA (hDA.symm.map e.toMonoidHom)
  rw [ratio_map] at h₂
  change ratio A (A.map e.toMonoidHom) * ratio A D = ratio A B at h₂
  change ratio A (fiber (unip σ n) (bigK σ n) m) = _
  rw [← hmap, ← hi]
  have hnz := ratio_ne hDA.symm
  apply mul_right_cancel₀ hnz
  rw [h₂, inv_mul_eq_div, eq_div_iff (Nat.cast_ne_zero.mpr hi0)]
  exact h₁

set_option maxHeartbeats 3800000 in
theorem modulus_unip (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) {u : bigU σ n} (hu : u ∈ unip σ n) :
    modulus (bigK σ n) (unip σ n) u = 1 := by
  obtain ⟨m, e, _, hem, he⟩ := dilation_data (n := n) σ
  have hm := normalizer_of_equiv e hem
  have hc := compact_commensurable hdeg hσ (n := n)
  let δ := modulus (bigK σ n) (unip σ n)
  have hstep (x : unip σ n) : δ (e x).val = δ x.val := by
    have hv := Subgroup.le_normalizer (e x).property
    apply mul_right_cancel₀ (modulus_ne _ _ hc m)
    unfold δ
    rw [← modulus_mul _ _ hc hv, hem, inv_mul_cancel_right,
      modulus_mul _ _ hc hm, mul_comm]
  obtain ⟨j, hj⟩ := he.reaches hdeg hσ 1 ⟨u, hu⟩
  have hit (i : ℕ) : δ (e^[i] ⟨u,hu⟩).val = δ u := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hstep, ih]
  rw [← show δ (e^[j] ⟨u,hu⟩).val = modulus (bigK σ n) (unip σ n) u from hit j]
  exact modulus_compact _ (congruence_le σ n _ hj)

end Modulus
section Absolute

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

omit [Fintype k] in
set_option maxHeartbeats 3800000 in
theorem norm_quadratic (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (x : K) :
    algebraMap (LaurentSeries k) K (Algebra.norm (LaurentSeries k) x) = σ x * x := by
  classical
  have : Algebra.IsQuadraticExtension (LaurentSeries k) K := ⟨hdeg⟩
  have hne : σ ≠ 1 := hσ
  have h : ({σ, 1} : Finset (K ≃ₐ[LaurentSeries k] K)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
    simp [hne]
  rw [Algebra.norm_eq_prod_automorphisms, ← h, Finset.prod_insert (by simp [hne]),
    Finset.prod_singleton]
  rfl

omit [Algebra.IsSeparable (LaurentSeries k) K] in
set_option maxHeartbeats 3800000 in
theorem absK_order (k : Type) [Field k] [Fintype k] {K : Type} [Field K]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K] (a : Kˣ) :
    absK k a = (Fintype.card k : ℝ) ^ (-(Algebra.norm (LaurentSeries k) (a : K)).order) := by
  have h : Algebra.norm (LaurentSeries k) (a : K) ≠ 0 := Algebra.norm_ne_zero_iff.mpr a.ne_zero
  have hd : ∀ (x : WithTop ℤ) (hx : x ≠ ⊤) (i : ℤ), x = ↑i → x.untop hx = i := by
    intro x hx i h'
    subst x
    rfl
  unfold absK
  rw [hd _ _ (Algebra.norm (LaurentSeries k) (a : K)).order (HahnSeries.order_eq_orderTop_of_ne_zero h).symm]

set_option maxHeartbeats 3800000 in
theorem absK_integral (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) {a : Kˣ} (ha : absK k a = 1) : (a : K) ∈ ints k K := by
  let x := Algebra.norm (LaurentSeries k) (a : K)
  have hq : 1 < (Fintype.card k : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := k)
  have hz : x.order = 0 := by
    rw [absK_order] at ha
    have h : -x.order = 0 := (zpow_right_strictMono₀ hq).injective (ha.trans (zpow_zero _).symm)
    exact neg_eq_zero.mp h
  apply integral_of_prod hdeg σ hσ
  rw [← norm_quadratic hdeg hσ]
  apply base_integral
  apply (LaurentSeries.val_le_one_iff_eq_coe k x).mpr
  exact ⟨x.powerSeriesPart, by
    simpa only [hz, neg_zero, ← HahnSeries.C_apply, map_one, one_mul] using
      (LaurentSeries.ofPowerSeries_powerSeriesPart x)⟩

set_option maxHeartbeats 3800000 in
theorem absK_sigma (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (a : Kˣ) :
    absK k (Units.map σ.toRingHom.toMonoidHom a) = absK k a := by
  have h : Algebra.norm (LaurentSeries k) (σ (a : K)) =
      Algebra.norm (LaurentSeries k) (a : K) := by
    apply (algebraMap (LaurentSeries k) K).injective
    rw [norm_quadratic hdeg hσ, norm_quadratic hdeg hσ, aut_involutive hdeg σ, mul_comm]
  rw [absK_order, absK_order]
  change (Fintype.card k : ℝ) ^ (-(Algebra.norm (LaurentSeries k) (σ (a : K))).order) = _
  rw [h]

omit [Algebra.IsSeparable (LaurentSeries k) K] in
set_option maxHeartbeats 3800000 in
theorem absK_inv (k : Type) [Field k] [Fintype k] {K : Type} [Field K]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K] (a : Kˣ) :
    absK k a⁻¹ = (absK k a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← absK_mul, inv_mul_cancel, absK_order]
  simp

omit [Algebra.IsSeparable (LaurentSeries k) K] in
set_option maxHeartbeats 3800000 in
theorem absK_zpow (k : Type) [Field k] [Fintype k] {K : Type} [Field K]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K] (a : Kˣ) (j : ℤ) :
    absK k (a ^ j) = absK k a ^ j := by
  let F : Kˣ →* ℝˣ := {
    toFun := fun a => Units.mk0 (absK k a) (absK_pos k a).ne'
    map_one' := by apply Units.ext; change absK k (1 : Kˣ) = 1; rw [absK_order]; simp
    map_mul' := fun a b => Units.ext (absK_mul k a b) }
  have h := congrArg Units.val (map_zpow F a j)
  rw [Units.val_zpow_eq_zpow_val] at h
  exact h

end Absolute

section DiagonalPower

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

set_option maxHeartbeats 3800000 in
theorem diagonal_zpow {m : bigU σ n} {d : Fin (n+2) → K}
    (he : m.val.val = diagonal d) (j : ℤ) :
    (m^j).val.val = diagonal (fun i => d i ^ j) := by
  have h (r : ℕ) : (m^r).val.val = diagonal (fun i => d i ^ r) := by
    induction r with
    | zero => simp [diagonal_one]
    | succ r ih =>
      rw [pow_succ]
      change (m^r).val.val * m.val.val = _
      rw [ih, he, diagonal_mul_diagonal]
      simp only [pow_succ]
  cases j with
  | ofNat j => simpa using h j
  | negSucc j =>
    rw [zpow_negSucc, diagonal_inverse (h _)]
    simp only [zpow_negSucc]

set_option maxHeartbeats 3800000 in
theorem modulus_zpow {G : Type} [Group G] (C N : Subgroup G)
    (hcomm : ∀ g, C.Commensurable (C.map (MulAut.conj g).toMonoidHom))
    {v : G} (hv : v ∈ Subgroup.normalizer (N : Set G)) (j : ℤ) :
    modulus C N (v^j) = modulus C N v ^ j := by
  let F : Subgroup.normalizer (N : Set G) →* ℂˣ := {
    toFun := fun x => Units.mk0 (modulus C N x.val) (modulus_ne C N hcomm _)
    map_one' := Units.ext (modulus_compact N C.one_mem)
    map_mul' := fun x y => Units.ext (modulus_mul C N hcomm x.property y.val) }
  have h := congrArg Units.val (map_zpow F ⟨v,hv⟩ j)
  rw [Units.val_zpow_eq_zpow_val] at h
  exact h

end DiagonalPower

section LeviMeasure

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

set_option maxHeartbeats 3800000 in
noncomputable def firstT (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K] : Kˣ :=
  Units.mk0 (tpow k K 1) (tpow_ne k K 1)

omit [Algebra.IsSeparable (LaurentSeries k) K] in
set_option maxHeartbeats 3800000 in
theorem absK_first (hdeg : Module.finrank (LaurentSeries k) K = 2) :
    absK k (firstT k K) = (Fintype.card k : ℝ)^(-(2 : ℤ)) := by
  have h : (Algebra.norm (LaurentSeries k) (firstT k K : K)).orderTop = ↑(2 : ℤ) := by
    change (Algebra.norm (LaurentSeries k) (algebraMap (LaurentSeries k) K
      (HahnSeries.single ((1 : ℕ) : ℤ) (1 : k)))).orderTop = _
    rw [Algebra.norm_algebraMap, hdeg, HahnSeries.single_pow, one_pow,
      HahnSeries.orderTop_single one_ne_zero]
    norm_num
  have he : ∀ (x : WithTop ℤ) (hx : x ≠ ⊤), x = ↑(2 : ℤ) → x.untop hx = 2 := by
    intro x hx h'
    subst x
    rfl
  unfold absK
  rw [he _ _ h]


end LeviMeasure
section WeylFlip

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

set_option maxHeartbeats 3800000 in
noncomputable def flipUnit (σ : K ≃ₐ[LaurentSeries k] K) (a : Kˣ) :=
  (Units.map σ.toRingHom.toMonoidHom a)⁻¹

set_option maxHeartbeats 3800000 in
theorem dual_revert (hdeg : Module.finrank (LaurentSeries k) K = 2)
    {χ ψ : Kˣ →* ℂˣ} (hd : ∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹)
    (a : Kˣ) : χ a = (ψ (Units.map σ.toRingHom.toMonoidHom a))⁻¹ := by
  have he : Units.map σ.toRingHom.toMonoidHom (Units.map σ.toRingHom.toMonoidHom a) = a :=
    Units.ext (aut_involutive hdeg σ a.val)
  rw [hd, he, inv_inv]

set_option maxHeartbeats 3800000 in
theorem inducing_switch [Fintype k] (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) {χ ψ : Kˣ →* ℂˣ}
    (hd : ∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹)
    (n : ℕ) (s : ℂ) (a : Kˣ) :
    (absK k a : ℂ) ^ (n+1) * inducing χ k n s (flipUnit σ a) = inducing ψ k n (-s) a := by
  let b := ((↑(n+1 : ℕ) : ℂ)/2)
  have hx : (absK k a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (absK_pos k a).ne'
  have hi : ((absK k a : ℂ)^(s+b)) * (((absK k a)⁻¹ : ℝ) : ℂ)^(s+b) = 1 := by
    rw [← Complex.mul_cpow_ofReal_nonneg (absK_pos k _).le (inv_pos.mpr (absK_pos k _)).le,
      ← Complex.ofReal_mul, mul_inv_cancel₀ (absK_pos k a).ne', Complex.ofReal_one,
      Complex.one_cpow]
  have hp : (absK k a : ℂ) ^ (n+1) = ((absK k a : ℂ)^(-s+b))*((absK k a : ℂ)^(s+b)) := by
    rw [← Complex.cpow_add _ _ hx, show -s + b + (s + b) = (↑(n+1 : ℕ) : ℂ) by unfold b; ring,
      Complex.cpow_natCast]
  rw [inducing, inducing, flipUnit, map_inv, hd, absK_inv, absK_sigma hdeg hσ, hp]
  change _ * (_ * (((absK k a)⁻¹ : ℝ) : ℂ)^(s+b)) = _ * (absK k a : ℂ)^(-s+b)
  rw [mul_mul_mul_comm, hi, mul_one, mul_comm]

end WeylFlip

section Covariance

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}


set_option maxHeartbeats 3800000 in
def Flat (τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)) (ψ : Kˣ →* ℂˣ)
    (f : ℂ → bigU σ n → V) : Prop :=
  (∃ L, OpenAt k (bigU σ n) L ∧ ∀ s g, ∀ t ∈ L, f s (g*t) = f s g) ∧
  Covariant τ ψ f ∧ ∀ s t, ∀ g ∈ bigK σ n, f s g = f t g

abbrev Operator (τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)) (w : bigU σ n)
    (ψ : Kˣ →* ℂˣ) (Q : Polynomial ℂ) (M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V) :=
  HigherRank.Intertwines (OpenAt k (smallGroup σ n)) τ (Fintype.card k) (OpenAt k (bigU σ n))
    (bigK σ n) (unip σ n) w (Flat τ ψ) Q M

set_option maxHeartbeats 3800000 in
def Induced (τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)) (χ : Kˣ →* ℂˣ) (s : ℂ)
    (F : bigU σ n → V) : Prop :=
  ∀ m a h, Levi m a h → ∀ u ∈ unip σ n, ∀ g,
    F (m*u*g) = inducing χ k n s a • τ h (F g)

omit [Algebra.IsSeparable (LaurentSeries k) K] in
set_option maxHeartbeats 3800000 in
theorem Flat.induced (hf : Flat τ χ f) (s : ℂ) : Induced τ χ s (f s) := hf.2.1 s

omit [Algebra.IsSeparable (LaurentSeries k) K] in
set_option maxHeartbeats 3800000 in
theorem inducing_laurent (χ : Kˣ →* ℂˣ) (k : Type) [Field k] [Fintype k]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K] (n : ℕ) (a : Kˣ) :
    Laurent (Fintype.card k) (fun s => inducing χ k n s a) := by
  let j := (Algebra.norm (LaurentSeries k) (a : K)).order
  have hq := Fintype.one_lt_card (α := k)
  have hx := Complex.ofReal_ne_zero.mpr (absK_pos k a).ne'
  refine ⟨j, Polynomial.C ((χ a : ℂ) * ((absK k a : ℂ)^((↑(n+1 : ℕ) : ℂ)/2))), ?_⟩
  intro s
  dsimp only
  rw [inducing, Polynomial.eval_C, Complex.cpow_add _ _ hx, absK_order, parameter_zpow hq]
  unfold j
  ring

set_option maxHeartbeats 3800000 in
theorem Induced.eq_of_compact (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) {s : ℂ} {F G : bigU σ n → V}
    (hF : Induced τ χ s F) (hG : Induced τ χ s G)
    (he : ∀ v ∈ bigK σ n, F v = G v) : F = G := by
  funext g
  obtain ⟨m,a,h,hm,u,hu,v,hv,rfl⟩ := iwasawa_levi hdeg hσ g
  rw [hF _ _ _ hm _ hu, hG _ _ _ hm _ hu, he v hv]

end Covariance

section Separation

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}

omit [Fintype k] [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K] in
set_option maxHeartbeats 3800000 in
theorem dilation_levi {t : bigU σ n} (ht : t.val.val = diagonal (torus n (tpow k K 1)⁻¹)) :
    Levi t (firstT k K) 1 := by
  unfold Levi
  rw [ht]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [torus, firstT]
  · simp [torus, firstT, tpow_fixed]
  · intro i j
    change _ = (1 : Matrix (Fin n) (Fin n) K) i j
    by_cases h : i = j
    · subst j
      rw [diagonal_apply_eq, Matrix.one_apply_eq]
      simp [torus, i.isLt.ne]
    · have hne : mid n i ≠ mid n j := by intro he; apply h; unfold mid at he; simp at he; omega
      rw [diagonal_apply_ne _ hne, Matrix.one_apply_ne h]
  · intro i j hij
    exact diagonal_apply_ne _ (by omega)

omit [Algebra.IsSeparable (LaurentSeries k) K] in
set_option maxHeartbeats 3800000 in
theorem inducing_ne (χ : Kˣ →* ℂˣ) (k : Type) [Field k] [Fintype k]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K]
    (n : ℕ) (s : ℂ) (a : Kˣ) : inducing χ k n s a ≠ 0 :=
  mul_ne_zero (χ a).ne_zero (Complex.cpow_ne_zero_iff.mpr
    (Or.inl (Complex.ofReal_ne_zero.mpr (absK_pos k a).ne')))

omit [Algebra.IsSeparable (LaurentSeries k) K] in
set_option maxHeartbeats 3800000 in
theorem regular_separation (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ)
    (hd : factor (χ (squareT k K) : ℂ) ∣ Q)
    {s : ℂ} (hs : Q.eval (parameter (Fintype.card k) s) ≠ 0) :
    ((Fintype.card k ^ (2*(n+1)) : ℕ) : ℂ) * inducing χ k n s (firstT k K) ≠
      inducing χ k n s (flipUnit σ (firstT k K)) := by
  let b := flipUnit σ (firstT k K)
  let d := Fintype.card k ^ (2*(n+1))
  have h₁ : squareT k K * b = firstT k K := by
    apply Units.ext
    change tpow k K 2 * ((Units.map σ.toRingHom.toMonoidHom (firstT k K))⁻¹ : Kˣ).val = _
    rw [Units.val_inv_eq_inv_val]
    change tpow k K 2 * (σ (tpow k K 1))⁻¹ = tpow k K 1
    rw [tpow_fixed, tpow_add k K 1 1, mul_inv_cancel_right₀ (tpow_ne k K 1)]
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ Fintype.card_pos.ne')
  intro h
  have ha : (χ (squareT k K) : ℂ) * parameter (Fintype.card k) s ^ 4 = 1 := by
    apply mul_right_cancel₀ (inducing_ne χ k n s b)
    rw [one_mul]
    refine Eq.trans ?_ (show (d : ℂ) * inducing χ k n s (firstT k K) = inducing χ k n s b from h)
    rw [← h₁, inducing_scale hdeg]
    change _ = (d : ℂ) * (_ / d * _)
    rw [← mul_assoc, mul_div_cancel₀ _ hd0]
  obtain ⟨R,rfl⟩ := hd
  apply hs
  simp [factor, ha]

end Separation

end UnitaryV4
namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {m n : ℕ}

set_option maxHeartbeats 3800000 in
theorem mem_compact {g : bigU σ n} (h : ∀ i j, g.val.val i j ∈ ints k K) :
    g ∈ bigK σ n := by
  obtain ⟨v,hv,he⟩ := compact_of_gram (gram_big g) h
  exact (show v = g from Subtype.ext (Units.ext he)) ▸ hv

set_option maxHeartbeats 3800000 in
theorem small_mem {g : smallGroup σ n} (h : ∀ i j, g.val.val i j ∈ ints k K) :
    g ∈ smallCompact σ n := by
  have hq := preserves σ _ g.property
  have ha := (gram_iff σ _ anti_apply _).mp hq
  obtain ⟨t,ht,he⟩ := small_matrix σ g.val.val (reflection σ g.val.val) h
    (fun i j => conjugate_integral σ (h j.rev i.rev))
    (mul_eq_one_comm.mp (gram_inv ha)) hq
  exact (show t = g from Subtype.ext (Units.ext he)) ▸ ht

set_option maxHeartbeats 3800000 in
noncomputable def centerMap (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) :
    smallGroup σ n →* bigU σ n := by
  have hm (g : smallGroup σ n) :=
    pad_gram g.val.val ((gram_iff σ _ anti_apply _).mp (preserves σ _ g.property))
  let f := fun g : smallGroup σ n =>
    (⟨⟨pad g.val.val,reflection σ _,mul_eq_one_comm.mp (gram_inv (hm g)),gram_inv (hm g)⟩,
      Subgroup.subset_closure ((gram_iff σ _ form_apply _).mpr (hm g))⟩ : bigU σ n)
  refine ⟨⟨f,?_⟩,?_⟩
  · apply Subtype.ext
    apply Units.ext
    change pad (1 : Matrix (Fin n) (Fin n) K) = 1
    ext i j
    rcases cases3 i with rfl | rfl | ⟨i,rfl⟩ <;>
      rcases cases3 j with rfl | rfl | ⟨j,rfl⟩ <;>
      simp [pad_zero,pad_zero',pad_far,pad_far',pad_mid,pin,Matrix.one_apply,Fin.ext_iff]
  · intro g h
    apply Subtype.ext
    apply Units.ext
    change pad (g.val.val * h.val.val) = pad g.val.val * pad h.val.val
    ext i j
    rw [Matrix.mul_apply,sum3]
    rcases cases3 i with rfl | rfl | ⟨i,rfl⟩ <;>
      rcases cases3 j with rfl | rfl | ⟨j,rfl⟩ <;>
      simp only [pad_zero,pad_zero',pad_far,pad_far',pad_mid,pin,mid_ne_zero,
        zero_ne_mid,mid_ne_far,far_ne_mid,zero_ne_far,far_ne_zero,↓reduceIte,zero_mul,
        mul_zero,one_mul,Finset.sum_const_zero,add_zero,zero_add,Matrix.mul_apply]

set_option maxHeartbeats 3800000 in
theorem center_coe (g : smallGroup σ n) :
    (centerMap σ n g).val.val = pad g.val.val := rfl

set_option maxHeartbeats 3800000 in
theorem center_levi (g : smallGroup σ n) : Levi (centerMap σ n g) 1 g := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [center_coe,pad_zero,pin_same];rfl
  · change (centerMap σ n g).val.val (far n) (far n) = _
    rw [center_coe,pad_far,pin_same];simp
  · rw [center_coe];exact pad_mid _
  · intro i j hu
    rw [center_coe,pad,Matrix.of_apply,dite_eq_right (by omega),pin,ite_eq_right (by omega)]

set_option maxHeartbeats 3800000 in
theorem center_compact {g : smallGroup σ n} (hg : g ∈ smallCompact σ n) :
    centerMap σ n g ∈ bigK σ n := by
  apply mem_compact
  intro i j
  rw [center_coe,pad,Matrix.of_apply]
  split
  · exact HigherRank.integral_entries hg _ _
  · unfold pin;split <;>simp

set_option maxHeartbeats 3800000 in
def ends (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) (a : Kˣ) (i : Fin (n+2)) :=
  if i.val = 0 then (a : K) else if i.val = n+1 then (σ a.val)⁻¹ else 1

set_option maxHeartbeats 3800000 in
theorem Levi.matrix {g : bigU σ n} {a : Kˣ} {h : smallGroup σ n} (hg : Levi g a h) :
    g.val.val = diagonal (ends σ n a) * pad h.val.val := by
  have hz := hg.1
  have hl : g.val.val (far n) (far n) = (σ a.val)⁻¹ := hg.2.1
  have hi := hg.2.2.1
  ext i j
  rw [diagonal_mul]
  rcases cases3 i with rfl | rfl | ⟨i,rfl⟩ <;>
    rcases cases3 j with rfl | rfl | ⟨j,rfl⟩ <;>
    simp only [pad_zero,pad_zero',pad_far,pad_far',pad_mid,pin,mid_ne_zero,zero_ne_mid,
      mid_ne_far,far_ne_mid,zero_ne_far,far_ne_zero,↓reduceIte,mul_zero,mul_one,hz,hl,hi]
  all_goals simp [ends,mid,far,Nat.ne_of_lt]
  all_goals apply hg.2.2.2 <;> simp [Fin.val_last] <;> omega

set_option maxHeartbeats 3800000 in
theorem Levi.diagonal {g : bigU σ n} {a : Kˣ} {h : smallGroup σ n} (hg : Levi g a h) :
    (g * (centerMap σ n h)⁻¹).val.val = Matrix.diagonal (ends σ n a) := by
  let t := centerMap σ n h
  change g.val.val * (t⁻¹).val.val = _
  rw [hg.matrix,← center_coe, Matrix.mul_assoc,show (centerMap σ n h).val.val * (t⁻¹).val.val = 1
    from t.val.val_inv,Matrix.mul_one]

set_option maxHeartbeats 3800000 in
theorem ends_integral (a : Kˣ) (ha : (a : K) ∈ ints k K) (ha' : (a : K)⁻¹ ∈ ints k K)
    (i : Fin (n+2)) : ends σ n a i ∈ ints k K := by
  unfold ends
  split
  · exact ha
  split
  · rw [← map_inv₀]; exact conjugate_integral σ ha'
  exact Subring.one_mem _

end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {m n : ℕ}

set_option maxHeartbeats 3800000 in
theorem small_eq_big (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) :
    smallGroup σ (n+2) = bigU σ n := by
  have e : anti (n+2) K = form n K := by ext i j;rw [anti_apply,form_apply]
  unfold smallGroup bigU
  rw [e]

/- A compact isometry reversing the full antidiagonal. -/
set_option maxHeartbeats 3800000 in
theorem reversal (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) :
    ∃ g ∈ bigK σ n, ∀ i j, g.val.val i j = pin i.rev j := by
  have hg : Gram σ (form n K) := by
    intro i j
    have hc (a : Fin (n+2)) : (fun x => form n K x a) = pin a.rev := by
      funext x; rw [form_apply,pin_rev,pin_swap]
    rw [hc,hc,left_pin,Fin.rev_rev,pin_rev,pin_swap]
  obtain ⟨g,hg',e⟩ := compact_of_gram hg (by
    intro i j
    rw [form_apply,pin];split <;>simp)
  exact ⟨g,hg',fun i j => by rw [e,form_apply]⟩

set_option maxHeartbeats 3800000 in
theorem reversal_mul {g t : bigU σ n}
    (hg : ∀ i j, g.val.val i j = pin i.rev j)
    {d : Fin (n+2) → K} (ht : t.val.val = diagonal d) :
    (g*t*g*t).val.val = diagonal (fun i => d i.rev * d i) := by
  change g.val.val * t.val.val * g.val.val * t.val.val = _
  rw [ht]
  ext i j
  rw [mul_diagonal, Matrix.mul_apply]
  simp only [mul_diagonal,hg,pin,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,↓reduceIte,Fin.rev_rev]
  by_cases e : i = j
  · subst j; simp
  simp [e]

variable [Fintype k] [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
include hdeg hσ

set_option maxHeartbeats 3800000 in
theorem ends_reverse_mem (a : Kˣ) (i : Fin (n+2)) :
    ends σ n a i.rev * ends σ n a i ∈ ints k K := by
  have h := conjugate_ratio hdeg hσ a.val
  rw [div_eq_mul_inv] at h
  rcases cases3 i with rfl | rfl | ⟨i,rfl⟩
  · rw [zero_rev,mul_comm]
    simpa [ends,far] using h
  · rw [far_rev]
    simpa [ends,far] using h
  · rw [mid_rev]
    have em (j : Fin n) : ends σ n a (mid n j) = 1 := by simp [ends,mid,j.isLt.ne]
    rw [em,em,mul_one]
    exact Subring.one_mem _

set_option maxHeartbeats 3800000 in
def TrivialOnIntegral {m : ℕ} (A : Subgroup (GeneralLinearGroup (Fin m) K))
    (δ : A → ℂ) (k : Type) [Field k] [Algebra (LaurentSeries k) K] : Prop :=
  (∀ x y, δ (x*y) = δ x * δ y) ∧ (∀ x, 0 < (δ x).re) ∧
  ∀ x, (∀ i j, x.val.val i j ∈ ints k K) → δ x = 1

set_option maxHeartbeats 3800000 in
theorem big_char_step
    (ih : ∀ δ : smallGroup σ n → ℂ, TrivialOnIntegral (smallGroup σ n) δ k → ∀ x, δ x = 1)
    (δ : bigU σ n → ℂ) (hd : TrivialOnIntegral (bigU σ n) δ k) (x : bigU σ n) : δ x = 1 := by
  obtain ⟨mul,pos,unit⟩ := hd
  have hu (x) (hx : x ∈ bigK σ n) : δ x = 1 := unit x (integral_entries hx)
  obtain ⟨g,a,h,hg,u,hun,v,hv,rfl⟩ := iwasawa_levi hdeg hσ x
  have hu' : δ u = 1 := by
    obtain ⟨t,e,_,he,he'⟩ := dilation_data (n := n) σ
    have hs (y : unip σ n) : δ (e y).val = δ y.val := by
      have one : δ t * δ t⁻¹ = 1 := by rw [← mul,mul_inv_cancel,hu _ (bigK _ _).one_mem]
      rw [he,mul,mul,mul_right_comm,one,one_mul]
    obtain ⟨l,hl⟩ := he'.reaches hdeg hσ 1 ⟨u,hun⟩
    have hi (j : ℕ) : δ (e^[j] ⟨u,hun⟩).val = δ u := by
      induction j with
      | zero => rfl
      | succ j hj => rw [Function.iterate_succ_apply',hs,hj]
    rw [← hi l]
    exact hu _ (congruence_le σ n _ hl)
  have center (y : smallGroup σ n) : δ (centerMap σ n y) = 1 := by
    apply ih (fun z => δ (centerMap σ n z)) _ y
    exact ⟨fun b c => by dsimp only; rw [map_mul,mul],fun _ => pos _,
      fun _ h => hu _ (center_compact (small_mem h))⟩
  let t := g * (centerMap σ n h)⁻¹
  have ht : t.val.val = diagonal (ends σ n a) := hg.diagonal
  obtain ⟨r,hr,he⟩ := reversal σ n
  have hi : δ (r*t*r*t) = 1 := by
    apply unit
    rw [reversal_mul he ht]
    intro i j
    rw [diagonal_apply]
    split
    · exact ends_reverse_mem hdeg hσ a _
    exact Subring.zero_mem _
  rw [mul,mul,mul,hu r hr,one_mul,mul_one] at hi
  have et : δ t = 1 := by
    rcases eq_or_eq_neg_of_sq_eq_sq (δ t) 1 (by rw [sq,hi,one_pow]) with e | e
    · exact e
    · have h := pos t
      simp [e] at h
      exact (not_lt_of_ge zero_le_one h).elim
  have eg : δ g = 1 := by
    rw [show g = t * centerMap σ n h by unfold t;group,mul,center,et,mul_one]
  rw [mul,mul,eg,hu',hu _ hv,one_mul,one_mul]

set_option maxHeartbeats 3800000 in
theorem small_char (n : ℕ) :
    ∀ δ : smallGroup σ n → ℂ, TrivialOnIntegral (smallGroup σ n) δ k → ∀ x, δ x = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun _ hd x => hd.2.2 x fun i => Fin.elim0 i
  | one =>
    intro δ hd x
    apply hd.2.2
    intro i j
    fin_cases i; fin_cases j
    have h := ((gram_iff σ _ anti_apply _).mp (preserves σ _ x.property)) 0 0
    change (∑ i : Fin 1, σ (x.val.val i 0) * x.val.val i.rev 0) = pin (0 : Fin 1).rev 0 at h
    rw [Fin.sum_univ_one,show (0 : Fin 1).rev = 0 from Subsingleton.elim _ _,pin_same] at h
    exact integral_of_prod hdeg σ hσ _ (h.symm ▸ (ints k K).one_mem)
  | more n ih _ =>
    rw [small_eq_big]
    exact big_char_step hdeg hσ ih

set_option maxHeartbeats 3800000 in
theorem modulus_center (x : smallGroup σ n) :
    modulus (bigK σ n) (unip σ n) (centerMap σ n x) = 1 := by
  have hc := compact_commensurable (n := n) hdeg hσ
  apply small_char hdeg hσ n (fun z => modulus (bigK σ n) (unip σ n) (centerMap σ n z)) _ x
  refine ⟨fun y z => ?_,fun y => modulus_re_pos _ _ hc _,fun y hy => ?_⟩
  · dsimp only
    rw [map_mul,modulus_mul _ _ hc (P_normalizes (levi_in_P (center_levi y)))]
  · exact modulus_compact _ (center_compact (small_mem hy))

end UnitaryV4
namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
open HigherRank (fiber weight parameter Laurent WithDen factor OpenAt Smooth SmoothRep)
section LeviMeasure

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

set_option maxHeartbeats 3800000 in
theorem modulus_levi (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl)
    {m : bigU σ n} {a : Kˣ} {h : smallGroup σ n} (hm : Levi m a h) :
    modulus (bigK σ n) (unip σ n) m = (absK k a : ℂ)^(n+1) := by
  obtain ⟨t, e, ht, het, he⟩ := dilation_data (n := n) σ
  let δ := modulus (bigK σ n) (unip σ n)
  let j := (Algebra.norm (LaurentSeries k) (a : K)).order
  let b := firstT k K
  have hq : (Fintype.card k : ℝ) ≠ 0 := by positivity
  have ha : absK k (a^2 * b^(-j)) = 1 := by
    rw [sq, absK_mul, absK_mul, absK_zpow, absK_first hdeg, absK_order k a]
    change (Fintype.card k : ℝ) ^ (-j) * _ * _ = 1
    rw [← zpow_mul, ← zpow_add₀ hq, ← zpow_add₀ hq,
      show -j + -j + -2 * -j = 0 by ring, zpow_zero]
  let g := m * (centerMap σ n h)⁻¹
  have hg : g.val.val = diagonal (ends σ n a) := hm.diagonal
  have hc : g*g*t^(-j) ∈ bigK σ n := by
    let d := ends σ n a
    let u := torus n (tpow k K 1)⁻¹
    let A := a^2 * b^(-j)
    have he : (g*g*t^(-j)).val.val = diagonal (ends σ n A) := by
      change g.val.val * g.val.val * (t^(-j)).val.val = _
      rw [hg,diagonal_zpow ht,diagonal_mul_diagonal,diagonal_mul_diagonal]
      apply congrArg diagonal
      funext i
      have hA : A.val = a.val ^ 2 * tpow k K 1 ^ (-j) := by
        rw [show A = a^2 * b^(-j) from rfl, Units.val_mul,Units.val_zpow_eq_zpow_val,
          Units.val_pow_eq_pow_val]
        rfl
      rcases cases3 i with rfl | rfl | ⟨i,rfl⟩
      · simp [ends,torus,hA,sq]
      · simp [ends,far,torus,hA,map_zpow₀,tpow_fixed,sq,mul_inv] <;> ring
      · simp [ends,mid,torus,i.isLt.ne]
    apply mem_compact
    intro i j
    rw [he,diagonal_apply]
    split
    · apply ends_integral A (absK_integral hdeg hσ ha)
      rw [← Units.val_inv_eq_inv_val]
      apply absK_integral hdeg hσ
      rw [absK_inv,show absK k A = 1 from ha,inv_one]
    exact Subring.zero_mem _
  have hcomm := compact_commensurable hdeg hσ (n := n)
  have hδ : δ t = (absK k b : ℂ)^(n+1) := by
    unfold δ b
    rw [modulus_dilation ho hdeg hσ het he, absK_first hdeg, Complex.ofReal_zpow,
      Complex.ofReal_natCast, zpow_neg, zpow_ofNat, inv_pow, ← pow_mul, Nat.cast_pow]
  have heq : δ m ^ 2 * ((absK k b : ℂ) ^ (n+1)) ^ (-j) = 1 := by
    have he : δ g = δ m := by
      unfold g δ
      rw [modulus_mul _ _ hcomm (P_normalizes (levi_in_P hm)), ← map_inv,modulus_center hdeg hσ,mul_one]
    have h₁ := modulus_compact (unip σ n) hc
    rw [mul_assoc, modulus_mul _ _ hcomm (P_normalizes (parabolic_of_diagonal hg)),
      modulus_mul _ _ hcomm (P_normalizes (parabolic_of_diagonal hg)),
      modulus_zpow _ _ hcomm (normalizer_of_equiv e het), ← mul_assoc] at h₁
    rw [← hδ, ← he, sq]; exact h₁
  have heq' : ((absK k a : ℂ) ^ (n+1))^2 * ((absK k b : ℂ) ^ (n+1)) ^ (-j) = 1 := by
    have hx : ((absK k b : ℂ) ^ (n+1)) ^ (-j) = ((absK k b : ℂ)^(-j))^(n+1) := by
      rw [← zpow_natCast, ← zpow_natCast _ (n+1), ← zpow_mul, ← zpow_mul, mul_comm (↑(n+1) : ℤ)]
    rw [hx, ← pow_mul, mul_comm (n+1) 2, pow_mul, ← mul_pow, ← Complex.ofReal_zpow,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rw [sq, absK_mul, absK_mul, absK_zpow] at ha
    rw [sq, ha, Complex.ofReal_one, one_pow]
  have hnz : (absK k b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (absK_pos k b).ne'
  have hh := mul_right_cancel₀ (zpow_ne_zero (-j) (pow_ne_zero (n+1) hnz)) (heq.trans heq'.symm)
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hh with h₁ | h₁
  · exact h₁
  · have hp : 0 < (δ m).re := modulus_re_pos _ _ hcomm m
    rw [h₁, ← Complex.ofReal_pow, Complex.neg_re, Complex.ofReal_re] at hp
    exact False.elim ((not_lt_of_ge (neg_nonpos.mpr (pow_nonneg (absK_pos k a).le _))) hp)

end LeviMeasure

end UnitaryV4
namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {m n : ℕ}

variable {w : bigU σ n}

set_option maxHeartbeats 3800000 in
theorem Flip.compact (hw : Flip w) : w ∈ bigK σ n := by
  apply mem_compact
  intro i j
  rw [hw];split <;>simp

set_option maxHeartbeats 3800000 in
def swapEnds (n : ℕ) := Equiv.swap (0 : Fin (n+2)) (far n)

@[simp] theorem swap_zero (n) : swapEnds n 0 = far n := Equiv.swap_apply_left _ _
@[simp] theorem swap_far (n) : swapEnds n (far n) = 0 := Equiv.swap_apply_right _ _
@[simp] theorem swap_mid (n) (i : Fin n) : swapEnds n (mid n i) = mid n i :=
  Equiv.swap_apply_of_ne_of_ne (mid_ne_zero _) (mid_ne_far _)

set_option maxHeartbeats 3800000 in
theorem Flip.entry (hw : Flip w) (i j : Fin (n+2)) : w.val.val i j = pin (swapEnds n i) j := by
  rcases cases3 i with rfl | rfl | ⟨i,rfl⟩
  · rw [hw.first,swap_zero]
  · rw [hw.last,swap_far]
  rw [hw.middle,swap_mid]

set_option maxHeartbeats 3800000 in
theorem Flip.inv (hw : Flip w) : w⁻¹ = w := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  rw [inverse_entry,hw.symm,hw.entry,hw.entry,pin_sigma]
  have he : swapEnds n i.rev = (swapEnds n i).rev := by
    rcases cases3 i with rfl | rfl | ⟨i,rfl⟩ <;>simp
  rw [he,pin_rev,Fin.rev_rev]

set_option maxHeartbeats 3800000 in
theorem Flip.conj_entry (hw : Flip w) (g : bigU σ n) (i j : Fin (n+2)) :
    (w*g*w⁻¹).val.val i j = g.val.val (swapEnds n i) (swapEnds n j) := by
  rw [hw.inv]
  change (w.val.val * g.val.val * w.val.val) i j = _
  rw [Matrix.mul_apply]
  conv_lhs => enter [2,a,2]; rw [hw.symm]
  simp [Matrix.mul_apply,hw.entry,pin]

set_option maxHeartbeats 3800000 in
theorem Flip.conj_levi [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
    (hdeg : Module.finrank (LaurentSeries k) K = 2) (hw : Flip w)
    {g : bigU σ n} {a : Kˣ} {h : smallGroup σ n} (hg : Levi g a h) :
    Levi (w*g*w⁻¹) (flipUnit σ a) h := by
  have hl : g.val.val (far n) (far n) = (σ a.val)⁻¹ := hg.2.1
  have hb : (flipUnit σ a).val = (σ a.val)⁻¹ := Units.val_inv_eq_inv_val _
  refine ⟨?_,?_,?_,?_⟩
  · rw [hw.conj_entry,swap_zero,hb,hl]
  · change (w*g*w⁻¹).val.val (far n) (far n) = _
    rw [hw.conj_entry,swap_far,hg.1,hb,map_inv₀,aut_involutive hdeg σ,inv_inv]
  · intro i j
    rw [hw.conj_entry,swap_mid,swap_mid,hg.2.2.1]
  · intro i j he
    rw [hw.conj_entry]
    apply hg.2.2.2
    rcases cases3 i with rfl | rfl | ⟨i,rfl⟩ <;>
      rcases cases3 j with rfl | rfl | ⟨j,rfl⟩ <;>
      simp only [swap_zero,swap_far,swap_mid] <;>
      simp [mid,far] at he ⊢ <;> omega

end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
open HigherRank (fiber weight parameter Laurent WithDen factor OpenAt Smooth SmoothRep)
variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}


set_option maxHeartbeats 3800000 in
theorem Operator.withDen (hM : Operator τ w χ Q M) (hf : Flat τ χ f)
    (g : bigU σ n) (φ : V →ₗ[ℂ] ℂ) (hφ : Smooth (OpenAt k (smallGroup σ n)) τ φ) :
    WithDen (Fintype.card k) Q (fun s => φ (M f s g)) := by
  obtain ⟨j,P,hP,_⟩ := (hM f hf).2 g φ hφ
  exact WithDen.of_eval (j := j) (P := P) hP

set_option maxHeartbeats 3800000 in
theorem Operator.induced (hM : Operator τ w χ Q M) (hf : Flat τ χ f)
    (sep : ∀ x y : V, (∀ φ, Smooth (OpenAt k (smallGroup σ n)) τ φ → φ x = φ y) → x = y)
    (ho : Fintype.card k % 2 = 1) (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hw : Flip w)
    (hd : ∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹)
    (hQ : Q ≠ 0) (s : ℂ) (hs : Q.eval (parameter (Fintype.card k) s) ≠ 0) :
    Induced τ ψ (-s) (M f s) := by
  intro m a h hm u hu g
  have hq := Fintype.one_lt_card (α := k)
  obtain ⟨L, hL', hF, R, hR⟩ := (hM f hf).1
  have hi := HigherRank.open_index (k := k) (A := bigU σ n) L hL'
  have hL : L ≤ bigK σ n := hL'.1
  let N := unip σ n
  let C := bigK σ n
  let δ := modulus C N m
  let c := fun z => inducing χ k n z (flipUnit σ a)
  have hc : Laurent (Fintype.card k) (fun z => δ * c z) :=
    (Laurent.const _ _).mul (inducing_laurent χ k n _) hq
  have heq : inducing ψ k n (-s) a = δ * c s := by
    unfold δ c C N
    rw [modulus_levi ho hdeg hσ hm, inducing_switch hdeg hσ hd]
  rw [heq]
  apply sep
  intro φ hφ
  rw [map_smul, smul_eq_mul]
  let φ' := φ.comp (τ h).toLinearMap
  have hφ' : Smooth (OpenAt k (smallGroup σ n)) τ φ' := by
    obtain ⟨A,hA,hfixed⟩ := hφ
    obtain ⟨D,hD,hconj⟩ := conjugate_open hdeg hσ h⁻¹ hA
    refine ⟨D,hD, fun b hb v => ?_⟩
    have hcon := hconj b hb
    rw [inv_inv] at hcon
    have he := hfixed _ hcon (τ h v)
    rw [HigherRank.rep_mul,inv_mul_cancel_right,← HigherRank.rep_mul] at he
    exact he
  refine (hM.withDen hf (m*u*g) φ hφ).agree ((hM.withDen hf g φ' hφ').mul_laurent hc hq)
    hq hQ R ?_ s hs
  intro z hz
  obtain ⟨h₁, hv⟩ := hR z hz g φ' hφ'
  obtain ⟨h₂, hw'⟩ := hR z hz (m*u*g) φ hφ
  have hsum : HasSum (fun i : N ⧸ fiber N L g =>
      weight C N L g * φ' (f z (w * (Quotient.out i).val * g))) (φ' (M f z g)) :=
    hv.symm ▸ h₁.hasSum
  obtain ⟨E, hE⟩ := reindex N L w m g ⟨u,hu⟩ (P_normalizes (levi_in_P hm))
  rw [hw']
  apply HasSum.tsum_eq
  have ht := (E.hasSum_iff.mpr hsum).mul_left (δ * c z)
  convert ht using 1
  funext i
  change weight C N L (m*u*g) * φ (f z (w*(Quotient.out i).val*(m*(⟨u,hu⟩ : N).val*g))) =
    δ * c z * (weight C N L g * φ' (f z (w*(Quotient.out (E i)).val*g)))
  rw [hE (f z) (hF z)]
  have he := hf.induced z _ _ _ (hw.conj_levi hdeg hm) 1 N.one_mem
  rw [mul_one] at he
  have hv' : weight C N L (m*u*g) = δ * weight C N L g := by
    have hcomm := compact_commensurable hdeg hσ (n := n)
    rw [mul_assoc, weight_shift C N L hcomm hL hi (P_normalizes (levi_in_P hm)),
      weight_shift C N L hcomm hL hi (Subgroup.le_normalizer hu), modulus_unip hdeg hσ hu, one_mul]
  rw [he, map_smul, smul_eq_mul, hv', mul_mul_mul_comm]
  rfl


end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
open HigherRank (fiber weight parameter Laurent WithDen factor OpenAt Smooth SmoothRep defect
  annular_rational annular_hasSum annularValue Escapes CompactCoefficients weak_of_escapes)
section CommonSum
variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}

set_option maxHeartbeats 3800000 in
theorem Operator.at_level (hM : Operator τ w ψ Q M) (hf : Flat τ ψ f)
    (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
    (g : bigU σ n) {m : ℕ}
    (h : ∀ s x, ∀ u ∈ congruence σ n (tpow k K m), f s (x*u*g) = f s (x*g)) :
    ∃ R : ℝ, ∀ s : ℂ, R < s.re → ∀ φ : V →ₗ[ℂ] ℂ, Smooth (OpenAt k (smallGroup σ n)) τ φ →
      HasSum (fun i : unip σ n ⧸ rootLevel σ n m =>
        ratio ((bigK σ n).comap (unip σ n).subtype) (rootLevel σ n m) *
          φ (f s (w * (Quotient.out i).val * g))) (φ (M f s g)) := by
  obtain ⟨L, hL', hF, R, hR⟩ := (hM f hf).1
  have hfi := HigherRank.open_index (k := k) (A := bigU σ n) L hL'
  have hL : L ≤ bigK σ n := hL'.1
  let N := unip σ n
  let C := bigK σ n
  let A := C.comap N.subtype
  let B := fiber N L g
  let D := rootLevel σ n m
  have hAB : A.Commensurable B := fiber_commensurable C N L hL hfi g (compact_commensurable hdeg hσ g)
  have hfi' := congruence_finite_index σ n (tpow_mem k K m) (tpow_ne k K m)
  have hAD : A.Commensurable D := by
    have h' : C.Commensurable (congruence σ n (tpow k K m)) :=
      ⟨⟨by rw [Subgroup.relIndex_eq_one.mpr (congruence_le _ _ _)]; decide⟩, ⟨hfi'.index_ne_zero⟩⟩
    exact h'.comap N.subtype
  have hBD := hAB.symm.trans hAD
  refine ⟨R, ?_⟩
  intro s hs φ hφ
  let F := fun x : N => φ (f s (w*x.val*g))
  have h₁ (x y : N) (hx : x⁻¹*y ∈ B) : F x = F y :=
    congrArg φ (fiber_congr N L (f s) (hF s) w g x y (QuotientGroup.eq.mpr hx))
  have h₂ (x y : N) (hx : x⁻¹*y ∈ D) : F x = F y := by
    have he := h s (w*x.val) (x.val⁻¹*y.val) hx
    rw [show w * x.val * (x.val⁻¹*y.val) = w * y.val by group] at he
    exact congrArg φ he.symm
  have hb : (B ⊓ D).relIndex B ≠ 0 := by rw [Subgroup.inf_relIndex_left]; exact hBD.2.relIndex_ne_zero
  have hd : (B ⊓ D).relIndex D ≠ 0 := by rw [Subgroup.inf_relIndex_right]; exact hBD.1.relIndex_ne_zero
  apply (quotient_sum_refine hAD inf_le_right hd F h₂ _).mpr
  apply (quotient_sum_refine hAB inf_le_left hb F h₁ _).mp
  obtain ⟨ht, he⟩ := hR s hs g φ hφ
  exact he.symm ▸ ht.hasSum

end CommonSum

section Defect

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}

set_option maxHeartbeats 3800000 in
def PointFix (f : ℂ → bigU σ n → V) (g : bigU σ n) (m : ℕ) : Prop :=
  ∀ s x, ∀ u ∈ congruence σ n (tpow k K m), f s (x*u*g) = f s (x*g)

set_option maxHeartbeats 3800000 in
noncomputable def rootWeight (σ : K ≃ₐ[LaurentSeries k] K) (n m : ℕ) : ℂ :=
  ratio ((bigK σ n).comap (unip σ n).subtype) (rootLevel σ n m)

set_option maxHeartbeats 3800000 in
noncomputable def weighted (m : ℕ) (w g : bigU σ n) (f : ℂ → bigU σ n → V)
    (s : ℂ) (i : unip σ n ⧸ rootLevel σ n m) : V :=
  rootWeight σ n m • f s (w * (Quotient.out i).val * g)


set_option maxHeartbeats 3800000 in
theorem Flat.proportional (hf : Flat τ ψ f)
    (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
    (x : bigU σ n) (s : ℂ) : ∃ c : ℂ, f s x = c • f 0 x := by
  obtain ⟨m,a,h,hm,u,hu,y,hy,rfl⟩ := iwasawa_levi hdeg hσ x
  refine ⟨inducing ψ k n s a / inducing ψ k n 0 a, ?_⟩
  rw [hf.2.1 _ _ _ _ hm _ hu,hf.2.1 0 _ _ _ hm _ hu,hf.2.2 s 0 _ hy,
    ← mul_smul,div_mul_cancel₀ _ (inducing_ne _ _ _ _ _)]

set_option maxHeartbeats 3800000 in
theorem Flat.laurent (hf : Flat τ ψ f)
    (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
    (x : bigU σ n) (φ : V →ₗ[ℂ] ℂ) :
    Laurent (Fintype.card k) (fun z => φ (f z x)) := by
  obtain ⟨m,a,h,hm,u,hu,y,hy,rfl⟩ := iwasawa_levi hdeg hσ x
  simp only [hf.2.1 _ _ _ _ hm _ hu,hf.2.2 _ 0 _ hy,map_smul,smul_eq_mul]
  exact (inducing_laurent ψ k n a).mul (Laurent.const _ _) Fintype.one_lt_card

set_option maxHeartbeats 3800000 in
theorem Flat.fixTranslate (hf : Flat τ ψ f)
    (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl) (g : bigU σ n) :
    ∃ l : ℕ, ∀ m ≥ l, PointFix f g m := by
  obtain ⟨A,hA,he⟩ := hf.1
  obtain ⟨l,_,hl,_⟩ := select_level (k := k) (σ := σ) (n := n) (L := A) hA
  obtain ⟨d,hd⟩ := small_conjugate hdeg hσ g⁻¹ l
  refine ⟨d, fun m hm s x u hu => ?_⟩
  have h := hd u ⟨hu.1,hu.2.weaken (tpow_dvd hm)⟩
  rw [inv_inv] at h
  rw [show x*u*g = x*g*(g⁻¹*u*g) by group, he s _ _ (hl h)]

variable {l : ℕ} {e : unip σ n ≃* unip σ n}
set_option maxHeartbeats 3800000 in
theorem translates_escape (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hw : Flip w) (v : bigU σ n) (hf : Flat τ ψ f)
    (hl : 2 ≤ l)
    (hL : ∀ s g, ∀ t ∈ congruence σ n (tpow k K l), f s (g*t*v) = f s (g*v))
    (he : Dilates e)
    (P : Cells σ n l → Cells σ n l)
    (hP : ∀ x : unip σ n, P x = (e x : Cells σ n l)) :
    Escapes (smallCompact σ n) τ
      (defect (Fintype.card k) (Fintype.card k ^ (2*(n+1))) (ψ (squareT k K) : ℂ) P
        (sample w v f l)) := by
  classical
  obtain ⟨p,y,hp,hy,hx⟩ := choose_rows hdeg hσ w l
  choose m a r hm ha hr b hb hmb using
    fun i => split_coordinates (aut_involutive hdeg σ) (hp i)
  let V₀ := fun i => f 0 (y i*v)
  refine HigherRank.escape_of_recursion V₀ r ?_ ?_ ?_
  · have hfin := HigherRank.finite_values
      (congruence_finite_index σ n (tpow_mem k K l) (tpow_ne k K l))
      (fun g => f 0 (g*v)) (hL 0)
    apply hfin.subset
    rintro _ ⟨i,rfl⟩
    exact ⟨_,hy i,rfl⟩
  · intro s i
    obtain ⟨c,hc⟩ := hf.proportional hdeg hσ (y i*v) s
    refine ⟨inducing ψ k n s (a i)*c,?_⟩
    rw [sample,hx i,hmb i,mul_assoc (m i * b i),hf.2.1 _ _ _ _ (hm i) _ (hb i),
        hc,map_smul,mul_smul]
  · intro S hS
    obtain ⟨C,hC⟩ := levi_bound hdeg hσ S hS
    let T := (l+2)+(l+2)+C+l
    have hcount := dilation_index ho hdeg hσ hl he
    obtain ⟨t, ht⟩ := contraction_exceptions _ e (he.into l) hcount (by positivity) (T+1)
    have good (x : unip σ n) (hs : (r x : smallGroup σ n ⧸ smallCompact σ n) ∈ S)
        (hn : e^[T] x ∉ rootLevel σ n l) : GoodChart (l+2) x := by
      obtain ⟨z,hz,hz'⟩ := change_sample hy hx x
      refine (outside_chart hdeg hσ hw he l C x (hp x) hz' hz ?_).resolve_right hn
      intro i j
      have h := hC (r x) hs i j
      rw [hr] at h
      exact h
    refine ⟨t,?_⟩
    intro s i hi hs
    induction i using QuotientGroup.induction_on with
    | _ x =>
      rw [hP] at hs ⊢
      rw [sample_eq hL,sample_eq hL]
      apply Covariant.step hf.2.1 hdeg hw he hL
      rcases hs with hs | hs
      · refine .inl (good x hs (fun h => hi (ht _ ?_)))
        rw [Function.iterate_succ_apply']
        exact he.into l ⟨_,h,rfl⟩
      · refine .inr (good (e x) hs (fun h => hi (ht _ ?_)))
        rw [Function.iterate_succ_apply]
        exact h

set_option maxHeartbeats 3800000 in
theorem scalar_formula
    (sm : SmoothRep (OpenAt k (smallGroup σ n)) τ)
    (cpt : CompactCoefficients (smallCompact σ n) (OpenAt k (smallGroup σ n)) τ) (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hw : Flip w)
    (hQ : Q ≠ 0) (ha : ‖(ψ (squareT k K) : ℂ)‖ = 1)
    (hd : factor (ψ (squareT k K) : ℂ) ∣ Q) (hM : Operator τ w ψ Q M)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ p : Cells σ n m → Cells σ n m, ∀ φ, Smooth (OpenAt k (smallGroup σ n)) τ φ →
      ∀ f, Flat τ ψ f → ∀ g, PointFix f g m →
      ∃ b : Finset (Cells σ n m), ∀ t : Finset (Cells σ n m), b ⊆ t →
      ∀ s, Q.eval (parameter (Fintype.card k) s) ≠ 0 → φ (M f s g) =
        φ (annularValue (Fintype.card k) (Fintype.card k ^ (2*(n+1))) (ψ (squareT k K) : ℂ)
          p t (weighted m w g f) s) := by
  classical
  let q := Fintype.card k
  let d := q ^ (2*(n+1))
  let D := rootLevel σ n m
  let a := (ψ (squareT k K) : ℂ)
  have hq : 1 < q := Fintype.one_lt_card
  have hd0 : 0 < d := by unfold d; exact pow_pos (by omega) _
  obtain ⟨e, he⟩ := dilation (n := n) σ
  have hsub := he.into m
  have hi := dilation_index ho hdeg hσ hm he
  obtain ⟨E, hE⟩ := quotient_contraction D e hsub hi hd0
  let p := fun i => (E i).1
  have hp (x : unip σ n) : p x = (e x : unip σ n ⧸ D) := hE x
  let o := ((1 : unip σ n) : unip σ n ⧸ D)
  have hpo : p o = o := by unfold o; rw [hp, map_one]
  have hreach (i : unip σ n ⧸ D) : ∃ j : ℕ, p^[j] i = o := by
    induction i using QuotientGroup.induction_on with
    | _ x =>
      obtain ⟨j, hj⟩ := he.reaches hdeg hσ m x
      have hit (b : ℕ) : p^[b] (x : unip σ n ⧸ D) = (e^[b] x : unip σ n ⧸ D) := by
        induction b with
        | zero => rfl
        | succ b ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hp]
      refine ⟨j, ?_⟩
      unfold o
      rw [hit, QuotientGroup.eq, mul_one]
      exact D.inv_mem hj
  refine ⟨p,fun φ hφ f hf g hg => ?_⟩
  have ht := translates_escape ho hdeg hσ hw g hf hm hg he p hp
  obtain ⟨b,hb⟩ := weak_of_escapes (fun L h => HigherRank.open_index
    (k := k) (A := smallGroup σ n) L h) sm cpt ht φ hφ
  refine ⟨b,fun t hbt s hs => ?_⟩
  let F := weighted m w g f
  have htail (z : ℂ) (i) (hi' : i ∉ t) :
      φ (F z i) = (a * parameter q z ^ 4 / d) • φ (F z (p i)) := by
    have h := hb z i (fun h => hi' (hbt h))
    rw [defect,map_sub,map_smul,sub_eq_zero] at h
    simp only [F,weighted,map_smul,smul_eq_mul]
    change _ * φ (sample w g f m z i) = _ * (_ * φ (sample w g f m z (p i)))
    rw [h,smul_eq_mul,mul_left_comm]
  have hF (i) : Laurent q (fun z => φ (F z i)) := by
    simp only [F, weighted, map_smul, smul_eq_mul]
    exact (Laurent.const _ _).mul (hf.laurent hdeg hσ _ φ) hq
  obtain ⟨j, P, hP⟩ := annular_rational hq a p t F φ (d := d) hF hd
  have hA : WithDen q Q (fun z => φ (annularValue q d a p t F z)) :=
    WithDen.of_eval (P := P) (j := j) hP
  obtain ⟨R, hR⟩ := hM.at_level hf hdeg hσ g (m := m) hg
  refine (hM.withDen hf g φ hφ).agree hA hq hQ (max R 0) ?_ s hs
  intro z hz
  have h₁ := hR z ((le_max_left R 0).trans_lt hz) φ hφ
  have h₂ := annular_hasSum hq hd0 ha E (fun _ => rfl) hpo hreach t (fun z i => φ (F z i)) z
    ((le_max_right R 0).trans_lt hz) (htail z) (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  have hc : HasSum (fun i => φ (F z i)) (φ (annularValue q d a p t F z)) := by
    simpa only [LinearMap.id_apply, annularValue, map_smul, map_sum, map_sub] using h₂
  simp only [F, weighted, map_smul, smul_eq_mul] at hc
  exact h₁.unique hc

end Defect
end UnitaryV4
namespace UnitaryV4
open HigherRank (parameter factor OpenAt Smooth SmoothRep CompactCoefficients annularValue)
set_option maxHeartbeats 3800000 in
theorem interpolate_smooth {ι X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (x : ι → X) (y : ι → Y)
    (test : (Y →ₗ[ℂ] ℂ) → Prop)
    (sep : ∀ v w : Y, (∀ φ, test φ → φ v = φ w) → v = w)
    (h : ∀ s : Finset ι, ∀ φ, test φ → ∃ A : X →ₗ[ℂ] Y, ∀ i ∈ s, φ (A (x i)) = φ (y i)) :
    ∃ A : X →ₗ[ℂ] Y, ∀ i, A (x i) = y i := by
  let F := Finsupp.linearCombination ℂ x
  let G := Finsupp.linearCombination ℂ y
  have hk : LinearMap.ker F.rangeRestrict ≤ LinearMap.ker G := by
    intro c hc
    have h₀ : F c = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hc)
    apply LinearMap.mem_ker.mpr
    refine sep _ _ fun φ hφ => ?_
    obtain ⟨A,hA⟩ := h c.support φ hφ
    have he : φ (G c) = φ (A (F c)) := by
      simp only [F, G, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
      exact Finset.sum_congr rfl fun i hi => by rw [hA i hi]
    rw [he, h₀, map_zero]
  have hsurj : Function.Surjective F.rangeRestrict := by
    rintro ⟨_, v, rfl⟩
    exact ⟨v, rfl⟩
  let B := LinearMap.liftOfSurjective hsurj ⟨G, hk⟩
  obtain ⟨A, hA⟩ := B.exists_extend
  refine ⟨A, fun i => ?_⟩
  have hh : A (F (Finsupp.single i 1)) = G (Finsupp.single i 1) := by
    change (A.comp (LinearMap.range F).subtype) (F.rangeRestrict _) = _
    rw [hA]
    exact LinearMap.equivOfSurjective_apply _ _
  simpa only [F, G, Finsupp.linearCombination_single, one_smul] using hh


section Functional
variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {ψ : Kˣ →* ℂˣ}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}

set_option maxHeartbeats 3800000 in
theorem Operator.functional (hM : Operator τ w ψ Q M)
    (ho : Fintype.card k % 2 = 1) (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hw : Flip w)
    (sm : SmoothRep (OpenAt k (smallGroup σ n)) τ)
    (cpt : CompactCoefficients (smallCompact σ n) (OpenAt k (smallGroup σ n)) τ)
    (sep : ∀ v w : V, (∀ φ, Smooth (OpenAt k (smallGroup σ n)) τ φ → φ v = φ w) → v = w)
    (hQ : Q ≠ 0) (ha : ‖(ψ (squareT k K) : ℂ)‖ = 1)
    (hd : factor (ψ (squareT k K) : ℂ) ∣ Q)
    (s : ℂ) (hs : Q.eval (parameter (Fintype.card k) s) ≠ 0) :
    ∃ T : (unip σ n → V) →ₗ[ℂ] V, ∀ f, Flat τ ψ f → ∀ g,
      T (fun u => f s (w*u.val*g)) = M f s g := by
  classical
  let I := {f : ℂ → bigU σ n → V // Flat τ ψ f} × bigU σ n
  let X : I → unip σ n → V := fun i u => i.1.val s (w*u.val*i.2)
  let Y : I → V := fun i => M i.1.val s i.2
  have hsamp (i : I) : ∃ l : ℕ, ∀ m ≥ l, PointFix i.1.val i.2 m :=
    i.1.property.fixTranslate hdeg hσ i.2
  choose b hb using hsamp
  suffices h : ∃ T : (unip σ n → V) →ₗ[ℂ] V, ∀ i, T (X i) = Y i by
    obtain ⟨T, hT⟩ := h
    exact ⟨T, fun f hf g => hT (⟨f, hf⟩, g)⟩
  apply interpolate_smooth X Y _ sep
  intro t φ hφ
  let m := t.sup b + 2
  have him (i) (hi : i ∈ t) : b i ≤ m :=
    (Finset.le_sup (f := b) hi).trans (Nat.le_add_right _ _)
  obtain ⟨p,hp⟩ := scalar_formula sm cpt ho hdeg hσ hw hQ ha hd hM (m := m) (by omega)
  choose B hB using fun i : ↥t => hp φ hφ i.val.1.val i.val.1.property i.val.2
    (hb i.val m (him _ i.property))
  let S := Finset.univ.biUnion B
  let q := Fintype.card k
  let d := q ^ (2*(n+1))
  let a := (ψ (squareT k K) : ℂ)
  let J := fun i : Cells σ n m => rootWeight σ n m •
    LinearMap.proj (R := ℂ) (φ := fun _ : unip σ n => V) (Quotient.out i)
  let A := ((factor a).eval (parameter q s))⁻¹ •
    ∑ i ∈ S, (J i - (a * parameter q s ^ 4 / d) • J (p i))
  refine ⟨A, fun i hi => ?_⟩
  have hsub : B ⟨i,hi⟩ ⊆ S := fun x hx => Finset.mem_biUnion.mpr
    ⟨⟨i,hi⟩,Finset.mem_univ _,hx⟩
  have he := hB ⟨i,hi⟩ S hsub s hs
  simpa only [A, J, X, Y, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply,
    LinearMap.proj_apply, annularValue, weighted, a, q, d] using he.symm

end Functional
end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
open HigherRank (fiber weight parameter Laurent WithDen factor OpenAt Smooth SmoothRep
  CompactCoefficients Admissible annularValue annular_rational annular_hasSum defect
  div_regular dual_annulus)
section InducedTheory

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}
  {s : ℂ} {F B : bigU σ n → V}

omit [Algebra.IsSeparable (LaurentSeries k) K] in
set_option maxHeartbeats 3800000 in
theorem Induced.translate (hF : Induced τ χ s F) (t : bigU σ n) :
    Induced τ χ s (fun g => F (g*t)) := by
  intro m a h hm u hu g
  dsimp only
  rw [mul_assoc (m*u), hF m a h hm u hu]

omit [Algebra.IsSeparable (LaurentSeries k) K] in
set_option maxHeartbeats 3800000 in
theorem Induced.diff (hF : Induced τ χ s F) (hB : Induced τ χ s B) (c : ℂ) :
    Induced τ χ s (F - c • B) := by
  intro m a h hm u hu g
  simp only [Pi.sub_apply, Pi.smul_apply, hF m a h hm u hu, hB m a h hm u hu,
    map_sub, map_smul, smul_sub]
  rw [smul_comm c]

omit [Algebra.IsSeparable (LaurentSeries k) K] in
set_option maxHeartbeats 3800000 in
theorem Induced.unip (hF : Induced τ χ s F) (u : UnitaryV4.unip σ n) (g : bigU σ n) :
    F (u.val*g) = F g := by
  have hm : Levi (1 : bigU σ n) 1 1 := by
    refine ⟨Matrix.one_apply_eq _, ?_, ?_, ?_⟩
    · change (1 : Matrix (Fin (n+2)) (Fin (n+2)) K) _ _ = (σ (1 : K))⁻¹
      rw [Matrix.one_apply_eq, map_one, inv_one]
    · intro i j
      have he : mid n i = mid n j ↔ i = j := by unfold mid; simp; omega
      change (1 : Matrix (Fin (n+2)) (Fin (n+2)) K) _ _ =
        (1 : Matrix (Fin n) (Fin n) K) _ _
      simp only [Matrix.one_apply, he]
    · intro i j hij
      exact Matrix.one_apply_ne (by omega)
  have he := hF _ _ _ hm _ u.property g
  simpa [inducing, absK_order] using he


set_option maxHeartbeats 3800000 in
def FixedAt (σ : K ≃ₐ[LaurentSeries k] K) {n : ℕ} {V : Type} (F : bigU σ n → V)
    (l : ℕ) : Prop := ∀ g, ∀ u ∈ congruence σ n (tpow k K l), F (g*u) = F g

omit [Fintype k] [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  [AddCommGroup V] [Module ℂ V] in
set_option maxHeartbeats 3800000 in
theorem FixedAt.congr {l : ℕ} (hF : FixedAt σ F l) (w : bigU σ n)
    (x y : unip σ n) (h : x⁻¹*y ∈ rootLevel σ n l) : F (w*x.val) = F (w*y.val) := by
  have he := hF (w*x.val) (x.val⁻¹*y.val) h
  rwa [show w*x.val*(x.val⁻¹*y.val) = w*y.val by group, eq_comm] at he

omit [Algebra.IsSeparable (LaurentSeries k) K] in
set_option maxHeartbeats 3800000 in
theorem Induced.levi (hF : Induced τ χ s F) {m : bigU σ n} {a : Kˣ}
    {h : smallGroup σ n} (hm : Levi m a h) (g : bigU σ n) :
    F (m*g) = inducing χ k n s a • τ h (F g) := by
  simpa only [mul_one] using hF _ _ _ hm 1 (UnitaryV4.unip σ n).one_mem g

set_option maxHeartbeats 3800000 in
def LocallyFixed (σ : K ≃ₐ[LaurentSeries k] K) {n : ℕ} {V : Type} (F : bigU σ n → V) : Prop :=
  ∃ l : ℕ, ∀ i ≥ l, FixedAt σ F i

omit [Fintype k] [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K] in
set_option maxHeartbeats 3800000 in
theorem LocallyFixed.diff (hF : LocallyFixed σ F) (hB : LocallyFixed σ B) (c : ℂ) :
    LocallyFixed σ (F - c • B) := by
  obtain ⟨a,ha⟩ := hF
  obtain ⟨b,hb⟩ := hB
  refine ⟨a+b, fun i hi g u hu => ?_⟩
  simp only [Pi.sub_apply, Pi.smul_apply, ha i (by omega) g u hu, hb i (by omega) g u hu]

omit [AddCommGroup V] [Module ℂ V] in
set_option maxHeartbeats 3800000 in
theorem LocallyFixed.translate (hF : LocallyFixed σ F)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (g : bigU σ n) : LocallyFixed σ (fun x => F (x*g)) := by
  obtain ⟨a,ha⟩ := hF
  obtain ⟨b,hb⟩ := small_conjugate hdeg hσ g⁻¹ a
  refine ⟨b, fun i hi x u hu => ?_⟩
  have hh := hb u ⟨hu.1,hu.2.weaken (tpow_dvd hi)⟩
  rw [inv_inv] at hh
  dsimp only
  rw [show x*u*g = x*g*(g⁻¹*u*g) by group, ha a le_rfl _ _ hh]

set_option maxHeartbeats 3800000 in
noncomputable def doubleIntegral (w : bigU σ n)
    (T T' : (unip σ n → V) →ₗ[ℂ] V) : (bigU σ n → V) →ₗ[ℂ] V where
  toFun F := T' (fun u => T (fun v => F (w*v.val*(w*u.val))))
  map_add' F B := by
    change T' (fun u => T ((fun v : unip σ n => F (w*v.val*(w*u.val))) +
      (fun v : unip σ n => B (w*v.val*(w*u.val))))) = _
    simp only [map_add]
    exact map_add T' _ _
  map_smul' c F := by
    change T' (fun u => T (c • (fun v : unip σ n => F (w*v.val*(w*u.val))))) = _
    simp only [map_smul]
    exact map_smul T' _ _
 
set_option maxHeartbeats 3800000 in
theorem Flat.fixed (hf : Flat τ χ f) :
    ∃ l : ℕ, 2 ≤ l ∧ ∀ z, FixedAt σ (f z) l := by
  obtain ⟨A,hA,he⟩ := hf.1
  obtain ⟨l,hl,hle,_⟩ := select_level (k := k) (σ := σ) (n := n) (L := A) hA
  exact ⟨l,hl,fun z x u hu => he z x u (hle hu)⟩

set_option maxHeartbeats 3800000 in
theorem Flat.locallyFixed (hf : Flat τ χ f) (s : ℂ) : LocallyFixed σ (f s) := by
  obtain ⟨l,_,h⟩ := hf.fixed
  exact ⟨l,fun i hi x u hu => h s x u ⟨hu.1,hu.2.weaken (tpow_dvd hi)⟩⟩

set_option maxHeartbeats 3800000 in
theorem open_level {l : ℕ} (hl : 1 ≤ l) :
    OpenAt k (bigU σ n) (congruence σ n (tpow k K l)) := by
  refine ⟨congruence_le _ _ _,l,hl,?_⟩
  intro x hx hh
  refine ⟨hx,fun i j => ?_⟩
  rw [Matrix.sub_apply, Matrix.one_apply]
  exact hh i j

end InducedTheory
section Lift

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}
  {s : ℂ} {F : bigU σ n → V}

set_option maxHeartbeats 3800000 in
theorem height_function (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) :
    ∃ H : bigU σ n → ℝ, (∀ g, 0 < H g) ∧ (∀ v ∈ bigK σ n, H v = 1) ∧
      (∀ g, ∀ v ∈ bigK σ n, H (g*v) = H g) ∧
      ∀ m a h, Levi m a h → ∀ u ∈ unip σ n, ∀ g, H (m*u*g) = absK k a * H g := by
  let δ := modulus (bigK σ n) (unip σ n)
  have hc := compact_commensurable hdeg hσ (n := n)
  have hδ {m : bigU σ n} {a : Kˣ} {h : smallGroup σ n} (hm : Levi m a h)
      {u : bigU σ n} (hu : u ∈ unip σ n) (g : bigU σ n) :
      δ (m*u*g) = (absK k a : ℂ)^(n+1) * δ g := by
    unfold δ
    rw [mul_assoc, modulus_mul _ _ hc (P_normalizes (levi_in_P hm)),
      modulus_mul _ _ hc (Subgroup.le_normalizer hu), modulus_unip hdeg hσ hu, one_mul,
      modulus_levi ho hdeg hσ hm]
  have hh (g : bigU σ n) : ∃ x : ℝ, 0 < x ∧ δ g = (x : ℂ)^(n+1) := by
    obtain ⟨m,a,h,hm,u,hu,v,hv,rfl⟩ := iwasawa_levi hdeg hσ g
    exact ⟨absK k a, absK_pos k a, by rw [hδ hm hu, show δ v = 1 from modulus_compact _ hv, mul_one]⟩
  choose H hpos hH using hh
  have hinj (g : bigU σ n) (x : ℝ) (hx : 0 < x) (he : δ g = (x : ℂ)^(n+1)) : H g = x := by
    have h := (hH g).symm.trans he
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_inj] at h
    exact (pow_left_inj₀ (hpos g).le hx.le (Nat.succ_ne_zero n)).mp h
  have hm (m : bigU σ n) (a : Kˣ) (h : smallGroup σ n) (he : Levi m a h)
      (u : bigU σ n) (hu : u ∈ unip σ n) (g : bigU σ n) : H (m*u*g) = absK k a * H g :=
    hinj _ _ (mul_pos (absK_pos k a) (hpos g)) (by rw [hδ he hu, hH g, Complex.ofReal_mul, mul_pow])
  have hK (v : bigU σ n) (hv : v ∈ bigK σ n) : H v = 1 :=
    hinj _ _ zero_lt_one (by rw [Complex.ofReal_one, one_pow]; exact modulus_compact _ hv)
  refine ⟨H,hpos,hK,?_,hm⟩
  intro g v hv
  obtain ⟨m,a,h,he,u,hu,x,hx,rfl⟩ := iwasawa_levi hdeg hσ g
  rw [mul_assoc (m*u), hm m a h he u hu, hm m a h he u hu, hK x hx,
    hK _ ((bigK σ n).mul_mem hx hv)]

set_option maxHeartbeats 3800000 in
theorem Induced.lift (hF : Induced τ χ s F)
    (ho : Fintype.card k % 2 = 1) (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl)
    {l : ℕ} (hl : 1 ≤ l) (hL : FixedAt σ F l) :
    ∃ f, Flat τ χ f ∧ f s = F ∧ ∀ z, FixedAt σ (f z) l := by
  obtain ⟨H,hpos,hK,hR,hP⟩ := height_function ho hdeg hσ
  let f := fun z : ℂ => fun g : bigU σ n => ((H g : ℂ)^(z-s)) • F g
  have h (z : ℂ) : FixedAt σ (f z) l := by
    intro g u hu
    unfold f
    rw [hR g u hu.1, hL g u hu]
  have hi := congruence_finite_index σ n (tpow_mem k K l) (tpow_ne k K l)
  refine ⟨f, ⟨⟨_,open_level hl,h⟩,?_,?_⟩, by funext g; simp [f], h⟩
  · intro z m a h hm u hu g
    change f z (m*u*g) = inducing χ k n z a • τ h (f z g)
    unfold f
    rw [hP m a h hm u hu, hF m a h hm u hu, map_smul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (absK_pos k _).le (hpos _).le, smul_smul, smul_smul]
    congr 1
    have hx := Complex.ofReal_ne_zero.mpr (absK_pos k a).ne'
    unfold inducing
    rw [show z + (↑(n+1 : ℕ) : ℂ)/2 = (z-s)+(s + (↑(n+1 : ℕ) : ℂ)/2) by ring,
      Complex.cpow_add (z-s) (s + (↑(n+1 : ℕ) : ℂ)/2) hx]
    ring
  · intro z y v hv
    simp [f, hK v hv]

end Lift

section Family

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}
  {M' : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}

omit [Fintype k] [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  [AddCommGroup V] [Module ℂ V] in
set_option maxHeartbeats 3800000 in
theorem compact_fixed {l : ℕ} (h : ∀ z, FixedAt σ (f z) l)
    {g : bigU σ n} (hg : g ∈ bigK σ n) : PointFix f g l := by
  intro z x u hu
  have hi := (bigK σ n).inv_mem hg
  have h' : g⁻¹*u*g ∈ congruence σ n (tpow k K l) :=
    ⟨(bigK σ n).mul_mem ((bigK σ n).mul_mem hi hu.1) hg, by
      simpa only [inv_inv] using hu.2.conjugate hi⟩
  rw [show x*u*g = x*g*(g⁻¹*u*g) by group, h z _ _ h']

set_option maxHeartbeats 3800000 in
theorem Operator.lift (hM : Operator τ w χ Q M) (hf : Flat τ χ f)
    (ho : Fintype.card k % 2 = 1) (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hw : Flip w)
    (sm : SmoothRep (OpenAt k (smallGroup σ n)) τ)
    (cpt : CompactCoefficients (smallCompact σ n) (OpenAt k (smallGroup σ n)) τ)
    (sep : ∀ x y : V, (∀ φ, Smooth (OpenAt k (smallGroup σ n)) τ φ → φ x = φ y) → x = y)
    (hχ : ∀ a : Kˣ, ‖(χ a : ℂ)‖ = 1)
    (hψ : ∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹)
    (hQ : Q ≠ 0) (hd : factor (χ (squareT k K) : ℂ) ∣ Q)
    {l : ℕ} (hl : 1 ≤ l) (hL : ∀ z, FixedAt σ (f z) l) {s : ℂ} (hs : Q.eval (parameter (Fintype.card k) s) ≠ 0) :
    ∃ f', Flat τ ψ f' ∧ f' (-s) = M f s ∧ ∀ z, FixedAt σ (f' z) l := by
  obtain ⟨T,hT⟩ := hM.functional ho hdeg hσ hw sm cpt sep hQ (hχ _) hd s hs
  apply (hM.induced hf sep ho hdeg hσ hw hψ hQ s hs).lift ho hdeg hσ hl
  intro g u hu
  rw [← hT f hf, ← hT f hf]
  apply congrArg T
  funext x
  rw [← mul_assoc, hL s _ _ hu]


end Family
section Uniform
variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}


set_option maxHeartbeats 3800000 in
theorem support_fixed (sm : SmoothRep (OpenAt k (smallGroup σ n)) τ)
    (adm : Admissible (OpenAt k (smallGroup σ n)) τ)
    (cpt : CompactCoefficients (smallCompact σ n) (OpenAt k (smallGroup σ n)) τ)
    (φ : V →ₗ[ℂ] ℂ) (hφ : Smooth (OpenAt k (smallGroup σ n)) τ φ)
    {l : ℕ} (hl : 2 ≤ l) :
    ∃ S : Set (smallGroup σ n ⧸ smallCompact σ n), S.Finite ∧
      ∀ h : smallGroup σ n, (h : smallGroup σ n ⧸ smallCompact σ n) ∉ S →
      ∀ x : V, (∀ u : smallGroup σ n, HigherRank.AtLevel k l u → τ u x = x) → φ (τ h x) = 0 := by
  classical
  let A := {h : smallGroup σ n | h ∈ smallCompact σ n ∧ HigherRank.AtLevel k l h}
  let L := Subgroup.closure A
  have hl' : OpenAt k (smallGroup σ n) L :=
    ⟨(Subgroup.closure_le _).mpr (fun _ h => h.1),l,by omega,
      fun x hx ha => Subgroup.subset_closure (show x ∈ A from ⟨hx,ha⟩)⟩
  let W : Submodule ℂ V := ⨅ h : L, LinearMap.ker ((τ h.1).toLinearMap - LinearMap.id)
  let : Module.Finite ℂ W := adm L hl'
  let b := Module.finBasis ℂ W
  choose S hf hs using fun i => HigherRank.compact_all_representatives (fun L h =>
    HigherRank.open_index (k := k) (A := smallGroup σ n) L h) sm cpt (b i).val φ hφ
  refine ⟨⋃ i, S i,Set.finite_iUnion hf,fun h hn x hx => ?_⟩
  have hx' : x ∈ W := by
    refine (Submodule.mem_iInf _).mpr fun t => LinearMap.mem_ker.mpr (sub_eq_zero.mpr ?_)
    change τ t.val x = x
    have ht : t.val ∈ Subgroup.closure A := t.property
    generalize t.val = z at ht ⊢
    induction ht using Subgroup.closure_induction with
    | mem g hg => exact hx _ hg.2
    | one => rw [map_one];rfl
    | mul g v _ _ hg hv => rw [← HigherRank.rep_mul,hv,hg]
    | inv g _ hg =>
      apply (τ g).injective
      rw [HigherRank.rep_mul,mul_inv_cancel,hg,map_one]
      rfl
  have hz (i) : φ (τ h (b i).val) = 0 := by
    by_contra ne
    exact hn (Set.mem_iUnion.mpr ⟨i,hs i _ ne⟩)
  let u : W := ⟨x,hx'⟩
  have he : ∑ i, b.repr u i • (b i).val = x := by
    simpa only [map_sum,map_smul,Submodule.subtype_apply] using congrArg W.subtype (b.sum_repr u)
  rw [← he]
  simp only [map_sum,map_smul,hz,smul_zero,Finset.sum_const_zero]

set_option maxHeartbeats 3800000 in
theorem uniform_defect
    (sm : SmoothRep (OpenAt k (smallGroup σ n)) τ)
    (cpt : CompactCoefficients (smallCompact σ n) (OpenAt k (smallGroup σ n)) τ)
    (adm : Admissible (OpenAt k (smallGroup σ n)) τ)
    (ho : Fintype.card k % 2 = 1) (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hw : Flip w)
    {l : ℕ} (hl : 2 ≤ l) {e : unip σ n ≃* unip σ n} (he : Dilates e)
    (P : Cells σ n l → Cells σ n l)
    (hP : ∀ x : unip σ n, P x = (e x : Cells σ n l))
    (φ : V →ₗ[ℂ] ℂ) (hφ : Smooth (OpenAt k (smallGroup σ n)) τ φ) :
    ∃ t : Finset (Cells σ n l), ∀ f, Flat τ ψ f → ∀ v, PointFix f v l →
      ∀ s i, i ∉ t → φ (defect (Fintype.card k) (Fintype.card k ^ (2*(n+1)))
        (ψ (squareT k K) : ℂ) P (sample w v f l) s i) = 0 := by
  classical
  obtain ⟨S,hS,hsupp⟩ := support_fixed sm adm cpt φ hφ hl
  obtain ⟨p,y,hp,hy,hx⟩ := choose_rows hdeg hσ w l
  choose m a r hm ha hr b hb hmb using
    fun i => split_coordinates (aut_involutive hdeg σ) (hp i)
  obtain ⟨C,hC⟩ := levi_bound hdeg hσ S hS
  let T := (l+2)+(l+2)+C+l
  have hcount := dilation_index ho hdeg hσ hl he
  obtain ⟨t, ht⟩ := contraction_exceptions _ e (he.into l) hcount (by positivity) (T+1)
  have good (x : unip σ n) (hs : (r x : smallGroup σ n ⧸ smallCompact σ n) ∈ S)
      (hn : e^[T] x ∉ rootLevel σ n l) : GoodChart (l+2) x := by
    obtain ⟨z,hz,hz'⟩ := change_sample hy hx x
    refine (outside_chart hdeg hσ hw he l C x (hp x) hz' hz ?_).resolve_right hn
    intro i j
    have h := hC (r x) hs i j
    rw [hr] at h
    exact h
  refine ⟨t,fun f hf v hL s i hi => ?_⟩
  have kill (j : Cells σ n l) (hj : (r j : smallGroup σ n ⧸ smallCompact σ n) ∉ S) :
      φ (sample w v f l s j) = 0 := by
    rw [sample,hx j,hmb j,mul_assoc (m j * b j),hf.2.1 _ _ _ _ (hm j) _ (hb j),map_smul]
    suffices h : φ (τ (r j) (f s (y j*v))) = 0 by rw [h,smul_zero]
    apply hsupp _ hj
    intro u hu
    obtain ⟨z,hz,hz',_⟩ := pad_open hu
    have hv := hf.2.1 s z 1 u hz' 1 (unip σ n).one_mem (y j*v)
    rw [mul_one,← mul_assoc] at hv
    have hcon : (y j)⁻¹*z*y j ∈ congruence σ n (tpow k K l) :=
      ⟨(bigK _ _).mul_mem ((bigK _ _).mul_mem ((bigK _ _).inv_mem (hy j)) hz.1) (hy j),
        by simpa only [inv_inv] using hz.2.conjugate ((bigK _ _).inv_mem (hy j))⟩
    rw [show z*y j = y j*((y j)⁻¹*z*y j) by group,hL _ _ _ hcon,
      show inducing ψ k n s 1 = 1 by simp [inducing,absK],one_smul] at hv
    exact hv.symm
  by_cases hs : (r i : smallGroup σ n ⧸ smallCompact σ n) ∈ S ∨
      (r (P i) : smallGroup σ n ⧸ smallCompact σ n) ∈ S
  · rw [defect]
    suffices h : sample w v f l s i = ((ψ (squareT k K) : ℂ) *
        parameter (Fintype.card k) s ^ 4 / ((Fintype.card k ^ (2*(n+1)) : ℕ) : ℂ)) •
        sample w v f l s (P i) by rw [h,sub_self,map_zero]
    induction i using QuotientGroup.induction_on with
    | _ x =>
      rw [hP] at hs ⊢
      rw [sample_eq hL,sample_eq hL]
      apply Covariant.step hf.2.1 hdeg hw he hL
      rcases hs with hs | hs
      · refine .inl (good x hs (fun h => hi (ht _ ?_)))
        rw [Function.iterate_succ_apply']
        exact he.into l ⟨_,h,rfl⟩
      · refine .inr (good (e x) hs (fun h => hi (ht _ ?_)))
        rw [Function.iterate_succ_apply]
        exact h


  · rw [defect,map_sub,map_smul,kill _ (fun h => hs (.inl h)),kill _ (fun h => hs (.inr h)),
      smul_zero,sub_self]

set_option maxHeartbeats 3800000 in
theorem uniform_scalar
    (adm : Admissible (OpenAt k (smallGroup σ n)) τ)
    (sm : SmoothRep (OpenAt k (smallGroup σ n)) τ)
    (cpt : CompactCoefficients (smallCompact σ n) (OpenAt k (smallGroup σ n)) τ) (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hw : Flip w)
    (hQ : Q ≠ 0) (ha : ‖(ψ (squareT k K) : ℂ)‖ = 1)
    (hd : factor (ψ (squareT k K) : ℂ) ∣ Q) (hM : Operator τ w ψ Q M)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ p : Cells σ n m → Cells σ n m, ∀ φ, Smooth (OpenAt k (smallGroup σ n)) τ φ →
      ∃ t : Finset (Cells σ n m), ∀ f, Flat τ ψ f → ∀ g, PointFix f g m →
      ∀ s, Q.eval (parameter (Fintype.card k) s) ≠ 0 → φ (M f s g) =
        φ (annularValue (Fintype.card k) (Fintype.card k ^ (2*(n+1))) (ψ (squareT k K) : ℂ)
          p t (weighted m w g f) s) := by
  classical
  let q := Fintype.card k
  let d := q ^ (2*(n+1))
  let D := rootLevel σ n m
  let a := (ψ (squareT k K) : ℂ)
  have hq : 1 < q := Fintype.one_lt_card
  have hd0 : 0 < d := by unfold d; exact pow_pos (by omega) _
  obtain ⟨e, he⟩ := dilation (n := n) σ
  have hsub := he.into m
  have hi := dilation_index ho hdeg hσ hm he
  obtain ⟨E, hE⟩ := quotient_contraction D e hsub hi hd0
  let p := fun i => (E i).1
  have hp (x : unip σ n) : p x = (e x : unip σ n ⧸ D) := hE x
  let o := ((1 : unip σ n) : unip σ n ⧸ D)
  have hpo : p o = o := by unfold o; rw [hp, map_one]
  have hreach (i : unip σ n ⧸ D) : ∃ j : ℕ, p^[j] i = o := by
    induction i using QuotientGroup.induction_on with
    | _ x =>
      obtain ⟨j, hj⟩ := he.reaches hdeg hσ m x
      have hit (b : ℕ) : p^[b] (x : unip σ n ⧸ D) = (e^[b] x : unip σ n ⧸ D) := by
        induction b with
        | zero => rfl
        | succ b ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hp]
      refine ⟨j, ?_⟩
      unfold o
      rw [hit, QuotientGroup.eq, mul_one]
      exact D.inv_mem hj
  refine ⟨p,fun φ hφ => ?_⟩
  obtain ⟨t,h⟩ := uniform_defect (ψ := ψ) sm cpt adm ho hdeg hσ hw hm he p hp φ hφ
  refine ⟨t,fun f hf g hg s hs => ?_⟩
  have hb := h f hf g hg
  let F := weighted m w g f
  have htail (z : ℂ) (i) (hi' : i ∉ t) :
      φ (F z i) = (a * parameter q z ^ 4 / d) • φ (F z (p i)) := by
    have h := hb z i hi'
    rw [defect,map_sub,map_smul,sub_eq_zero] at h
    simp only [F,weighted,map_smul,smul_eq_mul]
    change _ * φ (sample w g f m z i) = _ * (_ * φ (sample w g f m z (p i)))
    rw [h,smul_eq_mul,mul_left_comm]
  have hF (i) : Laurent q (fun z => φ (F z i)) := by
    simp only [F, weighted, map_smul, smul_eq_mul]
    exact (Laurent.const _ _).mul (hf.laurent hdeg hσ _ φ) hq
  obtain ⟨j, P, hP⟩ := annular_rational hq a p t F φ (d := d) hF hd
  have hA : WithDen q Q (fun z => φ (annularValue q d a p t F z)) :=
    WithDen.of_eval (P := P) (j := j) hP
  obtain ⟨R, hR⟩ := hM.at_level hf hdeg hσ g (m := m) hg
  refine (hM.withDen hf g φ hφ).agree hA hq hQ (max R 0) ?_ s hs
  intro z hz
  have h₁ := hR z ((le_max_left R 0).trans_lt hz) φ hφ
  have h₂ := annular_hasSum hq hd0 ha E (fun _ => rfl) hpo hreach t (fun z i => φ (F z i)) z
    ((le_max_right R 0).trans_lt hz) (htail z) (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  have hc : HasSum (fun i => φ (F z i)) (φ (annularValue q d a p t F z)) := by
    simpa only [LinearMap.id_apply, annularValue, map_smul, map_sum, map_sub] using h₂
  simp only [F, weighted, map_smul, smul_eq_mul] at hc
  exact h₁.unique hc

end Uniform
end UnitaryV4
namespace UnitaryV4
open HigherRank (parameter Laurent WithDen factor OpenAt Smooth SmoothRep
  CompactCoefficients Admissible annularValue div_regular dual_annulus)
section Family

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}
  {M' : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}
open Polynomial in
set_option maxHeartbeats 3800000 in
theorem composite_formula (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hw : Flip w)
    (sm : SmoothRep (OpenAt k (smallGroup σ n)) τ)
    (cpt : CompactCoefficients (smallCompact σ n) (OpenAt k (smallGroup σ n)) τ)
    (adm : Admissible (OpenAt k (smallGroup σ n)) τ)
    (hQ : Q ≠ 0) (ha : ‖(ψ (squareT k K) : ℂ)‖ = 1)
    (hd' : factor (ψ (squareT k K) : ℂ) ∣ Q)
    (hM : Operator τ w χ Q M) (hM' : Operator τ w ψ Q M') (hf : Flat τ χ f)
    {l : ℕ} (hl : 2 ≤ l) (φ : V →ₗ[ℂ] ℂ) (hφ : Smooth (OpenAt k (smallGroup σ n)) τ φ) :
    ∃ (j : ℤ) (P : Polynomial ℂ), ∀ s, Q.eval (parameter (Fintype.card k) s) ≠ 0 →
      Q.eval (parameter (Fintype.card k) (-s)) ≠ 0 →
      ∀ f', Flat τ ψ f' → f' (-s) = M f s → (∀ z, FixedAt σ (f' z) l) →
      φ (M' f' (-s) w) = parameter (Fintype.card k) s ^ j *
        (P.eval (parameter (Fintype.card k) s) /
          (Q * (X^4 - C (ψ (squareT k K) : ℂ))).eval (parameter (Fintype.card k) s)) := by
  let q := Fintype.card k
  let d := q^(2*(n+1))
  let a := (ψ (squareT k K) : ℂ)
  let F := weighted l w w (M f)
  have hq : 1 < q := Fintype.one_lt_card
  obtain ⟨p,hp⟩ := uniform_scalar adm sm cpt ho hdeg hσ hw hQ ha hd' hM' hl
  obtain ⟨t,h⟩ := hp φ hφ
  have hF (i) : WithDen q Q (fun s => φ (F s i)) := by
    simp only [F,weighted,map_smul,smul_eq_mul]
    exact (hM.withDen hf _ φ hφ).mul_laurent (Laurent.const _ _) hq
  obtain ⟨j,P,hP⟩ := dual_annulus hq d a p t F φ hF
  refine ⟨j,P,?_⟩
  intro s hs hs' f' hf' he hL
  rw [h f' hf' w (compact_fixed hL hw.compact) (-s) hs', ← hP s hs (div_regular hd' hs')]
  simp only [annularValue, F, weighted, neg_neg, he]
  rfl

end Family
section Axis

open Polynomial ComplexConjugate

set_option maxHeartbeats 3800000 in
theorem parameter_conj (q : ℕ) (s : ℂ) : conj (parameter q s) = parameter q (conj s) := by
  have hq : (q : ℂ).arg = 0 := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (by positivity)]
  have h := Complex.cpow_conj (q:ℂ) (-s) (by rw [hq]; exact Real.pi_pos.ne)
  rw [map_neg, map_natCast] at h
  exact h.symm

set_option maxHeartbeats 3800000 in
theorem axis_regular {q : ℕ} (hq : 1 < q) {Q : Polynomial ℂ} (hQ : Q ≠ 0) :
    ∃ s : ℂ, conj s = -s ∧ Q.eval (parameter q s) ≠ 0 ∧ Q.eval (parameter q (-s)) ≠ 0 := by
  let U := Set.Ioo (-Real.pi) Real.pi
  let x := fun r : ℝ => Complex.exp (r*Complex.I)
  have hx : Set.InjOn x U := by
    intro r hr t ht he
    have h := congrArg Complex.log he
    unfold x at h
    rw [Complex.log_exp (by simpa using hr.1) (by simpa using hr.2.le),
      Complex.log_exp (by simpa using ht.1) (by simpa using ht.2.le)] at h
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h)
  have hinf : (x '' U).Infinite := (Set.Ioo_infinite (neg_lt_self Real.pi_pos)).image hx
  let S := Q.roots.toFinset
  have hfin : (↑S ∪ (conj '' (↑S : Set ℂ)) : Set ℂ).Finite :=
    S.finite_toSet.union (S.finite_toSet.image _)
  obtain ⟨y,⟨r,_,rfl⟩,hy⟩ := hinf.exists_notMem_finite hfin
  let L := Real.log (q : ℝ)
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have hL : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hq').ne'
  let s := -(r * Complex.I) / (L : ℂ)
  have hcon : conj s = -s := by simp [s,neg_div]
  have hpar : parameter q s = x r := by
    rw [parameter, Complex.cpow_def_of_ne_zero (by exact_mod_cast (show q ≠ 0 by omega)),
      ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
    unfold s x
    congr 1
    change (L : ℂ) * _ = _
    field_simp
  refine ⟨s,hcon,?_,?_⟩
  · rw [hpar]
    intro h
    apply hy
    exact Or.inl (Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr h))
  · rw [← hcon, ← parameter_conj, hpar]
    intro h
    apply hy
    exact Or.inr ⟨_,Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr h),star_star _⟩

end Axis


end UnitaryV4


namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
open HigherRank (Smooth SmoothRep OpenAt parameter factor WithDen Laurent)
section Orbit

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

set_option maxHeartbeats 3800000 in
theorem vector_orbit (P L : Subgroup G) (w : G) (α : P → V → V)
    (h1 : ∀ v, α 1 v = v) (hm : ∀ p q v, α (p*q) v = α p (α q v))
    (h0 : ∀ p, α p 0 = 0) (v : V) (hα : ∀ p : P, w⁻¹*p.val*w ∈ L → α p v = v) :
    ∃ F : G → V, F w = v ∧ (∀ p : P, ∀ g, F (p.val*g) = α p (F g)) ∧
      (∀ g, ∀ u ∈ L, F (g*u) = F g) ∧ (∀ g, F g ≠ 0 → ∃ p : P, ∃ u ∈ L, g = p.val*w*u) := by
  classical
  let S := fun g => ∃ p : P, ∃ u ∈ L, g = p.val*w*u
  let F := fun g => if h : S g then α h.choose v else 0
  have hev (p : P) (u : G) (hu : u ∈ L) : F (p.val*w*u) = α p v := by
    have h : S (p.val*w*u) := ⟨p,u,hu,rfl⟩
    unfold F
    rw [dite_eq_left h]
    obtain ⟨a,ha,he⟩ := h.choose_spec
    have he' : α (p⁻¹*h.choose) v = v := by
      apply hα
      change w⁻¹*(p.val⁻¹*h.choose.val)*w ∈ L
      have hh : h.choose.val = p.val*w*u*a⁻¹*w⁻¹ := by
        have hr := congrArg (fun y => y*a⁻¹*w⁻¹) he
        simpa only [mul_inv_cancel_right] using hr.symm
      rw [hh, show w⁻¹*(p.val⁻¹*(p.val*w*u*a⁻¹*w⁻¹))*w = u*a⁻¹ by group]
      exact L.mul_mem hu (L.inv_mem ha)
    have eq := congrArg (α p) he'
    rwa [← hm,mul_inv_cancel_left] at eq
  have hZ (g) (h : ¬ S g) : F g = 0 := dite_eq_right h
  refine ⟨F, ?_, ?_, ?_, fun g hg => by by_contra h; exact hg (hZ g h)⟩
  · simpa only [Subgroup.coe_one,one_mul,mul_one,h1] using hev 1 1 L.one_mem
  · intro p g
    by_cases hg : S g
    · obtain ⟨q,u,hu,rfl⟩ := hg
      rw [hev q u hu, ← mul_assoc, ← mul_assoc, ← Subgroup.coe_mul, hev _ _ hu,hm]
    · rw [hZ _ hg,h0]
      apply hZ
      rintro ⟨q,u,hu,he⟩
      refine hg ⟨p⁻¹*q,u,hu,?_⟩
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, mul_assoc, ← mul_assoc q.val, ← he,
        inv_mul_cancel_left]
  · intro g u hu
    by_cases hg : S g
    · obtain ⟨p,a,ha,rfl⟩ := hg
      rw [hev p a ha, mul_assoc, hev _ _ (L.mul_mem ha hu)]
    · rw [hZ _ hg]
      apply hZ
      rintro ⟨q,a,ha,he⟩
      refine hg ⟨q,a*u⁻¹,L.mul_mem ha (L.inv_mem hu),?_⟩
      rw [← mul_assoc, ← he, mul_inv_cancel_right]

end Orbit
section Projection
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

set_option maxHeartbeats 3800000 in
noncomputable def firstProj (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) :
    parabolic σ n →* Kˣ := by
  have hn (p : parabolic σ n) : p.val.val.val 0 0 ≠ 0 :=
    σ.map_ne_zero_iff.mp (left_ne_zero_of_mul ((corners p.property).trans_ne one_ne_zero))
  exact ⟨⟨fun p => Units.mk0 _ (hn p),Units.ext (Matrix.one_apply_eq _)⟩,
    fun p q => Units.ext (mul_first _ _ (parabolic_col q.property) 0)⟩

set_option maxHeartbeats 3800000 in
noncomputable def midProj (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) :
    parabolic σ n →* smallGroup σ n := by
  choose f hf using fun p : parabolic σ n => small_of_gram (blockGram p.property)
  exact ⟨⟨f, Subtype.ext (Units.ext ((hf 1).trans one_inner))⟩,fun p q =>
    Subtype.ext (Units.ext (by
      change (f (p*q)).val.val = (f p).val.val * (f q).val.val
      rw [hf,hf,hf]
      exact parabolic_block_mul p.property q.property))⟩

set_option maxHeartbeats 3800000 in
theorem midProj_val (p : parabolic σ n) : (midProj σ n p).val.val = innerBlock p.val.val.val := by
  unfold midProj
  exact Classical.choose_spec (small_of_gram (blockGram p.property))

set_option maxHeartbeats 3800000 in
theorem firstProj_val (p : parabolic σ n) : (firstProj σ n p).val = p.val.val.val 0 0 := rfl

end Projection
section OrbitSupport

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}

omit [Fintype k] in
set_option maxHeartbeats 3800000 in
theorem first_column_test (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hw : Flip w)
    {l : ℕ} (hl : 1 ≤ l) {u : unip σ n} {p b : bigU σ n}
    (hp : p ∈ parabolic σ n) (hb : b ∈ congruence σ n (tpow k K l))
    (he : w*u.val = p*w*b) : u ∈ rootLevel σ n l := by
  let v := w*b⁻¹*w⁻¹
  have hv : Near (tpow k K l) v :=
    ((congruence _ _ _).inv_mem hb).2.conjugate (hw.compact)
  have hh : w*(u⁻¹).val*w = v*p⁻¹ := by
    have h := congrArg (fun g => w*g⁻¹) he
    simp only [mul_inv_rev, hw.inv, ← mul_assoc] at h
    unfold v
    rw [hw.inv]
    exact h
  have hc (i) : (w.val.val * (u⁻¹).val.val.val * w.val.val) i 0 =
      v.val.val i 0 * (p⁻¹).val.val 0 0 := by
    change (w*(u⁻¹).val*w).val.val i 0 = _
    rw [hh, mul_first _ _ (parabolic_col ((parabolic _ _).inv_mem hp))]
  have hr : (tpow k K l)⁻¹ ∉ ints k K := by
    intro h
    exact tpow_proper hdeg σ hσ ((tpow_dvd hl).trans ⟨_,h,(mul_inv_cancel₀ (tpow_ne k K l)).symm⟩)
  have hi := perturb_unit hdeg σ hσ hr (hv.diag 0) one_ne_zero
    (by rw [inv_one]; exact Subring.one_mem _)
  rw [add_comm, sub_add_cancel] at hi
  have h₀ : (w.val.val * (u⁻¹).val.val.val * w.val.val) 0 0 = 1 := by
    change (w*(u⁻¹).val*w).val.val 0 0 = 1
    rw [show w*(u⁻¹).val*w = w*(u⁻¹).val*w⁻¹ by rw [hw.inv],hw.conj_entry,swap_zero,
      radical_diag]
  have hi' : (p⁻¹).val.val 0 0 ∈ ints k K := by
    rw [eq_inv_of_mul_eq_one_right ((hc 0).symm.trans h₀)]
    exact hi.2
  have hx (i : Fin (n+2)) (h : i ≠ 0) :
      Deep k (tpow k K l) ((w.val.val * (u⁻¹).val.val.val * w.val.val) i 0) := by
    rw [hc]
    exact (hv.off h).mul hi'
  apply (rootLevel σ n l).inv_mem_iff.mp
  have hh' (i) (h : i ≠ 0) : AtDepth k l ((u⁻¹).val.val.val (swapEnds n i) (far n)) := by
    have hd := hx i h
    change AtDepth k l ((w*(u⁻¹).val*w).val.val i 0) at hd
    rw [show w*(u⁻¹).val*w = w*(u⁻¹).val*w⁻¹ by rw [hw.inv],hw.conj_entry,swap_zero] at hd
    exact hd
  rw [at_root (aut_involutive hdeg σ)]
  constructor
  · intro i
    simpa only [swap_mid, horizontal] using hh' _ (mid_ne_zero i)
  · simpa only [swap_far, centerEntry] using hh' _ (far_ne_zero n)

end OrbitSupport
section TestVector

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}

set_option maxHeartbeats 3800000 in
theorem test_vector (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hw : Flip w)
    (sm : SmoothRep (OpenAt k (smallGroup σ n)) τ)
    (hsm : ∃ r : ℕ, 1 ≤ r ∧ ∀ a : Kˣ,
      (∃ y ∈ ints k K, a.val = 1 + tpow k K r * y) → χ a = 1)
    (v : V) :
    ∃ (l : ℕ) (f : ℂ → bigU σ n → V), 2 ≤ l ∧ Flat τ χ f ∧
      (∀ z, FixedAt σ (f z) l) ∧ (∀ z, f z w = v) ∧
      ∀ z, ∀ u : unip σ n, u ∉ rootLevel σ n l → f z (w*u.val) = 0 := by
  obtain ⟨r,_,hr⟩ := hsm
  obtain ⟨D,⟨_,d,_,hd⟩,hD⟩ := sm v
  let l := r+d+2
  have hl : 2 ≤ l := by unfold l;omega
  let L := congruence σ n (tpow k K l)
  let α := fun p : parabolic σ n => fun x : V =>
    (χ (firstProj σ n p) : ℂ) • τ (midProj σ n p) x
  have h1 (x) : α 1 x = x := by simp [α]
  have hm (p q x) : α (p*q) x = α p (α q x) := by
    unfold α
    rw [map_mul,map_mul,map_mul,Units.val_mul,map_smul,← HigherRank.rep_mul,mul_smul]
  have h0 (p) : α p 0 = 0 := by simp [α]
  have hfix (p : parabolic σ n) (hp : w⁻¹*p.val*w ∈ L) : α p v = v := by
    have hp' := hp.2.conjugate hw.compact
    rw [show w*(w⁻¹*p.val*w)*w⁻¹ = p.val by group] at hp'
    have hχ : χ (firstProj σ n p) = 1 := by
      apply hr
      obtain ⟨y,hy,he⟩ := deep_shrink (show r ≤ l by unfold l;omega) (hp'.diag 0)
      exact ⟨y,hy,by rw [firstProj_val,← he,add_sub_cancel]⟩
    have hlev : HigherRank.AtLevel k d (midProj σ n p) := by
      intro i j
      have hx := deep_shrink (show d ≤ l by unfold l;omega) (hp' (mid n i) (mid n j))
      rw [Matrix.sub_apply,Matrix.one_apply, if_congr mid_inj rfl rfl] at hx
      rw [midProj_val]
      exact hx
    unfold α
    rw [hχ,hD _ (hd _ (level_compact hlev) hlev),Units.val_one,one_smul]
  obtain ⟨F,hFw,hP,hL,hS⟩ := vector_orbit _ L w α h1 hm h0 v hfix
  let b := -((↑(n+1 : ℕ) : ℂ)/2)
  have hF : Induced τ χ b F := by
    intro m a h hm u hu g
    have hp := levi_in_P hm
    obtain ⟨hu',ha,hh⟩ := radical_shape hu
    let p : parabolic σ n := ⟨m*u,(parabolic σ n).mul_mem hp hu'⟩
    have he : firstProj σ n p = a := by
      apply Units.ext
      change (m*u).val.val 0 0 = _
      rw [mul_first _ _ (parabolic_col hu'),hm.1,ha,mul_one]
    have he' : midProj σ n p = h := by
      apply Subtype.ext
      apply Units.ext
      rw [midProj_val]
      change innerBlock (m*u).val.val = _
      rw [parabolic_block_mul hp hu',hh,Matrix.mul_one]
      exact Matrix.ext hm.2.2.1
    change F (p.val*g) = _
    rw [hP]
    simp [α,he,he',inducing,b]
  obtain ⟨f,hf,he,hR⟩ := hF.lift ho hdeg hσ (l := l) (by omega) hL
  refine ⟨l,f,hl,hf,hR,fun z => ?_,?_⟩
  · rw [hf.2.2 z b w hw.compact, he, hFw]
  · intro z u hu
    have hz : F (w*u.val) = 0 := by
      by_contra h
      obtain ⟨p,b,hb,he⟩ := hS _ h
      exact hu (first_column_test hdeg hσ hw (by omega) p.property hb he)
    obtain ⟨m,a,h,hm,u',hu',v',hv',he'⟩ := iwasawa_levi hdeg hσ (w*u.val)
    rw [← he, he', hf.induced b _ _ _ hm _ hu', smul_eq_zero] at hz
    have hzero := (τ h).injective (((hz.resolve_left (inducing_ne _ _ _ _ _))).trans
      (map_zero (τ h)).symm)
    rw [he', hf.induced z _ _ _ hm _ hu', hf.2.2 z b v' hv', hzero, map_zero, smul_zero]

end TestVector
section TestValue

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}

set_option maxHeartbeats 3800000 in
theorem rootWeight_ne (σ : K ≃ₐ[LaurentSeries k] K) (n l : ℕ) : rootWeight σ n l ≠ 0 := by
  have hi := congruence_finite_index σ n (tpow_mem k K l) (tpow_ne k K l)
  have h : (bigK σ n).Commensurable (congruence σ n (tpow k K l)) :=
    ⟨⟨by rw [Subgroup.relIndex_eq_one.mpr (congruence_le _ _ _)]; decide⟩,⟨hi.index_ne_zero⟩⟩
  exact ratio_ne (h.comap (unip σ n).subtype)

set_option maxHeartbeats 3800000 in
theorem test_value (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hQ : Q ≠ 0) (hM : Operator τ w χ Q M)
    (sep : ∀ x y : V, (∀ φ, Smooth (OpenAt k (smallGroup σ n)) τ φ → φ x = φ y) → x = y)
    {l : ℕ} (hf : Flat τ χ f) (hL : ∀ z, FixedAt σ (f z) l)
    {v : V} (hv : ∀ z, f z w = v)
    (hZ : ∀ z, ∀ u : unip σ n, u ∉ rootLevel σ n l → f z (w*u.val) = 0)
    {s : ℂ} (hs : Q.eval (parameter (Fintype.card k) s) ≠ 0) :
    M f s 1 = rootWeight σ n l • v := by
  classical
  let D := rootLevel σ n l
  let o := ((1 : unip σ n) : unip σ n ⧸ D)
  have hq := Fintype.one_lt_card (α := k)
  obtain ⟨R,hR⟩ := hM.at_level hf hdeg hσ 1 (m := l)
    (by intro z x u hu; simpa only [mul_one] using hL z x u hu)
  apply sep
  intro φ hφ
  let b := φ (rootWeight σ n l • v)
  have hb : WithDen (Fintype.card k) Q (fun _ => b) :=
    ⟨_,(Laurent.const _ b).mul (show Laurent (Fintype.card k)
      (fun z => Q.eval (parameter (Fintype.card k) z)) from ⟨0,Q,by simp⟩) hq,
      fun z hz => (mul_div_cancel_right₀ b hz).symm⟩
  refine (hM.withDen hf 1 φ hφ).agree hb hq hQ R ?_ s hs
  intro z hz
  apply (hR z hz φ hφ).unique
  have hm (i : unip σ n ⧸ D) : Quotient.out i ∈ D ↔ i = o := by
    have he : (↑(Quotient.out i) : unip σ n ⧸ D) = i := QuotientGroup.out_eq' i
    rw [← show (↑(Quotient.out i) : unip σ n ⧸ D) = o ↔ i = o by rw [he]]
    unfold o
    rw [QuotientGroup.eq, mul_one, D.inv_mem_iff]
  let A := fun i : unip σ n ⧸ D => rootWeight σ n l * φ (f z (w*(Quotient.out i).val*1))
  have hA : HasSum A (A o) := hasSum_single o (by
    intro i hi
    unfold A
    rw [mul_one, hZ z _ (mt (hm i).mp hi), map_zero, mul_zero])
  change HasSum A b
  suffices e : A o = b by rw [← e]; exact hA
  unfold A b
  rw [mul_one, hL z w (Quotient.out o).val ((hm o).mpr rfl), hv, map_smul, smul_eq_mul]

end TestValue


end UnitaryV4
