import Mathlib

namespace SpinExchangeAux

open CliffordAlgebra

section
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (Q : QuadraticForm R V)

private def Sim (x : CliffordAlgebra Q) (a : Rˣ) : Prop :=
  x ∈ even Q ∧ IsUnit x ∧ x * reverse x = algebraMap R _ a ∧
  ∀ u : V, (∃ v : V, x * ι Q u = ι Q v * x) ∧ (∃ v : V, ι Q u * x = x * ι Q v)

private def pair (u v : V) (t : R) : CliffordAlgebra Q :=
  1 + t • (ι Q u * ι Q v)

private theorem polar_smul (u v : V) :
    ι Q u * ι Q v + ι Q v * ι Q u = QuadraticMap.polar Q u v • (1 : CliffordAlgebra Q) := by
  rw [ι_mul_ι_add_swap, Algebra.algebraMap_eq_smul_one]

private theorem vector_comm (u v x : V) :
    ι Q u * ι Q v * ι Q x =
      ι Q x * (ι Q u * ι Q v) +
        (QuadraticMap.polar Q v x • ι Q u - QuadraticMap.polar Q u x • ι Q v) := by
  have hv := eq_sub_of_add_eq (polar_smul Q v x)
  have hu := eq_sub_of_add_eq (polar_smul Q u x)
  rw [mul_assoc, hv, mul_sub, Algebra.mul_smul_comm, mul_one, ← mul_assoc, hu,
    sub_mul, Algebra.smul_mul_assoc, one_mul, mul_assoc]
  abel

private theorem pair_left (u v : V) (t d : R) (a : Rˣ)
    (hu : ι Q u * ι Q u = 0) (hv : ι Q v * ι Q v = 0)
    (hpair : ι Q u * ι Q v + ι Q v * ι Q u = d • (1 : CliffordAlgebra Q))
    (ha : 1 + t * d = ↑a) (x : V) :
    ∃ y, pair Q u v t * ι Q x = ι Q y * pair Q u v t := by
  have h₁ : ι Q u * pair Q u v t = ι Q u := by
    unfold pair
    rw [mul_add, mul_one, Algebra.mul_smul_comm, ← mul_assoc, hu, zero_mul, smul_zero, add_zero]
  have h₂ : ι Q v * pair Q u v t = (a : R) • ι Q v := by
    have h : ι Q v * (ι Q u * ι Q v) = d • ι Q v := by
      have e := congrArg (fun z => z * ι Q v) hpair
      change (ι Q u * ι Q v + ι Q v * ι Q u) * ι Q v = _ at e
      rw [add_mul, mul_assoc, hv, mul_zero, zero_add, mul_assoc] at e
      exact e.trans (by rw [Algebra.smul_mul_assoc, one_mul])
    unfold pair
    rw [mul_add, mul_one, Algebra.mul_smul_comm, h, smul_smul, ← ha, add_smul, one_smul]
  let b := t * QuadraticMap.polar Q v x
  let c := t * QuadraticMap.polar Q u x
  refine ⟨x + (b • u - (c * (↑(a⁻¹) : R)) • v), ?_⟩
  calc
    _ = ι Q x * pair Q u v t + (b • ι Q u - c • ι Q v) := by
      unfold pair
      rw [add_mul, one_mul, Algebra.smul_mul_assoc, vector_comm, mul_add, mul_one,
        Algebra.mul_smul_comm, smul_add, smul_sub, smul_smul, smul_smul, add_assoc]
    _ = _ := by
      rw [map_add, add_mul, map_sub, sub_mul, map_smul, map_smul, Algebra.smul_mul_assoc,
        Algebra.smul_mul_assoc, h₁, h₂, smul_smul, mul_assoc, Units.inv_mul, mul_one]

private theorem pair_norm (u v : V) (t d : R) (a : Rˣ)
    (hv : ι Q v * ι Q v = 0)
    (hpair : ι Q u * ι Q v + ι Q v * ι Q u = d • (1 : CliffordAlgebra Q))
    (ha : 1 + t * d = ↑a) :
    pair Q u v t * pair Q v u t = algebraMap R _ a := by
  have hz : ι Q u * ι Q v * (ι Q v * ι Q u) = 0 := by
    rw [mul_assoc, ← mul_assoc (ι Q v), hv, zero_mul, mul_zero]
  unfold pair
  rw [add_mul, one_mul, mul_add, mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    hz, smul_zero, smul_zero, add_zero, add_assoc, ← smul_add, add_comm (ι Q v * ι Q u),
    hpair, smul_smul, Algebra.algebraMap_eq_smul_one, ← ha, add_smul, one_smul]

private theorem even_pair (u v : V) : ι Q u * ι Q v ∈ even Q := by
  exact ι_mul_ι_mem_evenOdd_zero Q u v

private theorem pair_reverse (u v : V) (t : R) :
    reverse (pair Q u v t) = pair Q v u t := by
  unfold pair
  rw [map_add, reverse.map_one, map_smul, reverse.map_mul, reverse_ι, reverse_ι]

private theorem pair_sim (u v : V) (t d : R) (a : Rˣ)
    (hu : ι Q u * ι Q u = 0) (hv : ι Q v * ι Q v = 0)
    (hpair : ι Q u * ι Q v + ι Q v * ι Q u = d • (1 : CliffordAlgebra Q))
    (ha : 1 + t * d = ↑a) : Sim Q (pair Q u v t) a := by
  have hp' : ι Q v * ι Q u + ι Q u * ι Q v = d • (1 : CliffordAlgebra Q) :=
    (add_comm _ _).trans hpair
  have hn := pair_norm Q u v t d a hv hpair ha
  have hn' := pair_norm Q v u t d a hu hp' ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (even Q).add_mem (even Q).one_mem ((even Q).smul_mem (even_pair Q u v) t)
  · refine ⟨⟨pair Q u v t, (↑(a⁻¹) : R) • pair Q v u t, ?_, ?_⟩, rfl⟩
    · rw [Algebra.mul_smul_comm, hn, Algebra.algebraMap_eq_smul_one, smul_smul,
        Units.inv_mul, one_smul]
    · rw [Algebra.smul_mul_assoc, hn', Algebra.algebraMap_eq_smul_one, smul_smul,
        Units.inv_mul, one_smul]
  · rw [pair_reverse, hn]
  · intro x
    obtain ⟨y, hy⟩ := pair_left Q v u t d a hv hu hp' ha x
    refine ⟨pair_left Q u v t d a hu hv hpair ha x, y, ?_⟩
    simpa only [reverse.map_mul, reverse_ι, pair_reverse] using congrArg reverse hy

private theorem pair_product (u v z : V) (t s : R)
    (hu : ι Q u * ι Q u = 0)
    (hpair : ι Q u * ι Q v + ι Q v * ι Q u = 0) :
    pair Q u v t * pair Q u z s = 1 + (t • (ι Q u * ι Q v) + s • (ι Q u * ι Q z)) := by
  have h : ι Q v * ι Q u = -(ι Q u * ι Q v) :=
    eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hpair)
  have hz : ι Q u * ι Q v * (ι Q u * ι Q z) = 0 := by
    rw [mul_assoc, ← mul_assoc (ι Q v), h, neg_mul, mul_neg, ← mul_assoc,
      ← mul_assoc, hu, zero_mul, zero_mul, neg_zero]
  unfold pair
  rw [add_mul, one_mul, mul_add, mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    hz, smul_zero, smul_zero, add_zero, add_assoc, add_comm (s • _)]

private theorem correction (u v : V) (a : Rˣ)
    (hpair : ι Q u * ι Q v + ι Q v * ι Q u = 1) :
    1 + algebraMap R _ ((a : R) - 1) * (ι Q v * ι Q u) =
      algebraMap R _ (a : R) * (1 + algebraMap R _ ((↑(a⁻¹) : R) - 1) * (ι Q u * ι Q v)) := by
  have h : ι Q v * ι Q u = 1 - ι Q u * ι Q v :=
    eq_sub_of_add_eq ((add_comm _ _).trans hpair)
  rw [h, mul_add, mul_one, ← mul_assoc, ← map_mul (algebraMap R (CliffordAlgebra Q)), mul_sub (a : R), Units.mul_inv, mul_one,
    map_sub, map_sub, map_one]
  noncomm_ring

end

section
variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (Q : QuadraticForm R (I × Bool → R))
    (hQ : ∀ x, Q x = ∑ i : I, x (i,false) * x (i,true))

include hQ

private theorem coord_iso (i : I) (b : Bool) : Q (Pi.single (i,b) 1) = 0 := by
  cases b <;> simp [hQ, Pi.single_apply]

private theorem coord_sq (i : I) (b : Bool) :
    ι Q (Pi.single (i,b) 1) * ι Q (Pi.single (i,b) 1) = 0 := by
  rw [ι_sq_scalar, coord_iso Q hQ, map_zero]

private theorem coord_pair (i j : I) (b : Bool) :
    ι Q (Pi.single (i,false) 1) * ι Q (Pi.single (j,b) 1) +
      ι Q (Pi.single (j,b) 1) * ι Q (Pi.single (i,false) 1) =
      if i = j ∧ b = true then 1 else 0 := by
  rw [ι_mul_ι_add_swap]
  unfold QuadraticMap.polar
  rw [coord_iso Q hQ, coord_iso Q hQ, sub_zero, sub_zero, hQ]
  cases b
  · simp [Pi.single_apply]
  · by_cases hij : i = j
    · subst j
      simp [Pi.single_apply, mul_ite]
    · simp [Pi.single_apply, mul_ite, hij, Ne.symm hij]

private theorem root_good (i j : I) (b : Bool) (h : i ≠ j) (t : R) :
    Sim Q (1 + algebraMap R _ t *
      (ι Q (Pi.single (i,false) 1) * ι Q (Pi.single (j,b) 1))) 1 ∧
      ∀ s : R,
        (1 + algebraMap R _ t * (ι Q (Pi.single (i,false) 1) * ι Q (Pi.single (j,b) 1))) *
        (1 + algebraMap R _ s * (ι Q (Pi.single (i,false) 1) * ι Q (Pi.single (j,b) 1))) =
        1 + algebraMap R _ (t + s) * (ι Q (Pi.single (i,false) 1) * ι Q (Pi.single (j,b) 1)) := by
  have hpair := coord_pair Q hQ i j b
  simp only [h, false_and, ite_false] at hpair
  simp only [← Algebra.smul_def]
  constructor
  · exact pair_sim Q _ _ t 0 1 (coord_sq Q hQ i false) (coord_sq Q hQ j b)
      (by rw [zero_smul, hpair]) (by simp)
  · intro s
    exact (pair_product Q _ _ _ t s (coord_sq Q hQ i false) hpair).trans
      (by rw [add_smul])

private theorem root_comm (i j : I) (h : i ≠ j) (t s : R) :
    let p := fun b r => 1 + algebraMap R _ r *
      (ι Q (Pi.single (i,false) 1) * ι Q (Pi.single (j,b) 1))
    p true t * p false s = p false s * p true t := by
  have h₁ := coord_pair Q hQ i j true
  have h₂ := coord_pair Q hQ i j false
  simp only [h, false_and, ite_false] at h₁ h₂
  simp only [← Algebra.smul_def]
  exact (pair_product Q _ _ _ t s (coord_sq Q hQ i false) h₁).trans
    ((congrArg (fun z => 1 + z) (add_comm _ _)).trans
      (pair_product Q _ _ _ s t (coord_sq Q hQ i false) h₂).symm)

private theorem torus_good (i : I) (a : Rˣ) :
    Sim Q (1 + algebraMap R _ ((a : R) - 1) *
      (ι Q (Pi.single (i,false) 1) * ι Q (Pi.single (i,true) 1))) a := by
  rw [← Algebra.smul_def]
  exact pair_sim Q _ _ _ 1 a (coord_sq Q hQ i false) (coord_sq Q hQ i true)
    (by simp [coord_pair Q hQ]) (by simp)

private theorem swap_preserves (l : I) (x : I × Bool → R) :
    Q (x ∘ Equiv.swap (l,false) (l,true)) = Q x := by
  rw [hQ, hQ]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = l
  · subst i
    simp [mul_comm]
  · simp [Equiv.swap_apply_def, hi]

end

section
variable {B R : Type} [CommRing R] (Q : QuadraticForm R (B → R))
    (w : B ≃ B) (hw : Function.Involutive w)
    (ex : CliffordAlgebra Q ≃ₐ[R] CliffordAlgebra Q)
    (hι : ∀ x, ex (ι Q x) = ι Q (x ∘ w))

include hw hι in
private theorem exchange_involutive : Function.Involutive ex := by
  intro x
  induction x using CliffordAlgebra.induction with
  | algebraMap a => rw [ex.commutes, ex.commutes]
  | ι u =>
    rw [hι, hι]
    have h : (u ∘ w) ∘ w = u := funext fun b => congrArg u (hw b)
    rw [h]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

include hι in
private theorem exchange_reverse (x : CliffordAlgebra Q) :
    ex (reverse x) = reverse (ex x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap a => simp
  | ι u => rw [reverse_ι, hι, reverse_ι]
  | mul a b ha hb => simp only [reverse.map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

include hι in
private theorem exchange_even (x : CliffordAlgebra Q) (hx : x ∈ even Q) :
    ex x ∈ even Q := by
  refine even_induction Q (motive := fun z _ => ex z ∈ even Q) ?_ ?_ ?_ x hx
  · intro r
    rw [ex.commutes]
    exact (even Q).algebraMap_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact (even Q).add_mem ha hb
  · intro a b c _ hc
    rw [map_mul, map_mul, hι, hι]
    exact (even Q).mul_mem (even_pair Q _ _) hc

include hw hι in
private theorem exchange_sim (x : CliffordAlgebra Q) (a : Rˣ) :
    Sim Q (ex x) a ↔ Sim Q x a := by
  have forward (y : CliffordAlgebra Q) (hy : Sim Q y a) : Sim Q (ex y) a := by
    obtain ⟨he, hu, hn, hv⟩ := hy
    refine ⟨exchange_even Q w ex hι y he, hu.map ex, ?_, ?_⟩
    · rw [← exchange_reverse Q w ex hι, ← map_mul, hn, ex.commutes]
    · intro u
      obtain ⟨⟨v, hv⟩, ⟨z, hz⟩⟩ := hv (u ∘ w)
      have h : (u ∘ w) ∘ w = u := funext fun b => congrArg u (hw b)
      refine ⟨⟨v ∘ w, ?_⟩, ⟨z ∘ w, ?_⟩⟩
      · simpa only [map_mul, hι, h] using congrArg ex hv
      · simpa only [map_mul, hι, h] using congrArg ex hz
  refine ⟨fun h => ?_, forward x⟩
  have h' := forward (ex x) h
  rw [exchange_involutive Q w hw ex hι x] at h'
  exact h'

variable [DecidableEq B]

include hw hι in
private theorem exchange_basis (b : B) :
    ex (ι Q (Pi.single b 1)) = ι Q (Pi.single (w b) 1) := by
  rw [hι]
  congr 1
  funext i
  have h : w i = b ↔ i = w b :=
    ⟨fun h => (hw i).symm.trans (congrArg w h), fun h => (congrArg w h).trans (hw b)⟩
  simp [Pi.single_apply, h]

include hw hι in
private theorem exchange_lattice (O : Subring R) (x : CliffordAlgebra Q) :
    let S := Subring.closure (algebraMap R (CliffordAlgebra Q) '' (O : Set R) ∪
      Set.range (fun b => ι Q (Pi.single b 1)))
    ex x ∈ S ↔ x ∈ S := by
  intro S
  have hsub : S ≤ S.comap ex.toRingEquiv.toRingHom := by
    apply Subring.closure_le.mpr
    rintro _ (⟨r, hr, rfl⟩ | ⟨b, rfl⟩)
    · change ex (algebraMap R _ r) ∈ S
      rw [ex.commutes]
      exact Subring.subset_closure (Or.inl ⟨r, hr, rfl⟩)
    · change ex (ι Q (Pi.single b 1)) ∈ S
      rw [exchange_basis Q w hw ex hι]
      exact Subring.subset_closure (Or.inr ⟨w b, rfl⟩)
  have hf (z : CliffordAlgebra Q) (hz : z ∈ S) : ex z ∈ S := hsub hz
  refine ⟨fun h => ?_, hf x⟩
  have h' := hf (ex x) h
  rw [exchange_involutive Q w hw ex hι x] at h'
  exact h'

include hw hι in
private theorem exchange_semilinear [Fintype B]
    (τ : R ≃+* R) (γ : CliffordAlgebra Q ≃+* CliffordAlgebra Q) (twist : Bool)
    (hs : ∀ a, γ (algebraMap R _ a) = algebraMap R _ (τ a))
    (he : ∀ i, γ (ι Q (Pi.single i 1)) = ι Q (Pi.single (if twist then w i else i) 1))
    (x : CliffordAlgebra Q) : γ (ex x) = ex (γ x) := by
  have hb (b : B) : γ (ex (ι Q (Pi.single b 1))) = ex (γ (ι Q (Pi.single b 1))) := by
    rw [exchange_basis Q w hw ex hι, he, he, exchange_basis Q w hw ex hι]
    cases twist <;> rfl
  induction x using CliffordAlgebra.induction with
  | algebraMap a => rw [ex.commutes, hs, ex.commutes]
  | ι u =>
    have h : ι Q u = ∑ b : B, algebraMap R _ (u b) * ι Q (Pi.single b 1) := by
      have hu : u = ∑ b : B, u b • (Pi.single b 1 : B → R) := by
        funext i
        simp [Finset.sum_apply, Pi.single_apply]
      conv => lhs; rw [hu]
      simp only [map_sum, map_smul]
      simp only [Algebra.smul_def]
    rw [h]
    simp only [map_sum, map_mul, ex.commutes, hs, hb]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

end

section

variable {A R : Type} [Ring A] [CommRing R] {m : ℕ}

private def arm (e : Fin (m+2) × Bool → A) (scalar : R → A)
    (j : Option (Fin (m+1))) (t : R) : A :=
  match j with
  | some i => 1 + scalar t * (e (i.castSucc,false) * e (i.succ,true))
  | none => 1 + scalar t * (e ((Fin.last m).castSucc,false) * e (Fin.last (m+1),false))

omit [CommRing R] in
private theorem arm_image (e : Fin (m+2) × Bool → A) (scalar : R → A)
    (f : A ≃+* A) (τ : R → R)
    (hs : ∀ a, f (scalar a) = scalar (τ a))
    (he : ∀ i, f (e i) =
      e (Equiv.swap (Fin.last (m+1),false) (Fin.last (m+1),true) i))
    (j : Option (Fin (m+1))) (t : R) :
    f (arm e scalar j t) =
      arm e scalar (Equiv.swap none (some (Fin.last m)) j) (τ t) := by
  cases j with
  | none =>
    simp [arm, hs, he, Equiv.swap_apply_def, Fin.castSucc_ne_last, Fin.succ_last]
  | some i =>
    by_cases h : i = Fin.last m
    · subst i
      simp [arm, hs, he, Equiv.swap_apply_def, Fin.castSucc_ne_last, Fin.succ_last]
    · have hi : i.succ ≠ Fin.last (m+1) := by
        intro h'
        apply h
        apply Fin.ext
        have hh := congrArg Fin.val h'
        simp only [Fin.val_succ, Fin.val_last] at hh ⊢
        omega
      simp [arm, hs, he, Equiv.swap_apply_def, Fin.castSucc_ne_last, hi, h]

private theorem descent (e : Fin (m+2) × Bool → A) (scalar : R → A)
    (f γ : A ≃+* A) (τ : R ≃+* R)
    (hf : ∀ j t, f (arm e scalar j t) =
      arm e scalar (Equiv.swap none (some (Fin.last m)) j) t)
    (hs : ∀ a, γ (scalar a) = scalar (τ a))
    (he : ∀ i, γ (e i) =
      e (Equiv.swap (Fin.last (m+1),false) (Fin.last (m+1),true) i))
    (hc : ∀ t s, arm e scalar (some (Fin.last m)) t * arm e scalar none s =
      arm e scalar none s * arm e scalar (some (Fin.last m)) t)
    (t : R) (ht : τ (τ t) = t) :
    let z := fun a : R => arm e scalar (some (Fin.last m)) a * arm e scalar none (τ a)
    γ (z t) = z t ∧ f (z t) = z (τ t) ∧ τ t + τ (τ t) = t + τ t := by
  dsimp only
  rw [map_mul, arm_image e scalar γ τ hs he, arm_image e scalar γ τ hs he, map_mul,
    hf, hf, Equiv.swap_apply_right, Equiv.swap_apply_left, ht, hc, hc (τ t) t]
  exact ⟨rfl, rfl, add_comm _ _⟩

end

end SpinExchangeAux

open SpinExchangeAux in
theorem Conjectures.LanglandsBridges.V4SpinCliffordPinnedExchange : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] (m : ℕ),
    let I := Fin (m+2)
    let B := I × Bool
    let V := B → R
    ∀ Q : QuadraticForm R V,
    (∀ x, Q x = ∑ i : I, x (i,false) * x (i,true)) →
    let C := CliffordAlgebra Q
    let ι := CliffordAlgebra.ι Q
    let rev := CliffordAlgebra.reverse (Q := Q)
    let ev := CliffordAlgebra.even Q
    let scalar := algebraMap R C
    let e := fun b : B => ι (Pi.single b 1)
    let l := Fin.last (m+1)
    let k := (Fin.last m).castSucc
    let w := Equiv.swap (l,false) (l,true)
    let hyper := fun (i : I) (t : R) => 1 + scalar (t - 1) * (e (i,false) * e (i,true))
    let root := fun (j : Option (Fin (m+1))) (t : R) =>
      match j with
      | some i => 1 + scalar t * (e (i.castSucc,false) * e (i.succ,true))
      | none => 1 + scalar t * (e (k,false) * e (l,false))
    let r := Equiv.swap (none : Option (Fin (m+1))) (some (Fin.last m))
    let sim := fun (x : C) (a : Rˣ) =>
      x ∈ ev ∧ IsUnit x ∧ x * rev x = scalar a ∧
      ∀ u : V, (∃ v : V, x * ι u = ι v * x) ∧ (∃ v : V, ι u * x = x * ι v)
    let lattice := fun O : Subring R => Subring.closure (scalar '' (O : Set R) ∪ Set.range e)
    ∃ ex : C ≃ₐ[R] C,
      Function.Involutive ex ∧ (∀ x : V, ex (ι x) = ι (x ∘ w)) ∧
      (∀ x : C, ex (rev x) = rev (ex x)) ∧
      (∀ (x : C) (a : Rˣ), Iff (sim (ex x) a) (sim x a)) ∧
      (∀ O : Subring R, ∀ x, Iff (ex x ∈ lattice O) (x ∈ lattice O)) ∧
      (∀ (j : Option (Fin (m+1))) (t : R),
        sim (root j t) 1 ∧ ex (root j t) = root (r j) t ∧
        ∀ s : R, root j t * root j s = root j (t+s)) ∧
      (∀ i : I, ∀ t : Rˣ, sim (hyper i t) t ∧
        ex (hyper i t) = if i = l then scalar t * hyper i (↑(t⁻¹) : R) else hyper i t) ∧
      (∀ (τ : R ≃+* R) (γ : C ≃+* C) (twist : Bool),
        (∀ a, γ (scalar a) = scalar (τ a)) →
        (∀ i, γ (e i) = e (if twist then w i else i)) →
        (∀ x : C, γ (ex x) = ex (γ x)) ∧
        ∀ t : R, twist = true → τ (τ t) = t →
          let z := fun a : R => root (some (Fin.last m)) a * root none (τ a)
          γ (z t) = z t ∧ ex (z t) = z (τ t) ∧ τ t + τ (τ t) = t + τ t)) := by
  classical
  intro R _ m I B V Q hQ C ι rev ev scalar e l k w hyper root r sim lattice
  let W : Q.IsometryEquiv Q :=
    ⟨LinearEquiv.funCongrLeft R R w, swap_preserves Q hQ l⟩
  let ex := CliffordAlgebra.equivOfIsometry W
  have hι (x : V) : ex (ι x) = ι (x ∘ w) := by
    change CliffordAlgebra.equivOfIsometry W (CliffordAlgebra.ι Q x) =
      CliffordAlgebra.ι Q (W x)
    exact CliffordAlgebra.map_apply_ι W.toIsometry x
  have hw : Function.Involutive w := Equiv.swap_apply_self _ _
  have he (b : B) : ex (e b) = e (w b) := exchange_basis Q w hw ex hι b
  have hr (j : Option (Fin (m+1))) (t : R) : ex (root j t) = root (r j) t :=
    arm_image e scalar ex.toRingEquiv id ex.commutes he j t
  have hk : k ≠ l := Fin.castSucc_ne_last _
  refine ⟨ex, exchange_involutive Q w hw ex hι, hι, exchange_reverse Q w ex hι,
    exchange_sim Q w hw ex hι, exchange_lattice Q w hw ex hι, ?_, ?_, ?_⟩
  · intro j t
    have h : sim (root j t) 1 ∧ ∀ s, root j t * root j s = root j (t+s) := by
      cases j with
      | none => exact root_good Q hQ k l false hk t
      | some i =>
        have hi : i.castSucc ≠ i.succ := by
          intro h
          have hh := congrArg Fin.val h
          simp only [Fin.val_castSucc, Fin.val_succ] at hh
          omega
        exact root_good Q hQ i.castSucc i.succ true hi t
    exact ⟨h.1, hr j t, h.2⟩
  · intro i a
    refine ⟨torus_good Q hQ i a, ?_⟩
    have hs (t : R) : ex (scalar t) = scalar t := ex.commutes t
    unfold hyper
    rw [map_add, map_one, map_mul, hs, map_mul, he, he]
    by_cases hi : i = l
    · subst i
      rw [ite_eq_left rfl]
      have h₁ : w (l,false) = (l,true) := Equiv.swap_apply_left _ _
      have h₂ : w (l,true) = (l,false) := Equiv.swap_apply_right _ _
      rw [h₁, h₂]
      exact correction Q (Pi.single (l,false) 1) (Pi.single (l,true) 1) a
        (by simp [coord_pair Q hQ])
    · have hf (b : Bool) : w (i,b) = (i,b) :=
        Equiv.swap_apply_of_ne_of_ne (by simp [hi]) (by simp [hi])
      rw [hf, hf, ite_eq_right hi]
  · intro τ γ twist hs hg
    refine ⟨exchange_semilinear Q w hw ex hι τ γ twist hs hg, ?_⟩
    intro t ht htau
    subst twist
    have hc (t s : R) :
        arm e scalar (some (Fin.last m)) t * arm e scalar none s =
        arm e scalar none s * arm e scalar (some (Fin.last m)) t := by
      simp only [arm, Fin.succ_last]
      exact root_comm Q hQ k l hk t s
    exact descent e scalar ex.toRingEquiv γ τ hr hs hg hc t htau
