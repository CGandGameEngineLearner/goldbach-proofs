import Mathlib

namespace Sha457

open Algebra.FormallyUnramified

theorem markedEx : (by
  classical
  exact
    ∀ (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
      [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
      [Module.Finite A B] [Algebra.Etale A B]
      (t : A) (p : A →ₐ[R] R) (q : B →ₐ[R] R),
    Function.Injective (fun x : A => t * x) →
    RingHom.ker p.toRingHom = Ideal.span ({t} : Set A) →
    (∀ a, q (algebraMap A B a) = p a) →
    let u := algebraMap A B t
    let marked := fun r : B =>
      q r = 0 ∧ ∀ b, q b = 0 → (1 - r) * b ∈ Ideal.span ({u} : Set B)
    ∃ r, marked r) := by
  classical
  intro R A B _ _ _ _ _ _ _ _ _ t p q _ hk hq u marked
  let I := Ideal.span ({u} : Set B)
  let f := Ideal.Quotient.mkₐ A I
  have hu : q u = 0 := by
    rw [show u = algebraMap A B t from rfl,hq]
    change t ∈ RingHom.ker p.toRingHom
    rw [hk]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hin : I ≤ RingHom.ker q.toRingHom := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hu)
  let h := Ideal.Quotient.lift I q.toRingHom (fun _ h => hin h)
  have hf (b : B) : h (f b) = q b := rfl
  have hq' (r : R) : q (algebraMap R B r) = r := q.commutes r
  have hp' (r : R) : p (algebraMap R A r) = r := p.commutes r
  have comm (a : A) : f (algebraMap R B (q (algebraMap A B a))) =
      algebraMap A (B ⧸ I) a := by
    rw [hq, ← f.commutes, IsScalarTower.algebraMap_apply R A B]
    have ha : algebraMap R A (p a) - a ∈ Ideal.span ({t} : Set A) := by
      rw [← hk]
      change p (algebraMap R A (p a) - a) = 0
      rw [map_sub, hp', sub_self]
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp ha
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub,hb,map_mul]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right u _)
  let g : B →ₐ[A] (B ⧸ I) :=
    { toRingHom := f.toRingHom.comp ((algebraMap R B).comp q.toRingHom)
      commutes' := comm }
  have hg (b : B) : g b = f (algebraMap R B (q b)) := rfl
  let e := equalizerIdempotent f g
  have he : Ideal.span ({1 - e} : Set (B ⧸ I)) ≤ RingHom.ker h := by
    rw [show e = equalizerIdempotent f g from rfl, span_equalizerIdempotent_one_sub_eq]
    apply Ideal.span_le.mpr
    rintro _ ⟨b,rfl⟩
    change h (f b - g b) = 0
    rw [map_sub,hg,hf,hf,hq',sub_self]
  obtain ⟨r,hr⟩ := Ideal.Quotient.mkₐ_surjective A I (1 - e)
  change f r = 1 - e at hr
  refine ⟨r, ?_, ?_⟩
  · rw [← hf,hr]
    exact he (Ideal.subset_span (Set.mem_singleton _))
  · intro b hb
    have heq : f (1 - r) = e := by rw [map_sub,map_one,hr,sub_sub_cancel]
    have eqb : f b * e = g b * e := apply_mul_equalizerIdempotent f g b
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f ((1-r)*b) = 0
    rw [map_mul, heq, mul_comm, eqb, hg, hb, map_zero, map_zero, zero_mul]

end Sha457

namespace Uni455

theorem split : (by
  classical
  exact
    ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (t : A),
    Function.Injective (fun x : A => t * x) →
    ∀ (D : Type) [CommRing D] [Algebra R D] [Module.Finite R D] [Module.Projective R D]
      (p : A →ₐ[R] D), Function.Surjective p →
    RingHom.ker p.toRingHom = Ideal.span ({t} : Set A) →
    ∃ (d : A →ₗ[R] A) (ι : Type) (_ : Fintype ι) (u : ι → A →ₗ[R] R) (b : ι → A),
      (∀ x, d (t*x) = x) ∧ (∀ j x, u j (t*x) = 0) ∧ ∀ x, x = t * d x + ∑ j, u j x • b j) := by
  classical
  intro R A _ _ _ t ht D _ _ _ _ p hp hk
  obtain ⟨s,hs⟩ := p.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hp)
  have hs' (y : D) : p (s y) = y := LinearMap.congr_fun hs y
  have hker (x : A) : p x = 0 ↔ t ∣ x := by
    change x ∈ RingHom.ker p.toRingHom ↔ _
    rw [hk, Ideal.mem_span_singleton]
  have ht0 (x : A) : p (t*x) = 0 := (hker _).mpr (dvd_mul_right t x)
  let l : A →ₗ[R] A := LinearMap.id - s.comp p.toLinearMap
  have hl (x : A) : t ∣ l x := by
    apply (hker _).mp
    change p (x - s (p x)) = 0
    rw [map_sub, hs', sub_self]
  choose d hd using fun x => show ∃ y, l x = t * y from hl x
  let δ : A →ₗ[R] A :=
    { toFun := d
      map_add' := fun x y => ht (by
        change t * d (x + y) = t * (d x + d y)
        rw [mul_add, ← hd, ← hd, ← hd, map_add])
      map_smul' := fun c x => ht (by
        change t * d (c • x) = t * (c • d x)
        rw [mul_smul_comm, ← hd, ← hd, map_smul]) }
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' R D
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let e := Pi.basisFun R (Fin n)
  let u := fun j : Fin n => (e.coord j).comp (g.comp p.toLinearMap)
  let b := fun j : Fin n => s (f (e j))
  refine ⟨δ, Fin n, inferInstance, u, b, ?_, ?_, ?_⟩
  · intro x
    apply ht
    change t * d (t*x) = t*x
    rw [← hd]
    change t*x - s (p (t*x)) = t*x
    rw [ht0, map_zero, sub_zero]
  · intro j x
    change (e.coord j) (g (p (t*x))) = 0
    rw [ht0, map_zero, map_zero]
  · intro x
    have h := congrArg (fun v => s (f v)) (e.sum_repr (g (p x)))
    have hg' : f (g (p x)) = p x := LinearMap.congr_fun hg _
    simp only [map_sum, map_smul, hg'] at h
    change x = t * d x + ∑ j, e.repr (g (p x)) j • s (f (e j))
    rw [h, ← hd]
    exact (sub_add_cancel x (s (p x))).symm

end Uni455

namespace Sha457

theorem split : (by
  classical
  exact
    ∀ (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
      [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
      [Module.Finite A B] [Algebra.Etale A B]
      (t : A) (p : A →ₐ[R] R) (q : B →ₐ[R] R),
    Function.Injective (fun x : A => t * x) →
    RingHom.ker p.toRingHom = Ideal.span ({t} : Set A) →
    (∀ a, q (algebraMap A B a) = p a) →
    let u := algebraMap A B t
    Function.Injective (fun b : B => u*b) ∧
    ∃ (d : B →ₗ[R] B) (ι : Type) (_ : Fintype ι) (v : ι → B →ₗ[R] R) (b : ι → B),
      (∀ x, d (u*x) = x) ∧ (∀ j x, v j (u*x) = 0) ∧ ∀ x, x = u*d x + ∑ j, v j x • b j) := by
  classical
  intro R A B _ _ _ _ _ _ _ _ _ t p q ht hk _ u
  have hp : Function.Surjective p := fun x => ⟨algebraMap R A x, p.commutes x⟩
  obtain ⟨δ,J,hJ,v₀,b₀,hδ,hv₀,hb₀⟩ := Uni455.split R A t ht R p hp hk
  have : Module.FinitePresentation A B := Module.FinitePresentation.of_finite_of_finitePresentation A B
  have : Module.Projective A B := Module.Flat.projective_of_finitePresentation
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' A B
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let e := Pi.basisFun A (Fin n)
  let w (i : Fin n) := f (e i)
  let c (i : Fin n) : B →ₗ[A] A := (e.coord i).comp g
  have repr (x : B) : (∑ i, c i x • w i) = x := by
    have eq := congrArg f (e.sum_repr (g x))
    have eq' : f (g x) = x := LinearMap.congr_fun hg x
    simp only [map_sum, map_smul, eq'] at eq
    exact eq
  have cu (i : Fin n) (x : B) : c i (u*x) = t * c i x := by
    change c i (algebraMap A B t * x) = _
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  let d : B →ₗ[R] B := ∑ i, (δ.comp ((c i).restrictScalars R)).smulRight (w i)
  have deq (x : B) : d x = ∑ i, δ (c i x) • w i := by
    unfold d
    rw [LinearMap.sum_apply]
    rfl
  have hd (x : B) : d (u*x) = x := by
    simp only [deq, cu, hδ, repr]
  let v (ij : Fin n × J) : B →ₗ[R] R := (v₀ ij.2).comp ((c ij.1).restrictScalars R)
  let b (ij : Fin n × J) := b₀ ij.2 • w ij.1
  refine ⟨Function.LeftInverse.injective (show Function.LeftInverse d (fun x => u*x) from hd),
    d, Fin n × J, inferInstance, v, b, hd, ?_, ?_⟩
  · intro ij x
    change v₀ ij.2 (c ij.1 (u*x)) = 0
    rw [cu, hv₀]
  · intro x
    rw [deq, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (repr x).symm.trans (Finset.sum_congr rfl ?_)
    intro i _
    change c i x • w i = algebraMap A B t * (δ (c i x) • w i) +
      ∑ j, v₀ j (c i x) • (b₀ j • w i)
    have eq := congrArg (fun a : A => a • w i) (hb₀ (c i x))
    rw [add_smul, mul_smul, Finset.sum_smul] at eq
    rw [← Algebra.smul_def]
    simpa only [smul_assoc] using eq

end Sha457

namespace Sha457

theorem disc : (by
  classical
  exact
    ∀ (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
      [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
      [Module.Finite A B] [Algebra.Etale A B]
      (t : A) (p : A →ₐ[R] R) (q : B →ₐ[R] R),
    Function.Injective (fun x : A => t * x) →
    RingHom.ker p.toRingHom = Ideal.span ({t} : Set A) →
    (∀ a, q (algebraMap A B a) = p a) →
    let u := algebraMap A B t
    let marked := fun r : B =>
      q r = 0 ∧ ∀ b, q b = 0 → (1 - r) * b ∈ Ideal.span ({u} : Set B)
    Function.Injective (fun b : B => u * b) →
    (∀ r, marked r →
      (RingHom.ker q.toRingHom = Ideal.span ({u,r} : Set B)) ∧
      (∀ b, (q b = 0 ↔ (1 - r) * b ∈ Ideal.span ({u} : Set B))) ∧
      (∀ n : ℕ, 0 < n →
        let M := Localization.Away (1 - r)
        let j := (algebraMap B M).comp (algebraMap A B)
        (∀ x : M, ∃ a : A, x - j a ∈ Ideal.span ({j t ^ n} : Set M)) ∧
        (∀ a, j a ∈ Ideal.span ({j t ^ n} : Set M) ↔ a ∈ Ideal.span ({t ^ n} : Set A))))) := by
  classical
  intro R A B _ _ _ _ _ _ _ _ _ t p q _ hp hqp u marked hu r hr
  have pt (a : A) : p a = 0 ↔ t ∣ a := by
    change a ∈ RingHom.ker p.toRingHom ↔ _
    rw [hp, Ideal.mem_span_singleton]
  have qu : q u = 0 := (hqp t).trans ((pt t).mpr (dvd_refl _))
  have qr : q (1-r) = 1 := by rw [map_sub, map_one, hr.1, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · ext b
    change q b = 0 ↔ b ∈ Ideal.span ({u,r} : Set B)
    rw [Ideal.mem_span_pair]
    constructor
    · intro hb
      obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (hr.2 b hb)
      exact ⟨c,b,by rw [mul_comm c, ← hc]; ring⟩
    · rintro ⟨c,d,rfl⟩
      rw [map_add, map_mul, map_mul, qu, hr.1, mul_zero, mul_zero, add_zero]
  · intro b
    refine ⟨hr.2 b,?_⟩
    intro hb
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hb
    have hq := congrArg q hc
    rwa [map_mul, map_mul, qr, qu, one_mul, zero_mul] at hq
  · intro n _ M j
    let i := algebraMap B M
    have unit : IsUnit (i (1-r)) := IsLocalization.Away.algebraMap_isUnit (1-r)
    have first (x : M) : ∃ a : A, j t ∣ x - j a := by
      obtain ⟨k,b,hb⟩ := IsLocalization.Away.surj (1-r) x
      let a := algebraMap R A (q b)
      have hq : q (b - algebraMap A B a * (1-r)^k) = 0 := by
        rw [map_sub, map_mul, hqp, map_pow, qr, one_pow, mul_one, show p a = q b from p.commutes _,
          sub_self]
      have hc := map_dvd i (Ideal.mem_span_singleton.mp (hr.2 _ hq))
      rw [map_mul, map_sub i b, map_mul, map_pow] at hc
      change x * i (1-r) ^ k = i b at hb
      refine ⟨a, (unit.pow k).dvd_mul_right.mp ?_⟩
      rw [sub_mul,hb]
      exact unit.dvd_mul_left.mp hc
    have allN (l : ℕ) (x : M) : ∃ a : A, j t ^ l ∣ x - j a := by
      induction l generalizing x with
      | zero => exact ⟨0, by simp⟩
      | succ l ih =>
        obtain ⟨a, y, hy⟩ := first x
        obtain ⟨b, z, hz⟩ := ih y
        refine ⟨a + t * b, z, ?_⟩
        rw [map_add, map_mul, ← sub_sub, hy, ← mul_sub, hz, ← mul_assoc, pow_succ']
    have back (l : ℕ) (a : A) (c : B) (hqc : q c = 1)
        (hdiv : u ^ l ∣ algebraMap A B a * c) : t ^ l ∣ a := by
      induction l generalizing a with
      | zero => simp
      | succ l ih =>
        obtain ⟨b,hb⟩ := hdiv
        rw [pow_succ', mul_assoc] at hb
        have ht : p a = 0 := by
          have hc := congrArg q hb
          rwa [map_mul, hqp, hqc, mul_one, map_mul, qu, zero_mul] at hc
        obtain ⟨a',rfl⟩ := (pt a).mp ht
        rw [map_mul, mul_assoc] at hb
        have hba : algebraMap A B a' * c = u ^ l * b := hu hb
        rw [pow_succ']
        exact mul_dvd_mul_left t (ih a' ⟨b,hba⟩)
    constructor
    · intro x
      obtain ⟨a,ha⟩ := allN n x
      exact ⟨a, Ideal.mem_span_singleton.mpr ha⟩
    · intro a
      rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨x,hx⟩
        obtain ⟨k,b,hb⟩ := IsLocalization.Away.surj (1-r) x
        have hm : i (algebraMap A B a * (1-r)^k) = i (u^n * b) := by
          rw [map_mul, map_pow, map_mul, map_pow]
          change j a * i (1-r)^k = j t^n * i b
          rw [hx, mul_assoc, hb]
        obtain ⟨⟨c,l,rfl⟩,hc⟩ := (IsLocalization.eq_iff_exists
          (Submonoid.powers (1-r)) M).mp hm
        refine back n a ((1-r)^l * (1-r)^k) (by simp [qr]) ⟨(1-r)^l * b,?_⟩
        change (1-r)^l * (algebraMap A B a * (1-r)^k) = (1-r)^l * (u^n * b) at hc
        rwa [mul_left_comm, mul_left_comm ((1-r)^l) (u^n)] at hc
      · intro ha
        rw [← map_pow]
        exact map_dvd j ha

end Sha457

namespace Uni455

open scoped TensorProduct

theorem divStep (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (t : A)
    (d : A →ₗ[R] A) (ι : Type) [Fintype ι] (u : ι → A →ₗ[R] R) (b : ι → A)
    (hd : ∀ x, d (t*x) = x) (hu : ∀ j x, u j (t*x) = 0)
    (hb : ∀ x, x = t*d x + ∑ j, u j x • b j)
    (E : Type) [CommRing E] [Algebra R E] :
    let M := TensorProduct R A E
    let a := algebraMap A M
    Function.Injective (fun x : M => a t*x) ∧
      ∀ (x : A) (y : M), a x = a t*y ↔ y = a (d x) ∧ ∀ j, algebraMap R E (u j x) = 0 := by
  intro M a
  have atens (x : A) : a x = x ⊗ₜ[R] (1 : E) := rfl
  have left (y : M) : d.rTensor E (a t * y) = y := by
    induction y using TensorProduct.inductionOn with
    | tmul x e =>
      rw [atens, Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.rTensor_tmul, hd]
    | add x y hx hy => rw [mul_add,map_add,hx,hy]
  have zero (j : ι) (y : M) : (u j).rTensor E (a t * y) = 0 := by
    induction y using TensorProduct.inductionOn with
    | tmul x e =>
      rw [atens, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, hu,
        TensorProduct.zero_tmul]
    | add x y hx hy => rw [mul_add,map_add,hx,hy,add_zero]
  refine ⟨Function.LeftInverse.injective (show Function.LeftInverse (d.rTensor E)
    (fun x : M => a t*x) from left), ?_⟩
  intro x y
  constructor
  · intro h
    refine ⟨?_, fun j => ?_⟩
    · rw [← left y, ← h, atens, LinearMap.rTensor_tmul, atens]
    · have hz := zero j y
      rw [← h, atens, LinearMap.rTensor_tmul] at hz
      have h0 := congrArg (TensorProduct.lid R E) hz
      rwa [TensorProduct.lid_tmul, map_zero, Algebra.smul_def, mul_one] at h0
  · rintro ⟨rfl,h⟩
    have h0 (j : ι) : a (u j x • b j) = 0 := by
      rw [atens, TensorProduct.smul_tmul, Algebra.smul_def, h, zero_mul, TensorProduct.tmul_zero]
    have hh := congrArg a (hb x)
    rwa [map_add, map_mul, map_sum, Finset.sum_eq_zero (fun j _ => h0 j), add_zero] at hh

end Uni455

namespace Uni455

theorem gen (A B : Type) [CommRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B] :
    ∃ S : Finset B, ∀ (M : Type) [CommRing M] [Algebra A M] (N : Type) [CommRing N]
      (j : M →+* N) (f : B →+* N), Function.Injective j →
      (∀ x, f (algebraMap A B x) = j (algebraMap A M x)) →
      ((∃ v : B →ₐ[A] M, ∀ b, j (v b) = f b) ↔ ∀ b ∈ S, ∃ y, j y = f b) := by
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := A) (A := B)
  refine ⟨S, ?_⟩
  intro M _ _ N _ j f hj hf
  constructor
  · rintro ⟨v, hv⟩ b _
    exact ⟨v b, hv b⟩
  intro h
  have hl (b : B) : ∃ y, j y = f b := by
    have hb : b ∈ Algebra.adjoin A (S : Set B) := by rw [hS]; trivial
    induction hb using Algebra.adjoin_induction with
    | mem b hb => exact h b hb
    | algebraMap x => exact ⟨algebraMap A M x, (hf x).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hy
      exact ⟨u + v, by rw [map_add, hu, hv, map_add]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hy
      exact ⟨u * v, by rw [map_mul, hu, hv, map_mul]⟩
  choose v hv using hl
  let V : B →ₐ[A] M :=
    { toFun := v
      map_zero' := hj (by rw [hv, map_zero, map_zero])
      map_one' := hj (by rw [hv, map_one, map_one])
      map_add' x y := hj (by rw [hv, map_add, map_add, hv, hv])
      map_mul' x y := hj (by rw [hv, map_mul, map_mul, hv, hv])
      commutes' x := hj (by rw [hv, hf]) }
  exact ⟨V, hv⟩

end Uni455

namespace Uni455

theorem reg {A : Type} [CommRing A] (t : A)
    (h : Function.Injective (fun x : A => t * x)) :
    Function.Injective (algebraMap A (Localization.Away t)) := by
  apply IsLocalization.injective (M := Submonoid.powers t)
  apply (Submonoid.powers_le).mpr
  exact mem_nonZeroDivisors_iff_right.mpr (fun x hx =>
    h (show t*x = t*0 by rw [mul_zero, mul_comm, hx]))

theorem tests (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (t : A)
    (d : A →ₗ[R] A) (ι : Type) [Fintype ι] (u : ι → A →ₗ[R] R)
    (hs : ∀ (E : Type) [CommRing E] [Algebra R E],
      let M := TensorProduct R A E
      let a := algebraMap A M
      ∀ (x : A) (y : M), a x = a t*y ↔ y = a (d x) ∧ ∀ j, algebraMap R E (u j x) = 0)
    (n : ℕ) (x : A) : ∃ I : Ideal R, I.FG ∧ ∀ (E : Type) [CommRing E] [Algebra R E],
      let M := TensorProduct R A E
      let a := algebraMap A M
      (∃ y : M, a x = a t ^ n * y) ↔ I ≤ RingHom.ker (algebraMap R E) := by
  induction n generalizing x with
  | zero =>
    refine ⟨⊥, Submodule.fg_bot, ?_⟩
    intro E _ _ M a
    exact iff_of_true ⟨a x, by simp⟩ bot_le

  | succ n ih =>
    obtain ⟨I,hI,h⟩ := ih (d x)
    let J : Ideal R := Ideal.span (Set.range fun j => u j x)
    have fg : J.FG := Submodule.fg_span (Set.finite_range _)
    refine ⟨I ⊔ J,Submodule.FG.sup hI fg, ?_⟩
    intro E _ _ M a
    have h' := h E
    dsimp only at h'
    rw [sup_le_iff, ← h']
    have eq : J ≤ RingHom.ker (algebraMap R E) ↔ ∀ j, algebraMap R E (u j x) = 0 := by
      simp [J,Ideal.span_le,Set.range_subset_iff,RingHom.mem_ker]
    simp only [eq,pow_succ',mul_assoc]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨he,hz⟩ := (hs E x _).mp hy
      exact ⟨⟨y,he.symm⟩,hz⟩
    · rintro ⟨⟨y,hy⟩,hz⟩
      exact ⟨y,(hs E x _).mpr ⟨hy.symm,hz⟩⟩

theorem conv {A M : Type} [CommRing A] [CommRing M] (t : A) (a : A →+* M)
    (hr : Function.Injective (fun x : M => a t * x)) (z : Localization.Away t) (n : ℕ) (x : A)
    (hx : z * (algebraMap A (Localization.Away t)) t ^ n = algebraMap A _ x) :
    (∃ y : M, algebraMap M (Localization.Away (a t)) y =
      IsLocalization.Away.map (Localization.Away t) (Localization.Away (a t)) a t z) ↔
      ∃ y : M, a x = a t ^ n * y := by
  let j := algebraMap M (Localization.Away (a t))
  let h := IsLocalization.Away.map (Localization.Away t) (Localization.Away (a t)) a t
  have comm (v : A) : h (algebraMap A _ v) = j (a v) := by unfold h IsLocalization.Away.map; exact IsLocalization.map_eq _ _
  have e := congrArg h hx
  rw [map_mul,map_pow,comm,comm] at e
  apply exists_congr
  intro y
  change j y = h z ↔ _
  have hu : IsUnit (j (a t)^n) := (IsLocalization.Away.algebraMap_isUnit (a t)).pow n
  rw [←hu.mul_left_inj,e,eq_comm,←(show Function.Injective j from reg (a t) hr).eq_iff,
    map_mul,map_pow,mul_comm (j (a t)^n)]


end Uni455

namespace Sha457

theorem cancel (M : Type) [CommRing M] (r s u b : M)
    (hs : u ∣ (1-r)*s) (hr : u ∣ (1-s)*r) (n : ℕ) :
    let j := algebraMap M (Localization.Away r)
    (j u ^ n ∣ j b) ↔ u ^ n ∣ s ^ n * b := by
  intro j
  change (algebraMap M (Localization.Away r) u ^ n ∣ algebraMap M (Localization.Away r) b) ↔ _
  rw [← map_pow, ← Ideal.mem_span_singleton, ← Set.image_singleton, ← Ideal.map_span,
      IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers r)]
  simp only [Submonoid.mem_powers_iff, Ideal.mem_span_singleton]
  have cp (x : M) : IsCoprime x (1-x) := ⟨1,1,by ring⟩
  have step (x y : M) (ha : u ∣ (1-x)*y) (l : ℕ) (hh : u ^ n ∣ x ^ l * b) :
      u ^ n ∣ y ^ n * b := by
    obtain ⟨c,d,he⟩ : IsCoprime (x ^ l) ((1-x)^n) := (cp x).pow
    rw [← one_mul (y ^ n * b), ← he, add_mul]
    apply dvd_add
    · convert dvd_mul_of_dvd_right hh (c*y^n) using 1
      ring
    · convert dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ha n) (d*b) using 1
      rw [mul_pow]
      ring
  constructor
  · rintro ⟨_,⟨l,rfl⟩,hh⟩
    exact step r s hs l hh
  · intro hh
    exact ⟨r^n, ⟨n,rfl⟩,step s r hr n hh⟩

theorem injLoc (M : Type) [CommRing M] (r u : M)
    (h : Function.Injective (fun x : M => u*x)) :
    Function.Injective (fun x : Localization.Away r => algebraMap M _ u * x) :=
  IsSMulRegular.of_isLocalization (Localization.Away r) (Submonoid.powers r) (x:=u) h

theorem extension (B : Type) [CommRing B] (u : B)
    (D : Type) [CommRing D] [Algebra B D] (s : D →ₐ[B] Localization.Away u)
    (N : Type) [CommRing N] (j : B →+* N)
    (hi : Function.Injective (fun x : N => j u*x))
    (v : D →+* N) :
    let h := IsLocalization.Away.map (Localization.Away u) (Localization.Away (j u)) j u
    (∀ d, algebraMap N (Localization.Away (j u)) (v d) = h (s d)) →
    ∀ (d : D) (n : ℕ) (b : B),
        algebraMap B (Localization.Away u) (u ^ n) * s d = algebraMap B (Localization.Away u) b →
        j b ∈ Ideal.span ({j u ^ n} : Set N) := by
  intro h he d n b hb
  rw [map_pow,mul_comm] at hb
  exact Ideal.mem_span_singleton.mpr ((Uni455.conv u j hi (s d) n b hb).mp ⟨v d,he d⟩)

theorem unique {α : Type*} {P : α → Prop} (i : α) (hi : P i) (h : P i → ∀ y, P y → y=i) :
    ∃! x, P x := ExistsUnique.intro i hi (h hi)

end Sha457


theorem Conjectures.LanglandsBridges.BridgeShapiroSelectedDiscAndResidualDescent : (by
  classical
  exact
    ∀ (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
      [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
      [Module.Finite A B] [Algebra.Etale A B]
      (t : A) (p : A →ₐ[R] R) (q : B →ₐ[R] R),
    Function.Injective (fun x : A => t * x) →
    RingHom.ker p.toRingHom = Ideal.span ({t} : Set A) →
    (∀ a, q (algebraMap A B a) = p a) →
    let u := algebraMap A B t
    let marked := fun r : B =>
      q r = 0 ∧ ∀ b, q b = 0 → (1 - r) * b ∈ Ideal.span ({u} : Set B)
    (∃ r, marked r) ∧
    (∀ r, marked r →
      (RingHom.ker q.toRingHom = Ideal.span ({u,r} : Set B)) ∧
      (∀ b, (q b = 0 ↔ (1 - r) * b ∈ Ideal.span ({u} : Set B))) ∧
      (∀ n : ℕ, 0 < n →
        let M := Localization.Away (1 - r)
        let j := (algebraMap B M).comp (algebraMap A B)
        (∀ x : M, ∃ a : A, x - j a ∈ Ideal.span ({j t ^ n} : Set M)) ∧
        (∀ a, j a ∈ Ideal.span ({j t ^ n} : Set M) ↔ a ∈ Ideal.span ({t ^ n} : Set A)))) ∧
    ∀ (D : Type) [CommRing D] [Algebra B D] [Algebra.FiniteType B D]
      (s : D →ₐ[B] Localization.Away u),
    ∃! I : Ideal R, I.FG ∧
      ∀ (E : Type) [CommRing E] [Algebra R E] (r : B), marked r →
      let M := TensorProduct R B E
      let a := algebraMap B M
      let N := Localization.Away (a r)
      let j := (algebraMap M N).comp a
      let h : Localization.Away u →+* Localization.Away (j u) :=
        IsLocalization.Away.map (Localization.Away u) (Localization.Away (j u)) j u
      let extn := fun v : D →+* N =>
        (∀ b, v (algebraMap B D b) = j b) ∧
        ∀ d, algebraMap N (Localization.Away (j u)) (v d) = h (s d)
      let regular := ∀ (d : D) (n : ℕ) (b : B),
        algebraMap B (Localization.Away u) (u ^ n) * s d = algebraMap B (Localization.Away u) b →
        j b ∈ Ideal.span ({j u ^ n} : Set N)
      (I ≤ RingHom.ker (algebraMap R E) ↔ regular) ∧
      (regular ↔ ∃ v, extn v) ∧
      (∀ v w, extn v → extn w → v = w)) := by
  classical
  intro R A B _ _ _ _ _ _ _ _ _ t p q ht hk hq u marked
  obtain ⟨r₀,h₀⟩ := Sha457.markedEx R A B t p q ht hk hq
  obtain ⟨hi,d,ι,_,v,b,hd,hv,hb⟩ := Sha457.split R A B t p q ht hk hq
  refine ⟨⟨r₀,h₀⟩, Sha457.disc R A B t p q ht hk hq hi, ?_⟩
  intro D _ _ _ s
  have H := Uni455.divStep R B u d ι v b hd hv hb
  obtain ⟨S,hS⟩ := Uni455.gen B D
  choose n x hx using fun l : D => IsLocalization.Away.surj u (s l)
  choose K hK e using fun l : D =>
    Uni455.tests R B u d ι v (fun E _ _ => (H E).2) (n l) (r₀^(n l)*x l)
  let I : Ideal R := S.sup K
  have fg : I.FG := Submodule.fg_finset_sup S K (fun l _ => hK l)
  refine Sha457.unique I ⟨fg, ?_⟩ ?_
  · intro E _ _ r hr M a N j h extn regular
    have inj : Function.Injective (fun z : N => j u * z) := Sha457.injLoc M (a r) (a u) (H E).1
    let f := algebraMap N (Localization.Away (j u))
    have hf : Function.Injective f := Uni455.reg (j u) inj
    have eq (l : D) : K l ≤ RingHom.ker (algebraMap R E) ↔ j u ^ n l ∣ j (x l) := by
      have e' := e l E
      dsimp only at e'
      rw [← e']
      change (a u ^ n l ∣ a (r₀^n l*x l)) ↔ _
      rw [map_mul,map_pow]
      have hs : a u ∣ (1-a r)*a r₀ := by
        simpa using map_dvd a (Ideal.mem_span_singleton.mp (hr.2 r₀ h₀.1))
      have hr' : a u ∣ (1-a r₀)*a r := by
        simpa using map_dvd a (Ideal.mem_span_singleton.mp (h₀.2 r hr.1))
      exact (Sha457.cancel M (a r) (a r₀) (a u) (a (x l)) hs hr' (n l)).symm
    have hri (hrg : regular) : I ≤ RingHom.ker (algebraMap R E) := by
      refine Finset.sup_le_iff.mpr fun l _ => (eq l).mpr (Ideal.mem_span_singleton.mp ?_)
      exact hrg l (n l) (x l) (by rw [map_pow,mul_comm]; exact hx l)
    have hie (hI : I ≤ RingHom.ker (algebraMap R E)) : ∃ v, extn v := by
      let _ : Algebra B N := j.toAlgebra
      have hf' (z : B) : (h.comp s.toRingHom) (algebraMap B D z) = f (algebraMap B N z) := by
        change h (s (algebraMap B D z)) = f (j z)
        rw [s.commutes]
        unfold h IsLocalization.Away.map
        exact IsLocalization.map_eq _ _
      obtain ⟨w,hw⟩ := (hS N _ f (h.comp s.toRingHom) hf hf').mpr fun l hl =>
        (Uni455.conv u j inj (s l) (n l) (x l) (hx l)).mpr ((eq l).mp (Finset.sup_le_iff.mp hI l hl))
      exact ⟨w.toRingHom,w.commutes,hw⟩
    have her : (∃ v, extn v) → regular := by
      rintro ⟨w,hw⟩
      exact Sha457.extension B u D s N j inj w hw.2
    refine ⟨⟨fun hI => her (hie hI),hri⟩,⟨fun hr => hie (hri hr),her⟩,?_⟩
    intro w z hw hz
    ext l
    exact hf ((hw.2 l).trans (hz.2 l).symm)
  · rintro ⟨_,hgood⟩ T ⟨_,hT⟩
    have hh (U : Ideal R) : T ≤ U ↔ I ≤ U := by
      have a := (hT (R ⧸ U) r₀ h₀).1
      have b := (hgood (R ⧸ U) r₀ h₀).1
      simpa only [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker] using a.trans b.symm
    exact le_antisymm ((hh I).mpr le_rfl) ((hh T).mp le_rfl)
