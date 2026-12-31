import Mathlib

set_option maxHeartbeats 3500000 in
theorem Conjectures.LanglandsBridges.BridgeV1NormalizedSatakeParabolicRestriction : (by
  classical
  exact
    ∀ (G M V Λ : Type) [Group G] [Group M] [AddCommGroup V] [Module ℂ V]
      [AddCommGroup Λ] (P K : Subgroup G) (D U : Subgroup M)
      (q : ↥P →* M) (s : M →* ↥P) (d : M →* ℂˣ)
      (b : Λ → M) (dG dM : Λ → ℂˣ) (z : Multiplicative Λ →* ℂˣ)
      (π : Representation ℂ M V) (v : V),
      let J := K.comap P.subtype
      let B := U.comap q
      let supportReps := fun {A : Type} [Group A] (H : Subgroup A)
        (h : A → ℂ) (S : Finset A) =>
        (∀ x ∈ S, ∀ y ∈ S, x⁻¹*y ∈ H → x = y) ∧
        (∀ x, h x ≠ 0 → ∃ y ∈ S, y⁻¹*x ∈ H)
      let bi := fun {A : Type} [Group A] (H : Subgroup A) (h : A → ℂ) =>
        ∀ x, ∀ k ∈ H, h (k*x) = h x ∧ h (x*k) = h x
      let avg := fun {A : Type} [Group A] (N H : Subgroup A) (g : A → ℂ) =>
        ∑ᶠ a : ↥N ⧸ (H.comap N.subtype), g (Quotient.out a).val
      let ct := fun (f : G → ℂ) (m : M) =>
        (d m : ℂ) * avg q.ker J (fun n => f (s m * n).val)
      let satG := fun (f : G → ℂ) (l : Λ) =>
        (dG l : ℂ) * avg B J (fun n => f (s (b l) * n).val)
      let satM := fun (h : M → ℂ) (l : Λ) =>
        (dM l : ℂ) * avg U D (fun u => h (b l * u))
      let value := fun a : Λ → ℂ => ∑ᶠ l, a l * (z (Multiplicative.ofAdd l) : ℂ)
      (∀ m, q (s m) = m) →
      (∀ p ∈ J, q p ∈ D) →
      (∀ m ∈ D, s m ∈ J ∧ d m = 1 ∧ π m v = v) →
      (∀ u ∈ U, d u = 1) →
      (∀ l, dG l = dM l * d (b l)) →
      (∀ i j, ∀ a ∈ U, ∀ c ∈ U, (b i * a)⁻¹ * (b j * c) ∈ D → i = j) →
      (∀ (h : M → ℂ) (T : Finset M), bi D h → supportReps D h T →
        (∑ m ∈ T, h m • π m v) = value (satM h) • v) →
      ∀ f : G → ℂ, bi K f → (∃ S, supportReps K f S) →
      bi D (ct f) ∧ (satG f = satM (ct f)) ∧
      (Function.support (satG f)).Finite ∧
      (∀ l : Λ, (Function.support (fun a : ↥B ⧸ (J.comap B.subtype) =>
        f (s (b l) * (Quotient.out a).val).val)).Finite) ∧
      (∀ m : M, (Function.support (fun a : ↥(q.ker) ⧸ (J.comap q.ker.subtype) =>
        f (s m * (Quotient.out a).val).val)).Finite) ∧
      (∀ l : Λ, (Function.support (fun a : ↥U ⧸ (D.comap U.subtype) =>
        ct f (b l * (Quotient.out a).val))).Finite) ∧
      ∃ (T : Finset M) (R : M → Finset (↥P)),
        supportReps D (ct f) T ∧
        (∀ p : ↥P, f p.val ≠ 0 → ∃ m ∈ T, m⁻¹*q p ∈ D) ∧
        (∀ m, (∀ a ∈ R m, q a = 1 ∧ f (s m * a).val ≠ 0) ∧
          (∀ a ∈ R m, ∀ r ∈ R m, a.val⁻¹*r.val ∈ K → a = r) ∧
          (∀ a : ↥P, q a = 1 → f (s m * a).val ≠ 0 →
            ∃ r ∈ R m, r.val⁻¹*a.val ∈ K) ∧
          ct f m = (d m : ℂ) * ∑ a ∈ R m, f (s m * a).val) ∧
        (∑ m ∈ T, ((d m : ℂ) * ∑ a ∈ R m, f (s m * a).val) • π m v) =
          value (satG f) • v) := by
  classical
  intro G M V Λ _ _ _ _ _ P K D U q s d b dG dM z π v J B supportReps bi avg ct satG satM value
    hq hj hd hu hδ hi he f hf hs
  obtain ⟨S,hS,hcover⟩ := hs
  have right (p r : ↥P) (h : p⁻¹*r ∈ J) : f p.val = f r.val := by
    have hh : p.val⁻¹*r.val ∈ K := h
    simpa using (hf p.val _ hh).2.symm
  have qe {A : Type} [Group A] {H : Subgroup A} {x y : A} (heq : (x : A ⧸ H) = y) : x⁻¹*y ∈ H := QuotientGroup.eq.mp heq
  have fin {A : Type} (w : A → ↥P)
      (hw : ∀ x y, (w x)⁻¹*w y ∈ J → x = y) :
      (Function.support (fun a => f (w a).val)).Finite := by
    apply Set.Finite.of_injOn (f := fun a => ((w a).val : G ⧸ K)) (t := (fun g : G => (g : G ⧸ K)) '' (S : Set G))
    · intro x hx
      obtain ⟨y,hy,h⟩ := hcover _ hx
      exact ⟨y,hy,QuotientGroup.eq.mpr h⟩
    · exact fun x _ y _ h => hw _ _ (qe (H := K) (x := (w x).val) (y := (w y).val) h)
    · exact S.finite_toSet.image _
  have oe {A : Type} [Group A] {H : Subgroup A} (x : A ⧸ H) :
      ((Quotient.out x : A) : A ⧸ H) = x := Quotient.out_eq x
  have inj {A : Type} [Group A] {H : Subgroup A} (x y : A ⧸ H)
      (h : (Quotient.out x)⁻¹ * Quotient.out y ∈ H) : x = y :=
    (oe x).symm.trans ((QuotientGroup.eq.mpr h).trans (oe y))
  let X := ↥U ⧸ D.comap U.subtype
  let Y := ↥q.ker ⧸ J.comap q.ker.subtype
  let Z := ↥B ⧸ J.comap B.subtype
  let u (x : X) := (Quotient.out x).val
  let n (y : Y) := (Quotient.out y).val
  let p (t : Z) := (Quotient.out t).val
  have qn (y) : q (n y) = 1 := (Quotient.out y).property
  have un (x) : u x ∈ U := (Quotient.out x).property
  have fp (m : M) := fin (fun t => s m * p t) (fun x y h => inj x y (show (p x)⁻¹ * p y ∈ J by simpa [mul_assoc] using h))
  have fn' (m : M) := fin (fun y => s m * n y) (fun x y h => inj x y (show (n x)⁻¹ * n y ∈ J by simpa [mul_assoc] using h))
  let w (a : X × Y) : ↥B := ⟨s (u a.1) * n a.2,show q _ ∈ U by rw [map_mul,hq,qn,mul_one];exact un _⟩
  let e (a : X × Y) : Z := (w a : Z)
  have eb : Function.Bijective e := by
    constructor
    · rintro ⟨x,y⟩ ⟨x',y'⟩ h
      have j : (s (u x) * n y)⁻¹ * (s (u x') * n y') ∈ J := qe (H := J.comap B.subtype) (x := w (x,y)) (y := w (x',y')) h
      have hh := hj _ j
      simp only [map_mul,map_inv,hq,qn,mul_one] at hh
      have eq : x = x' := inj x x' hh
      subst x'
      have ey : y = y' := inj y y' (show (n y)⁻¹ * n y' ∈ J by simpa [mul_assoc] using j)
      rw [ey]
    · intro t
      let a : ↥U := ⟨q (p t),(Quotient.out t).property⟩
      let x : X := (a : X)
      have hx : (u x)⁻¹ * q (p t) ∈ D := qe (H := D.comap U.subtype) (x := Quotient.out x) (y := a) (show ((Quotient.out x : ↥U) : X) = a from oe x)
      let c := (u x)⁻¹ * q (p t)
      let r : ↥q.ker := ⟨(s (u x))⁻¹ * p t * (s c)⁻¹,show q _ = 1 by rw [map_mul,map_mul,map_inv,map_inv,hq,hq];exact mul_inv_cancel c⟩
      let y : Y := (r : Y)
      refine ⟨(x,y),Eq.trans ?_ (oe t)⟩
      apply QuotientGroup.eq.mpr
      have hy : (n y)⁻¹ * r.val ∈ J := qe (H := J.comap q.ker.subtype) (x := Quotient.out y) (y := r) (show ((Quotient.out y : ↥q.ker) : Y) = r from oe y)
      change (s (u x) * n y)⁻¹ * p t ∈ J
      simpa [r,mul_assoc] using J.mul_mem hy (hd c hx).1
  have hb : bi D (ct f) := by
    intro m k hk
    obtain ⟨hj',hdk,_⟩ := hd k hk
    dsimp only [ct,avg]
    simp only [map_mul d,hdk,one_mul,mul_one,map_mul s]
    constructor
    · congr 1
      exact finsum_congr fun y => by
        rw [mul_assoc]
        exact (hf _ _ hj').1
    · congr 1
      let r (y : Y) : ↥q.ker := ⟨s k * n y * (s k)⁻¹,show q _ = 1 by simp [qn]⟩
      let g (y : Y) : Y := (r y : Y)
      have gr (y) : (n (g y))⁻¹ * (r y).val ∈ J :=
        qe (H := J.comap q.ker.subtype) (x := Quotient.out (g y)) (y := r y) (oe (g y))
      apply finsum_eq_of_bijective g
      · constructor
        · intro y y' eq
          have h := qe (H := J.comap q.ker.subtype) (x := r y) (y := r y') eq
          have h1 : (r y).val⁻¹*(r y').val ∈ J := h
          exact inj y y' (show (n y)⁻¹ * n y' ∈ J by
            simpa [r,mul_assoc] using J.mul_mem (J.inv_mem hj') (J.mul_mem h1 hj'))
        · intro y
          let t : ↥q.ker := ⟨(s k)⁻¹ * n y * s k,show q _ = 1 by simp [qn]⟩
          let x : Y := (t : Y)
          have h1 : (n x)⁻¹ * t.val ∈ J := qe (H := J.comap q.ker.subtype) (x := Quotient.out x) (y := t) (oe x)
          refine ⟨x, Eq.trans ?_ (oe y)⟩
          apply QuotientGroup.eq.mpr
          change (s k * n x * (s k)⁻¹)⁻¹ * n y ∈ J
          simpa [t,mul_assoc] using J.mul_mem hj' (J.mul_mem h1 (J.inv_mem hj'))
      · intro y
        apply right
        have h := J.inv_mem (gr y)
        simpa [n,r,mul_assoc] using J.mul_mem (J.inv_mem hj') h
  let h (m : M) (y : Y) := f (s m * n y).val
  have pair (m : M) (a : X × Y) : f (s m * p (e a)).val = h (m * u a.1) a.2 := by
    have hj' : (p (e a))⁻¹*(w a).val ∈ J :=
      qe (H := J.comap B.subtype) (x := Quotient.out (e a)) (y := w a) (oe (e a))
    unfold h
    rw [map_mul,mul_assoc]
    exact right _ _ (by simpa [w,mul_assoc] using hj')
  have fpair (m : M) : (Function.support (fun a : X × Y => h (m * u a.1) a.2)).Finite := by
    simp_rw [← pair m]
    exact (fp m).preimage eb.1.injOn
  have nz (m) (hm : ct f m ≠ 0) : ∃ y, h m y ≠ 0 := by
    by_contra! hw
    exact hm (mul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero hw))
  have fx (m : M) : (Function.support (fun x => ct f (m * u x))).Finite := by
    refine ((fpair m).image Prod.fst).subset ?_
    intro x hx
    obtain ⟨y,hy⟩ := nz _ hx
    exact ⟨(x,y),hy,rfl⟩
  have sat : satG f = satM (ct f) := by
    funext i
    have heq : (∑ᶠ t : Z, f (s (b i) * p t).val) = ∑ᶠ a : X × Y, h (b i * u a.1) a.2 :=
      (finsum_eq_of_bijective e eb (fun a => (pair (b i) a).symm)).symm
    have ft : Function.HasFiniteSupport (fun x => ∑ᶠ y : Y, h (b i * u x) y) := by
      refine ((fpair (b i)).image Prod.fst).subset ?_
      intro x hx
      by_contra nh
      apply hx
      exact finsum_eq_zero_of_forall_eq_zero fun y => by
        by_contra ny
        exact nh ⟨(x,y),ny,rfl⟩
    have h0 := (summable_of_hasFiniteSupport (show Function.HasFiniteSupport _ from fpair (b i))).tsum_prod
    rw [tsum_eq_finsum (fpair (b i))] at h0
    change (dG i : ℂ) * (∑ᶠ t : Z, f (s (b i) * p t).val) =
      (dM i : ℂ) * (∑ᶠ x : X, ct f (b i * u x))
    rw [heq,h0,hδ,Units.val_mul,mul_assoc]
    congr 1
    have hh (x : X) : (∑' y : Y, h (b i * u x) y) = ∑ᶠ y, h (b i * u x) y :=
      tsum_eq_finsum (fn' _)
    simp_rw [hh]
    rw [tsum_eq_finsum ft,mul_finsum]
    apply finsum_congr
    intro x
    dsimp only [ct]
    rw [map_mul,hu _ (un x),mul_one]
  let a (x : ↥P ⧸ J) := Quotient.out x
  have fa := fin a (fun x y hx => inj x y hx)
  let L := fa.toFinset.image (fun x => (q (a x) : M ⧸ D))
  let T := L.image (fun x => Quotient.out x)
  have cover (r : ↥P) (hr : f r.val ≠ 0) : ∃ m ∈ T, m⁻¹ * q r ∈ D := by
    let x := (r : ↥P ⧸ J)
    have ha : (a x)⁻¹*r ∈ J := qe (x := a x) (y := r) (H := J) (oe x)
    have hm : x ∈ fa.toFinset := fa.mem_toFinset.mpr (show f (a x).val ≠ 0 by rwa [right _ _ ha])
    let y := (q (a x) : M ⧸ D)
    refine ⟨Quotient.out y,Finset.mem_image.mpr ⟨y,Finset.mem_image.mpr ⟨x,hm,rfl⟩,rfl⟩,?_⟩
    apply QuotientGroup.eq.mp
    rw [oe]
    exact QuotientGroup.eq.mpr (by simpa using hj _ ha)
  have ht : supportReps D (ct f) T := by
    constructor
    · intro x hx y hy h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      rw [inj i j h]
    · intro m hm
      obtain ⟨y,hy⟩ := nz _ hm
      simpa only [map_mul,hq,qn,mul_one] using cover (s m * n y) hy
  have fs : (Function.support (satG f)).Finite := by
    let A (m : M) := {i : Λ | ∃ c ∈ U, m⁻¹ * (b i * c) ∈ D}
    have huq (m) : (A m).Subsingleton := by
      rintro i ⟨x,hx,hx'⟩ j ⟨y,hy,hy'⟩
      apply hi i j x hx y hy
      simpa [mul_assoc] using D.mul_mem (D.inv_mem hx') hy'
    refine (T.finite_toSet.biUnion (fun m _ => (huq m).finite)).subset ?_
    intro i hi'
    rw [sat] at hi'
    have hx : ∃ x, ct f (b i * u x) ≠ 0 := by
      by_contra! h0
      exact hi' (mul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero h0))
    obtain ⟨x,hx⟩ := hx
    obtain ⟨m,hm,heq⟩ := ht.2 _ hx
    exact Set.mem_biUnion hm ⟨u x,un x,heq⟩
  let R (m : M) := (fn' m).toFinset.image n
  have rm (m : M) : ct f m = (d m : ℂ) * ∑ t ∈ R m, f (s m * t).val := by
    unfold R ct avg
    rw [Finset.sum_image]
    · congr 1
      exact finsum_eq_sum_of_support_subset _ (fun _ hx => (fn' m).mem_toFinset.mpr hx)
    · intro x _ y _ hh
      exact inj x y (show (n x)⁻¹ * n y ∈ J by rw [hh,inv_mul_cancel]; exact J.one_mem)
  refine ⟨hb,sat,fs,fun l => fp _,fn',fun l => fx _,T,R,ht,cover,?_,?_⟩
  · intro m
    refine ⟨?_,?_,?_,rm m⟩
    · intro t ht
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨qn y,(fn' m).mem_toFinset.mp hy⟩
    · intro t ht r hr hh
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
      rw [inj y x hh]
    · intro r hr hn
      let t : ↥q.ker := ⟨r,hr⟩
      let y : Y := (t : Y)
      have hh : (n y)⁻¹ * r ∈ J := qe (H := J.comap q.ker.subtype) (x := Quotient.out y) (y := t) (oe y)
      refine ⟨n y, Finset.mem_image.mpr ⟨y,(fn' m).mem_toFinset.mpr ?_,rfl⟩,hh⟩
      change f (s m * n y).val ≠ 0
      rwa [right _ (s m * r) (by simpa [mul_assoc] using hh)]
  · rw [sat]
    simp_rw [← rm]
    exact he _ _ hb ht
