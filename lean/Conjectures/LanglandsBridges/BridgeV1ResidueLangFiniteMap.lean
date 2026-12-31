import Mathlib

private lemma inj254 {k R : Type} [Field k] [CommRing R] [Algebra k R] [IsDomain R]
    [IsNoetherianRing R] (P : R →ₐ[k] R) (h : Module.Finite (↥P.range) R) :
    Function.Injective P := by
  let S : Set (Ideal R) := {I | I.IsPrime ∧ I < I.comap P.toRingHom}
  change Function.Injective P.toRingHom
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hn
  have hS : S.Nonempty := ⟨⊥,inferInstance,bot_lt_iff_ne_bot.mpr hn⟩
  obtain ⟨J,hI,hmax⟩ := set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R) S hS
  let I : Ideal R := J
  have hp : I.IsPrime := hI.1
  have hi : I < I.comap P.toRingHom := hI.2
  apply hmax (I.comap P.toRingHom) _ hi
  refine ⟨Ideal.IsPrime.comap _,lt_of_le_not_ge (Ideal.comap_mono hi.le) ?_⟩
  intro hle
  have hlt : I.under (↥P.range) < (I.comap P.toRingHom).under (↥P.range) :=
    Ideal.IsIntegral.under_lt_under hi
  apply hlt.not_ge
  rintro ⟨x,y,rfl⟩ hy
  exact @hle y hy

lemma extend254 {k R : Type} [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R] [IsDomain R]
    (P : R →ₐ[k] R) (h : Module.Finite (↥P.range) R) (hi : Function.Injective P)
    (f : R →ₐ[k] k) : ∃ g : R →ₐ[k] k, ∀ x, g (P x) = f x := by
  classical
  let E := AlgEquiv.ofInjective P hi
  let u : P.range →ₐ[k] k := f.comp E.symm.toAlgHom
  have hk : RingHom.ker (algebraMap P.range R) ≤ RingHom.ker u := by
    intro y hy
    have hzero : y = 0 := Subtype.ext (RingHom.mem_ker.mp hy)
    rw [hzero]
    exact Ideal.zero_mem _
  have : (RingHom.ker u).IsPrime := RingHom.ker_isPrime u
  obtain ⟨Q,hQ,hu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S:=R) (RingHom.ker u) hk
  have he (y : P.range) : algebraMap k (R ⧸ Q) (u y) =
      Ideal.Quotient.mk Q (algebraMap P.range R y) := by
    change Ideal.Quotient.mk Q (algebraMap P.range R (algebraMap k P.range (u y))) = _
    rw [Ideal.Quotient.eq,← map_sub,← Ideal.mem_under P.range Q,hu,RingHom.mem_ker,
      map_sub,u.commutes]
    exact sub_self _
  have hc : (algebraMap k (R ⧸ Q)).comp u.toRingHom =
      (Ideal.Quotient.mk Q).comp (algebraMap P.range R) := RingHom.ext he
  have hint : Algebra.IsIntegral k (R ⧸ Q) := by
    constructor
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact IsIntegral.map_of_comp_eq _ _ hc (Algebra.IsIntegral.isIntegral x)
  let v : (R ⧸ Q) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨v.comp (Ideal.Quotient.mkₐ k Q),fun x => ?_⟩
  change v (Ideal.Quotient.mk Q (algebraMap P.range R (E x))) = f x
  rw [← he,v.commutes]
  change f (E.symm (E x)) = f x
  rw [E.symm_apply_apply]

open scoped Pointwise in
set_option maxHeartbeats 2500000 in
lemma finite254 {k R : Type} [Field k] [CommRing R] [Algebra k R]
    (P : R →ₐ[k] R) (s : Set R) (hs : s.Finite) (hg : Algebra.adjoin k s = ⊤)
    (q : ℕ) (hq : 1 < q) (hp : ∀ x ∈ s, x ^ q ∈ Submodule.span (↥P.range) s) :
    Module.Finite (↥P.range) R := by
  classical
  let S := insert (1 : R) s
  have hS : S.Finite := hs.insert _
  let A := Submodule.span (↥P.range) S
  let n := hS.toFinset.card * (q-1)
  have h1 : (1 : R) ∈ A := Submodule.subset_span (Set.mem_insert _ _)
  have hA (x : R) (hx : x ∈ s) : x ∈ A :=
    Submodule.subset_span (Set.mem_insert_of_mem _ hx)
  have hpow (x : R) (hx : x ∈ S) : x^q ∈ A := by
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · simpa using h1
    exact Submodule.span_mono (Set.subset_insert _ _) (hp x hx)
  have mono : Monotone (fun m : ℕ => A^m) := by
    apply monotone_nat_of_le_succ
    intro m
    rw [pow_succ]
    intro x hx
    simpa using Submodule.mul_mem_mul hx h1
  have step : A^(n+1) ≤ A^n := by
    change (Submodule.span (↥P.range) S)^(n+1) ≤ A^n
    rw [Submodule.span_pow,Submodule.span_le]
    intro x hx
    obtain ⟨f,hf,rfl⟩ := Set.mem_pow_iff_prod.mp hx
    have hm : ∀ i ∈ Finset.univ, f i ∈ hS.toFinset :=
      fun i _ => hS.mem_toFinset.mpr (hf i)
    obtain ⟨y,hy,hcard⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hm
      (show hS.toFinset.card * (q-1) < (Finset.univ : Finset (Fin (n+1))).card by
        rw [Finset.card_univ,Fintype.card_fin]
        exact Nat.lt_succ_self n)
    obtain ⟨U,hU,hu⟩ := Finset.exists_subset_card_eq
      (show q ≤ (Finset.univ.filter fun i => f i = y).card by omega)
    have hpU : ∏ i ∈ U, f i = y^q := by
      rw [Finset.prod_congr (s₂ := U) (g := fun _ => y) rfl
        (fun _ hi => (Finset.mem_filter.mp (hU hi)).2),Finset.prod_const,hu]
    let T := Finset.univ \ U
    have hpT : (∏ i ∈ T, f i) ∈ A^T.card := by
      unfold A
      rw [Submodule.span_pow]
      apply Submodule.subset_span
      have he := (Set.mem_finsetProd T (fun _ => S) (∏ i ∈ T, f i)).mpr
        ⟨f,fun {i} _ => hf i,rfl⟩
      rwa [Finset.prod_const] at he
    have hsize : T.card + 1 ≤ n := by
      have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
      rw [hu,Finset.card_univ,Fintype.card_fin] at hc
      unfold T
      omega
    rw [← Finset.prod_sdiff (Finset.subset_univ U),hpU]
    apply mono hsize
    change _ ∈ A^(T.card+1)
    rw [pow_succ]
    exact Submodule.mul_mem_mul hpT (hpow y (hS.mem_toFinset.mp hy))
  have ht : A^n = ⊤ := by
    apply top_unique
    intro x hxTop
    clear hxTop
    have hx : x ∈ Algebra.adjoin k s := by rw [hg]; trivial
    have stab : ∀ y ∈ A^n, x*y ∈ A^n := by
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        intro y hy
        apply step
        rw [pow_succ']
        exact Submodule.mul_mem_mul (hA x hx) hy
      | algebraMap r =>
        intro y hy
        rw [← Algebra.smul_def]
        exact Submodule.smul_of_tower_mem _ r hy
      | add x z _ _ ihx ihz =>
        intro y hy
        rw [add_mul]
        exact add_mem (ihx y hy) (ihz y hy)
      | mul x z _ _ ihx ihz =>
        intro y hy
        rw [mul_assoc]
        exact ihx _ (ihz y hy)
    have h1n : (1 : R) ∈ A^n := by simpa using Submodule.pow_mem_pow A h1 n
    simpa using stab 1 h1n
  apply Module.finite_def.mpr
  rw [← ht]
  exact (Submodule.fg_span hS).pow n

set_option maxHeartbeats 4000000 in

theorem Conjectures.LanglandsBridges.BridgeV1ResidueLangFiniteMap : (by
  classical
  exact
    ∀ (k G : Type) [Field k] [IsAlgClosed k] [Group G]
      (n q : ℕ) (ρ : G →* (Matrix (Fin n) (Fin n) k)ˣ) (F : G →* G),
    let coord := fun (i j : Fin n) (x : G) => (ρ x).val i j
    let R := Algebra.adjoin k {f : G → k | ∃ i j, f = coord i j ∨ f = fun x => coord i j x⁻¹}
    let L := fun x => x * (F x)⁻¹
    1 < q →
    Function.Injective ρ →
    (∀ x i j, coord i j (F x) = (coord i j x)^q) →
    IsDomain ↥R →
    (∀ χ : (↥R) →ₐ[k] k, ∃ x : G, ∀ f : ↥R, χ f = f.val x) →
    (∃ P : (↥R) →ₐ[k] (↥R), (∀ f x, (P f).val x = f.val (L x)) ∧
      Function.Injective P ∧ Module.Finite (↥P.range) (↥R)) ∧
    (∀ b : G, ∃ x : G, x * (F x)⁻¹ = b) ∧
    (∀ x y : G, L x = L y ↔ F (x⁻¹*y) = x⁻¹*y)) := by
  classical
  intro k G _ _ _ n q ρ F c R L hq hi hf hd hχ
  let u (i j : Fin n) : R := ⟨c i j,Algebra.subset_adjoin ⟨i,j,.inl rfl⟩⟩
  let v (i j : Fin n) : R := ⟨fun x => c i j x⁻¹,Algebra.subset_adjoin ⟨i,j,.inr rfl⟩⟩
  have mul (a b : G) (i j) : c i j (a*b) = ∑ t, c i t a * c t j b := by
    simp only [c,map_mul,Units.val_mul,Matrix.mul_apply]
  let W : (G → k) →ₐ[k] (G → k) := Pi.algHom k (fun _ : G => k)
    (fun x => Pi.evalAlgHom k (fun _ : G => k) (L x))
  have hW : R ≤ R.comap W := by
    apply Algebra.adjoin_le
    rintro f ⟨i,j,rfl|rfl⟩
    · change (fun x => c i j (x * (F x)⁻¹)) ∈ R
      have eq : (fun x => c i j (x * (F x)⁻¹)) =
          ∑ t, c i t * (fun x => c t j x⁻¹)^q := by
        funext x
        simp only [Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,mul,←map_inv,hf]
      rw [eq]
      exact R.sum_mem fun t _ => R.mul_mem (u i t).property (R.pow_mem (v t j).property _)
    · change (fun x => c i j (x * (F x)⁻¹)⁻¹) ∈ R
      have eq : (fun x => c i j (x * (F x)⁻¹)⁻¹) =
          ∑ t, (c i t)^q * (fun x => c t j x⁻¹) := by
        funext x
        simp only [Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,mul_inv_rev,inv_inv,mul,hf]
      rw [eq]
      exact R.sum_mem fun t _ => R.mul_mem (R.pow_mem (u i t).property _) (v t j).property
  let P := (W.comp R.val).codRestrict R (fun f => hW f.property)
  have hP (f : R) (x : G) : (P f).val x = f.val (L x) := rfl
  let s : Set R := Set.range (fun z : Fin n × Fin n => u z.1 z.2) ∪
    Set.range (fun z : Fin n × Fin n => v z.1 z.2)
  have hs : s.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hg : Algebra.adjoin k s = ⊤ := by
    have inc : R ≤ (Algebra.adjoin k s).map R.val := by
      rw [AlgHom.map_adjoin]
      apply Algebra.adjoin_mono
      rintro f ⟨i,j,rfl|rfl⟩
      · exact ⟨u i j,.inl ⟨(i,j),rfl⟩,rfl⟩
      · exact ⟨v i j,.inr ⟨(i,j),rfl⟩,rfl⟩
    apply top_unique
    intro x _
    obtain ⟨y,hy,hyx⟩ := inc x.property
    exact (show y = x from Subtype.ext hyx) ▸ hy
  letI : Algebra.FiniteType k R := ⟨⟨hs.toFinset,by simpa using hg⟩⟩
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  let B := Submodule.span (↥P.range) s
  have hpow : ∀ z ∈ s, z ^ q ∈ B := by
    rintro z (⟨⟨i,j⟩,rfl⟩|⟨⟨i,j⟩,rfl⟩)
    · change u i j ^ q ∈ B
      have eq : u i j ^ q = ∑ t, P (v i t) * u t j := by
        apply Subtype.ext
        change R.val (u i j ^ q) = R.val (∑ t, P (v i t) * u t j)
        rw [map_pow,map_sum]
        funext x
        rw [Pi.pow_apply,Finset.sum_apply]
        change c i j x ^ q = ∑ t, c i t (L x)⁻¹ * c t j x
        rw [←hf,←mul]
        simp [L,mul_assoc]
      rw [eq]
      exact B.sum_mem fun t _ => B.smul_mem (P.rangeRestrict (v i t))
        (Submodule.subset_span (show u t j ∈ s from .inl ⟨(t,j),rfl⟩))
    · change v i j ^ q ∈ B
      have eq : v i j ^ q = ∑ t, v i t * P (u t j) := by
        apply Subtype.ext
        change R.val (v i j ^ q) = R.val (∑ t, v i t * P (u t j))
        rw [map_pow,map_sum]
        funext x
        rw [Pi.pow_apply,Finset.sum_apply]
        change c i j x⁻¹ ^ q = ∑ t, c i t x⁻¹ * c t j (L x)
        rw [←hf,←mul]
        simp [L]
      rw [eq]
      apply B.sum_mem
      intro t _
      rw [mul_comm]
      exact B.smul_mem (P.rangeRestrict (u t j))
        (Submodule.subset_span (show v i t ∈ s from .inr ⟨(i,t),rfl⟩))
  have hfin := finite254 P s hs hg q hq hpow
  have hin := inj254 P hfin
  refine ⟨⟨P,hP,hin,hfin⟩,?_,?_⟩
  · intro b
    obtain ⟨g,hg'⟩ := extend254 P hfin hin ((Pi.evalAlgHom k (fun _ : G => k) b).comp R.val)
    obtain ⟨x,hx⟩ := hχ g
    refine ⟨x,hi (Units.ext (Matrix.ext fun i j => ?_))⟩
    exact (hx (P (u i j))).symm.trans (hg' (u i j))
  · intro x y
    simp only [L,map_mul,map_inv]
    constructor
    · intro h
      calc
        _ = x⁻¹ * (x * (F x)⁻¹) * F y := by group
        _ = _ := by rw [h];group
    · intro h
      calc
        _ = x * ((F x)⁻¹ * F y) * (F y)⁻¹ := by group
        _ = _ := by rw [h];group
