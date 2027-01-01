import Mathlib

open Polynomial hiding map_div
set_option maxHeartbeats 5000000 in

theorem Conjectures.LanglandsBridges.V4SuSpectralPoleSaturation : (by
  classical
  exact
    ∀ (A I : Type) [CommGroup A] [Fintype I] (ν : A →* Multiplicative ℤ)
      (π : A) (σ : MulAut A) (θ χ : A →* ℂˣ) (ζ : I → A →* ℂˣ)
      (d : I → ℕ) (m n : ℕ) (inert : Bool) (a : Fin n → ℂ) (a₀ : ℂ),
    let unitary := fun ξ : A →* ℂˣ => (∀ x, ν x = 1 → ξ x = 1) ∧ ∀ x, ‖(ξ x : ℂ)‖ = 1
    let μ := fun (z : ℂˣ) (x : A) => θ x * z ^ (-(ν x).toAdd)
    let hit := fun (ξ : A → ℂˣ) (i : I) => d i = 1 ∧
      ∃ z : ℂˣ, ‖(z : ℂ)‖ = 1 ∧ ∀ x, ξ x = μ z x
    let root := fun (ξ : A → ℂˣ) => ((θ π / ξ π : ℂˣ) : ℂ)
    let lin := fun z : ℂ => Polynomial.X - Polynomial.C z
    let star := fun (i : I) (x : A) => (ζ i (σ x))⁻¹
    let P := (∏ j, lin (a j)) * (if inert then lin a₀ else 1)
    let D := (∏ i, if hit (ζ i) i then lin (root (ζ i)) else 1) *
      (if inert then (∏ i, if hit (star i) i then lin (root (star i)) else 1) *
        (lin (θ π : ℂ) * lin (-(θ π : ℂ))) else 1)
    ν π = Multiplicative.ofAdd (1 : ℤ) → (∀ x, ν (σ x) = ν x) →
    unitary (θ * χ) → (inert = true → χ = 1) →
    (∀ i, 0 < d i) → 3 ≤ n →
    n = (if inert then 2 * (∑ i, d i) + m else (∑ i, d i)) →
    (∀ j, ‖a j‖ = 1) → (inert = true → ‖a₀‖ = 1) →
    (∀ z : ℂ, ‖z‖ = 1 → ∃ L R : Polynomial ℂ, R.eval z ≠ 0 ∧
      P ^ 2 * L = D ^ 2 * R) →
    (∀ i, d i = 1 ∧ unitary (ζ i * χ) ∧ hit (ζ i) i) ∧
    (inert = false → Fintype.card I = n ∧ D = P) ∧
    (inert = true → m ≤ 1 ∧ n = 2 * Fintype.card I + m ∧
      (∀ i, hit (star i) i) ∧
      (m = 1 → D = P) ∧
      (m = 0 → ∃ z : ℂ, ‖z‖ = 1 ∧ D = P * lin z))) := by
  classical
  intro A I _ _ ν π σ θ χ ζ d m n inert a a₀ unitary μ hit root lin star P D
  intro hp hv hu hc hd _ hn ha ha₀ hreg
  have ml (z) : (lin z).Monic := monic_X_sub_C _
  have dl (z) : (lin z).natDegree = 1 := natDegree_X_sub_C _
  have rl (z x) : (lin z).eval x = 0 ↔ x = z := by simp [lin, sub_eq_zero]
  have pm : P.Monic := (monic_prod_of_monic _ _ (fun j _ => ml (a j))).mul
    (by split <;> [apply ml; exact monic_one])
  have pdeg : P.natDegree = n + (if inert then 1 else 0) := by
    unfold P
    rw [natDegree_mul (monic_prod_of_monic _ _ (fun j _ => ml (a j))).ne_zero
      (show (if inert then lin a₀ else 1) ≠ 0 by split <;> [exact (ml _).ne_zero; exact one_ne_zero])]
    rw [natDegree_prod_of_monic _ _ (fun j _ => ml (a j))]
    split <;> simp [dl]
  have pr (z) (hz : P.IsRoot z) : ‖z‖ = 1 := by
    change P.eval z = 0 at hz
    unfold P at hz
    rw [eval_mul,eval_prod,mul_eq_zero] at hz
    rcases hz with h|h
    · obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp h
      rw [(rl _ _).mp hj]; exact ha j
    · split at h
      · rw [(rl _ _).mp h]; exact ha₀ (by assumption)
      · simp at h
  let f := fun (i : I) => if hit (ζ i) i then lin (root (ζ i)) else 1
  let g := fun (i : I) => if hit (star i) i then lin (root (star i)) else 1
  have fm (i) : (f i).Monic := by unfold f; split <;> [apply ml; exact monic_one]
  have gm (i) : (g i).Monic := by unfold g; split <;> [apply ml; exact monic_one]
  have Fm := monic_prod_of_monic Finset.univ f (fun i _ => fm i)
  have Gm := monic_prod_of_monic Finset.univ g (fun i _ => gm i)
  have Wm := (ml (θ π : ℂ)).mul (ml (-(θ π : ℂ)))
  have dm : D.Monic := Fm.mul (by split <;> [exact Gm.mul Wm; exact monic_one])
  have dvd : P ∣ D := by
    apply ((IsAlgClosed.splits P).dvd_iff_roots_le_roots pm.ne_zero dm.ne_zero).mpr
    apply Multiset.le_iff_count.mpr
    intro z
    rw [count_roots,count_roots]
    by_cases h : P.IsRoot z
    · obtain ⟨L,R,hr,he⟩ := hreg z (pr z h)
      have hr0 : R ≠ 0 := by rintro rfl; simp at hr
      have hnz := mul_ne_zero (pow_ne_zero 2 dm.ne_zero) hr0
      have h1 := congrArg (rootMultiplicity z) he
      rw [rootMultiplicity_mul (he.symm ▸ hnz : P ^ 2 * L ≠ 0),rootMultiplicity_mul hnz,
        sq,sq,rootMultiplicity_mul (mul_ne_zero pm.ne_zero pm.ne_zero),
        rootMultiplicity_mul (mul_ne_zero dm.ne_zero dm.ne_zero),
        rootMultiplicity_eq_zero (show ¬R.IsRoot z from hr)] at h1
      omega
    · rw [rootMultiplicity_eq_zero h]; exact Nat.zero_le _
  obtain ⟨U,eU⟩ := dvd
  have um := pm.of_mul_monic_left (eU ▸ dm : (P*U).Monic)
  have deg : D.natDegree = P.natDegree + U.natDegree := by rw [eU,natDegree_mul pm.ne_zero um.ne_zero]
  rw [pdeg] at deg
  have degD : D.natDegree = (∑ i, (f i).natDegree) +
      (if inert then (∑ i, (g i).natDegree) + 2 else 0) := by
    change ((∏ i, f i) * (if inert then (∏ i, g i) * _ else 1)).natDegree = _
    split <;> simp [natDegree_mul Fm.ne_zero (Gm.mul Wm).ne_zero,
      natDegree_mul Gm.ne_zero Wm.ne_zero, natDegree_mul (ml _).ne_zero (ml _).ne_zero,
      natDegree_prod_of_monic _ f (fun i _ => fm i),natDegree_prod_of_monic _ g (fun i _ => gm i),dl]
  have flip (h : inert = true) (i : I) : hit (ζ i) i ↔ hit (star i) i := by
    have ht : unitary θ := by
      have hh : θ * χ = θ := by ext x; simp [hc h]
      rw [hh] at hu; exact hu
    have et (x : A) : θ x = θ π ^ (ν x).toAdd := by
      have hh := ht.1 (x / π ^ (ν x).toAdd) (by
        rw [map_div,map_zpow,hp,div_eq_one]
        apply Multiplicative.toAdd.injective
        simp)
      rw [map_div,map_zpow,div_eq_one] at hh
      exact hh
    have conv (z : ℂˣ) (x y : A) (eq : ν x = ν y) :
        (μ z x)⁻¹ = μ (θ π * θ π / z) y := by
      unfold μ
      rw [et x,et y,eq,div_zpow,mul_zpow,zpow_neg,zpow_neg]
      simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
    have norm (z : ℂˣ) (hz : ‖(z : ℂ)‖ = 1) : ‖((θ π * θ π / z : ℂˣ) : ℂ)‖ = 1 := by
      simp [norm_mul,norm_div,hz,ht.2]
    constructor
    · rintro ⟨e,z,hz,h⟩
      refine ⟨e,_,norm z hz, fun x => ?_⟩
      unfold star
      rw [h,conv _ _ _ (hv x)]
    · rintro ⟨e,z,hz,h⟩
      refine ⟨e,_,norm z hz, fun x => ?_⟩
      obtain ⟨y,rfl⟩ := σ.surjective x
      rw [← conv z y (σ y) (hv y).symm,← h]
      simp [star]
  have ff (i) : (f i).natDegree ≤ d i := by
    unfold f
    split <;> simp [dl] <;> exact hd i
  have fd := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ff i)
  have tight : (∑ i, (f i).natDegree) = ∑ i, d i := by
    cases h : inert
    · simp only [h,Bool.false_eq_true,↓reduceIte] at deg degD hn
      omega
    · have eg : (∑ i, (f i).natDegree) = ∑ i, (g i).natDegree := by
        apply Finset.sum_congr rfl
        intro i _
        unfold f g
        by_cases t : hit (ζ i) i
        · simp [t,(flip h i).mp t,dl]
        · simp [t,mt (flip h i).mpr t]
      simp only [h,↓reduceIte] at deg degD hn
      omega
  have hits (i) : hit (ζ i) i := by
    have hh := (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ) (fun i _ => ff i)).mp tight i (Finset.mem_univ i)
    by_contra hn
    simp [f,hn] at hh
    have := hd i
    omega
  have count : (∑ i, d i) = Fintype.card I := by simp [fun i => (hits i).1]
  have one (h : U.natDegree = 0) : D = P := by rw [eU,um.natDegree_eq_zero.mp h,mul_one]
  refine ⟨?_,?_,?_⟩
  · intro i
    refine ⟨(hits i).1,?_,hits i⟩
    obtain ⟨z,hz,hz'⟩ := (hits i).2
    constructor
    · intro x hx
      simpa [hz',μ,hx] using hu.1 x hx
    · intro x
      have := hu.2 x
      simp only [MonoidHom.mul_apply,Units.val_mul,norm_mul] at this ⊢
      rw [hz']
      simp [μ, norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow,hz,this]
  · intro h
    simp only [h,Bool.false_eq_true,↓reduceIte] at deg degD hn
    exact ⟨by omega,one (by omega)⟩
  · intro h
    have eg : (∑ i, (g i).natDegree) = Fintype.card I := by simp [g,fun i => (flip h i).mp (hits i),dl]
    simp only [h,↓reduceIte] at deg degD hn
    refine ⟨by omega, by omega, fun i => (flip h i).mp (hits i), fun hm => one (by omega),?_⟩
    intro hm
    refine ⟨-U.coeff 0,?_,?_⟩
    · have uq := um.eq_X_add_C (show U.natDegree = 1 by omega)
      have hroot : D.eval (-U.coeff 0) = 0 := by
        rw [eU,eval_mul]
        suffices U.eval (-U.coeff 0) = 0 by rw [this,mul_zero]
        nth_rw 2 [uq]; simp
      unfold D at hroot
      simp only [h,↓reduceIte,eval_mul, eval_prod,mul_eq_zero,Finset.prod_eq_zero_iff,rl] at hroot
      have nroot (ξ i) (q : hit ξ i) : ‖root ξ‖ = 1 := by
        obtain ⟨_,z,hz,hz'⟩ := q
        unfold root
        rw [hz']
        simp [μ,hp,div_eq_mul_inv,hz]
      have nt : ‖(θ π : ℂ)‖ = 1 := by simpa [hc h] using hu.2 π
      rcases hroot with ⟨i,_,e⟩|⟨i,_,e⟩|e|e
      · rw [if_pos (hits i),rl] at e
        rw [e]; exact nroot _ _ (hits i)
      · have vi := (flip h i).mp (hits i)
        rw [if_pos vi,rl] at e
        rw [e]; exact nroot _ _ vi
      · rw [e,nt]
      · rw [e,norm_neg,nt]
    rw [eU]
    apply congrArg (P * ·)
    simpa [lin,sub_eq_add_neg] using um.eq_X_add_C (by omega)
