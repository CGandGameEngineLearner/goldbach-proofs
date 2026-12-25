import Mathlib

open Polynomial

private lemma common_monic {B : Type} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    {f g : B[X]} (hf : f.Monic) (h0 : f.resultant g = 0) :
    ∃ a : B[X], a.Monic ∧ a ∣ f ∧ a ∣ g ∧ a.natDegree ≠ 0 ∧
      ∀ b : B[X], b.Monic → b ∣ f → b ∣ g → b ∣ a := by
  classical
  let j := algebraMap B (FractionRing B)
  have hj : Function.Injective j := IsFractionRing.injective B (FractionRing B)
  have h : ¬ IsCoprime (f.map j) (g.map j) := by
    intro hc
    apply resultant_ne_zero _ _ hc
    rw [natDegree_map_eq_of_injective hj, natDegree_map_eq_of_injective hj,
      resultant_map_map,h0,map_zero]
  let c := EuclideanDomain.gcd (f.map j) (g.map j)
  have hc : ¬ IsUnit c := fun hh => h (EuclideanDomain.gcd_isUnit_iff.mp hh)
  have h1 : c ∣ f.map j := EuclideanDomain.gcd_dvd_left _ _
  have h2 : c ∣ g.map j := EuclideanDomain.gcd_dvd_right _ _
  have hn : c ≠ 0 := ne_zero_of_dvd_ne_zero (hf.map j).ne_zero h1
  let d := c*C c.leadingCoeff⁻¹
  have hd : d.Monic := monic_mul_leadingCoeff_inv hn
  have hdc : d ∣ c := by
    refine ⟨C c.leadingCoeff,?_⟩
    dsimp [d]
    rw [mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hn), C_1, mul_one]
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (FractionRing B) hf (hdc.trans h1)
  rw [hd, C_1, mul_one] at ha
  change a.map j = d at ha
  have am : a.Monic := Polynomial.monic_of_injective hj (ha.symm ▸ hd : (a.map j).Monic)
  refine ⟨a,am,(Polynomial.map_dvd_map j hj am).mp ?_,(Polynomial.map_dvd_map j hj am).mp ?_,?_,?_⟩
  · rw [show a.map j = d from ha]; exact hdc.trans h1
  · rw [show a.map j = d from ha]; exact hdc.trans h2
  · intro h0
    have au : a = 1 := by
      have ha0 : a.coeff 0 = 1 := by simpa [Monic,leadingCoeff,h0] using am
      rw [eq_C_of_natDegree_eq_zero h0,ha0,C_1]
    have d1 : d = 1 := by rw [← ha,au,Polynomial.map_one]
    apply hc
    apply isUnit_of_dvd_one
    exact ⟨C c.leadingCoeff⁻¹,d1.symm⟩

  · intro b hb hbf hbg
    apply (Polynomial.map_dvd_map j hj hb).mp
    rw [ha]
    exact dvd_mul_of_dvd_left (EuclideanDomain.dvd_gcd (Polynomial.map_dvd j hbf)
      (Polynomial.map_dvd j hbg)) _

private lemma normal_parameter {B : Type} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    {f g : B[X]} (hf : f.Monic) (h0 : f.resultant g = 0)
    {m r : B} (hn : ¬ IsUnit m) (q l k : B[X])
    (hid : l*f+k*g = X-C r + C m*q) :
    ∃! u : B, eval u f = 0 ∧ eval u g = 0 ∧ u ∣ eval 0 f ∧ m ∣ u-r := by
  obtain ⟨a,ha,af,ag,an,amax⟩ := common_monic hf h0
  have ad : a ∣ X-C r + C m*q := hid ▸ dvd_add (dvd_mul_of_dvd_right af l) (dvd_mul_of_dvd_right ag k)
  have adeg : a.natDegree = 1 := by
    by_contra he
    have hgt : (X-C r).degree < a.degree := degree_lt_degree (by rw [natDegree_X_sub_C]; omega)
    have hrem := (modByMonic_eq_zero_iff_dvd ha).mpr ad
    rw [add_modByMonic,(modByMonic_eq_self_iff ha).mpr hgt,C_mul',smul_modByMonic] at hrem
    have eq := congrArg (fun p : B[X] => p.coeff 1) hrem
    simp [coeff_add,coeff_sub,smul_eq_C_mul] at eq
    apply hn
    apply isUnit_of_dvd_one
    refine ⟨-((q %ₘ a).coeff 1), ?_⟩
    linear_combination eq
  obtain ⟨u,hu⟩ : ∃ u : B, a = X - C u := by
    refine ⟨-(a.coeff 0),?_⟩
    rw [map_neg,sub_neg_eq_add]
    exact ha.eq_X_add_C adeg
  rw [hu] at af ag ad amax
  have ht := (dvd_iff_isRoot.mp ad : eval u _ = 0)
  rw [IsRoot,eval_add,eval_sub,eval_X,eval_C,eval_mul,eval_C] at ht
  refine ⟨u,⟨dvd_iff_isRoot.mp af,dvd_iff_isRoot.mp ag,?_,⟨-eval u q,?_⟩⟩,?_⟩
  · obtain ⟨w,hw⟩ := af
    refine ⟨-eval 0 w,?_⟩
    simp [hw]
  · linear_combination ht
  · rintro v ⟨hv,hg,_,_⟩
    have h := amax (X-C v) (monic_X_sub_C v) (dvd_iff_isRoot.mpr hv) (dvd_iff_isRoot.mpr hg)
    simpa [IsRoot,sub_eq_zero] using dvd_iff_isRoot.mp h

theorem Conjectures.CenterManuscripts.QuarticNormalParameter : (by
  classical
  exact ∀ (B : Type) [CommRing B] [IsDomain B] [CharZero B] [IsIntegrallyClosed B], ¬ IsUnit (73 : B) → ∀ z x y : B, let U : Polynomial B := Polynomial.X; let f := (U-2)^4-Polynomial.C (60+73*y)*U; let g := (U-2)^2*(1+Polynomial.C (73*z)*(U-2))-Polynomial.C (31+73*x)*U; Polynomial.resultant f g = 0 → ∃! u : B, Polynomial.eval u f = 0 ∧ Polynomial.eval u g = 0 ∧ u ∣ 16 ∧ (73:B) ∣ u-5) := by
  intro B _ _ _ _ hn z x y U f g h
  have hm : f.Monic := by
    unfold f U
    apply Monic.sub_of_left
    · simpa only [map_ofNat] using (monic_X_sub_C (2:B)).pow 4
    · apply degree_lt_degree
      apply lt_of_le_of_lt natDegree_mul_le
      rw [natDegree_C,natDegree_X,natDegree_pow]
      have deg : (X-2 : B[X]).natDegree = 1 := by
        simpa only [map_ofNat] using (natDegree_X_sub_C (2:B))
      rw [deg]
      decide
  have he : eval 0 f = (16:B) := by
    simp [f,U]
    <;> ring
  let l : B[X] := 29
  let k : B[X] := -29*((X-2)^2+31*X+961)
  let q : B[X] := 13338*X-1527-l*C y*X+k*((X-2)^3*C z-C x*X)
  have hid : l*f + k*g = X-C (5:B) + C 73*q := by
    simp only [q,l,k,f,g,U,map_add,map_mul,map_ofNat]
    ring
  have result := normal_parameter hm h hn q l k hid
  rw [he] at result
  exact result
