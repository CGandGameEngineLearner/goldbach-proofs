import Conjectures.Langlands.GlnMultiplicityOneAndStrongMultiplicityOneV2.Fourier

namespace GlobalGL.Local
noncomputable section
open Matrix hiding mul_inv_rev inv_inj
open LanglandsAutomorphic.GodementJacquetCS
open LanglandsAutomorphic.GodementJacquetCS.Whittaker Finset
variable {K A : Type} [Field K] [CommRing A] {O : Subring K}
    {n q : ℕ} {π : K} {lift : Fin q → K} {ψ : AddChar A ℂ}


def Common (O : Subring K) (ι : Gr K n →* Gr A n) (f g : Gr A n → ℂ) :=
  (∀ a ∈ compact O n, right (ι a) f = f ∧ right (ι a) g = g) ∧
  ∀ ker : Gr K n → ℂ,
    (∀ k₁ ∈ compact O n, ∀ k₂ ∈ compact O n, ∀ x, ker (k₁*x*k₂) = ker x) →
    Set.Finite {c : Gr K n ⧸ compact O n | ker c.out ≠ 0} →
    ∃ c : ℂ, (∀ z, (∑' x : Gr K n ⧸ compact O n, ker x.out*f (z*ι x.out)) = c*f z) ∧
      (∀ z, (∑' x : Gr K n ⧸ compact O n, ker x.out*g (z*ι x.out)) = c*g z)

theorem compact_eq (O : Subring K) (n : ℕ) :
    AdelicHN.compactGroup O n = compact O n := by
  ext g
  exact AdelicHN.mem_compact O g

theorem coset_iff {t : Gr K n} (x : Gr K n ⧸ compact O n) :
    (∃ g ∈ doubleCoset O t, QuotientGroup.mk g = x) ↔ x.out ∈ doubleCoset O t := by
  constructor
  · rintro ⟨g,⟨a,ha,b,hb,e⟩,rfl⟩
    let c := (QuotientGroup.mk g : Gr K n ⧸ compact O n).out
    have h : g⁻¹*c ∈ compact O n := QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm
    refine ⟨a,ha,_,(compact O n).mul_mem hb h,?_⟩
    rw [← mul_assoc,← e,mul_inv_cancel_left]
  exact fun h => ⟨_,h,QuotientGroup.out_eq' _⟩

theorem coset_mem {t : Gr K n} (a b : Gr K n) (ha : a ∈ compact O n) (hb : b ∈ compact O n)
    (x : Gr K n) : a*x*b ∈ doubleCoset O t ↔ x ∈ doubleCoset O t := by
  constructor
  · rintro ⟨c,hc,d,hd,h⟩
    refine ⟨_,(compact O n).mul_mem ((compact O n).inv_mem ha) hc,_,
      (compact O n).mul_mem hd ((compact O n).inv_mem hb),?_⟩
    rw [show a⁻¹*c*t*(d*b⁻¹) = a⁻¹*(c*t*d)*b⁻¹ by group,← h];group
  rintro ⟨c,hc,d,hd,rfl⟩
  exact ⟨_,(compact O n).mul_mem ha hc,_,(compact O n).mul_mem hd hb,by group⟩

def action (O : Subring K) (t : Gr K n) (ι : Gr K n →* Gr A n)
    (f : Gr A n → ℂ) (c : ℂ) := ∀ z, (∑ᶠ x : Fiber O t, f (z*ι x.val.out)) = c*f z

theorem action_both {f g : Gr A n → ℂ} {ι : Gr K n →* Gr A n} (hc : Common O ι f g)
    (t : Gr K n) [Finite (Fiber O t)] : ∃ c, action O t ι f c ∧ action O t ι g c := by
  classical
  let ker := fun x => if x ∈ doubleCoset O t then (1 : ℂ) else 0
  let _ := Fintype.ofFinite (Fiber O t)
  let E : Fiber O t ↪ (Gr K n ⧸ compact O n) := ⟨Subtype.val,Subtype.val_injective⟩
  let s := univ.map E
  have supp (a : Gr K n ⧸ compact O n) (ha : ker a.out ≠ 0) : a ∈ s := by
    have h : a.out ∈ doubleCoset O t := by simpa [ker] using ha
    exact mem_map.mpr ⟨⟨a,(coset_iff _).mpr h⟩,mem_univ _,rfl⟩
  obtain ⟨c,hf,hg⟩ := hc.2 ker (fun a ha b hb x => by simp only [ker,coset_mem a b ha hb])
    (s.finite_toSet.subset fun a => supp a)
  have aux (v : Gr A n → ℂ) (h : ∀ z, (∑' x : Gr K n ⧸ compact O n, ker x.out*v (z*ι x.out)) = c*v z) :
      action O t ι v c := by
    intro z
    rw [← h z,tsum_eq_sum (s := s) (fun x hx => by
      rw [show ker x.out = 0 from not_ne_iff.mp (mt (supp _) hx),zero_mul]),
      finsum_eq_sum_of_fintype]
    unfold s
    rw [Finset.sum_map]
    apply sum_congr rfl
    intro x _
    have h1 : ker (E x).out = 1 := ite_eq_left ((coset_iff _).mp x.property)
    rw [h1,one_mul]
    rfl
  exact ⟨c,aux f hf,aux g hg⟩

theorem center_ne {ι : Gr K n →* Gr A n} {f : Gr A n → ℂ} (hf : f ≠ 0)
    (hπ : π ≠ 0) {c : ℂ}
    (hx : action O (torus hπ (column (front n n))) ι f c) : c ≠ 0 := by
  classical
  let t := torus hπ (column (front n n))
  have cent (a : Gr K n) : a*t = t*a := by
    apply Units.ext
    ext i j
    change (a.val*Matrix.diagonal (fun i => π^(column (front n n) i))) i j =
      (Matrix.diagonal (fun i => π^(column (front n n) i))*a.val) i j
    simp [Matrix.mul_diagonal,Matrix.diagonal_mul,column,front,i.isLt,j.isLt,mul_comm]
  let h : Fiber O t := ⟨QuotientGroup.mk t,_,⟨1,(compact O n).one_mem,1,(compact O n).one_mem,by group⟩,rfl⟩
  have eq (x : Fiber O t) : x = h := by
    apply Subtype.ext
    obtain ⟨z,⟨a,ha,b,hb,rfl⟩,ez⟩ := x.property
    rw [← ez]
    symm
    change (QuotientGroup.mk t : Gr K n ⧸ compact O n) = QuotientGroup.mk (a*t*b)
    rw [cent, mul_assoc]
    exact QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left];exact (compact O n).mul_mem ha hb)
  intro he
  apply hf
  funext z
  have hh := hx (z*(ι h.val.out)⁻¹)
  change (∑ᶠ x : Fiber O t, f (z*(ι h.val.out)⁻¹*ι x.val.out)) = _ at hh
  rw [finsum_eq_single _ h (fun x h' => (h' (eq x)).elim),inv_mul_cancel_right,he,zero_mul] at hh
  exact hh

theorem action_W {ι : Gr K n →* Gr A n} {f : Gr A n → ℂ} {t : Gr K n} [Finite (Fiber O t)]
    {c : ℂ} (h : action O t ι f c) (M : UMean A n 0) (ψ : AddChar A ℂ) (z : Gr A n) :
    (∑ᶠ x : Fiber O t, coeff M ψ f (z*ι x.val.out)) = c*coeff M ψ f z := by
  classical
  let _ := Fintype.ofFinite (Fiber O t)
  have eq : ∑ x : Fiber O t, right (ι x.val.out) f = c • f := by
    funext g
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,right,finsum_eq_sum_of_fintype] using h g
  have hh := congrArg (fun v => coeff M ψ v z) eq
  have hright (u g : Gr A n) (v : Gr A n → ℂ) : coeff M ψ (right u v) g = coeff M ψ v (g*u) := coeff_right M ψ u g v
  simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hright,
    finsum_eq_sum_of_fintype] using hh

theorem eigen {f g : Gr A n → ℂ} {ι : Gr K n →* Gr A n} (hc : Common O ι f g)
    (hn : 1 ≤ n) (hf : f ≠ 0) (hπ : π ≠ 0) (D : Residues O π lift)
    (M : UMean A n 0) (ψ : AddChar A ℂ) :
    ∃ a : ℕ → ℂ, a n ≠ 0 ∧ ∀ u : Gr A n, ∀ v, v = f ∨ v = g →
      Joint O hπ a (fun x => coeff M ψ v (u*ι x)) := by
  classical
  let t := fun r => torus hπ (column (front n r))
  have fin (r : ℕ) (hr : r ≤ n) : Finite (Fiber O (t r)) := by
    let E := Equiv.ofBijective _ (toFiber_bijective hπ D hr)
    exact Finite.of_equiv _ E
  have both (r : ℕ) : ∃ c, r ≤ n → action O (t r) ι f c ∧ action O (t r) ι g c := by
    by_cases hr : r ≤ n
    · let _ := fin _ hr
      obtain ⟨c,h⟩ := action_both hc (t r)
      exact ⟨c,fun _ => h⟩
    exact ⟨0,fun h => (hr h).elim⟩
  choose a ha using both
  refine ⟨a,center_ne hf hπ (ha n le_rfl).1,fun u v hv r _ hr x => ?_⟩
  let _ := fin _ hr
  have hh : action O (t r) ι v (a r) := by rcases hv with rfl|rfl;exact (ha _ hr).1;exact (ha _ hr).2
  unfold operator
  simp only [map_mul,← mul_assoc]
  exact action_W hh M ψ _
end
end GlobalGL.Local

namespace GlobalGL
noncomputable section
open AdelicHN IsDedekindDomain WithZero Filter
open Matrix hiding mul_inv_rev inv_inj
variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F] {n : ℕ}

open Finset
theorem finite_places (k : Type) [Field k] [Algebra (Polynomial k) R]
    [Algebra.IsIntegral (Polynomial k) R] (hinj : Function.Injective (algebraMap (Polynomial k) R)) :
    Infinite (HeightOneSpectrum R) := by
  classical
  refine ⟨fun ht => ?_⟩
  let _ := Fintype.ofFinite (HeightOneSpectrum R)
  have hp (v : HeightOneSpectrum R) : ∃ x : Polynomial k, x ∈ v.asIdeal.under (Polynomial k) ∧ x ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (fun h => v.ne_bot (Ideal.eq_bot_of_under_eq_bot h))
  choose x hx hn using hp
  let p := ∏ v, x v
  have h0 : p ≠ 0 := prod_ne_zero_iff.mpr fun v _ => hn v
  have hdeg : 0 < (Polynomial.X * p + 1).natDegree := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt,Polynomial.natDegree_X_mul h0]
    · omega
    rw [Polynomial.natDegree_one,Polynomial.natDegree_X_mul h0];omega
  obtain ⟨q,hq,hd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hdeg
  let P := Ideal.span ({q} : Set (Polynomial k))
  have : P.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq.prime
  have H : RingHom.ker (algebraMap (Polynomial k) R) ≤ P := by
    intro x hx
    have hx' : algebraMap (Polynomial k) R x = 0 := hx
    rw [show x = 0 from hinj (hx'.trans (map_zero _).symm)]
    exact P.zero_mem
  obtain ⟨Q,hQ,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain P H
  have hu : Q ≠ ⊥ := by
    intro he
    have hg : algebraMap (Polynomial k) R q ∈ Q :=
      show q ∈ Q.under (Polynomial k) by rw [e];exact Ideal.subset_span (Set.mem_singleton _)
    rw [he,Ideal.mem_bot] at hg
    exact hq.ne_zero (hinj (hg.trans (map_zero _).symm))
  let v : HeightOneSpectrum R := ⟨Q,hQ,hu⟩
  have hq' : x v ∈ P := e ▸ (show x v ∈ Q.under (Polynomial k) from hx v)
  have hm : p ∈ P := P.mem_of_dvd (dvd_prod_of_mem x (mem_univ v)) hq'
  have hz := P.sub_mem (show Polynomial.X*p+1 ∈ P from Ideal.mem_span_singleton.mpr hd) (P.mul_mem_left Polynomial.X hm)
  rw [add_sub_cancel_left] at hz
  exact hq.not_isUnit (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp hz))

def pick (S : Type) [CommRing S] [IsDedekindDomain S] [Algebra S F] [IsFractionRing S F]
    (v : HeightOneSpectrum R) : v.adicCompletion F →+ Adele R S F where
  toFun x := by
    classical
    exact (⟨Pi.single v x,by
      filter_upwards [(Set.finite_singleton v).compl_mem_cofinite] with w hw
      rw [Pi.single_eq_of_ne (show w ≠ v from hw)]
      exact Subring.zero_mem _⟩,0)
  map_zero' := by
    classical
    apply Prod.ext
    · apply FiniteAdeleRing.ext F
      intro i
      change (Pi.single v (0 : v.adicCompletion F) : ∀ w : HeightOneSpectrum R, w.adicCompletion F) i = 0
      simp
    rfl
  map_add' := by
    classical
    intro x y
    apply Prod.ext
    · apply FiniteAdeleRing.ext F
      intro i
      change (Pi.single v (x+y) : ∀ w : HeightOneSpectrum R, w.adicCompletion F) i =
        (Pi.single v x : ∀ w : HeightOneSpectrum R, w.adicCompletion F) i + (Pi.single v y : ∀ w : HeightOneSpectrum R, w.adicCompletion F) i
      rw [Pi.single_add];rfl
    exact (zero_add (0 : ∀ w : HeightOneSpectrum S, w.adicCompletion F)).symm

theorem pick_here (v : HeightOneSpectrum R) (x : v.adicCompletion F) :
    placeFin v (pick S v x) = x := by
  classical
  exact Pi.single_eq_same v x

theorem pick_else (v : HeightOneSpectrum R) (x : v.adicCompletion F) (w) (h : w ≠ v) :
    placeFin w (pick S v x) = 0 := by
  classical
  exact Pi.single_eq_of_ne h x

theorem pick_inf (v : HeightOneSpectrum R) (x : v.adicCompletion F) (w) :
    placeInf w (pick S v x) = 0 := rfl

theorem adeq {x y : Adele R S F} (h : ∀ v, placeFin v x = placeFin v y)
    (h' : ∀ w, placeInf w x = placeInf w y) : x = y := Prod.ext (FiniteAdeleRing.ext F h) (funext h')

theorem pick_mul (v : HeightOneSpectrum R) (x : v.adicCompletion F) (y : Adele R S F) :
    pick S v x * y = pick S v (x*placeFin v y) := by
  apply adeq
  · intro p
    by_cases e : p = v
    · subst p;rw [map_mul,pick_here,pick_here]
    rw [map_mul,pick_else _ _ _ e,pick_else _ _ _ e,zero_mul]
  intro p;rw [map_mul,pick_inf,pick_inf,zero_mul]

def mask (R S F : Type) [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
    (T : Finset (HeightOneSpectrum R)) : Adele R S F := by
  classical
  exact (⟨fun p => if p ∈ T then 1 else 0, Eventually.of_forall fun p => by
    change (if p ∈ T then (1 : p.adicCompletion F) else 0) ∈ p.adicCompletionIntegers F
    split <;> simp⟩,1)

theorem mask_in {T : Finset (HeightOneSpectrum R)} {v : HeightOneSpectrum R} (h : v ∈ T) :
    placeFin v (mask R S F T) = 1 := by
  classical
  exact ite_eq_left h

theorem mask_out {T : Finset (HeightOneSpectrum R)} {v : HeightOneSpectrum R} (h : v ∉ T) :
    placeFin v (mask R S F T) = 0 := by
  classical
  exact ite_eq_right h

theorem mask_inf (T : Finset (HeightOneSpectrum R)) (w) : placeInf w (mask R S F T) = 1 := rfl

theorem good_sat (v : HeightOneSpectrum R)
    {ψ : AddChar (Adele R S F) ℂ} {d B : (Adele R S F)ˣ}
    (h : Rational (AdelicHN.diag R S) ψ d (integers R S F))
    (hb : ∀ x, Annihilates (integers R S F) ψ x → x ∈ Tube (integers R S F) B)
    (hd : Valued.v (placeFin v d.val) = 1) (hB : Valued.v (placeFin v B.val) = 1)
    {π : v.adicCompletion F} (hπ : π⁻¹ ∉ v.adicCompletionIntegers F) :
    (∀ x ∈ v.adicCompletionIntegers F, ψ (pick S v x) = 1) ∧
    ∃ x ∈ v.adicCompletionIntegers F, ψ (pick S v (x*π⁻¹)) ≠ 1 := by
  constructor
  · intro x hx
    apply h.ball
    apply (tube_places _ _).mpr
    refine ⟨fun p => ?_,fun w => by rw [pick_inf,map_zero];exact zero_le⟩
    by_cases hp : p = v
    · subst p;rw [pick_here,hd];exact hx
    rw [pick_else _ _ _ hp,map_zero];exact zero_le
  by_contra! hn
  have hh : Annihilates (integers R S F) ψ (pick S v π⁻¹) := by
    intro y hy
    rw [pick_mul,mul_comm]
    exact hn _ (hy.1 v)
  have e := ((tube_places _ _).mp (hb _ hh)).1 v
  rw [pick_here,hB] at e
  exact hπ e

end
end GlobalGL

namespace GlobalGL
noncomputable section
open AdelicHN IsDedekindDomain WithZero Filter
open Matrix hiding mul_inv_rev inv_inj
variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F] {n : ℕ}

theorem ad_nontrivial [Nonempty (HeightOneSpectrum S)] : Nontrivial (Adele R S F) := by
  let w := Classical.arbitrary (HeightOneSpectrum S)
  let ev : Adele R S F →+* w.adicCompletion F := placeInf w
  exact ⟨⟨0,1,fun h => zero_ne_one ((map_zero ev).symm.trans ((congrArg ev h).trans (map_one ev)))⟩⟩

theorem mask_cut [Infinite (HeightOneSpectrum R)] [Nonempty (HeightOneSpectrum S)]
    (T : Finset (HeightOneSpectrum R)) : Cut (integers R S F) (mask R S F T) := by
  classical
  letI := ad_nontrivial (R:=R) (S:=S) (F:=F)
  let e := mask R S F T
  have one (x : Adele R S F) (hx : e*x = x) (p : HeightOneSpectrum R) (hp : p ∉ T) :
      placeFin p x = 0 := by
    have eq := congrArg (placeFin p) hx
    rw [map_mul,show placeFin p e = 0 from mask_out hp,zero_mul] at eq
    exact eq.symm
  constructor
  · let w := Classical.arbitrary (HeightOneSpectrum S)
    intro h
    exact one_ne_zero ((mask_inf T w (F := F)).symm.trans ((congrArg (placeInf w) h).trans (map_zero _)))
  · apply adeq
    · intro v
      by_cases h : v ∈ T
      · rw [map_mul,mask_in h,one_mul]
      rw [map_mul,mask_out h,zero_mul]
    intro w;rw [map_mul,mask_inf,one_mul]
  · rw [mem_integers]
    refine ⟨fun v => ?_,fun w => by rw [mask_inf,map_one]⟩
    by_cases h : v ∈ T
    · rw [mask_in h,map_one]
    rw [mask_out h,map_zero];exact zero_le
  · intro b
    obtain ⟨v,hv⟩ := T.exists_notMem
    obtain ⟨a,ha⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective F v
      (exp (WithZero.log (Valued.v (placeFin v b.val))+1))
    refine ⟨pick S v a,?_,fun h => ?_⟩
    · rw [mul_comm,pick_mul,mask_out hv,mul_zero,map_zero]
    have e' := ((tube_places _ _).mp h).1 v
    rw [pick_here,ha,← le_log_iff_exp_le (Valued.v.ne_zero_iff.mpr
      (((ad_unit_test _).mp b.isUnit).1 v))] at e'
    omega
  choose x hx using fun p : HeightOneSpectrum R =>
    HeightOneSpectrum.valuedAdicCompletion_surjective F p (if p ∈ T then exp (-1) else 1)
  choose y hy using fun p : HeightOneSpectrum S =>
    HeightOneSpectrum.valuedAdicCompletion_surjective F p (exp (-1))
  have cf : ∀ᶠ p in cofinite, Valued.v (x p) = 1 := by
    filter_upwards [T.finite_toSet.compl_mem_cofinite] with p hp
    rw [hx,ite_eq_right (show p ∉ T from hp)]
  obtain ⟨a,ha,ha'⟩ := make_unit x y
    (fun p => Valued.v.ne_zero_iff.mp (by rw [hx];split <;> simp [exp_ne_zero]))
    (fun p => Valued.v.ne_zero_iff.mp (by rw [hy];exact exp_ne_zero)) cf
  have h₁ : exp (-1 : ℤ) < 1 := exp_lt_one_iff.mpr (by decide)
  have h₂ (p) : Valued.v (placeFin p a.val) = if p ∈ T then exp (-1) else 1 :=
    (congrArg Valued.v (ha p)).trans (hx p)
  have h₃ (p) : Valued.v (placeInf p a.val) = exp (-1) := (congrArg Valued.v (ha' p)).trans (hy p)
  refine ⟨a,(mem_integers _).mpr ⟨fun p => by rw [h₂];split <;> first | exact h₁.le | exact le_rfl,
    fun p => (h₃ p).le.trans h₁.le⟩,fun t ht hte => ?_⟩
  have h₄ (v) : Valued.v (placeFin v (1+t)) = 1 := by
    rw [map_add,map_one]
    apply Valued.v.map_one_add_of_lt
    by_cases hv : v ∈ T
    · exact lt_of_le_of_lt ((tube_places _ _ |>.mp ht).1 v) (by rw [h₂,ite_eq_left hv];exact h₁)
    rw [one t hte _ hv,map_zero];exact zero_lt_one
  have h₅ (v) : Valued.v (placeInf v (1+t)) = 1 := by
    rw [map_add,map_one]
    apply Valued.v.map_one_add_of_lt
    exact lt_of_le_of_lt ((tube_places _ _ |>.mp ht).2 v) (by rw [h₃];exact h₁)
  have unit : IsUnit (1+t) := (ad_unit_test _).mpr
    ⟨fun v => Valued.v.ne_zero_iff.mp ((h₄ v).trans_ne one_ne_zero),
     fun w => Valued.v.ne_zero_iff.mp ((h₅ w).trans_ne one_ne_zero), Eventually.of_forall h₄⟩
  refine ⟨unit,unit.ne_zero,fun u hu => ?_⟩
  have aux {K : Type} [Field K] (p : Adele R S F →+* K) (v : Valuation K ℤᵐ⁰)
      (hh : v (p (1+t)) = 1) : v (p u.inv) ≤ 1 := by
    have eq := congrArg (fun x => v (p x)) u.val_inv
    simp only [map_mul,map_one,hu,hh,one_mul] at eq
    exact eq.le
  exact (mem_integers _).mpr ⟨fun p => aux _ _ (h₄ p),fun p => aux _ _ (h₅ p)⟩

def atF (v : HeightOneSpectrum R) : Gr (Adele R S F) n →* Gr (v.adicCompletion F) n :=
  GeneralLinearGroup.map (placeFin v)
def atI (v : HeightOneSpectrum S) : Gr (Adele R S F) n →* Gr (v.adicCompletion F) n :=
  GeneralLinearGroup.map (placeInf v)

theorem gl_entry {A : Type} [CommRing A] {n : ℕ} {x y : Gr A n} (i j : Fin n) (he : x = y) : x.val i j = y.val i j := by rw [he]

theorem eq_local {g h : Gr (Adele R S F) n} (hf : ∀ p, atF p g = atF p h)
    (hi : ∀ w, atI w g = atI w h) : g = h := by
  apply Units.ext
  apply Matrix.ext;intro i j
  exact adeq (fun p => gl_entry i j (hf p))
    (fun p => gl_entry i j (hi p))

def away (T : Finset (HeightOneSpectrum R)) (g : Gr (Adele R S F) n) :=
  (∀ p ∈ T, atF p g = 1) ∧ (∀ w, atI w g = 1)

theorem away_iff (T : Finset (HeightOneSpectrum R)) (g : Gr (Adele R S F) n) :
    Part (mask R S F T) 0 g ↔ away T g := by
  constructor
  · intro h
    constructor
    · intro v hv
      apply Units.ext
      apply Matrix.ext;intro i j
      have e := congrArg (placeFin v) (h i (Nat.zero_le _) j)
      simp only [map_mul,mask_in hv,one_mul,gl_map_identity] at e
      exact e
    intro w
    apply Units.ext
    apply Matrix.ext;intro i j
    have e := congrArg (placeInf w) (h i (Nat.zero_le _) j)
    simp only [map_mul,mask_inf,one_mul,gl_map_identity] at e
    exact e
  intro h i _ j
  apply adeq
  · intro p
    by_cases hp : p ∈ T
    · have e : placeFin p (g.val i j) = (1 : MatA (p.adicCompletion F) n) i j :=
        gl_entry i j (h.1 _ hp)
      simp only [map_mul,e,gl_map_identity]
    rw [map_mul,map_mul,mask_out hp,zero_mul,zero_mul]
  intro w
  have e : placeInf w (g.val i j) = (1 : MatA (w.adicCompletion F) n) i j :=
    gl_entry i j (h.2 _)
  simp only [map_mul,e,gl_map_identity]

end
end GlobalGL

namespace GlobalGL
noncomputable section
open AdelicHN IsDedekindDomain WithZero Filter
open Matrix hiding mul_inv_rev inv_inj
variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F] {n : ℕ}

variable {v : HeightOneSpectrum R}
def inset (S : Type) [CommRing S] [IsDedekindDomain S] [Algebra S F] [IsFractionRing S F]
    (v : HeightOneSpectrum R) (x : MatA (v.adicCompletion F) n) : MatA (Adele R S F) n :=
  1 + (x-1).map (pick S v)

theorem inset_here (x : MatA (v.adicCompletion F) n) :
    (placeFin v).mapMatrix (inset S v x) = x := by
  apply Matrix.ext;intro i j
  change placeFin v ((inset S v x) i j) = _
  simp only [inset,Matrix.add_apply,Matrix.map_apply,map_add,pick_here,Matrix.sub_apply,
    gl_map_identity,add_sub_cancel]

theorem inset_away (x : MatA (v.adicCompletion F) n) (p : HeightOneSpectrum R) (hp : p ≠ v) :
    (placeFin p).mapMatrix (inset S v x) = 1 := by
  apply Matrix.ext;intro i j
  change placeFin p ((inset S v x) i j) = _
  simp only [inset,Matrix.add_apply,Matrix.map_apply,map_add,pick_else _ _ _ hp,gl_map_identity,add_zero]

theorem inset_inf (x : MatA (v.adicCompletion F) n) (w : HeightOneSpectrum S) :
    (placeInf w).mapMatrix (inset S v x) = 1 := by
  apply Matrix.ext;intro i j
  change placeInf w ((inset S v x) i j) = _
  simp only [inset,Matrix.add_apply,Matrix.map_apply,map_add,pick_inf,gl_map_identity,add_zero]

theorem inset_mul (x y : MatA (v.adicCompletion F) n) :
    inset S v (x*y) = inset S v x * inset S v y := by
  have hf (p : HeightOneSpectrum R) : (placeFin p).mapMatrix (inset S v (x*y)) =
      (placeFin p).mapMatrix (inset S v x * inset S v y) := by
    rw [map_mul]
    by_cases hp : p = v
    · subst p;rw [inset_here,inset_here,inset_here]
    rw [inset_away _ p hp,inset_away _ p hp,inset_away _ p hp,Matrix.one_mul]
  have hi (w : HeightOneSpectrum S) : (placeInf w).mapMatrix (inset S v (x*y)) =
      (placeInf w).mapMatrix (inset S v x * inset S v y) := by
    rw [map_mul,inset_inf,inset_inf,inset_inf,Matrix.one_mul]
  exact Matrix.ext fun i j => adeq (fun p => congrArg (fun m => m i j) (hf p))
    (fun w => congrArg (fun m => m i j) (hi w))

def insertAt (S : Type) [CommRing S] [IsDedekindDomain S] [Algebra S F] [IsFractionRing S F]
    (v : HeightOneSpectrum R) : Gr (v.adicCompletion F) n →* Gr (Adele R S F) n :=
  Units.map (show MatA (v.adicCompletion F) n →* MatA (Adele R S F) n from
    ⟨⟨inset S v,by apply Matrix.ext;intro i j;simp [inset]⟩,inset_mul⟩)

theorem at_self (x : Gr (v.adicCompletion F) n) :
    atF v (insertAt S v x) = x := Units.ext (inset_here _)

theorem at_away (x : Gr (v.adicCompletion F) n) (p) (hp : p ≠ v) :
    atF p (insertAt S v x) = 1 := Units.ext (inset_away _ _ hp)

theorem at_inf (x : Gr (v.adicCompletion F) n) (w) :
    atI w (insertAt S v x) = 1 := Units.ext (inset_inf _ _)

theorem pure_comm {u : Gr (Adele R S F) n} (hu : atF v u = 1) (x : Gr (v.adicCompletion F) n) :
    u * insertAt S v x = insertAt S v x * u := by
  apply eq_local
  · intro p
    rw [map_mul,map_mul]
    by_cases hp : p = v
    · subst p;rw [hu,one_mul,mul_one]
    rw [at_away _ _ hp,mul_one,one_mul]
  intro w;rw [map_mul,map_mul,at_inf,mul_one,one_mul]

theorem ins_upper (x : Gr (v.adicCompletion F) n) (hx : Upper x) :
    insertAt S v x ∈ UC (Adele R S F) n 0 := by
  refine ⟨⟨fun i => ?_,fun i j hij => ?_⟩,fun j hj => (Nat.not_lt_zero _ hj).elim⟩
  · change inset S v x.val i i = 1
    simp [inset,hx.1]
  change inset S v x.val i j = 0
  simp [inset,hx.2 i j hij,one_apply_ne hij.ne']

open LanglandsAutomorphic.GodementJacquetCS.Whittaker

theorem ins_phase (ψ : AddChar (Adele R S F) ℂ) (x : Gr (v.adicCompletion F) n) :
    phase ψ (insertAt S v x) = ψ (pick S v (simpleSum x)) := by
  have e : simpleSum x = ∑ i : Fin (n-1), x.val (lo i) (hi i) := by
    unfold simpleSum
    symm
    apply Fintype.sum_of_injective lo (fun i j e => by have hh := congrArg Fin.val e;exact Fin.ext hh)
    · intro i h
      exact Finset.sum_eq_zero fun j _ => ite_eq_right (fun e => h ⟨⟨i.val,by omega⟩,rfl⟩)
    intro i
    rw [Finset.sum_eq_single_of_mem (hi i) (Finset.mem_univ _),ite_eq_left (show (lo i).val+1 = (hi i).val from rfl)]
    exact fun j _ h => ite_eq_right fun he => h (Fin.ext he.symm)
  rw [e,map_sum,sum_char]
  apply Finset.prod_congr rfl
  intro i _
  change ψ (inset S v x.val (lo i) (hi i)) = _
  have h : lo i ≠ hi i := fun e => (Nat.lt_succ_self i.val).ne (congrArg Fin.val e)
  simp [inset,one_apply_ne h]

theorem local_spherical {u : Gr (Adele R S F) n} (hu : atF v u = 1) {d : (Adele R S F)ˣ}
    {ψ : AddChar (Adele R S F) ℂ} (h : Rational (AdelicHN.diag R S) ψ d (integers R S F))
    (L : Lattice (integers R S F) (AdelicHN.diag R S)) (M : UMean (Adele R S F) n 0)
    {f : Gr (Adele R S F) n → ℂ}
    (hf : ∀ a ∈ compact (v.adicCompletionIntegers F).toSubring n, right (insertAt S v a) f = f) :
    Spherical (v.adicCompletionIntegers F).toSubring (fun x => ψ (pick S v x))
      (fun x => coeff M ψ f (u*insertAt S v x)) := by
  constructor
  · intro x a ha
    rw [map_mul,← mul_assoc,← coeff_right M ψ,hf _ ha]
  intro x y hx
  rw [map_mul,← mul_assoc,pure_comm hu,mul_assoc,coeff_left M h L _ _ (ins_upper _ hx),ins_phase]

end
end GlobalGL

namespace GlobalGL
noncomputable section
open AdelicHN IsDedekindDomain WithZero Filter
open Matrix hiding mul_inv_rev inv_inj
variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F] {n : ℕ}

open LanglandsAutomorphic.GodementJacquetCS.Whittaker

theorem residue_data {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) (O : Subring K)
    (hO : ∀ x, x ∈ O ↔ v x ≤ 1) {π : K} (hπ : v π = exp (-1))
    (hf : ∃ (T : Type) (_ : Finite T) (p : O → T), ∀ x y, p x = p y → π⁻¹*(x.val-y.val) ∈ O) :
    discrete O π ∧ ∃ (q : ℕ) (lift : Fin q → K), q ≠ 0 ∧ Residues O π lift := by
  classical
  have nz := v.ne_zero_iff.mp (hπ.trans_ne exp_ne_zero)
  have hval : v π⁻¹ = exp 1 := by rw [map_inv₀,hπ,WithZero.exp_neg,inv_inv]
  constructor
  · intro x hx
    let m := WithZero.log (v x)
    let a := x*π^m
    have ha : v a = 1 := by
      rw [show a = x*π^m from rfl,map_mul,map_zpow₀,hπ,← WithZero.exp_zsmul,zsmul_eq_mul,Int.cast_id,
        mul_neg_one,WithZero.exp_neg,show exp m = v x from exp_log (v.ne_zero_iff.mpr hx),
        mul_inv_cancel₀ (v.ne_zero_iff.mpr hx)]
    exact ⟨-m,a,by unfold a;rw [mul_assoc,← zpow_add₀ nz,add_neg_cancel,zpow_zero,mul_one],
      (hO a).mpr ha.le,(hO a⁻¹).mpr (by rw [map_inv₀,ha,inv_one])⟩
  let e : Setoid O := ⟨fun x y => π⁻¹*(x.val-y.val) ∈ O,⟨fun x => by simp,
    fun {x y} h => by rw [← neg_sub x.val,mul_neg];exact O.neg_mem h,
    fun {x y z} h h' => by
      have hh := O.add_mem h h'
      rwa [← mul_add,sub_add_sub_cancel] at hh⟩⟩
  let X := Quotient e
  obtain ⟨T,hT,p,hp⟩ := hf
  have fin : Finite X := by
    apply Finite.of_injective (fun x : X => p x.out)
    intro x y h
    exact (Quotient.out_eq x).symm.trans ((Quotient.sound (s := e) (hp _ _ h)).trans (Quotient.out_eq y))
  let _ := Fintype.ofFinite X
  let _ : Nonempty X := ⟨Quotient.mk e 0⟩
  let E := (Fintype.equivFin X).symm
  refine ⟨_,fun i => (E i).out.val,Fintype.card_ne_zero,
    ⟨(hO _).mpr (by rw [hπ,exp_le_one_iff];decide),fun h => ?_,?_,
     fun i => (E i).out.property,?_,?_⟩⟩
  · have hh := (hO _).mp h
    rw [hval,exp_le_one_iff] at hh;omega
  · intro x hx hn
    have hn' : ¬v (π⁻¹*x) ≤ 1 := mt (hO _).mpr hn
    have hx' : x ≠ 0 := by intro h;apply hn;rw [h,mul_zero];exact O.zero_mem
    have hh := (hO _).mp hx
    have e' := exp_log (v.ne_zero_iff.mpr hx')
    rw [map_mul,hval,← e',← exp_add,exp_le_one_iff] at hn'
    rw [← e',exp_le_one_iff] at hh
    rw [hO,map_inv₀,← e',← WithZero.exp_neg,exp_le_one_iff]
    omega
  · intro x hx
    let a := Quotient.mk e (⟨x,hx⟩ : O)
    refine ⟨E.symm a,?_⟩
    exact Quotient.exact (show a = Quotient.mk e (E (E.symm a)).out by rw [Quotient.out_eq,E.apply_symm_apply])
  intro i j hij
  exact E.injective ((Quotient.out_eq (E i)).symm.trans
    ((Quotient.sound (s := e) hij).trans (Quotient.out_eq (E j))))

theorem local_data (L : Lattice (integers R S F) (AdelicHN.diag R S)) (v : HeightOneSpectrum R) :
    ∃ (π : v.adicCompletion F) (q : ℕ) (lift : Fin q → v.adicCompletion F), π ≠ 0 ∧ q ≠ 0 ∧
      discrete (v.adicCompletionIntegers F).toSubring π ∧ Residues (v.adicCompletionIntegers F).toSubring π lift := by
  obtain ⟨π,hπ⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective F v (exp (-1))
  have hi (x : v.adicCompletionIntegers F) : pick S v x.val ∈ integers R S F := by
    apply (mem_integers _).mpr
    refine ⟨fun p => ?_,fun w => by rw [pick_inf,map_zero];exact zero_le⟩
    by_cases e : p = v
    · subst p;rw [pick_here];exact x.property
    rw [pick_else _ _ _ e,map_zero];exact zero_le
  obtain ⟨T,hT,c,hc⟩ := L.coding (pick S v π⁻¹)
  have h (x y : v.adicCompletionIntegers F) (he : c (pick S v x.val) = c (pick S v y.val)) :
      π⁻¹*(x.val-y.val) ∈ v.adicCompletionIntegers F := by
    have t := ((mem_integers _).mp (hc _ _ (hi x) (hi y) he)).1 v
    rw [map_mul,map_sub,pick_here,pick_here,pick_here] at t
    exact t
  obtain ⟨hd,q,lift,hq,hr⟩ := residue_data Valued.v (v.adicCompletionIntegers F).toSubring
    (fun _ => Iff.rfl) hπ ⟨T,hT,fun x => c (pick S v x.val),h⟩
  exact ⟨π,q,lift,Valued.v.ne_zero_iff.mp (hπ.trans_ne exp_ne_zero),hq,hd,hr⟩

end
end GlobalGL

namespace GlobalGL
noncomputable section
open AdelicHN IsDedekindDomain WithZero Filter
open Matrix hiding mul_inv_rev inv_inj
variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F] {n : ℕ}

open LanglandsAutomorphic.GodementJacquetCS.Whittaker
variable {v : HeightOneSpectrum R} {ψ : AddChar (Adele R S F) ℂ} {d B : (Adele R S F)ˣ}
    {f g : Gr (Adele R S F) n → ℂ} {y z : Gr (Adele R S F) n}
    {M : UMean (Adele R S F) n 0}


def compactAt (v : HeightOneSpectrum R) (g : Gr (Adele R S F) n) :=
  atF v g ∈ compact (v.adicCompletionIntegers F).toSubring n

theorem cof_compact (g : Gr (Adele R S F) n) : ∀ᶠ v in cofinite, compactAt v g := by
  filter_upwards [cofiniteMatrix (F := F) (R := R) (g.val.map Prod.fst),
    cofiniteMatrix (F := F) (R := R) (g.inv.map Prod.fst)] with v h h'
  exact ⟨h,h'⟩

theorem exact_level {g : Gr (Adele R S F) n} (T : Finset (HeightOneSpectrum R))
    (hg : away T g) (h : ∀ v, compactAt v g) (hd : ∀ v ∉ T, Valued.v (placeFin v d.val) = 1) :
    g ∈ level (integers R S F) n d := by
  have aux (u : Gr (Adele R S F) n) (h : ∀ v, compactAt v u) (a : away T u) :
      clean (integers R S F) u.val := by
    intro i j
    refine (mem_integers _).mpr ⟨fun v => (h v).1 i j,fun w => ?_⟩
    have he : placeInf w (u.val i j) = (1 : MatA (w.adicCompletion F) n) i j :=
      gl_entry i j (a.2 w)
    rw [he];exact clean_one (w.adicCompletionIntegers F).toSubring i j
  have k := aux g h hg
  refine ⟨(mem_compact _ _).mpr ⟨k,aux g⁻¹ ?_ ?_⟩,fun i j => (tube_places _ _).mpr ⟨fun v => ?_,fun w => ?_⟩⟩
  · intro v;unfold compactAt;rw [map_inv];exact (compact _ _).inv_mem (h v)
  · exact ⟨fun v hv => by rw [map_inv,hg.1 _ hv,inv_one],fun w => by rw [map_inv,hg.2,inv_one]⟩
  · by_cases hv : v ∈ T
    · have e : placeFin v (g.val i j) = (1 : MatA (v.adicCompletion F) n) i j :=
        gl_entry i j (hg.1 _ hv)
      simp only [Matrix.sub_apply,map_sub,e,gl_map_identity,sub_self,map_zero]
      exact zero_le
    rw [hd _ hv]
    exact ((mem_integers _).mp ((integers R S F).sub_mem (k i j) (clean_one (integers R S F) i j))).1 v
  have e : placeInf w (g.val i j) = (1 : MatA (w.adicCompletion F) n) i j :=
    gl_entry i j (hg.2 w)
  simp only [Matrix.sub_apply,map_sub,e,gl_map_identity,sub_self,map_zero]
  exact zero_le

theorem remove_local (hu : atF v y = 1) (hz : compactAt v z)
    (hfix : ∀ a ∈ compact (v.adicCompletionIntegers F).toSubring n, right (insertAt S v a) f = f)
    (M : UMean (Adele R S F) n 0) (ψ : AddChar (Adele R S F) ℂ) :
    ∃ w : Gr (Adele R S F) n, atF v w = 1 ∧ ∀ x,
      coeff M ψ (right z f) (y*insertAt S v x) = coeff M ψ f (w*insertAt S v x) := by
  let a := atF v z
  let b := z*(insertAt S v a)⁻¹
  have hb : atF v b = 1 := by unfold b;rw [map_mul,map_inv,at_self,mul_inv_cancel]
  refine ⟨y*b,by rw [map_mul,hu,hb,one_mul],fun x => ?_⟩
  have eq : y*insertAt S v x*z = y*b*insertAt S v x*insertAt S v a := by
    rw [mul_assoc y b, pure_comm hb]
    unfold b;group
  rw [coeff_right M ψ,eq,← coeff_right M ψ (insertAt S v a),hfix _ hz]

theorem compare_at (hn : 1 ≤ n) (L : Lattice (integers R S F) (AdelicHN.diag R S))
    (M : UMean (Adele R S F) n 0)
    (h : Rational (AdelicHN.diag R S) ψ d (integers R S F))
    (hb : ∀ x, Annihilates (integers R S F) ψ x → x ∈ Tube (integers R S F) B)
    (hd : Valued.v (placeFin v d.val) = 1) (hB : Valued.v (placeFin v B.val) = 1)
    (hf : f ≠ 0) (hc : Local.Common (v.adicCompletionIntegers F).toSubring (insertAt S v) f g)
    (hy : compactAt v y) (hz : compactAt v z)
    (u : Gr (Adele R S F) n) (hu : atF v u = 1) (x : Gr (v.adicCompletion F) n) :
    coeff M ψ (right z g) 1 * coeff M ψ (right y f) (u*insertAt S v x) =
    coeff M ψ (right z g) (insertAt S v x) * coeff M ψ (right y f) u ∧
    coeff M ψ (right y f) 1 * coeff M ψ (right z g) (u*insertAt S v x) =
    coeff M ψ (right y f) (insertAt S v x) * coeff M ψ (right z g) u := by
  obtain ⟨π,q,l,hπ,hq,D,H⟩ := local_data L v
  obtain ⟨ht,hd'⟩ := good_sat v h hb hd hB H.nonunit
  obtain ⟨a,ha,hs⟩ := Local.eigen hc hn hf hπ H M ψ
  obtain ⟨Q,hQ⟩ := IsAlgClosed.exists_pow_nat_eq (q : ℂ) (show (0:ℕ) < 2 by decide)
  have hQ' : Q ≠ 0 := by intro eq;rw [eq,zero_pow (by decide)] at hQ;exact Nat.cast_ne_zero.mpr hq hQ.symm
  have aux (p p' : Gr (Adele R S F) n → ℂ) (hp : p = f ∨ p = g) (hp' : p' = f ∨ p' = g)
      (b c : Gr (Adele R S F) n) (hb' : compactAt v b) (hc' : compactAt v c) :
      coeff M ψ (right c p') 1 * coeff M ψ (right b p) (u*insertAt S v x) =
      coeff M ψ (right c p') (insertAt S v x) * coeff M ψ (right b p) u := by
    have fixed {s} (he : s = f ∨ s = g) (m) (hm : m ∈ compact (v.adicCompletionIntegers F).toSubring n) :
        right (insertAt S v m) s = s := by
      rcases he with rfl|rfl
      · exact (hc.1 _ hm).1
      exact (hc.1 _ hm).2
    obtain ⟨w,hw,h₁⟩ := remove_local hu hb' (fixed hp) M ψ
    obtain ⟨w',hw',h₂⟩ := remove_local (map_one (atF (S := S) (F := F) (n := n) v)) hc' (fixed hp') M ψ
    have eq := Local.proportional (by omega) hπ H D ht hd' hQ hQ'
      ha (local_spherical hw h L M (fixed hp)) (local_spherical hw' h L M (fixed hp'))
      (hs w p hp) (hs w' p' hp') 1 x
    rw [mul_comm _ (coeff M ψ (right b p) u)]
    rw [← h₂ 1,← h₁ x,← h₁ 1,← h₂ x] at eq
    simpa only [map_one,mul_one,one_mul] using eq
  exact ⟨aux f g (.inl rfl) (.inr rfl) y z hy hz,aux g f (.inr rfl) (.inl rfl) z y hz hy⟩

end
end GlobalGL

namespace GlobalGL
noncomputable section
open AdelicHN IsDedekindDomain WithZero Filter
open Matrix hiding mul_inv_rev inv_inj
variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F] {n : ℕ}

open LanglandsAutomorphic.GodementJacquetCS.Whittaker
variable {v : HeightOneSpectrum R} {ψ : AddChar (Adele R S F) ℂ} {d B : (Adele R S F)ˣ}
    {f g : Gr (Adele R S F) n → ℂ} {y z : Gr (Adele R S F) n}
    {M : UMean (Adele R S F) n 0}


theorem finite_transfer (T : Finset (HeightOneSpectrum R)) (W V : Gr (Adele R S F) n → ℂ)
    (hw : W 1 ≠ 0) (hv : V 1 ≠ 0)
    (base : ∀ a, away T a → (∀ p, compactAt p a) → W a = W 1 ∧ V a = V 1)
    (push : ∀ v ∉ T, ∀ u, atF v u = 1 → ∀ x,
       V 1 * W (u*insertAt S v x) = V (insertAt S v x) * W u ∧
       W 1 * V (u*insertAt S v x) = W (insertAt S v x) * V u) :
    ∀ a, away T a → V 1*W a = W 1*V a := by
  classical
  have step (s : Finset (HeightOneSpectrum R)) (a) (ha : away T a)
      (hs : ∀ p ∉ s, compactAt p a) : V 1*W a = W 1*V a := by
    induction s using Finset.induction_on generalizing a with
    | empty =>
      obtain ⟨h1,h2⟩ := base a ha (fun p => hs p (Finset.notMem_empty _))
      rw [h1,h2,mul_comm]
    | @insert v s hvs ih =>
      by_cases h : v ∈ T
      · apply ih _ ha
        intro p hp
        by_cases e : p = v
        · subst p;unfold compactAt;rw [ha.1 _ h];exact Subgroup.one_mem _
        exact hs p (by simp [e,hp])
      let x := atF v a
      let u := a*(insertAt S v x)⁻¹
      have hu : atF v u = 1 := by unfold u;rw [map_mul,map_inv,at_self,mul_inv_cancel]
      have hu' (p) (hp : p ≠ v) : atF p u = atF p a := by
        unfold u;rw [map_mul,map_inv,at_away _ _ hp,inv_one,mul_one]
      have ht : away T u := by
        refine ⟨fun p hp => (hu' p (by rintro rfl;contradiction)).trans (ha.1 p hp),fun w => ?_⟩
        unfold u;rw [map_mul,map_inv,at_inf,ha.2,inv_one,mul_one]
      have hc (p) (hp : p ∉ s) : compactAt p u := by
        unfold compactAt
        by_cases e : p = v
        · subst p;rw [hu];exact Subgroup.one_mem _
        rw [hu' p e];exact hs p (by simp [e,hp])
      have eq := ih u ht hc
      obtain ⟨h1,h2⟩ := push v h u hu x
      have h3 := (push v h 1 (map_one _) x).1
      rw [one_mul] at h3
      rw [show u*insertAt S v x = a by unfold u;group] at h1 h2
      rw [h1,h2]
      apply mul_left_cancel₀ hv
      calc
        _ = V (insertAt S v x) * (V 1*W u) := by ring
        _ = V (insertAt S v x) * W 1 * V u := by rw [eq,mul_assoc]
        _ = _ := by rw [← h3,mul_assoc]
  intro a ha
  let h : Set.Finite {p | ¬ compactAt p a} := cof_compact a
  exact step h.toFinset a ha fun p hp => by simpa using hp

def Good (f g : Gr (Adele R S F) n → ℂ) :=
  ∀ᶠ (v : HeightOneSpectrum R) in cofinite, Local.Common (v.adicCompletionIntegers F).toSubring (insertAt S v) f g

theorem almost_equal (hn : 1 ≤ n) (L : Lattice (integers R S F) (AdelicHN.diag R S))
    (M : UMean (Adele R S F) n 0)
    (h : Rational (AdelicHN.diag R S) ψ d (integers R S F)) (hne : ψ ≠ 0)
    (hf : f ≠ 0) (hc : Good f g)
    (hy : Fixed (integers R S F) (right y f)) (hz : Fixed (integers R S F) (right z g))
    (hy' : coeff M ψ (right y f) 1 ≠ 0) (hz' : coeff M ψ (right z g) 1 ≠ 0) :
    ∃ T : Finset (HeightOneSpectrum R), ∀ u, Part (mask R S F T) 0 u →
      coeff M ψ (right z g) 1 * coeff M ψ (right y f) u =
      coeff M ψ (right y f) 1 * coeff M ψ (right z g) u := by
  classical
  obtain ⟨a,ha⟩ := hy
  obtain ⟨b,hb⟩ := hz
  obtain ⟨B,hB⟩ := annihilator_bound L h hne
  let cond := fun v : HeightOneSpectrum R => Valued.v (placeFin v a.val) = 1 ∧ Valued.v (placeFin v b.val) = 1 ∧
    Valued.v (placeFin v d.val) = 1 ∧ Valued.v (placeFin v B.val) = 1 ∧
    Local.Common (v.adicCompletionIntegers F).toSubring (insertAt S v) f g ∧ compactAt v y ∧ compactAt v z
  have ev : ∀ᶠ v in cofinite, cond v := by
    exact ((ad_unit_test _).mp a.isUnit).2.2.and (((ad_unit_test _).mp b.isUnit).2.2.and
      (((ad_unit_test _).mp d.isUnit).2.2.and (((ad_unit_test _).mp B.isUnit).2.2.and
        (hc.and ((cof_compact y).and (cof_compact z))))))
  let T := (show Set.Finite {v | ¬cond v} from ev).toFinset
  have ok (v) (h : v ∉ T) : cond v := by simpa [T] using h
  refine ⟨T,fun u hu => finite_transfer T _ _ hy' hz' ?_ ?_ _ ((away_iff T _).mp hu)⟩
  · intro x hx hh
    have e₁ := exact_level T hx hh (d := a) (fun v h => (ok v h).1)
    have e₂ := exact_level T hx hh (d := b) (fun v h => (ok v h).2.1)
    have e (p : Gr (Adele R S F) n → ℂ) (hp : right x p = p) : coeff M ψ p x = coeff M ψ p 1 :=
      by simpa only [one_mul,hp] using (coeff_right M ψ x 1 p).symm
    exact ⟨e _ (funext fun w => ha w x e₁),e _ (funext fun w => hb w x e₂)⟩
  intro v hv
  obtain ⟨_,_,h₁,h₂,h₃,h₄,h₅⟩ := ok v hv
  exact compare_at hn L M h hB h₁ h₂ hf h₃ h₄ h₅

theorem strong [Infinite F] [Infinite (HeightOneSpectrum R)] [Nonempty (HeightOneSpectrum S)]
    (k : Type) [Field k] [Fintype k] [Module k (Adele R S F)] (hn : 1 ≤ n)
    (L : Lattice (integers R S F) (AdelicHN.diag R S))
    {V U : Submodule ℂ (Gr (Adele R S F) n → ℂ)}
    (cv : ∀ a ∈ V, Cuspidal (integers R S F) (AdelicHN.diag R S) a)
    (cu : ∀ a ∈ U, Cuspidal (integers R S F) (AdelicHN.diag R S) a)
    (sv : Stable V) (su : Stable U) (iv : Simple V) (iu : Simple U)
    (cf : f ∈ V) (nf : f ≠ 0) (cg : g ∈ U) (ng : g ≠ 0) (hc : Good f g) : V = U := by
  letI := ad_nontrivial (R:=R) (S:=S) (F:=F)
  obtain ⟨ψ,h₁,⟨d,h₂⟩,hψ⟩ := L.character
  have h : Rational (AdelicHN.diag R S) ψ d (integers R S F) := by
    refine ⟨h₁,fun x hx => ?_⟩
    obtain ⟨a,ha,rfl⟩ := tub.mp hx
    exact h₂ a ha
  obtain ⟨M⟩ := tower_mean (A := Adele R S F) (n := n) (r := 0) k
  have witness (a : Gr (Adele R S F) n → ℂ) (ca : Cuspidal (integers R S F) (AdelicHN.diag R S) a)
      (na : a ≠ 0) : ∃ y, coeff M ψ (right y a) 1 ≠ 0 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp na
    obtain ⟨u,_,hu⟩ := detection k hn L ca h hψ M x hx
    exact ⟨u*x,by rw [coeff_right M ψ,one_mul];exact hu⟩
  obtain ⟨y,hy⟩ := witness f (cv _ cf) nf
  obtain ⟨z,hz⟩ := witness g (cu _ cg) ng
  obtain ⟨T,ht⟩ := almost_equal hn L M h hψ nf hc ((cv _ cf).smooth.translate L y)
    ((cu _ cg).smooth.translate L z) hy hz
  have he := mask_cut (F := F) (S := S) T
  exact coincidence sv su iv iu (fun r => {x | Part (mask R S F T) r x}) (n-1)
    (fun _ hr _ ha _ hb => rowTest_exists k L he h hψ M (cv _ ha).smooth (cu _ hb).smooth hr)
    (fun _ ha _ hb heq => part_detect k hn L he h hψ (M := M) (cv _ ha) (cu _ hb) heq)
    _ _ (sv _ _ cf) (su _ _ cg) hy hz ht

end
end GlobalGL
