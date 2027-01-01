import Conjectures.LanglandsBridges.Assembly.AffineResidue
namespace V1Assembly
open MvPolynomial
variable {k G I : Type} [Field k] (f : I → G → k)

theorem graphPrime (g : I → G → k) (hf : PrimeModel f)
    (poly : ∀ i, ∃ P : MvPolynomial I k, ∀ x, aeval (fun j => f j x) P = g i x) :
    PrimeModel (fun i : Bool × I => if i.1 then g i.2 else f i.2) := by
  obtain ⟨J,hJ,eq⟩ := hf
  choose P hP using poly
  let l := fun i : I => (false,i)
  let a := fun i : Bool × I => if i.1 then P i.2 else X i.2
  let b := bind₁ a
  have sectionB (p : MvPolynomial I k) : b (rename l p) = p := by
    have he : b.comp (rename l) = AlgHom.id k (MvPolynomial I k) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [b,l,a]
    exact DFunLike.congr_fun he p
  refine ⟨J.comap b,Ideal.comap_isPrime _ _,?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    intro p hp
    have h : (fun i => f i x) ∈ zeroLocus k J := by rw [← eq]; exact ⟨x,rfl⟩
    have he := mem_zeroLocus_iff.mp h (b p) hp
    unfold b at he
    rw [aeval_bind₁] at he
    convert he using 2
    congr 1
    funext ⟨v,i⟩
    cases v <;> simp [a,hP]
  · intro hy
    have hv : (y ∘ l) ∈ zeroLocus k J := by
      intro p hp
      rw [← aeval_rename]
      exact mem_zeroLocus_iff.mp hy _ (show b (rename l p) ∈ J by rw [sectionB]; exact hp)
    rw [← eq] at hv
    obtain ⟨x,hx⟩ := hv
    refine ⟨x,?_⟩
    funext ⟨v,i⟩
    cases v
    · exact congrFun hx i
    · have hp : b (X (true,i) - rename l (P i)) ∈ J := by
        rw [map_sub,sectionB]
        simp [b,a]
      have he := mem_zeroLocus_iff.mp hy _ hp
      rw [map_sub,aeval_X,aeval_rename,← hx,sub_eq_zero] at he
      exact (hP i x).symm.trans he.symm
#print axioms graphPrime

theorem polynomialReciprocal [IsAlgClosed k] [Finite I] (hf : PrimeModel f)
    (D : MvPolynomial I k) (hn : ∀ x, aeval (fun i => f i x) D ≠ 0) :
    ∃ p : MvPolynomial I k, ∀ x, aeval (fun i => f i x) p * aeval (fun i => f i x) D = 1 := by
  obtain ⟨J,_,eq⟩ := hf
  let B := J ⊔ Ideal.span {D}
  have emp : zeroLocus k B = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro y hy
    have hj : y ∈ zeroLocus k J := fun p hp => hy p ((show J ≤ B from le_sup_left) hp)
    rw [← eq] at hj
    obtain ⟨x,rfl⟩ := hj
    exact hn x (hy D ((show Ideal.span {D} ≤ B from le_sup_right) (Ideal.subset_span (Set.mem_singleton D))))
  have ho : (1 : MvPolynomial I k) ∈ B.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K:=k),emp,vanishingIdeal_empty]
    exact Submodule.mem_top
  obtain ⟨n,hn⟩ := ho
  rw [one_pow] at hn
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hn
  obtain ⟨p,rfl⟩ := Ideal.mem_span_singleton.mp hb
  refine ⟨p,fun x => ?_⟩
  have hx : (fun i => f i x) ∈ zeroLocus k J := by rw [← eq]; exact ⟨x,rfl⟩
  have hz := congrArg (aeval (R:=k) fun i => f i x) he
  rw [map_add,hx _ ha,zero_add,map_one,map_mul,mul_comm] at hz
  exact hz

theorem primeInverse [IsAlgClosed k] [Group G] {m : ℕ}
    (ρ : G →* (Matrix (Fin m) (Fin m) k)ˣ)
    (hf : PrimeModel (fun i : Fin m × Fin m => fun x => (ρ x).val i.1 i.2)) :
    PrimeModel (matrixCoords ρ) := by
  let f := fun i : Fin m × Fin m => fun x => (ρ x).val i.1 i.2
  let M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) k) :=
    Matrix.of fun i j => X (i,j)
  let ev := fun x => aeval (R:=k) (fun i => f i x)
  have hM (x : G) : (ev x).toRingHom.mapMatrix M = (ρ x).val := by
    ext i j
    exact aeval_X _ _
  have hd (x : G) : ev x M.det = (ρ x).val.det :=
    ((ev x).toRingHom.map_det M).trans (congrArg Matrix.det (hM x))
  obtain ⟨p,hp⟩ := polynomialReciprocal f hf M.det (fun x =>
    (hd x).symm ▸ ((Matrix.isUnit_iff_isUnit_det _).mp (ρ x).isUnit).ne_zero)
  suffices PrimeModel (fun i : Bool × Fin m × Fin m => if i.1 then
      (fun x => f i.2 x⁻¹) else f i.2) by
    rw [show matrixCoords ρ = (fun i : Bool × Fin m × Fin m => if i.1 then
      (fun x => f i.2 x⁻¹) else f i.2) by funext ⟨v,i,j⟩; cases v <;> rfl]
    exact this
  apply graphPrime f (fun i x => f i x⁻¹) hf
  intro i
  refine ⟨p * M.adjugate i.1 i.2,fun x => ?_⟩
  have hA := (ev x).toRingHom.map_adjugate M
  rw [hM] at hA
  have inv : ((ρ x).val).adjugate = (ρ x).val.det • (ρ x⁻¹).val := by
    rw [map_inv,← Matrix.one_mul ((ρ x).val).adjugate,← (ρ x).inv_val,
      mul_assoc,Matrix.mul_adjugate,mul_smul_comm,Matrix.mul_one]
    rfl
  rw [inv] at hA
  have ht := hp x
  change ev x p * ev x M.det = 1 at ht
  rw [hd] at ht
  change ev x _ = (ρ x⁻¹).val i.1 i.2
  have he : ev x (M.adjugate i.1 i.2) = _ := congrArg (fun B => B i.1 i.2) hA
  rw [map_mul,he]
  change ev x p * ((ρ x).val.det * (ρ x⁻¹).val i.1 i.2) = _
  rw [← mul_assoc,ht,one_mul]
#print axioms primeInverse
end V1Assembly
