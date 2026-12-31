import Mathlib

lemma leviCentre {W H Δ : Type} [Group W] [Group H] [Group Δ] [Fintype Δ]
    (d : W →* Multiplicative ℤ) (φ : W) (a : W →* H) (p : H →* Δ)
    (hd : d φ = Multiplicative.ofAdd 1) (hf : (a '' (d.ker : Set W)).Finite)
    (hs : Function.Surjective (p.comp a))
    (comm : ∀ x ∈ p.ker, ∀ y ∈ p.ker, x*y=y*x) :
    a φ ^ (Fintype.card Δ * Nat.factorial (a '' (d.ker : Set W)).ncard) ∈ Subgroup.center H := by
  classical
  let Θ := a '' (d.ker : Set W)
  let : Fintype Θ := hf.fintype
  have conj (u : W) (x : Θ) : a u * x.val * (a u)⁻¹ ∈ Θ := by
    obtain ⟨w,hw,e⟩ := x.property
    refine ⟨u*w*u⁻¹,?_,by simp only [map_mul,map_inv,e]⟩
    change d w = 1 at hw
    change d _ = 1
    simp [hw]
  let r : Equiv.Perm Θ := {
    toFun := fun x => ⟨_,conj φ x⟩
    invFun := fun x => ⟨_,conj φ⁻¹ x⟩
    left_inv := by intro x;apply Subtype.ext;dsimp;rw [map_inv];group
    right_inv := by intro x;apply Subtype.ext;dsimp;rw [map_inv];group }
  have act (n : ℕ) (x : Θ) : ((r^n) x).val * a φ ^ n = a φ ^ n * x.val := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' r,Equiv.Perm.mul_apply,pow_succ' (a φ)]
      change a φ * ((r^n) x).val * (a φ)⁻¹ * (a φ * a φ ^ n) = _
      rw [mul_assoc _ (a φ)⁻¹,inv_mul_cancel_left,mul_assoc,ih,mul_assoc]
  have rp : r ^ Θ.ncard.factorial = 1 := by
    have h : r ^ Fintype.card (Equiv.Perm Θ) = 1 := pow_card_eq_one
    rwa [Fintype.card_perm,Set.fintypeCard_eq_ncard] at h
  let m := Fintype.card Δ * Θ.ncard.factorial
  let z := a φ ^ m
  have inert (x : H) (hx : x ∈ Θ) : Commute z x := by
    have e := act Θ.ncard.factorial ⟨x,hx⟩
    rw [rp] at e
    change x * _ = _ * x at e
    change Commute (a φ ^ (Fintype.card Δ * Θ.ncard.factorial)) x
    rw [Nat.mul_comm,pow_mul]
    exact (show Commute (a φ ^ Θ.ncard.factorial) x from e.symm).pow_left _
  have image (w : W) : Commute z (a w) := by
    let n := (d w).toAdd
    have hw : w*(φ^n)⁻¹ ∈ d.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,map_zpow,hd,← Int.ofAdd_mul,one_mul]
      exact mul_inv_cancel _
    have first := inert _ (show a (w*(φ^n)⁻¹) ∈ Θ from ⟨_,hw,rfl⟩)
    have second : Commute z (a φ ^ n) := ((Commute.refl (a φ)).pow_left m).zpow_right n
    simpa only [map_mul,map_inv,map_zpow,inv_mul_cancel_right] using first.mul_right second
  have zp : z ∈ p.ker := by
    change p (a φ ^ (Fintype.card Δ * Θ.ncard.factorial)) = 1
    rw [map_pow,pow_mul,pow_card_eq_one,one_pow]
  apply Subgroup.mem_center_iff.mpr
  intro x
  obtain ⟨w,h⟩ := hs (p x)
  change p (a w) = p x at h
  have t : x*(a w)⁻¹ ∈ p.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,h,mul_inv_cancel]
  have c : Commute z (x*(a w)⁻¹) := comm z zp _ t
  simpa only [inv_mul_cancel_right] using (c.mul_right (image w)).symm.eq

lemma leviRange {W H : Type} [Group W] [Group H]
    (d : W →* Multiplicative ℤ) (φ : W) (a f : W →* H) (m : ℕ) (hm : 0 < m)
    (hd : d φ = Multiplicative.ofAdd 1) (hf : (a '' (d.ker : Set W)).Finite)
    (agree : ∀ w ∈ d.ker, f w = a w) (period : f φ ^ m = 1) :
    (Set.range f).Finite ∧ (Set.range f).ncard ≤ (a '' (d.ker : Set W)).ncard * m := by
  let g : H × Fin m → H := fun t => t.1 * f φ ^ (t.2.val : ℤ)
  have fin := hf.prod (Set.finite_univ (α := Fin m))
  have sub : Set.range f ⊆ g '' ((a '' (d.ker : Set W)) ×ˢ (Set.univ : Set (Fin m))) := by
    rintro _ ⟨w,rfl⟩
    let n := (d w).toAdd
    let v := w * (φ ^ n)⁻¹
    have ker : v ∈ d.ker := by
      rw [MonoidHom.mem_ker]
      show d (w * (φ ^ n)⁻¹) = 1
      rw [map_mul,map_inv,map_zpow,hd]
      apply Multiplicative.toAdd.injective
      simp [n]
    have hp : 0 < (m:ℤ) := by omega
    have low := Int.emod_nonneg n hp.ne'
    have high := Int.emod_lt_of_pos n hp
    let r : Fin m := ⟨(n % (m:ℤ)).toNat, by omega⟩
    have e : f φ ^ (r.val:ℤ) = f φ ^ n := by
      have hr : (r.val:ℤ) = n % (m:ℤ) := Int.toNat_of_nonneg low
      rw [hr,eq_comm,← zpow_mod_orderOf, ← Int.emod_emod_of_dvd n
        (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one period)), zpow_mod_orderOf]
    refine ⟨(a v,r), ⟨⟨v,ker,rfl⟩, Set.mem_univ _⟩, ?_⟩
    change a v * f φ ^ (r.val:ℤ) = f w
    rw [e,←agree v ker]
    simp [v]
  refine ⟨(fin.image g).subset sub,?_⟩
  apply (Set.ncard_le_ncard sub (fin.image g)).trans
  apply (Set.ncard_image_le (f := g) fin).trans
  simp [Set.ncard_prod]

lemma leviTwist {W J : Type} [Group W] [Group J] (d : W →* Multiplicative ℤ)
    (ρ : W →* J) (z : J) (hz : z ∈ Subgroup.center J) :
    ∃ σ : W →* J, (∀ w, σ w = z ^ (-(d w).toAdd) * ρ w) ∧
      Subgroup.centralizer (Set.range σ) = Subgroup.centralizer (Set.range ρ) := by
  let t (w : W) := z ^ (-(d w).toAdd)
  have ht (w : W) (x : J) : x * t w = t w * x :=
    Subgroup.mem_center_iff.mp ((Subgroup.center J).zpow_mem hz _) x
  let σ : W →* J := {
    toFun := fun w => t w * ρ w
    map_one' := by simp [t]
    map_mul' := by
      intro x y
      have e : t (x*y) = t x * t y := by
        unfold t
        rw [map_mul]
        change z ^ (-((d x).toAdd + (d y).toAdd)) = _
        rw [neg_add, zpow_add]
      rw [e, map_mul, mul_assoc, mul_assoc, ← mul_assoc (ρ x), ht y (ρ x), mul_assoc] }
  refine ⟨σ, fun _ => rfl, ?_⟩
  ext x
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  have e (w : W) : σ w * x = x * σ w ↔ ρ w * x = x * ρ w := by
    change t w * ρ w * x = x * (t w * ρ w) ↔ _
    rw [mul_assoc, ← mul_assoc x, ht w x, mul_assoc, mul_right_inj]
  constructor
  · rintro h _ ⟨w,rfl⟩
    exact (e w).mp (h _ ⟨w,rfl⟩)
  rintro h _ ⟨w,rfl⟩
  exact (e w).mpr (h _ ⟨w,rfl⟩)

theorem Conjectures.LanglandsBridges.V3LeviNormDegreeMultiple : (by
  classical
  exact
    ∀ (W J H T Δ : Type) [Group W] [Group J] [Group H] [CommGroup T]
      [Group Δ] [Fintype Δ] (d : W →* Multiplicative ℤ) (φ : W) (ρ : W →* J)
      (q : J →* H) (p : H →* Δ) (c : T →* J) (α : Δ →* MulAut T),
    let a := q.comp ρ
    let Θ := a '' (d.ker : Set W)
    let m₀ := Fintype.card Δ * Nat.factorial Θ.ncard
    let m := m₀ * Fintype.card Δ
    d φ = Multiplicative.ofAdd 1 → Θ.Finite → Function.Surjective (p.comp a) →
    (∀ n : ℕ, 0 < n → ∀ x : T, ∃ y : T, y ^ n = x) →
    (q.comp c).range = p.ker →
    (∀ j t, c ((α (p (q j))) t) = j * c t * j⁻¹) →
    a φ ^ m₀ ∈ Subgroup.center H ∧
    ∃ u : T, let b := ∏ δ : Δ, (α δ) u
    (∀ δ, (α δ) b = b) ∧ c b ∈ Subgroup.center J ∧
    q (c b) ^ m = a φ ^ m ∧
    ∃ σ : W →* J,
      (∀ w, σ w = (c b) ^ (-(d w).toAdd) * ρ w) ∧
      (∀ w ∈ d.ker, σ w = ρ w) ∧ p.comp (q.comp σ) = p.comp a ∧
      Subgroup.centralizer (Set.range σ) = Subgroup.centralizer (Set.range ρ) ∧
      q (σ φ) ^ m = 1 ∧ (Set.range (q.comp σ)).Finite ∧
      (Set.range (q.comp σ)).ncard ≤ Θ.ncard * m) := by
  classical
  intro W J H T Δ _ _ _ _ _ _ d φ ρ q p c α a Θ m₀ m hd hf hs roots hr equiv
  have comm : ∀ x ∈ p.ker, ∀ y ∈ p.ker, x*y=y*x := by
    rw [←hr]
    rintro _ ⟨t,rfl⟩ _ ⟨v,rfl⟩
    rw [←map_mul,←map_mul,mul_comm]
  have cent : a φ ^ m₀ ∈ Subgroup.center H := leviCentre d φ a p hd hf hs comm
  have lift : a φ ^ m₀ ∈ (q.comp c).range := by
    rw [hr,MonoidHom.mem_ker,map_pow]
    unfold m₀
    rw [pow_mul,pow_card_eq_one,one_pow]
  obtain ⟨t,ht⟩ := lift
  change q (c t)=a φ ^ m₀ at ht
  have hm : 0 < m := by
    unfold m m₀
    exact Nat.mul_pos (Nat.mul_pos Fintype.card_pos (Nat.factorial_pos _)) Fintype.card_pos
  obtain ⟨u,hu⟩ := roots m hm t
  let b := ∏ δ : Δ, (α δ) u
  have inv (δ : Δ) : (α δ) b = b := by
    unfold b
    rw [map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft δ) _ _ (fun x => by simp [map_mul])
  have cb : c b ∈ Subgroup.center J := by
    apply Subgroup.mem_center_iff.mpr
    intro j
    have e := equiv j b
    rw [inv] at e
    exact (eq_mul_inv_iff_mul_eq.mp e).symm
  have each (δ : Δ) : q (c ((α δ) t)) = a φ ^ m₀ := by
    obtain ⟨w,rfl⟩ := hs δ
    change q (c ((α (p (q (ρ w)))) t)) = _
    rw [equiv,map_mul,map_mul,map_inv,ht,Subgroup.mem_center_iff.mp cent, mul_assoc,mul_inv_cancel,mul_one]
  have prod (S : Finset Δ) : q (c (∏ δ ∈ S, (α δ) t)) = (a φ ^ m₀)^S.card := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S hx ih =>
      rw [Finset.prod_insert hx,map_mul,map_mul,each,ih,Finset.card_insert_of_notMem hx,pow_succ']
  have norm : q (c b) ^ m = a φ ^ m := by
    rw [←map_pow,←map_pow]
    have e : b^m=∏ δ : Δ, (α δ) t := by
      unfold b
      rw [←Finset.prod_pow]
      exact Finset.prod_congr rfl (fun δ _ => by rw [←map_pow,hu])
    rw [e,prod,Finset.card_univ,←pow_mul]
  obtain ⟨σ,hσ,cen⟩ := leviTwist d ρ (c b) cb
  have agree (w : W) (hw : w ∈ d.ker) : σ w=ρ w := by
    rw [hσ,MonoidHom.mem_ker.mp hw];simp
  have keep : p.comp (q.comp σ) = p.comp a := by
    have e : (q.comp c) b ∈ p.ker := by rw [←hr];exact ⟨b,rfl⟩
    have h : p (q (c b))=1 := e
    ext w
    simp only [MonoidHom.comp_apply,hσ,map_mul,map_zpow,h,one_zpow,one_mul,a]
  have per : q (σ φ) ^ m = 1 := by
    have z : Commute (q (c b)) (q (ρ φ)) :=
      (show Commute (c b) (ρ φ) from (Subgroup.mem_center_iff.mp cb _).symm).map q
    rw [hσ,hd]
    change q (c b ^ (-1:ℤ)*ρ φ)^m=1
    rw [zpow_neg_one,map_mul,map_inv,z.inv_left.mul_pow,inv_pow,norm]
    exact inv_mul_cancel _
  exact ⟨cent,u,inv,cb,norm,σ,hσ,agree,keep,cen,per,
    leviRange d φ a (q.comp σ) m hm hd hf (fun w hw => congrArg q (agree w hw)) per⟩
