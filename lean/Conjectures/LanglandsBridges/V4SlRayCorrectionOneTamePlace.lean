import Mathlib
set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4SlRayCorrectionOneTamePlace : (by
  classical
  exact
    ∀ (Γ A X k : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
      [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
      [TotallyDisconnectedSpace A] [T2Space A] [DecidableEq X]
      [Field k] [CharZero k] [IsAlgClosed k] [TopologicalSpace k] [IsTopologicalRing k]
      (p n d : ℕ) (κ : Type) [Field κ] [Fintype κ] [CharP κ p]
      (U : Set X) (v : X) (S : Finset X) (I : X → Subgroup Γ)
      (L : X → Type) [∀ x, CommGroup (L x)] [∀ x, TopologicalSpace (L x)]
      [∀ x, IsTopologicalGroup (L x)] [∀ x, CompactSpace (L x)]
      (j : (∀ x, L x) →* A) (red : L v →* κˣ)
      (art : Γ →* A) (u : ∀ x, I x →* L x) (η : ∀ x, L x →* kˣ)
      (r : Γ →* Matrix (Fin n) (Fin n) k),
    let unit := fun (x : X) (a : L x) => Pi.mulSingle x a
    let scalar := fun (z : kˣ) => (z : k) • (1 : Matrix (Fin n) (Fin n) k)
    p.Prime → 2 ≤ n → 0 < d → (v ∈ U → U = Set.univ) →
    Continuous j → Continuous art → IsLocallyConstant red →
    (∀ a, j a = 1 → red (a v) = 1 → a = 1) →
    (∀ x, IsLocallyConstant (η x)) → (∀ x, x ∉ S → η x = 1) →
    (∀ g, (r g).det ^ d = 1) → (∀ i h, Continuous (fun g => r g i h)) →
    (∀ x ∈ U, ∀ g : I x, art g.val = j (unit x (u x g)) ∧ r g.val = scalar (η x (u x g))) →
    ∃ (χ : A →* kˣ) (ε : κˣ →* kˣ) (M : ℕ) (σ : Γ →* Matrix (Fin n) (Fin n) k),
      0 < M ∧ IsLocallyConstant χ ∧ (∀ a, χ a ^ M = 1) ∧
      (∀ a : ∀ x, L x, χ (j a) * (∏ x ∈ S, η x (a x)) = ε (red (a v))) ∧
      (∀ g, σ g = (χ (art g) : k) • r g) ∧
      (∀ i h, Continuous (fun g => σ g i h)) ∧ (∀ g, (σ g).det ^ (d*M) = 1) ∧
      (∀ x ∈ U, x ≠ v → I x ≤ σ.ker) ∧
      (v ∈ U → (∀ g : I v, σ g.val = scalar (ε (red (u v g)))) ∧
        (∀ g : I v, red (u v g) = 1 → σ g.val = 1) ∧
        (∀ g : I v, σ g.val ^ (Fintype.card κ - 1) = 1) ∧
        (Set.range (fun g : I v => σ g.val)).Finite ∧
        (Set.range (fun g : I v => σ g.val)).ncard ∣ Fintype.card κ - 1) ∧
      (∀ g h, r g = r h → art g = art h → σ g = σ h) ∧
      (∀ T : Submodule k (Fin n → k),
        Iff (∀ g x, x ∈ T → (σ g).mulVec x ∈ T) (∀ g x, x ∈ T → (r g).mulVec x ∈ T))) := by
  classical
  intro Γ A X k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p n d κ _ _ _ U v S I L _ _ _ _ j red art u η r unit scalar
  intro hp hn hd hu cj ca cr hj hη hηS det cont loc
  have ext : ∀ (M N : Type) [CommGroup M] [CommGroup N] (f : M →* N), Function.Injective f → ∀ g : M →* kˣ,
      ∃ h : N →* kˣ, ∀ m, h (f m) = g m := by
    intro M N _ _ f hf g
    letI r1 : RootableBy kˣ ℕ := rootableByOfPowLeftSurj _ _ fun {n} hn x => by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : k) (Nat.pos_of_ne_zero hn)
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [zero_pow hn] at hz
        exact x.ne_zero hz.symm
      exact ⟨Units.mk0 z hz0, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz)⟩
    letI r2 : RootableBy kˣ ℤ := Group.rootableByIntOfRootableByNat _
    letI r3 : DivisibleBy (Additive kˣ) ℤ :=
      { div := fun a n => Additive.ofMul (RootableBy.root a.toMul n)
        div_zero := fun a => congrArg Additive.ofMul (RootableBy.root_zero a.toMul)
        div_cancel := fun a hn => congrArg Additive.ofMul (RootableBy.root_cancel a.toMul hn) }
    obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive kˣ)).extension_property_addMonoidHom
      (MonoidHom.toAdditive f) hf (MonoidHom.toAdditive g)
    exact ⟨MonoidHom.toAdditive.symm h, fun m => DFunLike.congr_fun hh (Additive.ofMul m)⟩
  let P := ∀ x, L x
  let H : P →* kˣ := {
    toFun := fun a => ∏ x ∈ S, η x (a x)
    map_one' := Finset.prod_eq_one fun x _ => map_one (η x)
    map_mul' := by intro a b; rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun x _ => map_mul (η x) (a x) (b x) }
  have lc : IsLocallyConstant H := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro a
    refine ⟨⋂ x ∈ S, {b : P | η x (b x) = η x (a x)},?_,?_,?_⟩
    · exact S.finite_toSet.isOpen_biInter fun x _ =>
        ((hη x).comp_continuous (continuous_apply x)).isOpen_fiber _
    · exact Set.mem_iInter₂.mpr fun _ _ => rfl
    · intro b hb
      exact Finset.prod_congr rfl fun x hx => Set.mem_iInter₂.mp hb x hx
  let Bad := {a : P | red (a v) = 1} ∩ {a : P | H a = 1}ᶜ
  have closed : IsClosed (j '' Bad) := by
    have t : IsClosed Bad := ((cr.comp_continuous (continuous_apply v)).isClosed_fiber 1).inter
      (lc.isOpen_fiber 1).isClosed_compl
    exact (t.isCompact.image cj).isClosed
  have good : (1:A) ∈ (j '' Bad)ᶜ := by
    rintro ⟨a,ha,h⟩
    exact ha.2 (show H a = 1 by rw [hj a h ha.1,map_one])
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one closed.isOpen_compl good
  let B := N.toSubgroup
  let Q := A ⧸ B
  let q : A →* Q := QuotientGroup.mk' B
  haveI : DiscreteTopology Q := QuotientGroup.discreteTopology (N := B) N.isOpen
  letI : Fintype Q := Fintype.ofFinite Q
  let red' : P →* κˣ := red.comp (Pi.evalMonoidHom L v)
  let F := (q.comp j).prod red'
  have sub : F.ker ≤ H.ker := by
    intro a ha
    change (q (j a),red (a v)) = ((1:Q),(1:κˣ)) at ha
    have ja : j a ∈ B := (QuotientGroup.eq_one_iff _).mp (congrArg Prod.fst ha)
    by_contra h
    exact hN ja ⟨a,⟨congrArg Prod.snd ha,h⟩,rfl⟩
  obtain ⟨m,hm⟩ := ext _ _ (QuotientGroup.kerLift F) (QuotientGroup.kerLift_injective F)
    (QuotientGroup.lift F.ker H sub)
  let χ : A →* kˣ := ((m.comp (MonoidHom.inl Q κˣ)).comp q)⁻¹
  let ε := m.comp (MonoidHom.inr Q κˣ)
  let M := Fintype.card Q
  have cm : IsLocallyConstant χ :=
    (IsLocallyConstant.of_discrete (fun x : Q => (m (x,1))⁻¹)).comp_continuous
      (show Continuous q from continuous_quot_mk)
  have pm (a : A) : χ a ^ M = 1 := by
    change (m (q a,1))⁻¹ ^ M = 1
    rw [inv_pow,← map_pow,Prod.pow_mk,one_pow,show q a ^ M = 1 from pow_card_eq_one]
    exact (congrArg Inv.inv (map_one m)).trans inv_one
  have corr (a : P) : χ (j a) * H a = ε (red (a v)) := by
    have eq : m (q (j a),red (a v)) = H a := hm (QuotientGroup.mk a)
    change (m (q (j a),1))⁻¹ * H a = m (1,red (a v))
    rw [inv_mul_eq_iff_eq_mul,← map_mul,← eq]
    simp
  haveI : NeZero n := ⟨by omega⟩
  let T := Matrix (Fin n) (Fin n) k
  let σ : Γ →* T := {
    toFun := fun g => (χ (art g) : k) • r g
    map_one' := by rw [map_one,map_one,map_one,Units.val_one,one_smul]
    map_mul' := by
      intro g h
      rw [map_mul art,map_mul χ,map_mul r,Units.val_mul,smul_mul_assoc,mul_smul_comm,smul_smul] }
  have sm (g) : σ g = (χ (art g) : k) • r g := rfl
  have eq (x : X) (b : L x) : H (unit x b) = η x b := by
    change ∏ y ∈ S, η y (Pi.mulSingle x b y) = _
    rw [Finset.prod_eq_single x,Pi.mulSingle_eq_same]
    · intro y _ hy
      rw [Pi.mulSingle_eq_of_ne hy,map_one]
    · intro hh
      rw [hηS x hh]
      rfl
  have et (x) (hx : x ∈ U) (g : I x) : σ g.val = scalar (ε (red (unit x (u x g) v))) := by
    obtain ⟨a₁,a₂⟩ := loc x hx g
    rw [sm,a₁,a₂,← corr,eq]
    unfold scalar
    rw [Units.val_mul,smul_smul]
  refine ⟨χ,ε,M,σ,Fintype.card_pos,cm,pm,corr,sm,?_,?_,?_,?_,?_,?_⟩
  · intro i h
    have hc : Continuous (fun g => (χ (art g) : k)) :=
      ((cm.comp_continuous ca).comp (fun u : kˣ => u.val)).continuous
    simp only [sm,Matrix.smul_apply,smul_eq_mul]
    exact hc.mul (cont i h)
  · intro g
    rw [sm,Matrix.det_smul,Fintype.card_fin,mul_pow,← pow_mul,← mul_assoc,mul_comm (n*d) M,
      pow_mul,← Units.val_pow_eq_pow_val,pm,Units.val_one,one_pow,pow_mul,det,one_pow,one_mul]
  · intro x hx hne g hg
    rw [MonoidHom.mem_ker,et x hx ⟨g,hg⟩]
    unfold scalar unit
    rw [Pi.mulSingle_eq_of_ne (Ne.symm hne),map_one,map_one,Units.val_one,one_smul]
  · intro hv
    have ev (g : I v) : σ g.val = scalar (ε (red (u v g))) := by
      rw [et v hv g]
      unfold unit
      rw [Pi.mulSingle_eq_same]
    let f := (ε.comp red).comp (u v)
    have inj : Function.Injective scalar := fun a b h =>
      Units.ext (smul_left_injective k (one_ne_zero : (1:T) ≠ 0) h)
    have crd : Nat.card f.range ∣ Fintype.card κ - 1 := by
      have h := ((red.comp (u v)).range.card_map_dvd ε).trans
        (Subgroup.card_subgroup_dvd_card _)
      rw [show Nat.card κˣ = Fintype.card κ - 1 from Nat.card_eq_fintype_card.trans (Fintype.card_units κ)] at h
      unfold f
      rw [show (ε.comp red).comp (u v) = ε.comp (red.comp (u v)) from rfl,MonoidHom.range_comp]
      exact h
    have rr : Set.range (fun g : I v => σ g.val) = scalar '' (f.range : Set kˣ) := by
      change _ = scalar '' Set.range f
      rw [← Set.range_comp]
      exact congrArg Set.range (funext ev)
    haveI : Finite f.range := by
      have h : (f.range : Set kˣ).Finite := (Set.finite_range ε).subset (by
        rintro _ ⟨g,rfl⟩
        exact ⟨red (u v g),rfl⟩)
      exact h
    refine ⟨ev,?_,?_,?_,?_⟩
    · intro g h
      rw [ev,h,map_one]
      exact one_smul k _
    · intro g
      rw [ev]
      unfold scalar
      rw [smul_pow,← Units.val_pow_eq_pow_val,← map_pow,← Fintype.card_units,
        pow_card_eq_one,map_one,Units.val_one,one_smul,one_pow]
    · rw [rr]
      exact (Set.toFinite _).image _
    · rw [rr,Set.ncard_image_of_injective _ inj]
      exact crd
  · intro g h h₁ h₂
    rw [sm,sm,h₁,h₂]
  intro W
  constructor
  · intro h g x hx
    have p := W.smul_mem ((χ (art g))⁻¹ : kˣ).val (h g x hx)
    rw [sm,Matrix.smul_mulVec,smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul] at p
    exact p
  · intro h g x hx
    rw [sm,Matrix.smul_mulVec]
    exact W.smul_mem _ (h g x hx)
